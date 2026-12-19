import asyncio
import json
import sys
import types
import unittest
from pathlib import Path
from unittest.mock import AsyncMock, patch


def load_bot_with_telegram_mocks():
    """Load bot.py without network/database packages so routing can be tested locally."""
    stubs = {}

    def module(name):
        value = types.ModuleType(name)
        stubs[name] = value
        sys.modules[name] = value
        return value

    dotenv = module("dotenv")
    dotenv.load_dotenv = lambda: None

    asyncpg = module("asyncpg")
    asyncpg.Pool = type("Pool", (), {})

    fitz = module("fitz")
    fitz.Document = type("Document", (), {})

    aiohttp = module("aiohttp")
    aiohttp.ClientSession = type("ClientSession", (), {})
    aiohttp.ClientTimeout = type("ClientTimeout", (), {})
    aiohttp.TCPConnector = type("TCPConnector", (), {})
    web = types.ModuleType("aiohttp.web")
    for name in ("Application", "Request", "Response", "AppRunner", "TCPSite"):
        setattr(web, name, type(name, (), {}))
    aiohttp.web = web
    stubs["aiohttp.web"] = web
    sys.modules["aiohttp.web"] = web

    telegram = module("telegram")

    class Markup:
        def __init__(self, keyboard, **kwargs):
            self.inline_keyboard = keyboard
            self.keyboard = keyboard
            self.options = kwargs

    class Button:
        def __init__(self, text, **kwargs):
            self.text = text
            self.__dict__.update(kwargs)

    telegram.Update = type("Update", (), {})
    telegram.ReplyKeyboardMarkup = Markup
    telegram.KeyboardButton = Button
    telegram.InlineKeyboardMarkup = Markup
    telegram.InlineKeyboardButton = Button

    errors = module("telegram.error")
    for name in ("NetworkError", "TimedOut", "Forbidden", "BadRequest", "TelegramError"):
        setattr(errors, name, type(name, (Exception,), {}))

    class RetryAfter(Exception):
        def __init__(self, retry_after=0):
            self.retry_after = retry_after

    errors.RetryAfter = RetryAfter

    ext = module("telegram.ext")
    for name in ("Application", "CommandHandler", "MessageHandler", "CallbackQueryHandler"):
        setattr(ext, name, type(name, (), {}))
    ext.filters = types.SimpleNamespace()
    ext.ContextTypes = types.SimpleNamespace(DEFAULT_TYPE=object)

    source_path = Path(__file__).resolve().parents[1] / "bot.py"
    source = source_path.read_text(encoding="utf-8")
    if sys.version_info < (3, 10):
        source = "from __future__ import annotations\n" + source
    module_name = "bot_broadcast_tests"
    bot_module = types.ModuleType(module_name)
    bot_module.__file__ = str(source_path)
    sys.modules[module_name] = bot_module
    exec(compile(source, str(source_path), "exec"), bot_module.__dict__)
    return bot_module


bot = load_bot_with_telegram_mocks()


class FakeUser:
    id = 123
    username = "admin"


class FakeMessage:
    def __init__(self):
        self.chat_id = 123
        self.reply_text = AsyncMock()


class FakeQuery:
    def __init__(self, data):
        self.data = data
        self.from_user = FakeUser()
        self.message = FakeMessage()
        self.answer = AsyncMock()
        self.edit_message_text = AsyncMock()


class FakeConnection:
    def __init__(self, campaign=None, recipient_count=0, fetchval_results=None):
        self.campaign = campaign
        self.recipient_count = recipient_count
        self.executed = []
        self.fetchval_results = list(fetchval_results or [])
        self.fetchval_queries = []

    async def fetchrow(self, query, *params):
        return self.campaign

    async def fetchval(self, query, *params):
        self.fetchval_queries.append(query)
        if self.fetchval_results:
            return self.fetchval_results.pop(0)
        if "COUNT(*)" in query:
            return self.recipient_count
        return None

    async def execute(self, query, *params):
        self.executed.append((query, params))

    def transaction(self):
        return FakeTransaction()


class FakeTransaction:
    async def __aenter__(self):
        return self

    async def __aexit__(self, exc_type, exc, tb):
        return False


class FakeAcquire:
    def __init__(self, connection):
        self.connection = connection

    async def __aenter__(self):
        return self.connection

    def __await__(self):
        async def resolve():
            return self.connection
        return resolve().__await__()

    async def __aexit__(self, exc_type, exc, tb):
        return False


class FakePool:
    def __init__(self, connection):
        self.connection = connection

    def acquire(self):
        return FakeAcquire(self.connection)

    async def release(self, connection):
        return None


class BroadcastManagerTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.old_admins = bot.ADMIN_IDS
        bot.ADMIN_IDS = {123}

    def tearDown(self):
        bot.ADMIN_IDS = self.old_admins

    async def test_asyncpg_pool_disables_prepared_statement_cache(self):
        old_pool = bot._db_pool
        old_url = bot.DATABASE_URL
        fake_pool = object()
        create_pool = AsyncMock(return_value=fake_pool)
        bot.asyncpg.create_pool = create_pool
        bot._db_pool = None
        bot.DATABASE_URL = "postgresql://db.example.test:5432/binchecker"
        try:
            await bot._db_connect()
        finally:
            bot._db_pool = old_pool
            bot.DATABASE_URL = old_url
            del bot.asyncpg.create_pool

        self.assertIs(bot._db_pool, old_pool)
        self.assertEqual(create_pool.await_args.kwargs["statement_cache_size"], 0)

    async def test_create_opens_saved_draft_without_starting_send(self):
        query = FakeQuery("bc:create")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "db_fetchone", new=AsyncMock(return_value={"id": 17})), \
             patch.object(bot, "_bc_schedule_worker", new=AsyncMock()) as schedule:
            await bot.broadcast_callback(update, context)

        self.assertEqual(context.user_data["broadcast_campaign_id"], 17)
        self.assertEqual(context.user_data["broadcast_step"], "builder_photo")
        self.assertFalse(schedule.await_count)
        markup = query.edit_message_text.await_args.kwargs["reply_markup"]
        callbacks = [button.callback_data for row in markup.inline_keyboard for button in row]
        self.assertIn("bc:builder_next:photo:17", callbacks)
        self.assertFalse(any(callback.startswith("bc:type:") for callback in callbacks))

    async def test_skipping_optional_stages_cannot_preview_an_empty_campaign(self):
        campaign = {
            "id": 71, "status": "draft", "message_type": None,
            "photo_file_id": None, "body": None, "buttons_json": "[]",
        }
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 71}, application=types.SimpleNamespace(bot_data={}), bot=object())
        for callback_data, expected_step in (
            ("bc:builder_next:photo:71", "builder_text"),
            ("bc:builder_next:text:71", "builder_buttons"),
        ):
            query = FakeQuery(callback_data)
            update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
            with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
                await bot.broadcast_callback(update, context)
            self.assertEqual(context.user_data["broadcast_step"], expected_step)
            labels = [button.text for row in query.edit_message_text.await_args.kwargs["reply_markup"].inline_keyboard for button in row]
            self.assertIn("Далее" if expected_step == "builder_text" else "Пропустить", labels)
            self.assertTrue(any("Отмена" in label for label in labels))
            if expected_step == "builder_text":
                self.assertIn("⬅️ Назад", labels)

        query = FakeQuery("bc:builder_next:buttons:71")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "_bc_render_preview", new=AsyncMock()) as render:
            await bot.broadcast_callback(update, context)

        self.assertIn("Пустую рассылку запустить нельзя", query.edit_message_text.await_args.args[0])
        self.assertNotIn("broadcast_step", context.user_data)
        render.assert_not_awaited()
        controls = query.edit_message_text.await_args.kwargs["reply_markup"]
        callbacks = [button.callback_data for row in controls.inline_keyboard for button in row]
        self.assertIn("bc:builder_edit:photo:71", callbacks)
        self.assertIn("bc:builder_edit:text:71", callbacks)

    async def test_back_navigation_keeps_saved_campaign_content(self):
        campaign = {
            "id": 72, "status": "draft", "message_type": "photo",
            "photo_file_id": "saved-photo", "body": "saved caption", "buttons_json": "[]",
        }
        query = FakeQuery("bc:builder_back:photo:72")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            await bot.broadcast_callback(update, context)

        save.assert_not_awaited()
        self.assertEqual(context.user_data["broadcast_step"], "builder_photo")
        self.assertEqual(query.edit_message_text.await_args.kwargs["reply_markup"].inline_keyboard[0][0].callback_data, "bc:builder_next:photo:72")

    async def test_photo_stage_saves_file_id_and_advances_to_text_stage(self):
        campaign = {
            "id": 73, "status": "draft", "message_type": None,
            "photo_file_id": None, "body": None, "buttons_json": "[]",
        }
        updated = {**campaign, "message_type": "photo", "photo_file_id": "saved-file-id"}
        message = types.SimpleNamespace(
            photo=[types.SimpleNamespace(file_id="saved-file-id")],
            caption="caption from upload is not the text step",
            reply_text=AsyncMock(),
        )
        update = types.SimpleNamespace(effective_user=FakeUser(), message=message)
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 73, "broadcast_step": "builder_photo"}, bot=object())
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, updated])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            await bot.handle_admin_broadcast_photo(update, context)

        self.assertIn("photo_file_id = $2", save.await_args.args[0])
        self.assertNotIn("body =", save.await_args.args[0])
        self.assertEqual(context.user_data["broadcast_step"], "builder_text")
        self.assertIn("Шаг 2/3", message.reply_text.await_args.args[0])

    async def test_photo_only_campaign_skips_text_and_buttons_to_preview(self):
        campaign = {
            "id": 80, "status": "draft", "message_type": "photo",
            "photo_file_id": "photo-id", "body": None, "buttons_json": "[]",
        }
        context = types.SimpleNamespace(
            user_data={"broadcast_campaign_id": 80, "broadcast_step": "builder_text"},
            application=types.SimpleNamespace(bot_data={}),
            bot=object(),
        )
        text_skip = FakeQuery("bc:builder_next:text:80")
        text_update = types.SimpleNamespace(callback_query=text_skip, effective_user=text_skip.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
            await bot.broadcast_callback(text_update, context)
        self.assertEqual(context.user_data["broadcast_step"], "builder_buttons")

        finish = FakeQuery("bc:builder_next:buttons:80")
        finish_update = types.SimpleNamespace(callback_query=finish, effective_user=finish.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "_bc_render_preview", new=AsyncMock()) as render:
            await bot.broadcast_callback(finish_update, context)

        render.assert_awaited_once_with(context.bot, 123, campaign)
        self.assertIn("Предпросмотр рассылки", finish.message.reply_text.await_args.args[0])

    async def test_text_after_skipping_photo_becomes_text_only_campaign(self):
        campaign = {
            "id": 74, "status": "draft", "message_type": None,
            "photo_file_id": None, "body": None, "buttons_json": "[]",
        }
        query = FakeQuery("bc:builder_next:photo:74")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 74}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
            await bot.broadcast_callback(update, context)

        message = types.SimpleNamespace(text="Text only", reply_text=AsyncMock())
        text_update = types.SimpleNamespace(effective_user=FakeUser(), message=message)
        updated = {**campaign, "message_type": "text", "body": "Text only"}
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, updated])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            handled = await bot._bc_handle_text_input(text_update, context)

        self.assertTrue(handled)
        self.assertIn("ELSE 'text'", save.await_args.args[0])
        self.assertEqual(save.await_args.args[1], (74, "Text only"))
        self.assertEqual(context.user_data["broadcast_step"], "builder_buttons")

    async def test_text_limit_is_caption_limit_when_photo_is_present(self):
        campaign = {
            "id": 75, "status": "draft", "message_type": "photo",
            "photo_file_id": "existing-photo", "body": None, "buttons_json": "[]",
        }
        message = types.SimpleNamespace(text="x" * (bot.BC_MAX_CAPTION + 1), reply_text=AsyncMock())
        update = types.SimpleNamespace(effective_user=FakeUser(), message=message)
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 75, "broadcast_step": "builder_text"})
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            handled = await bot._bc_handle_text_input(update, context)

        self.assertTrue(handled)
        save.assert_not_awaited()
        self.assertIn(str(bot.BC_MAX_CAPTION), message.reply_text.await_args.args[0])

    async def test_text_only_and_photo_only_previews_have_full_edit_controls(self):
        campaigns = [
            {"id": 76, "message_type": "text", "photo_file_id": None, "body": "text", "buttons_json": "[]"},
            {"id": 77, "message_type": "photo", "photo_file_id": "photo-id", "body": None, "buttons_json": "[]"},
        ]
        for campaign in campaigns:
            message = FakeMessage()
            with patch.object(bot, "_bc_render_preview", new=AsyncMock()) as render:
                shown = await bot._bc_show_preview(message, object(), campaign)
            self.assertTrue(shown)
            render.assert_awaited_once()
            controls = message.reply_text.await_args.kwargs["reply_markup"]
            labels = [button.text for row in controls.inline_keyboard for button in row]
            self.assertIn("🚀 Запустить рассылку", labels)
            self.assertIn("✏️ Изменить сообщение", labels)
            self.assertIn("🖼 Изменить фотографию", labels)
            self.assertIn("🔘 Изменить кнопки", labels)

    async def test_removing_text_or_photo_preserves_other_content(self):
        cases = (
            ("bc:builder_remove:text:78", "photo_file_id IS NOT NULL", {"photo_file_id": "photo", "body": None, "message_type": "photo"}),
            ("bc:builder_remove:photo:79", "body IS NOT NULL", {"photo_file_id": None, "body": "text", "message_type": "text"}),
        )
        for callback_data, expected_sql, campaign in cases:
            campaign = {"id": int(callback_data.split(":")[-1]), "status": "draft", "buttons_json": "[]", **campaign}
            query = FakeQuery(callback_data)
            update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
            context = types.SimpleNamespace(user_data={}, bot=object(), application=types.SimpleNamespace(bot_data={}))
            with patch.object(bot, "db_execute", new=AsyncMock()) as save, \
                 patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
                 patch.object(bot, "_bc_show_preview", new=AsyncMock()) as preview:
                await bot.broadcast_callback(update, context)
            self.assertIn(expected_sql, save.await_args.args[0])
            preview.assert_awaited_once()

    async def test_broadcast_callbacks_reject_non_admins_before_database_access(self):
        query = FakeQuery("bc:create")
        query.from_user = types.SimpleNamespace(id=456, username="not-admin")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "db_fetchone", new=AsyncMock()) as fetch:
            await bot.broadcast_callback(update, context)

        query.answer.assert_awaited_once_with("Недостаточно прав", show_alert=True)
        fetch.assert_not_awaited()

    async def test_preview_renders_only_to_admin_and_does_not_schedule(self):
        campaign = {
            "id": 9,
            "status": "draft",
            "message_type": "photo",
            "photo_file_id": "telegram-file-id",
            "body": "Caption",
            "buttons_json": json.dumps([[{"text": "Open", "url": "https://example.com"}]]),
        }
        query = FakeQuery("bc:preview:9")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, bot=object(), application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "_bc_render_preview", new=AsyncMock()) as preview, \
             patch.object(bot, "_bc_schedule_worker", new=AsyncMock()) as schedule:
            await bot.broadcast_callback(update, context)

        preview.assert_awaited_once_with(context.bot, 123, campaign)
        schedule.assert_not_awaited()
        controls = query.message.reply_text.await_args.kwargs["reply_markup"]
        labels = [button.text for row in controls.inline_keyboard for button in row]
        self.assertIn("🚀 Запустить рассылку", labels)
        self.assertIn("✏️ Изменить сообщение", labels)
        self.assertIn("🖼 Изменить фотографию", labels)
        self.assertIn("🔘 Изменить кнопки", labels)
        self.assertIn("❌ Отменить создание", labels)

    async def test_count_is_snapshotted_before_second_confirmation(self):
        campaign = {
            "id": 31,
            "status": "draft",
            "message_type": "text",
            "photo_file_id": None,
            "body": "Hello",
            "recipients_snapshotted": False,
            "total_recipients": 0,
        }
        connection = FakeConnection(campaign, recipient_count=3)
        old_pool = bot._db_pool
        bot._db_pool = FakePool(connection)
        query = FakeQuery("bc:launch:31")
        try:
            await bot._bc_start_campaign_confirm(query, 31)
        finally:
            bot._db_pool = old_pool

        insert = next((sql for sql, _ in connection.executed if "INSERT INTO broadcast_recipients" in sql), None)
        self.assertIsNotNone(insert)
        text = query.edit_message_text.await_args.args[0]
        self.assertIn("Получателей: 3", text)
        markup = query.edit_message_text.await_args.kwargs["reply_markup"]
        callbacks = [button.callback_data for row in markup.inline_keyboard for button in row]
        self.assertIn("bc:launch_confirm:31", callbacks)

    async def test_empty_campaign_cannot_snapshot_recipients_or_request_launch(self):
        campaign = {
            "id": 30,
            "status": "draft",
            "message_type": None,
            "photo_file_id": None,
            "body": None,
            "buttons_json": "[]",
            "recipients_snapshotted": False,
            "total_recipients": 0,
        }
        connection = FakeConnection(campaign)
        old_pool = bot._db_pool
        bot._db_pool = FakePool(connection)
        query = FakeQuery("bc:launch:30")
        try:
            await bot._bc_start_campaign_confirm(query, 30)
        finally:
            bot._db_pool = old_pool

        self.assertEqual(connection.executed, [])
        self.assertIn("Сначала добавь содержимое", query.edit_message_text.await_args.args[0])

    async def test_stale_launch_confirmation_cannot_reconfirm_started_campaign(self):
        campaign = {
            "id": 32,
            "status": "pending",
            "message_type": "text",
            "photo_file_id": None,
            "body": "Hello",
            "recipients_snapshotted": True,
            "total_recipients": 3,
            "started_at": object(),
        }
        connection = FakeConnection(campaign, recipient_count=3)
        old_pool = bot._db_pool
        bot._db_pool = FakePool(connection)
        query = FakeQuery("bc:launch:32")
        try:
            await bot._bc_start_campaign_confirm(query, 32)
        finally:
            bot._db_pool = old_pool

        self.assertEqual(connection.executed, [])
        self.assertIn("уже подтверждена", query.edit_message_text.await_args.args[0])

    async def test_stale_edit_action_cannot_reset_started_campaign(self):
        campaign = {
            "id": 33,
            "status": "pending",
            "started_at": object(),
        }
        connection = FakeConnection(campaign)
        old_pool = bot._db_pool
        bot._db_pool = FakePool(connection)
        query = FakeQuery("bc:launch_back:33")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        try:
            with patch.object(bot, "_db_connect", new=AsyncMock()), \
                 patch.object(bot, "_bc_edit_campaign", new=AsyncMock()) as edit:
                await bot.broadcast_callback(update, context)
        finally:
            bot._db_pool = old_pool

        self.assertFalse(any("DELETE FROM broadcast_recipients" in sql for sql, _ in connection.executed))
        edit.assert_awaited_once_with(query, 33, context)

    async def test_explicit_launch_confirmation_is_the_only_start_path(self):
        query = FakeQuery("bc:launch_confirm:31")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "db_fetchone", new=AsyncMock(return_value={"id": 31})) as update_status, \
             patch.object(bot, "_bc_schedule_worker", new=AsyncMock()) as schedule:
            await bot.broadcast_callback(update, context)

        self.assertIn("started_at = now()", update_status.await_args.args[0])
        self.assertIn("status = 'pending'", update_status.await_args.args[0])
        schedule.assert_awaited_once_with(context.application, 31)
        self.assertIn("принята к запуску", query.edit_message_text.await_args.args[0])

    async def test_local_worker_scheduler_deduplicates_campaign_tasks(self):
        application = types.SimpleNamespace(bot_data={})
        started = asyncio.Event()
        finish = asyncio.Event()

        async def blocked_worker(app, campaign_id):
            started.set()
            await finish.wait()

        with patch.object(bot, "_bc_worker", new=blocked_worker), \
             patch.object(bot, "_bc_reschedule_if_active", new=AsyncMock()):
            await bot._bc_schedule_worker(application, 99)
            first_task = application.bot_data["broadcast_tasks"][99]
            await bot._bc_schedule_worker(application, 99)
            second_task = application.bot_data["broadcast_tasks"][99]

            self.assertIs(first_task, second_task)
            self.assertEqual(len(application.bot_data["broadcast_tasks"]), 1)

            await started.wait()
            finish.set()
            await first_task
            await asyncio.sleep(0)

    async def test_pause_resume_and_cancel_are_database_transitions(self):
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))

        pause_query = FakeQuery("bc:pause:12")
        pause_update = types.SimpleNamespace(callback_query=pause_query, effective_user=pause_query.from_user)
        paused_campaign = {"id": 12, "status": "paused", "created_at": None, "total_recipients": 4, "sent_count": 1, "error_count": 0}
        with patch.object(bot, "db_execute", new=AsyncMock()) as execute, \
             patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=paused_campaign)), \
             patch.object(bot, "_bc_show_detail", new=AsyncMock()):
            await bot.broadcast_callback(pause_update, context)
        self.assertIn("status = 'paused'", execute.await_args.args[0])

        resume_query = FakeQuery("bc:resume:12")
        resume_update = types.SimpleNamespace(callback_query=resume_query, effective_user=resume_query.from_user)
        with patch.object(bot, "db_fetchone", new=AsyncMock(return_value={"id": 12})) as execute, \
             patch.object(bot, "_bc_schedule_worker", new=AsyncMock()) as schedule:
            await bot.broadcast_callback(resume_update, context)
        self.assertIn("status = 'pending'", execute.await_args.args[0])
        schedule.assert_awaited_once_with(context.application, 12)

        cancel_query = FakeQuery("bc:cancel:12")
        cancel_update = types.SimpleNamespace(callback_query=cancel_query, effective_user=cancel_query.from_user)
        with patch.object(bot, "db_execute", new=AsyncMock()) as execute, \
             patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value={**paused_campaign, "status": "cancelled"})), \
             patch.object(bot, "_bc_show_detail", new=AsyncMock()):
            await bot.broadcast_callback(cancel_update, context)
        self.assertIn("status = 'cancelled'", execute.await_args.args[0])

    async def test_restart_recovery_pauses_and_marks_in_flight_delivery_unknown(self):
        connection = FakeConnection(fetchval_results=[True, "running", 1])
        old_pool = bot._db_pool
        bot._db_pool = FakePool(connection)
        try:
            with patch.object(bot, "db_fetchall", new=AsyncMock(return_value=[{"id": 77}])), \
                 patch.object(bot, "_db_connect", new=AsyncMock()):
                await bot.recover_broadcasts_on_startup()
        finally:
            bot._db_pool = old_pool

        sql = "\n".join(connection.fetchval_queries + [statement for statement, _ in connection.executed])
        self.assertIn("status = 'paused'", sql)
        self.assertIn("status = 'unknown'", sql)
        self.assertIn("error_count = error_count +", sql)

    async def test_startup_recovery_does_not_schedule_campaigns_automatically(self):
        old_pool = bot._db_pool
        bot._db_pool = FakePool(FakeConnection())
        try:
            with patch.object(bot, "db_fetchall", new=AsyncMock(return_value=[])) as query, \
                 patch.object(bot, "_db_connect", new=AsyncMock()), \
                 patch.object(bot, "_bc_schedule_worker", new=AsyncMock()) as schedule:
                await bot.recover_broadcasts_on_startup()
        finally:
            bot._db_pool = old_pool

        recovery_sql = query.await_args.args[0]
        self.assertIn("r.status = 'sending' OR c.status = 'running'", recovery_sql)
        self.assertNotIn("c.status = 'pending'", recovery_sql)
        schedule.assert_not_awaited()

    async def test_photo_delivery_reuses_file_id_and_buttons(self):
        class FakeBot:
            def __init__(self):
                self.send_photo = AsyncMock()
                self.send_message = AsyncMock()

        fake_bot = FakeBot()
        campaign = {
            "id": 8,
            "message_type": "photo",
            "photo_file_id": "stored-file-id",
            "body": "Caption",
            "buttons_json": json.dumps([[{"text": "Go", "url": "https://example.com"}]]),
        }
        await bot._bc_send_one(fake_bot, campaign, 456)
        fake_bot.send_photo.assert_awaited_once()
        kwargs = fake_bot.send_photo.await_args.kwargs
        self.assertEqual(kwargs["photo"], "stored-file-id")
        self.assertEqual(kwargs["caption"], "Caption")
        self.assertEqual(kwargs["reply_markup"].inline_keyboard[0][0].url, "https://example.com")
        fake_bot.send_message.assert_not_awaited()

        campaign["body"] = ""
        fake_bot.send_photo.reset_mock()
        await bot._bc_send_one(fake_bot, campaign, 456)
        self.assertIsNone(fake_bot.send_photo.await_args.kwargs["caption"])

    async def test_text_delivery_uses_exact_text_and_inline_markup(self):
        class FakeBot:
            def __init__(self):
                self.send_photo = AsyncMock()
                self.send_message = AsyncMock()

        fake_bot = FakeBot()
        campaign = {
            "id": 10,
            "message_type": "text",
            "body": "Plain broadcast text",
            "buttons_json": json.dumps([[{"text": "First", "url": "https://one.example"}], [{"text": "Second", "url": "https://two.example"}]]),
        }
        await bot._bc_send_one(fake_bot, campaign, 456)
        fake_bot.send_message.assert_awaited_once()
        kwargs = fake_bot.send_message.await_args.kwargs
        self.assertEqual(kwargs["text"], "Plain broadcast text")
        self.assertEqual(len(kwargs["reply_markup"].inline_keyboard), 2)
        fake_bot.send_photo.assert_not_awaited()

    async def test_text_creation_saves_draft_without_sending_to_recipients(self):
        campaign = {"id": 55, "status": "draft", "message_type": None, "photo_file_id": None, "body": None, "buttons_json": "[]"}
        message = types.SimpleNamespace(text="Hello", reply_text=AsyncMock())
        update = types.SimpleNamespace(effective_user=FakeUser(), message=message)
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 55, "broadcast_step": "builder_text"})
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, {**campaign, "message_type": "text", "body": "Hello"}])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save, \
             patch.object(bot, "_bc_builder_prompt", wraps=bot._bc_builder_prompt) as prompt:
            handled = await bot._bc_handle_text_input(update, context)

        self.assertTrue(handled)
        self.assertIn("SET body = $2", save.await_args.args[0])
        prompt.assert_called_once()
        self.assertEqual(context.user_data["broadcast_step"], "builder_buttons")

    async def test_photo_creation_persists_file_id_and_optional_caption(self):
        campaign = {"id": 56, "status": "draft", "message_type": "photo", "body": None, "photo_file_id": None}
        message = types.SimpleNamespace(
            photo=[types.SimpleNamespace(file_id="photo-file-id")],
            caption=None,
            reply_text=AsyncMock(),
        )
        update = types.SimpleNamespace(effective_user=FakeUser(), message=message)
        context = types.SimpleNamespace(user_data={"broadcast_campaign_id": 56, "broadcast_step": "content_photo"})
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, {**campaign, "photo_file_id": "photo-file-id", "body": ""}])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save, \
             patch.object(bot, "_bc_show_editor", new=AsyncMock()) as editor:
            await bot.handle_admin_broadcast_photo(update, context)

        self.assertIn("photo_file_id = $2", save.await_args.args[0])
        self.assertEqual(save.await_args.args[1], (56, "photo-file-id", ""))
        editor.assert_awaited_once()

    async def test_inline_buttons_can_be_appended_in_same_or_new_row(self):
        campaign = {"id": 88, "status": "draft", "buttons_json": json.dumps([[{"text": "A", "url": "https://a.example"}]])}
        context = types.SimpleNamespace(user_data={"broadcast_button_draft": {"text": "B", "url": "https://b.example"}})
        query = FakeQuery("bc:button_place:88:same")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, {**campaign, "buttons_json": json.dumps([[{"text": "A", "url": "https://a.example"}, {"text": "B", "url": "https://b.example"}]])}])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save, \
             patch.object(bot, "_bc_show_buttons", new=AsyncMock()):
            await bot.broadcast_callback(update, context)
        stored_rows = json.loads(save.await_args.args[1][1])
        self.assertEqual(len(stored_rows), 1)
        self.assertEqual([button["text"] for button in stored_rows[0]], ["A", "B"])

        campaign["buttons_json"] = json.dumps(stored_rows)
        context.user_data["broadcast_button_draft"] = {"text": "C", "url": "https://c.example"}
        query = FakeQuery("bc:button_place:88:new")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        updated_campaign = {**campaign, "buttons_json": json.dumps([stored_rows[0], [{"text": "C", "url": "https://c.example"}]])}
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, updated_campaign])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save, \
             patch.object(bot, "_bc_show_buttons", new=AsyncMock()):
            await bot.broadcast_callback(update, context)
        stored_rows = json.loads(save.await_args.args[1][1])
        self.assertEqual(len(stored_rows), 2)

    async def test_builder_add_button_collects_title_url_and_returns_to_button_step(self):
        campaign = {"id": 89, "status": "draft", "message_type": "text", "photo_file_id": None, "body": "Text", "buttons_json": "[]"}
        context = types.SimpleNamespace(
            user_data={"broadcast_campaign_id": 89, "broadcast_builder": True},
            application=types.SimpleNamespace(bot_data={}),
        )
        query = FakeQuery("bc:builder_add_button:89")
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
            await bot.broadcast_callback(update, context)
        self.assertEqual(context.user_data["broadcast_step"], "button_text")

        title_message = types.SimpleNamespace(text="Open", reply_text=AsyncMock())
        title_update = types.SimpleNamespace(effective_user=FakeUser(), message=title_message)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
            await bot._bc_handle_text_input(title_update, context)
        self.assertEqual(context.user_data["broadcast_step"], "button_url")
        self.assertEqual(context.user_data["broadcast_button_draft"], {"text": "Open"})

        invalid_message = types.SimpleNamespace(text="javascript:alert(1)", reply_text=AsyncMock())
        invalid_update = types.SimpleNamespace(effective_user=FakeUser(), message=invalid_message)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            await bot._bc_handle_text_input(invalid_update, context)
        save.assert_not_awaited()
        self.assertEqual(context.user_data["broadcast_step"], "button_url")

        url_message = types.SimpleNamespace(text="https://example.com", reply_text=AsyncMock())
        url_update = types.SimpleNamespace(effective_user=FakeUser(), message=url_message)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(return_value=campaign)):
            await bot._bc_handle_text_input(url_update, context)
        self.assertIsNone(context.user_data["broadcast_step"])
        placement = url_message.reply_text.await_args.kwargs["reply_markup"]
        placement_callbacks = [button.callback_data for row in placement.inline_keyboard for button in row]
        self.assertIn("bc:button_place:89:same", placement_callbacks)
        self.assertIn("bc:button_place:89:new", placement_callbacks)

        updated = {**campaign, "buttons_json": json.dumps([[{"text": "Open", "url": "https://example.com"}]])}
        place_query = FakeQuery("bc:button_place:89:new")
        place_update = types.SimpleNamespace(callback_query=place_query, effective_user=place_query.from_user)
        with patch.object(bot, "_bc_get_campaign", new=AsyncMock(side_effect=[campaign, updated])), \
             patch.object(bot, "db_execute", new=AsyncMock()) as save:
            await bot.broadcast_callback(place_update, context)

        self.assertIn("buttons_json = $2", save.await_args.args[0])
        self.assertEqual(context.user_data.get("broadcast_button_draft"), None)
        self.assertIn("Кнопка добавлена", place_query.edit_message_text.await_args.args[0])
        self.assertEqual(place_query.edit_message_text.await_args.kwargs["reply_markup"].inline_keyboard[0][0].callback_data, "bc:builder_add_button:89")

    async def test_delete_is_restricted_to_inactive_campaigns(self):
        completed_conn = FakeConnection(campaign={"status": "completed"})
        active_conn = FakeConnection(campaign={"status": "running"})
        old_pool = bot._db_pool
        try:
            bot._db_pool = FakePool(completed_conn)
            self.assertTrue(await bot._bc_delete_campaign(101))
            bot._db_pool = FakePool(active_conn)
            self.assertFalse(await bot._bc_delete_campaign(102))
        finally:
            bot._db_pool = old_pool
        self.assertTrue(any("DELETE FROM broadcast_campaigns" in sql for sql, _ in completed_conn.executed))
        self.assertFalse(any("DELETE FROM broadcast_campaigns" in sql for sql, _ in active_conn.executed))

    async def test_active_campaign_list_uses_correct_count_and_page_offset(self):
        query = FakeQuery("bc:list:active:2")
        campaign_rows = [{
            "id": 101,
            "status": "running",
            "started_at": None,
            "sent_count": 20,
            "total_recipients": 25,
        }]
        update = types.SimpleNamespace(callback_query=query, effective_user=query.from_user)
        context = types.SimpleNamespace(user_data={}, application=types.SimpleNamespace(bot_data={}))
        with patch.object(bot, "db_fetchone", new=AsyncMock(return_value={"n": 25})) as count_query, \
             patch.object(bot, "db_fetchall", new=AsyncMock(return_value=campaign_rows)) as page_query:
            await bot.broadcast_callback(update, context)

        self.assertIn("status IN ('running','paused','pending')", count_query.await_args.args[0])
        self.assertEqual(page_query.await_args.args[1], (10, 20))
        self.assertIn("страница 3/3", query.edit_message_text.await_args.args[0])
        controls = query.edit_message_text.await_args.kwargs["reply_markup"]
        callbacks = [button.callback_data for row in controls.inline_keyboard for button in row]
        self.assertIn("bc:show:101", callbacks)
        self.assertIn("bc:list:active:1", callbacks)
        self.assertNotIn("bc:list:active:3", callbacks)

    def test_campaign_summary_calculates_counts_and_progress(self):
        summary = bot._bc_summary({
            "id": 102,
            "status": "running",
            "started_at": None,
            "created_at": None,
            "total_recipients": 20,
            "sent_count": 7,
            "error_count": 2,
        })

        self.assertIn("Получателей: 20", summary)
        self.assertIn("Успешно: 7", summary)
        self.assertIn("Ошибок/неизвестно: 2", summary)
        self.assertIn("Осталось: 11", summary)
        self.assertIn("Прогресс: 45%", summary)

    async def test_retry_after_retries_but_timeout_is_not_replayed(self):
        campaign = {"id": 44}
        retry = bot.RetryAfter(0)
        with patch.object(bot, "_bc_throttled_send", new=AsyncMock(side_effect=[retry, object()])) as send, \
             patch.object(bot, "_bc_wait_before_retry", new=AsyncMock(return_value=True)), \
             patch.object(bot, "_bc_mark_recipient", new=AsyncMock()) as mark, \
             patch.object(bot.asyncio, "sleep", new=AsyncMock()):
            await bot._bc_process_recipient(object(), campaign, 456)
        self.assertEqual(send.await_count, 2)
        mark.assert_awaited_once_with(44, 456, "sent")

        timeout = bot.TimedOut()
        with patch.object(bot, "_bc_throttled_send", new=AsyncMock(side_effect=timeout)) as send, \
             patch.object(bot, "_bc_mark_recipient", new=AsyncMock()) as mark:
            await bot._bc_process_recipient(object(), campaign, 789)
        send.assert_awaited_once()
        mark.assert_awaited_once_with(44, 789, "unknown", "TimedOut")

        forbidden = bot.Forbidden()
        with patch.object(bot, "_bc_throttled_send", new=AsyncMock(side_effect=forbidden)), \
             patch.object(bot, "_bc_mark_recipient", new=AsyncMock()) as mark:
            await bot._bc_process_recipient(object(), campaign, 790)
        mark.assert_awaited_once_with(44, 790, "failed", "forbidden")

    def test_limits_and_inline_button_rows(self):
        self.assertTrue(bot._bc_valid_url("https://example.com/path"))
        self.assertFalse(bot._bc_valid_url("javascript:alert(1)"))
        self.assertFalse(bot._bc_valid_url("https:///missing-host"))
        self.assertEqual(bot._bc_text_length("😀"), 2)
        self.assertGreater(bot._bc_text_length("😀" * 2049), bot.BC_MAX_TEXT)
        self.assertEqual(bot._bc_flat_position([[{"text": "A"}], [{"text": "B"}]], 1), (1, 0, {"text": "B"}))


if __name__ == "__main__":
    unittest.main()
