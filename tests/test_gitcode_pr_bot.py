import copy
import json
import sys
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch
from urllib import parse as urllib_parse

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import gitcode_pr_bot as mod  # noqa: E402
from gitcode_pr_bot import (  # noqa: E402
    ApiError,
    GitCodeClient,
    PrBot,
    StateStore,
    build_mention_regex,
    find_latest_mention,
    load_token,
)


T0 = datetime(2026, 12, 19, 10, 0, tzinfo=timezone.utc)


def make_comment(body, when, author="alice", cid=1, reply=None):
    return {
        "id": cid,
        "body": body,
        "created_at": when.isoformat(),
        "user": {"login": author},
        "reply": reply or [],
    }


class FakeClient:
    """模拟 GitCode API，并在内存中维护 PR 状态。"""

    def __init__(self, login="me"):
        self.login = login
        self.org_prs = []
        self.pulls = {}
        self.comments = {}
        self.repo_ids = {}
        self.repo_by_id = {}
        self.calls = []
        self.fail_pass_approval = 0
        self.review_marks_approval = False

    def get_current_user(self):
        self.calls.append(("get_current_user",))
        return {"login": self.login}

    def get_repo_open_pull_requests(
        self, owner, repo, *, updated_after=None, per_page=100
    ):
        self.calls.append(("repo_prs", owner, repo, updated_after, per_page))
        result = []
        for pr in self.org_prs:
            repo_obj = (pr.get("base") or {}).get("repo") or {}
            owner_path = ((repo_obj.get("name_space") or {}).get("path")) or owner
            if repo_obj.get("path") == repo and owner_path == owner:
                result.append(copy.deepcopy(pr))
        return result

    def get_pull_comments(self, owner, repo, number, *, per_page=100):
        self.calls.append(("comments", owner, repo, number))
        return copy.deepcopy(self.comments.get((owner, repo, number), []))

    def get_pull(self, owner, repo, number):
        self.calls.append(("get_pull", owner, repo, number))
        return copy.deepcopy(self.pulls[(owner, repo, number)])

    def get_repository(self, owner, repo):
        self.calls.append(("get_repository", owner, repo))
        return {"id": self.repo_ids.get((owner, repo), 123)}

    def add_assignee(self, owner, repo, number, login, existing_logins=None):
        existing = list(existing_logins or [])
        self.calls.append(("add_assignee", owner, repo, number, login, existing))
        detail = self.pulls[(owner, repo, number)]
        old = {item["login"]: item for item in detail.get("assignees", [])}
        new_list = [old.get(name, {"login": name, "accept": False}) for name in existing]
        if not any(item["login"] == login for item in new_list):
            new_list.append({"login": login, "accept": False})
        detail["assignees"] = new_list

    def add_reviewer(self, owner, repo, number, login):
        self.calls.append(("add_reviewer", owner, repo, number, login))
        detail = self.pulls[(owner, repo, number)]
        detail.setdefault("approval_reviewers", [])
        if not any(item["login"] == login for item in detail["approval_reviewers"]):
            detail["approval_reviewers"].append(
                {"login": login, "accept": False, "accept_status": "pending"}
            )

    def pass_review(self, owner, repo, number):
        self.calls.append(("pass_review", owner, repo, number))
        detail = self.pulls[(owner, repo, number)]
        for item in detail.get("assignees", []):
            if item["login"].lower() == self.login.lower():
                item["accept"] = True
        if self.review_marks_approval:
            for item in detail.get("approval_reviewers", []):
                if item["login"].lower() == self.login.lower():
                    item["accept"] = True
                    item["accept_status"] = "approved"

    def fallback_pass_review(self, repo_id, number):
        self.calls.append(("fallback_pass_review", repo_id, number))
        owner, repo = self.repo_by_id[repo_id]
        detail = self.pulls[(owner, repo, number)]
        for item in detail.get("assignees", []):
            if item["login"].lower() == self.login.lower():
                item["accept"] = True

    def pass_approval(self, repo_id, number):
        self.calls.append(("pass_approval", repo_id, number))
        if self.fail_pass_approval > 0:
            self.fail_pass_approval -= 1
            raise ApiError(500, "approval failed")
        owner, repo = self.repo_by_id[repo_id]
        detail = self.pulls[(owner, repo, number)]
        for item in detail.get("approval_reviewers", []):
            if item["login"].lower() == self.login.lower():
                item["accept"] = True
                item["accept_status"] = "approved"

    def call_names(self):
        return [call[0] for call in self.calls]


class BotTestCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.state_path = Path(self.tmp.name) / "state.json"
        self.client = FakeClient()
        self.client.repo_ids[("Cangjie", "repo")] = 123
        self.client.repo_by_id[123] = ("Cangjie", "repo")
        self.state = StateStore(self.state_path)
        self.bot = PrBot(
            self.client,
            self.state,
            org="Cangjie",
            repos=("repo",),
            full_scan_interval=300,
        )
        with patch.object(mod, "utcnow", return_value=T0):
            self.bot.initialize()

    def add_pr(
        self,
        number=12,
        *,
        owner="Cangjie",
        repo="repo",
        head="abc",
        state="open",
        assignees=None,
        reviewers=None,
        comments=None,
        notes=None,
    ):
        key = (owner, repo, number)
        self.client.pulls[key] = {
            "number": number,
            "state": state,
            "head": {"sha": head},
            "assignees": copy.deepcopy(assignees) if assignees is not None else [],
            "approval_reviewers": copy.deepcopy(reviewers)
            if reviewers is not None
            else [],
        }
        self.client.comments[key] = copy.deepcopy(comments) if comments else []
        pr_item = {
            "number": number,
            "state": state,
            "base": {
                "repo": {
                    "path": repo,
                    "name_space": {"path": owner},
                    "full_name": f"{owner}/{repo}",
                }
            },
            "url": f"https://api.gitcode.com/api/v5/repos/{owner}/{repo}/pulls/{number}",
        }
        if notes is not None:
            pr_item["notes"] = notes
        self.client.org_prs.append(pr_item)

    def poll(self, now):
        with patch.object(mod, "utcnow", return_value=now):
            return self.bot.poll_once()

    def pr_record(self, key="Cangjie/repo#12"):
        return self.state.data["prs"].get(key)


class MentionDetectionTests(unittest.TestCase):
    def test_mention_regex_boundaries(self):
        pattern = build_mention_regex("MyUser")
        self.assertIsNotNone(pattern.search("请 @myuser 看一下"))
        self.assertIsNotNone(pattern.search("hi @MyUser!"))
        self.assertIsNone(pattern.search("hi @MyUser2"))
        self.assertIsNone(pattern.search("hi @MyUser-dev"))
        self.assertIsNone(pattern.search("foo@MyUser.com"))
        self.assertIsNone(pattern.search("hi @MyUser.dev"))

    def test_find_latest_mention_nested_reply_and_filters(self):
        comments = [
            make_comment("@me old", T0 - timedelta(hours=1), author="alice"),
            make_comment("@me self", T0 + timedelta(minutes=1), author="me"),
            make_comment(
                "top comment",
                T0 + timedelta(minutes=2),
                author="alice",
                reply=[
                    {
                        "id": 9,
                        "body": "回复 @ME",
                        "created_at": (T0 + timedelta(minutes=5)).isoformat(),
                        "user": {"login": "bob"},
                    }
                ],
            ),
        ]
        found = find_latest_mention(comments, "me", T0)
        self.assertIsNotNone(found)
        when, info = found
        self.assertEqual(when, T0 + timedelta(minutes=5))
        self.assertEqual(info["author"], "bob")

    def test_find_latest_mention_ignores_pre_baseline_only(self):
        comments = [make_comment("@me", T0 - timedelta(seconds=1), author="alice")]
        self.assertIsNone(find_latest_mention(comments, "me", T0))


class PollBehaviorTests(BotTestCase):
    def test_historical_mention_ignored(self):
        self.add_pr(
            comments=[
                make_comment("@me 看看", T0 - timedelta(hours=1), author="alice")
            ]
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.prs_scanned, 1)
        self.assertEqual(stats.mentions_found, 0)
        self.assertEqual(stats.approved, 0)
        self.assertNotIn("add_assignee", self.client.call_names())
        self.assertNotIn("pass_review", self.client.call_names())
        self.assertIsNone(self.pr_record())

    def test_new_mention_adds_roles_and_approves(self):
        self.add_pr(
            comments=[
                make_comment(
                    "@Me 请帮忙看下", T0 + timedelta(seconds=30), author="alice"
                )
            ]
        )
        poll_time = T0 + timedelta(seconds=60)
        stats = self.poll(poll_time)
        self.assertEqual(stats.mentions_found, 1)
        self.assertEqual(stats.approved, 1)
        self.assertEqual(stats.errors, 0)

        calls = self.client.call_names()
        self.assertIn("add_assignee", calls)
        self.assertIn("add_reviewer", calls)
        self.assertIn("pass_review", calls)
        self.assertIn("pass_approval", calls)

        detail = self.client.pulls[("Cangjie", "repo", 12)]
        self.assertTrue(
            any(
                x["login"] == "me" and x["accept"] for x in detail["assignees"]
            )
        )
        self.assertTrue(
            any(
                x["login"] == "me" and x["accept_status"] == "approved"
                for x in detail["approval_reviewers"]
            )
        )
        record = self.pr_record()
        self.assertIsNotNone(record)
        self.assertEqual(record["last_approved_head_sha"], "abc")
        self.assertEqual(record["last_approved_at"], poll_time.isoformat())
        self.assertEqual(self.state.data["retry_prs"], [])

    def test_existing_roles_not_readded_and_other_assignees_preserved(self):
        self.add_pr(
            assignees=[{"login": "bob", "accept": True}],
            reviewers=[],
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.approved, 1)
        add_calls = [c for c in self.client.calls if c[0] == "add_assignee"]
        self.assertEqual(len(add_calls), 1)
        # 保留已有审查人 bob，同时把自己加进去
        self.assertEqual(add_calls[0][5], ["bob"])
        detail = self.client.pulls[("Cangjie", "repo", 12)]
        self.assertEqual([x["login"] for x in detail["assignees"]], ["bob", "me"])

    def test_already_in_both_lists_skips_add(self):
        self.add_pr(
            assignees=[{"login": "me", "accept": False}],
            reviewers=[
                {"login": "me", "accept": False, "accept_status": "pending"}
            ],
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.approved, 1)
        self.assertNotIn("add_assignee", self.client.call_names())
        self.assertNotIn("add_reviewer", self.client.call_names())
        record = self.pr_record()
        self.assertEqual(record["last_approved_head_sha"], "abc")

    def test_no_reapprove_when_code_unchanged_even_with_new_mention(self):
        self.add_pr(
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ]
        )
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        first_record = copy.deepcopy(self.pr_record())
        pass_review_count = self.client.call_names().count("pass_review")
        pass_approval_count = self.client.call_names().count("pass_approval")

        self.client.comments[("Cangjie", "repo", 12)].append(
            make_comment("@me again", t1 + timedelta(seconds=60), author="bob", cid=2)
        )
        t3 = t1 + timedelta(seconds=120)
        stats = self.poll(t3)
        self.assertEqual(stats.mentions_found, 1)
        self.assertEqual(stats.approved, 0)
        self.assertEqual(self.client.call_names().count("pass_review"), pass_review_count)
        self.assertEqual(
            self.client.call_names().count("pass_approval"), pass_approval_count
        )
        self.assertEqual(self.pr_record(), first_record)

    def test_reapprove_after_code_change_and_new_mention(self):
        self.add_pr(
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ]
        )
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        count_review_before = self.client.call_names().count("pass_review")
        count_approval_before = self.client.call_names().count("pass_approval")

        # 模拟新提交：head 变化，平台重置审查/评审通过状态
        detail = self.client.pulls[("Cangjie", "repo", 12)]
        detail["head"]["sha"] = "def"
        for item in detail["assignees"]:
            item["accept"] = False
        for item in detail["approval_reviewers"]:
            item["accept"] = False
            item["accept_status"] = "pending"

        self.client.comments[("Cangjie", "repo", 12)].append(
            make_comment(
                "@me 已更新代码，请重新看一下",
                t1 + timedelta(seconds=60),
                author="alice",
                cid=2,
            )
        )
        t3 = t1 + timedelta(seconds=120)
        stats = self.poll(t3)
        self.assertEqual(stats.approved, 1)
        self.assertEqual(
            self.client.call_names().count("pass_review"), count_review_before + 1
        )
        self.assertEqual(
            self.client.call_names().count("pass_approval"),
            count_approval_before + 1,
        )
        # 已在列表中，不应重复添加
        self.assertEqual(len([c for c in self.client.calls if c[0] == "add_assignee"]), 1)
        self.assertEqual(len([c for c in self.client.calls if c[0] == "add_reviewer"]), 1)
        record = self.pr_record()
        self.assertEqual(record["last_approved_head_sha"], "def")
        self.assertEqual(record["last_approved_at"], t3.isoformat())

    def test_code_changed_without_new_mention_no_reapprove(self):
        self.add_pr(
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ]
        )
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        record_before = copy.deepcopy(self.pr_record())
        count_review_before = self.client.call_names().count("pass_review")
        count_approval_before = self.client.call_names().count("pass_approval")

        detail = self.client.pulls[("Cangjie", "repo", 12)]
        detail["head"]["sha"] = "def"
        for item in detail["assignees"]:
            item["accept"] = False
        for item in detail["approval_reviewers"]:
            item["accept_status"] = "pending"

        stats = self.poll(t1 + timedelta(minutes=5))
        self.assertEqual(stats.approved, 0)
        self.assertEqual(
            self.client.call_names().count("pass_review"), count_review_before
        )
        self.assertEqual(
            self.client.call_names().count("pass_approval"), count_approval_before
        )
        self.assertEqual(self.pr_record(), record_before)

    def test_self_mention_ignored(self):
        self.add_pr(
            comments=[
                make_comment("@me note", T0 + timedelta(seconds=30), author="me")
            ]
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.mentions_found, 0)
        self.assertNotIn("pass_review", self.client.call_names())

    def test_approval_failure_retried_via_retry_list(self):
        self.add_pr(
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ]
        )
        self.client.fail_pass_approval = 1
        t1 = T0 + timedelta(seconds=60)
        stats = self.poll(t1)
        self.assertEqual(stats.errors, 1)
        self.assertEqual(stats.approved, 0)
        self.assertIsNone(self.pr_record())
        self.assertIn("Cangjie/repo#12", self.state.data["retry_prs"])

        # 下一轮增量列表为空，也应通过 retry_prs 重试
        self.client.org_prs = []
        t2 = t1 + timedelta(seconds=60)
        stats2 = self.poll(t2)
        self.assertEqual(stats2.prs_scanned, 1)
        self.assertEqual(stats2.approved, 1)
        self.assertEqual(self.state.data["retry_prs"], [])
        record = self.pr_record()
        self.assertIsNotNone(record)
        self.assertEqual(record["last_approved_at"], t2.isoformat())

    def test_internal_review_fallback_when_v5_review_ineffective(self):
        self.add_pr(
            assignees=[{"login": "me", "accept": False}],
            reviewers=[
                {"login": "me", "accept": False, "accept_status": "pending"}
            ],
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        def noop_review(owner, repo, number):
            self.client.calls.append(("pass_review", owner, repo, number))
            # 模拟 v5 /review 没有实际生效

        self.client.pass_review = noop_review
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.approved, 1)
        self.assertIn("fallback_pass_review", self.client.call_names())
        self.assertIn("pass_approval", self.client.call_names())
        self.assertEqual(self.pr_record()["last_approved_head_sha"], "abc")

    def test_v5_review_marks_both_then_internal_approval_not_needed(self):
        self.add_pr(
            assignees=[{"login": "me", "accept": False}],
            reviewers=[
                {"login": "me", "accept": False, "accept_status": "pending"}
            ],
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        self.client.review_marks_approval = True
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.approved, 1)
        self.assertNotIn("pass_approval", self.client.call_names())
        self.assertNotIn("fallback_pass_review", self.client.call_names())

    def test_closed_pr_skipped(self):
        self.add_pr(
            state="closed",
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.prs_scanned, 0)
        self.assertNotIn("pass_review", self.client.call_names())

    def test_incremental_and_full_scan_params(self):
        self.add_pr(comments=[])
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        repo_calls = [c for c in self.client.calls if c[0] == "repo_prs"]
        self.assertEqual(repo_calls[-1][3], T0 - timedelta(seconds=120))

        t2 = T0 + timedelta(seconds=400)
        self.poll(t2)
        repo_calls = [c for c in self.client.calls if c[0] == "repo_prs"]
        self.assertEqual(repo_calls[-1][3], T0 - timedelta(seconds=120))
        self.assertEqual(self.state.data["last_full_scan_at"], t2.isoformat())

    def test_comment_marker_skips_unchanged_and_refetches_on_update(self):
        self.add_pr(
            notes=1,
            comments=[
                make_comment("hello", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        self.assertEqual(self.client.call_names().count("comments"), 1)
        self.assertEqual(self.pr_record()["comment_marker"], "c:1")

        # PR 因代码推送等更新但评论数不变，应跳过评论拉取
        self.client.org_prs[0]["updated_at"] = (
            t1 + timedelta(seconds=10)
        ).isoformat()
        t2 = T0 + timedelta(seconds=400)
        self.poll(t2)
        self.assertEqual(self.client.call_names().count("comments"), 1)
        self.assertNotIn("get_pull", self.client.call_names())

        # 评论数变化且出现新 @，应重新拉取并处理
        self.client.org_prs[0]["notes"] = 2
        self.client.comments[("Cangjie", "repo", 12)].append(
            make_comment(
                "@me 请再看下", t2 + timedelta(seconds=30), author="alice", cid=2
            )
        )
        t3 = t2 + timedelta(seconds=60)
        stats = self.poll(t3)
        self.assertEqual(self.client.call_names().count("comments"), 2)
        self.assertEqual(stats.approved, 1)
        self.assertEqual(self.pr_record()["comment_marker"], "c:2")

    def test_only_configured_repos_are_scanned(self):
        self.add_pr(
            owner="Cangjie",
            repo="other_repo",
            number=99,
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ],
        )
        stats = self.poll(T0 + timedelta(seconds=60))
        self.assertEqual(stats.prs_scanned, 0)
        self.assertNotIn("comments", self.client.call_names())
        repo_calls = [c[:3] for c in self.client.calls if c[0] == "repo_prs"]
        self.assertEqual(repo_calls, [("repo_prs", "Cangjie", "repo")])

    def test_repos_config_default_and_custom(self):
        client = FakeClient()
        state = StateStore(Path(self.tmp.name) / "state2.json")
        bot = PrBot(client, state, org="Cangjie")
        self.assertEqual(
            bot.repos,
            (
                ("Cangjie", "cangjie_runtime"),
                ("Cangjie", "cangjie_stdx"),
                ("Cangjie", "cangjie_test"),
            ),
        )
        bot2 = PrBot(
            client, state, org="MyOrg", repos="repoA, MyOrg/repoB, repoa"
        )
        self.assertEqual(
            bot2.repos, (("MyOrg", "repoA"), ("MyOrg", "repoB"))
        )

    def test_state_persists_between_instances(self):
        self.add_pr(
            comments=[
                make_comment("@me", T0 + timedelta(seconds=30), author="alice")
            ]
        )
        t1 = T0 + timedelta(seconds=60)
        self.poll(t1)
        reloaded = StateStore(self.state_path)
        self.assertEqual(
            reloaded.data["prs"]["Cangjie/repo#12"]["last_approved_head_sha"], "abc"
        )
        self.assertEqual(reloaded.data["baseline_at"], T0.isoformat())


class FakeResponse:
    def __init__(self, status_code=200, payload=None, headers=None, text=None):
        self.status_code = status_code
        self.headers = headers or {}
        self._payload = payload
        if payload is not None:
            body = json.dumps(payload).encode("utf-8")
            self.content = body
            self.text = body.decode("utf-8")
        else:
            self.text = text or ""
            self.content = self.text.encode("utf-8")

    @property
    def ok(self):
        return 200 <= self.status_code < 300

    def json(self):
        if self._payload is None:
            raise ValueError("no json")
        return self._payload


class FakeTransport:
    """模拟 urllib 传输层，记录请求并返回预设响应。"""

    def __init__(self, handler):
        self.handler = handler
        self.requests = []
        self.closed = False

    def __call__(self, req, timeout):
        parsed = urllib_parse.urlsplit(req.full_url)
        params = dict(urllib_parse.parse_qsl(parsed.query, keep_blank_values=True))
        raw_body = req.data
        json_body = json.loads(raw_body.decode("utf-8")) if raw_body else None
        record = {
            "method": req.get_method(),
            "url": f"{parsed.scheme}://{parsed.netloc}{parsed.path}",
            "params": params,
            "json": json_body,
            "timeout": timeout,
            "headers": {k.lower(): v for k, v in req.header_items()},
        }
        self.requests.append(record)
        resp = self.handler(record)
        if isinstance(resp, FakeResponse):
            return resp.status_code, dict(resp.headers), resp.content
        return resp

    def close(self):
        self.closed = True


class ClientTests(unittest.TestCase):
    def test_user_and_headers(self):
        def handler(req):
            return FakeResponse(200, {"login": "alice"})

        transport = FakeTransport(handler)
        client = GitCodeClient("secret-token", transport=transport, rate_limit_per_minute=0)
        user = client.get_current_user()
        self.assertEqual(user["login"], "alice")
        headers = transport.requests[0]["headers"]
        self.assertEqual(headers["authorization"], "Bearer secret-token")
        self.assertEqual(headers["private-token"], "secret-token")
        self.assertEqual(headers["accept"], "application/json")
        self.assertEqual(
            transport.requests[0]["url"], "https://api.gitcode.com/api/v5/user"
        )

    def test_repo_pr_pagination_and_updated_after(self):
        def handler(req):
            self.assertTrue(
                req["url"].endswith("/repos/Cangjie/cangjie_runtime/pulls")
            )
            self.assertEqual(req["params"]["state"], "open")
            self.assertEqual(req["params"]["sort"], "updated")
            self.assertEqual(req["params"]["direction"], "desc")
            if req["params"]["page"] == "1":
                return FakeResponse(200, [{"number": 1}, {"number": 2}])
            return FakeResponse(200, [{"number": 3}])

        transport = FakeTransport(handler)
        client = GitCodeClient("t", transport=transport, rate_limit_per_minute=0)
        since = datetime(2026, 12, 19, 1, 0, tzinfo=timezone.utc)
        prs = client.get_repo_open_pull_requests(
            "Cangjie", "cangjie_runtime", updated_after=since, per_page=2
        )
        self.assertEqual([p["number"] for p in prs], [1, 2, 3])
        self.assertEqual(len(transport.requests), 2)
        self.assertEqual(
            transport.requests[0]["params"]["updated_after"], since.isoformat()
        )

    def test_comments_pagination_and_reply_preserved(self):
        def handler(req):
            self.assertTrue(
                req["url"].endswith("/repos/Cangjie/repo/pulls/7/comments")
            )
            if req["params"]["page"] == "1":
                return FakeResponse(200, [{"id": 1, "reply": [{"id": 2}]}])
            return FakeResponse(200, [])

        client = GitCodeClient(
            "t", transport=FakeTransport(handler), rate_limit_per_minute=0
        )
        comments = client.get_pull_comments("Cangjie", "repo", 7, per_page=1)
        self.assertEqual(len(comments), 1)
        self.assertEqual(comments[0]["reply"][0]["id"], 2)

    def test_add_assignee_body_is_additive_style(self):
        def handler(req):
            return FakeResponse(200, {"assignees_number": 2})

        transport = FakeTransport(handler)
        client = GitCodeClient("t", transport=transport, rate_limit_per_minute=0)
        client.add_assignee("Cangjie", "repo", 5, "me", ["bob", "me"])
        req = transport.requests[0]
        self.assertEqual(req["method"], "POST")
        self.assertEqual(req["json"], {"assignees": "bob,me"})
        self.assertTrue(req["url"].endswith("/repos/Cangjie/repo/pulls/5/assignees"))
        self.assertEqual(req["headers"]["content-type"], "application/json")

    def test_add_reviewer_and_pass_approval_payloads(self):
        def handler(req):
            return FakeResponse(200, {})

        transport = FakeTransport(handler)
        client = GitCodeClient("t", transport=transport, rate_limit_per_minute=0)
        client.add_reviewer("Cangjie", "repo", 5, "me")
        client.pass_review("Cangjie", "repo", 5)
        client.pass_approval(123, 5)
        reqs = transport.requests
        self.assertEqual(reqs[0]["json"], {"reviewers": "me", "add": True})
        self.assertEqual(reqs[1]["json"], {"force": False})
        self.assertEqual(
            reqs[2]["url"],
            "https://web-api.gitcode.com/issuepr/api/v1/projects/123/merge_requests/5/approval",
        )
        self.assertEqual(
            reqs[2]["json"],
            {"repoId": "123", "iid": "5", "action_type": "approve"},
        )
        self.assertEqual(reqs[2]["method"], "PUT")

    def test_unauthorized_raises_without_retry(self):
        def handler(req):
            return FakeResponse(401, {"message": "bad token"})

        transport = FakeTransport(handler)
        client = GitCodeClient("t", transport=transport, rate_limit_per_minute=0)
        with self.assertRaises(ApiError) as ctx:
            client.get_current_user()
        self.assertEqual(ctx.exception.status, 401)
        self.assertEqual(len(transport.requests), 1)

    def test_429_retry_then_success(self):
        responses = [
            FakeResponse(429, {"message": "rate limited"}, headers={"Retry-After": "0"}),
            FakeResponse(200, {"login": "alice"}),
        ]

        def handler(req):
            return responses.pop(0)

        transport = FakeTransport(handler)
        client = GitCodeClient(
            "t", transport=transport, max_retries=2, rate_limit_per_minute=0
        )
        with patch.object(mod.time, "sleep") as sleep_mock:
            user = client.get_current_user()
        self.assertEqual(user["login"], "alice")
        self.assertEqual(len(transport.requests), 2)
        sleep_mock.assert_called()

    def test_429_without_retry_after_waits_full_minute(self):
        responses = [
            FakeResponse(429, {"message": "rate limited"}),
            FakeResponse(200, {"login": "alice"}),
        ]
        transport = FakeTransport(lambda req: responses.pop(0))
        client = GitCodeClient(
            "t", transport=transport, max_retries=1, rate_limit_per_minute=0
        )
        with patch.object(mod.time, "sleep") as sleep_mock:
            user = client.get_current_user()
        self.assertEqual(user["login"], "alice")
        sleep_mock.assert_called_once_with(60.0)

    def test_client_rate_limit_spaces_requests(self):
        transport = FakeTransport(lambda req: FakeResponse(200, {"login": "alice"}))
        client = GitCodeClient("t", transport=transport, rate_limit_per_minute=15)
        now = [0.0]
        sleeps = []

        def fake_sleep(seconds):
            sleeps.append(seconds)
            now[0] += seconds

        with (
            patch.object(mod.time, "monotonic", side_effect=lambda: now[0]),
            patch.object(mod.time, "sleep", side_effect=fake_sleep),
        ):
            client.get_current_user()
            client.get_current_user()
            client.get_current_user()
        self.assertEqual(len(transport.requests), 3)
        self.assertEqual(sleeps, [4.0, 4.0])

    def test_network_error_retry_then_success(self):
        from urllib import error as urllib_error

        attempts = {"count": 0}

        def handler(req):
            attempts["count"] += 1
            if attempts["count"] == 1:
                raise urllib_error.URLError("temporary network error")
            return FakeResponse(200, {"login": "alice"})

        transport = FakeTransport(handler)
        client = GitCodeClient(
            "t", transport=transport, max_retries=2, rate_limit_per_minute=0
        )
        with patch.object(mod.time, "sleep") as sleep_mock:
            user = client.get_current_user()
        self.assertEqual(user["login"], "alice")
        self.assertEqual(attempts["count"], 2)
        sleep_mock.assert_called()

    def test_http_error_body_decoded_and_non_json_fallback(self):
        def handler(req):
            return FakeResponse(500, None, text="server exploded")

        transport = FakeTransport(handler)
        client = GitCodeClient(
            "t", transport=transport, max_retries=0, rate_limit_per_minute=0
        )
        with self.assertRaises(ApiError) as ctx:
            client.get_current_user()
        self.assertEqual(ctx.exception.status, 500)
        self.assertIn("server exploded", str(ctx.exception))


class ConfigTests(unittest.TestCase):
    def test_cli_repos_default_and_override(self):
        with patch.dict(mod.os.environ, {}, clear=True):
            parser = mod.build_arg_parser()
            args = parser.parse_args([])
            self.assertEqual(
                args.repos, "cangjie_runtime,cangjie_stdx,cangjie_test"
            )
            args = parser.parse_args(["--repos", "repo_a,repo_b"])
            self.assertEqual(args.repos, "repo_a,repo_b")


class TokenTests(unittest.TestCase):
    def test_load_token_strips_whitespace_and_bearer_prefix(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "token"
            path.write_text("\n  Bearer abc.def  \n", encoding="utf-8")
            self.assertEqual(load_token(path), "abc.def")

    def test_load_token_missing_or_empty(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(RuntimeError):
                load_token(Path(tmp) / "missing")
            empty = Path(tmp) / "empty"
            empty.write_text("  \n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                load_token(empty)


if __name__ == "__main__":
    unittest.main()
