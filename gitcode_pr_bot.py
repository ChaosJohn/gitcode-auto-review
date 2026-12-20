#!/usr/bin/env python3
"""GitCode PR @提及自动审查/评审机器人。

每 3 分钟轮询 GitCode 指定组织（默认 Cangjie）下指定仓库（默认 cangjie_runtime、
cangjie_stdx、cangjie_test）的开放 PR 评论，发现启动后新增的 @自己 评论时，
把自己加入 PR 的审查人（assignees）与评审人（approval_reviewers），并通过审查和评审。
仅当 PR 评论有更新时才拉取该 PR 的评论。

重新通过规则：记录上次通过的时间与 head sha；仅当代码发生变动（head sha
变化）且存在晚于上次通过时间的新的 @ 时，才重新通过。
"""

from __future__ import annotations

import argparse
import json
import logging
import os
import re
import signal
import sys
import time
from collections import deque
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator
from urllib import error as urllib_error
from urllib import request as urllib_request
from urllib.parse import quote, urlencode

logger = logging.getLogger("gitcode-pr-bot")

API_BASE = "https://api.gitcode.com/api/v5"
WEB_API_BASE = "https://web-api.gitcode.com"
INTERNAL_API_PREFIX = "/issuepr/api/v1"

DEFAULT_TOKEN_FILE = "~/.gitcode_token"
DEFAULT_STATE_FILE = "~/.gitcode_pr_bot_state.json"
DEFAULT_ORG = "Cangjie"
DEFAULT_REPOS = ("cangjie_runtime", "cangjie_stdx", "cangjie_test")
DEFAULT_INTERVAL = 180.0
DEFAULT_FULL_SCAN_INTERVAL = 300.0
# GitCode 限流为每用户每分钟 25 次，预留余量给同一 token 的其他程序
DEFAULT_RATE_LIMIT_PER_MINUTE = 15
RATE_LIMIT_WINDOW_SECONDS = 60.0
RATE_LIMIT_429_DEFAULT_WAIT = 60.0
POLL_BUFFER_SECONDS = 120
OPEN_STATES = {"open", "opened"}


# ---------------------------------------------------------------------------
# 时间与基础工具
# ---------------------------------------------------------------------------


def utcnow() -> datetime:
    return datetime.now(timezone.utc)


def parse_time(value: Any) -> datetime | None:
    """解析 GitCode 返回的 ISO 8601 时间（或 epoch）为 UTC aware datetime。"""
    if value is None or value == "":
        return None
    dt: datetime | None = None
    if isinstance(value, datetime):
        dt = value
    elif isinstance(value, (int, float)):
        dt = datetime.fromtimestamp(value, tz=timezone.utc)
    else:
        text = str(value).strip()
        if not text:
            return None
        try:
            dt = datetime.fromisoformat(text.replace("Z", "+00:00"))
        except ValueError:
            return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def isoformat_utc(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).isoformat()


def _truthy(value: Any) -> bool:
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, float)):
        return value != 0
    return str(value).strip().lower() in ("true", "1", "yes", "y", "approved", "pass")


def _nested(obj: Any, *keys: str) -> Any:
    cur = obj
    for key in keys:
        if not isinstance(cur, dict):
            return None
        cur = cur.get(key)
    return cur


def _as_list(payload: Any) -> list[Any]:
    """兼容接口返回 list 或常见分页包裹结构。"""
    if isinstance(payload, list):
        return payload
    if isinstance(payload, dict):
        for key in ("items", "data", "list", "comments", "notes", "pull_requests"):
            value = payload.get(key)
            if isinstance(value, list):
                return value
            if isinstance(value, dict):
                nested = _as_list(value)
                if nested:
                    return nested
    return []


# ---------------------------------------------------------------------------
# GitCode API 客户端
# ---------------------------------------------------------------------------


class ApiError(Exception):
    def __init__(self, status: int | None, message: str):
        super().__init__(message)
        self.status = status
        self.message = message

    def __str__(self) -> str:
        if self.status is not None:
            return f"HTTP {self.status}: {self.message}"
        return self.message


# 传输函数签名：(urllib.request.Request, timeout) -> (status, headers, body)
Transport = Callable[[urllib_request.Request, float], tuple[int, dict[str, str], bytes]]


def _default_transport(
    req: urllib_request.Request, timeout: float
) -> tuple[int, dict[str, str], bytes]:
    try:
        with urllib_request.urlopen(req, timeout=timeout) as resp:
            status = getattr(resp, "status", None) or resp.getcode()
            headers = dict(resp.headers.items())
            return int(status), headers, resp.read()
    except urllib_error.HTTPError as exc:
        try:
            body = exc.read()
        except Exception:
            body = b""
        headers = dict(exc.headers.items()) if exc.headers else {}
        return int(exc.code), headers, body


class GitCodeClient:
    def __init__(
        self,
        token: str,
        *,
        timeout: float = 30.0,
        max_retries: int = 3,
        transport: Transport | None = None,
        rate_limit_per_minute: float = DEFAULT_RATE_LIMIT_PER_MINUTE,
    ):
        self.token = token
        self.timeout = timeout
        self.max_retries = max_retries
        self.rate_limit_per_minute = rate_limit_per_minute
        self._request_times: deque[float] = deque()
        self._last_request_at: float | None = None
        self._transport: Transport = transport or _default_transport
        self.headers = {
            "Accept": "application/json",
            "Authorization": f"Bearer {token}",
            "PRIVATE-TOKEN": token,
            "User-Agent": "gitcode-pr-bot/1.0",
        }
        self._repository_cache: dict[str, dict[str, Any]] = {}

    def close(self) -> None:
        # 纯标准库 urllib 实现无需显式关闭连接
        pass

    # -- 底层请求 ----------------------------------------------------------

    def _throttle(self) -> None:
        """客户端限速，避免在短时间内突发请求触发 GitCode 429。"""
        if self.rate_limit_per_minute <= 0:
            return
        window = RATE_LIMIT_WINDOW_SECONDS
        min_interval = window / self.rate_limit_per_minute
        now = time.monotonic()
        while self._request_times and now - self._request_times[0] >= window:
            self._request_times.popleft()
        wait = 0.0
        if self._last_request_at is not None:
            wait = max(wait, self._last_request_at + min_interval - now)
        if len(self._request_times) >= self.rate_limit_per_minute:
            wait = max(wait, self._request_times[0] + window - now)
        if wait > 0:
            logger.debug("本地限速：等待 %.2f 秒", wait)
            time.sleep(wait)
            now = time.monotonic()
            while self._request_times and now - self._request_times[0] >= window:
                self._request_times.popleft()
        self._request_times.append(now)
        self._last_request_at = now

    def _request(
        self,
        method: str,
        url: str,
        *,
        params: dict[str, Any] | None = None,
        json_body: dict[str, Any] | None = None,
        allow_404: bool = False,
    ) -> Any:
        full_url = url
        if params:
            filtered = {k: v for k, v in params.items() if v is not None}
            if filtered:
                full_url = f"{url}?{urlencode(filtered)}"

        data: bytes | None = None
        headers = dict(self.headers)
        if json_body is not None:
            data = json.dumps(json_body).encode("utf-8")
            headers["Content-Type"] = "application/json"

        last_exc: Exception | None = None
        for attempt in range(self.max_retries + 1):
            self._throttle()
            req = urllib_request.Request(
                full_url, data=data, headers=headers, method=method
            )
            try:
                status, resp_headers, body = self._transport(req, self.timeout)
            except (urllib_error.URLError, TimeoutError, OSError) as exc:
                last_exc = exc
                if attempt >= self.max_retries:
                    raise ApiError(None, f"请求失败（{method} {url}）: {exc}") from exc
                wait = min(2**attempt, 10)
                logger.warning(
                    "请求异常（%s %s），%s 秒后重试: %s", method, url, wait, exc
                )
                time.sleep(wait)
                continue

            if status == 429 or status >= 500:
                if attempt < self.max_retries:
                    wait = self._retry_wait(resp_headers, attempt, status)
                    logger.warning(
                        "HTTP %s，%s 秒后重试（%s %s）",
                        status,
                        wait,
                        method,
                        url,
                    )
                    time.sleep(wait)
                    continue

            if status in (401, 403):
                raise ApiError(
                    status,
                    "鉴权失败，请检查 ~/.gitcode_token 是否有效且具备操作权限",
                )
            if status == 404:
                if allow_404:
                    return None
                raise ApiError(404, f"接口或资源不存在: {method} {url}")
            if not (200 <= status < 300):
                raise ApiError(
                    status,
                    f"{method} {url} 返回 {status}: {self._body_snippet(body)}",
                )
            return self._decode(body)

        raise ApiError(None, f"请求失败（{method} {url}）: {last_exc}")

    @staticmethod
    def _retry_wait(
        headers: dict[str, str], attempt: int, status: int | None = None
    ) -> float:
        header = None
        for key, value in (headers or {}).items():
            if str(key).lower() == "retry-after":
                header = value
                break
        if header:
            try:
                return max(0.0, min(float(header), 60.0))
            except (TypeError, ValueError):
                pass
        if status == 429:
            return RATE_LIMIT_429_DEFAULT_WAIT
        return float(min(2**attempt, 30))

    @staticmethod
    def _decode(body: bytes) -> Any:
        if not body:
            return None
        text = body.decode("utf-8", errors="replace")
        try:
            return json.loads(text)
        except ValueError:
            return text

    @staticmethod
    def _body_snippet(body: bytes) -> str:
        if isinstance(body, (bytes, bytearray)):
            text = body.decode("utf-8", errors="replace")
        else:
            text = str(body)
        return text[:300].replace("\n", " ")

    # -- 业务接口 ----------------------------------------------------------

    def get_current_user(self) -> dict[str, Any]:
        data = self._request("GET", f"{API_BASE}/user")
        if not isinstance(data, dict):
            raise ApiError(None, f"/user 返回格式异常: {str(data)[:200]}")
        return data

    def get_repo_open_pull_requests(
        self,
        owner: str,
        repo: str,
        *,
        updated_after: datetime | None = None,
        per_page: int = 100,
    ) -> list[dict[str, Any]]:
        base_params: dict[str, Any] = {
            "state": "open",
            "sort": "updated",
            "direction": "desc",
            "per_page": per_page,
        }
        if updated_after is not None:
            base_params["updated_after"] = isoformat_utc(updated_after)
        results: list[dict[str, Any]] = []
        for page in range(1, 101):
            params = dict(base_params, page=page)
            data = self._request(
                "GET",
                f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
                f"/pulls",
                params=params,
            )
            items = _as_list(data)
            if not items:
                break
            results.extend(item for item in items if isinstance(item, dict))
            if len(items) < per_page:
                break
        return results

    def get_pull(self, owner: str, repo: str, number: int) -> dict[str, Any]:
        data = self._request(
            "GET",
            f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
            f"/pulls/{number}",
        )
        if not isinstance(data, dict):
            raise ApiError(None, f"PR {owner}/{repo}#{number} 详情返回格式异常")
        return data

    def get_pull_comments(
        self,
        owner: str,
        repo: str,
        number: int,
        *,
        per_page: int = 100,
    ) -> list[dict[str, Any]]:
        results: list[dict[str, Any]] = []
        for page in range(1, 101):
            data = self._request(
                "GET",
                f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
                f"/pulls/{number}/comments",
                params={"per_page": per_page, "page": page},
            )
            items = _as_list(data)
            if not items:
                break
            results.extend(item for item in items if isinstance(item, dict))
            if len(items) < per_page:
                break
        return results

    def get_repository(self, owner: str, repo: str) -> dict[str, Any]:
        key = f"{owner}/{repo}".lower()
        cached = self._repository_cache.get(key)
        if cached is not None:
            return cached
        data = self._request(
            "GET",
            f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}",
        )
        if not isinstance(data, dict):
            raise ApiError(None, f"仓库 {owner}/{repo} 详情返回格式异常")
        self._repository_cache[key] = data
        return data

    def add_assignee(
        self,
        owner: str,
        repo: str,
        number: int,
        login: str,
        existing_logins: list[str] | None = None,
    ) -> Any:
        logins: list[str] = []
        for item in [*(existing_logins or []), login]:
            if item and item not in logins:
                logins.append(item)
        return self._request(
            "POST",
            f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
            f"/pulls/{number}/assignees",
            json_body={"assignees": ",".join(logins)},
        )

    def add_reviewer(
        self, owner: str, repo: str, number: int, login: str
    ) -> Any:
        return self._request(
            "POST",
            f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
            f"/pulls/{number}/reviewers",
            json_body={"reviewers": login, "add": True},
        )

    def pass_review(self, owner: str, repo: str, number: int) -> Any:
        """v5 审查通过。"""
        return self._request(
            "POST",
            f"{API_BASE}/repos/{quote(owner, safe='')}/{quote(repo, safe='')}"
            f"/pulls/{number}/review",
            json_body={"force": False},
        )

    def fallback_pass_review(self, repo_id: Any, number: int) -> Any:
        """内部接口：审查通过（v5 /review 未生效时的兜底）。"""
        url = (
            f"{WEB_API_BASE}{INTERNAL_API_PREFIX}/projects/"
            f"{quote(str(repo_id), safe='')}/merge_requests/{number}/approval_review"
        )
        return self._request(
            "PUT",
            url,
            json_body={
                "repoId": str(repo_id),
                "iid": str(number),
                "action_type": "complete",
            },
        )

    def pass_approval(self, repo_id: Any, number: int) -> Any:
        """内部接口：评审通过（v5 未提供该端点）。"""
        url = (
            f"{WEB_API_BASE}{INTERNAL_API_PREFIX}/projects/"
            f"{quote(str(repo_id), safe='')}/merge_requests/{number}/approval"
        )
        return self._request(
            "PUT",
            url,
            json_body={
                "repoId": str(repo_id),
                "iid": str(number),
                "action_type": "approve",
            },
        )


# ---------------------------------------------------------------------------
# 评论 @ 检测
# ---------------------------------------------------------------------------


def build_mention_regex(login: str) -> re.Pattern[str]:
    escaped = re.escape(login)
    return re.compile(
        rf"(?<![A-Za-z0-9_.-])@{escaped}(?![A-Za-z0-9_-]|\.[A-Za-z0-9])",
        re.IGNORECASE,
    )


def _comment_author(item: dict[str, Any]) -> str:
    for key in ("user", "author", "user_info"):
        value = item.get(key)
        if isinstance(value, dict):
            for login_key in ("login", "username", "user_name"):
                login = value.get(login_key)
                if login:
                    return str(login)
    for key in ("user_login", "author_name"):
        value = item.get(key)
        if value:
            return str(value)
    return ""


def _iter_comment_items(comments: Any) -> Iterator[dict[str, Any]]:
    """遍历顶层评论及其嵌套回复。"""
    if not isinstance(comments, list):
        return
    queue: list[Any] = list(comments)
    while queue:
        item = queue.pop(0)
        if not isinstance(item, dict):
            continue
        yield item
        for key in ("reply", "replies"):
            sub = item.get(key)
            if isinstance(sub, dict):
                queue.append(sub)
            elif isinstance(sub, list):
                queue.extend(sub)


def find_latest_mention(
    comments: Any,
    login: str,
    baseline: datetime,
) -> tuple[datetime, dict[str, Any]] | None:
    """返回 baseline 之后、非自己发布的评论/回复中最近一次 @login 的时间。"""
    pattern = build_mention_regex(login)
    me = login.lower()
    latest_time: datetime | None = None
    latest_info: dict[str, Any] = {}
    for item in _iter_comment_items(comments):
        body = item.get("body")
        if body is None:
            body = item.get("note")
        if not isinstance(body, str) or not body:
            continue
        author = _comment_author(item)
        if author and author.lower() == me:
            continue
        created = parse_time(
            item.get("created_at") or item.get("createdAt") or item.get("created")
        )
        if created is None:
            created = parse_time(item.get("updated_at") or item.get("updatedAt"))
        if created is None or created <= baseline:
            continue
        if not pattern.search(body):
            continue
        if latest_time is None or created > latest_time:
            latest_time = created
            latest_info = {
                "author": author,
                "comment_id": item.get("id"),
                "body": body[:200],
            }
    if latest_time is None:
        return None
    return latest_time, latest_info


# ---------------------------------------------------------------------------
# 状态持久化
# ---------------------------------------------------------------------------


class StateStore:
    def __init__(self, path: Path):
        self.path = path
        self.data: dict[str, Any] = self._load()

    @staticmethod
    def _default() -> dict[str, Any]:
        return {
            "version": 1,
            "baseline_at": None,
            "last_poll_at": None,
            "last_full_scan_at": None,
            "repos": {},
            "prs": {},
            "retry_prs": [],
        }

    def _load(self) -> dict[str, Any]:
        if not self.path.exists():
            return self._default()
        try:
            raw = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise RuntimeError(f"无法读取状态文件 {self.path}: {exc}") from exc
        if not isinstance(raw, dict):
            raise RuntimeError(f"状态文件格式异常: {self.path}")
        data = self._default()
        data.update(raw)
        if not isinstance(data.get("repos"), dict):
            data["repos"] = {}
        if not isinstance(data.get("prs"), dict):
            data["prs"] = {}
        if not isinstance(data.get("retry_prs"), list):
            data["retry_prs"] = []
        return data

    def save(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_name(self.path.name + ".tmp")
        payload = json.dumps(self.data, ensure_ascii=False, indent=2, sort_keys=True)
        tmp.write_text(payload, encoding="utf-8")
        os.replace(tmp, self.path)


# ---------------------------------------------------------------------------
# 机器人核心逻辑
# ---------------------------------------------------------------------------


def _item_login(item: Any) -> str:
    if not isinstance(item, dict):
        return ""
    for key in ("login", "username", "user_name"):
        value = item.get(key)
        if value:
            return str(value)
    user = item.get("user")
    if isinstance(user, dict):
        return str(user.get("login") or user.get("username") or "")
    return ""


def _contains_login(items: Any, login: str) -> bool:
    me = login.lower()
    if not isinstance(items, list):
        return False
    return any(_item_login(item).lower() == me for item in items)


def _pass_flags(detail: dict[str, Any], login: str) -> tuple[bool, bool]:
    """返回（审查是否通过，评审是否通过）。"""
    me = login.lower()
    review_ok = False
    for item in detail.get("assignees") or []:
        if _item_login(item).lower() == me:
            status = str(item.get("accept_status") or "").strip().lower()
            review_ok = _truthy(item.get("accept")) or status in (
                "approved",
                "pass",
                "true",
            )
            break
    approval_ok = False
    for item in detail.get("approval_reviewers") or []:
        if _item_login(item).lower() == me:
            status = str(item.get("accept_status") or "").strip().lower()
            approval_ok = status in ("approved", "pass", "true") or (
                not status and _truthy(item.get("accept"))
            )
            break
    return review_ok, approval_ok


def _parse_pr_key(key: str) -> tuple[str, str, int] | None:
    match = re.match(r"^([^/#]+)/([^#]+)#(\d+)$", key or "")
    if not match:
        return None
    return match.group(1), match.group(2), int(match.group(3))


def parse_target_repos(
    value: str | Iterable[str] | None, org: str
) -> tuple[tuple[str, str], ...]:
    """解析仓库配置（逗号分隔或可迭代），返回去重后的 (owner, repo) 列表。"""
    if value is None:
        items = list(DEFAULT_REPOS)
    elif isinstance(value, str):
        items = [part.strip() for part in value.split(",") if part.strip()]
        if not items:
            items = list(DEFAULT_REPOS)
    else:
        items = [str(part).strip() for part in value if str(part).strip()]
        if not items:
            items = list(DEFAULT_REPOS)

    targets: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for item in items:
        if "/" in item:
            owner, repo = item.split("/", 1)
        else:
            owner, repo = org, item
        owner, repo = owner.strip(), repo.strip()
        if not owner or not repo:
            continue
        marker = (owner.lower(), repo.lower())
        if marker in seen:
            continue
        seen.add(marker)
        targets.append((owner, repo))
    return tuple(targets)


_COMMENT_TIME_FIELDS = (
    "last_comment_at",
    "comments_updated_at",
    "comment_updated_at",
    "last_note_at",
    "notes_updated_at",
)
_COMMENT_COUNT_FIELDS = (
    "notes",
    "notes_count",
    "comments_count",
    "comment_count",
    "user_notes_count",
    "comments",
)


def extract_comment_marker(pr: dict[str, Any]) -> str | None:
    """从 PR 列表项提取评论更新标记：优先评论更新时间，其次评论数量。"""
    for key in _COMMENT_TIME_FIELDS:
        value = pr.get(key)
        if value not in (None, ""):
            return f"t:{value}"
    for key in _COMMENT_COUNT_FIELDS:
        value = pr.get(key)
        if isinstance(value, bool) or value is None:
            continue
        if isinstance(value, int):
            return f"c:{value}"
        if isinstance(value, str) and value.strip().isdigit():
            return f"c:{int(value)}"
    for container_key in ("stats", "comment_stats"):
        stats = pr.get(container_key)
        if not isinstance(stats, dict):
            continue
        for key in _COMMENT_COUNT_FIELDS:
            value = stats.get(key)
            if isinstance(value, int) and not isinstance(value, bool):
                return f"c:{value}"
    return None


@dataclass
class PollStats:
    prs_scanned: int = 0
    mentions_found: int = 0
    approved: int = 0
    errors: int = 0


class PrBot:
    def __init__(
        self,
        client: GitCodeClient,
        state: StateStore,
        *,
        org: str = DEFAULT_ORG,
        repos: str | Iterable[str] | None = None,
        full_scan_interval: float = DEFAULT_FULL_SCAN_INTERVAL,
        per_page: int = 100,
    ):
        self.client = client
        self.state = state
        self.org = org
        self.repos = parse_target_repos(repos, org)
        self.full_scan_interval = full_scan_interval
        self.per_page = per_page
        self.login: str | None = None

    def initialize(self) -> str:
        user = self.client.get_current_user()
        login = None
        if isinstance(user, dict):
            for key in ("login", "username", "user_name"):
                if user.get(key):
                    login = str(user[key])
                    break
        if not login:
            raise ApiError(None, f"无法从 /user 响应中获取登录名: {str(user)[:200]}")
        self.login = login

        st = self.state.data
        now = utcnow()
        if not st.get("baseline_at"):
            st["baseline_at"] = isoformat_utc(now)
            st["last_poll_at"] = isoformat_utc(now)
            st["last_full_scan_at"] = isoformat_utc(now)
            self.state.save()
            logger.info("首次启动，基线时间设为 %s，忽略此前历史 @", st["baseline_at"])
        repo_text = ", ".join(f"{o}/{r}" for o, r in self.repos) or "(未配置仓库)"
        logger.info("机器人账号: @%s，目标仓库: %s", login, repo_text)
        return login

    def poll_once(self) -> PollStats:
        if not self.login:
            raise RuntimeError("请先调用 initialize()")
        st = self.state.data
        baseline = parse_time(st.get("baseline_at")) or utcnow()
        last_poll = parse_time(st.get("last_poll_at")) or baseline
        last_full = parse_time(st.get("last_full_scan_at"))
        now = utcnow()
        full_scan = (
            last_full is None
            or (now - last_full).total_seconds() >= self.full_scan_interval
        )
        poll_since = last_poll - timedelta(seconds=POLL_BUFFER_SECONDS)
        if full_scan:
            # 周期补扫只回看上次补扫之后的更新，避免全量拉取组织内所有开放 PR
            full_since = (last_full or baseline) - timedelta(
                seconds=POLL_BUFFER_SECONDS
            )
            since = min(poll_since, full_since)
        else:
            since = poll_since
        logger.debug(
            "开始轮询（%s）",
            f"{'周期补扫' if full_scan else '增量扫描'} since={since.isoformat()}",
        )

        candidates: dict[str, tuple[str, str, int, str | None]] = {}
        for owner, repo in self.repos:
            items = self.client.get_repo_open_pull_requests(
                owner, repo, updated_after=since, per_page=self.per_page
            )
            for pr in items:
                if not isinstance(pr, dict):
                    continue
                if str(pr.get("state") or "").lower() not in OPEN_STATES:
                    continue
                raw_number = pr.get("number", pr.get("iid"))
                try:
                    number = int(raw_number) if raw_number is not None else None
                except (TypeError, ValueError):
                    number = None
                if number is None:
                    logger.warning(
                        "无法解析 PR 编号，跳过: url=%s",
                        pr.get("url") or pr.get("html_url"),
                    )
                    continue
                key = f"{owner}/{repo}#{number}"
                candidates[key] = (owner, repo, number, extract_comment_marker(pr))

        target_keys = {(o.lower(), r.lower()) for o, r in self.repos}
        for key in list(st.get("retry_prs") or []):
            parsed = _parse_pr_key(str(key))
            if not parsed:
                continue
            if (parsed[0].lower(), parsed[1].lower()) not in target_keys:
                st["retry_prs"].remove(str(key))
                continue
            candidates[str(key)] = (parsed[0], parsed[1], parsed[2], None)

        stats = PollStats()
        for key, (owner, repo, number, comment_marker) in candidates.items():
            stats.prs_scanned += 1
            try:
                ok = self._process_pr(
                    owner, repo, number, comment_marker, baseline, stats
                )
                if ok and key in st["retry_prs"]:
                    st["retry_prs"].remove(key)
            except ApiError as exc:
                stats.errors += 1
                logger.error("处理 %s 失败: %s", key, exc)
                if key not in st["retry_prs"]:
                    st["retry_prs"].append(key)
                if exc.status == 429:
                    logger.warning(
                        "触发 GitCode 限流，中止本轮剩余 PR 扫描，等待下一轮重试"
                    )
                    break
            except Exception as exc:  # noqa: BLE001
                stats.errors += 1
                logger.exception("处理 %s 出现未预期错误: %s", key, exc)
                if key not in st["retry_prs"]:
                    st["retry_prs"].append(key)

        finished = utcnow()
        st["last_poll_at"] = isoformat_utc(finished)
        if full_scan:
            st["last_full_scan_at"] = isoformat_utc(finished)
        self.state.save()
        return stats

    def _process_pr(
        self,
        owner: str,
        repo: str,
        number: int,
        comment_marker: str | None,
        baseline: datetime,
        stats: PollStats,
    ) -> bool:
        """返回 True 表示本轮处理结束（无需重试）；False 表示需要下一轮重试。"""
        assert self.login
        key = f"{owner}/{repo}#{number}"
        st = self.state.data
        record = st["prs"].get(key) or {}
        if (
            comment_marker is not None
            and record.get("comment_marker") == comment_marker
        ):
            logger.debug("%s 评论未更新（marker=%s），跳过", key, comment_marker)
            return True
        comments = self.client.get_pull_comments(
            owner, repo, number, per_page=self.per_page
        )
        if comment_marker is not None:
            record = st["prs"].setdefault(key, {})
            record["comment_marker"] = comment_marker
        mention = find_latest_mention(comments, self.login, baseline)
        if mention is None:
            return True
        mention_time, mention_info = mention
        stats.mentions_found += 1

        last_approved_at = parse_time(record.get("last_approved_at"))
        last_approved_sha = str(record.get("last_approved_head_sha") or "")

        if last_approved_at is not None and mention_time <= last_approved_at:
            logger.debug(
                "%s 最新 @ 时间 %s 不晚于上次通过时间 %s，忽略",
                key,
                isoformat_utc(mention_time),
                isoformat_utc(last_approved_at),
            )
            return True

        detail = self.client.get_pull(owner, repo, number)
        detail_state = str(detail.get("state") or "").lower()
        if detail_state not in OPEN_STATES:
            logger.debug("%s 当前状态为 %s，跳过", key, detail_state)
            return True

        head_sha = str(_nested(detail, "head", "sha") or "")
        if last_approved_at is not None:
            if not head_sha or head_sha == last_approved_sha:
                logger.info(
                    "%s 检测到新的 @（%s），但代码未变动，不重复通过",
                    key,
                    isoformat_utc(mention_time),
                )
                return True
            logger.info(
                "%s 代码已变动（%s -> %s）且有新的 @（%s），重新审查和评审",
                key,
                last_approved_sha[:8],
                head_sha[:8],
                isoformat_utc(mention_time),
            )
        else:
            logger.info(
                "%s 检测到 @我（%s，来自 @%s），开始加入审查人/评审人并通过",
                key,
                isoformat_utc(mention_time),
                mention_info.get("author") or "?",
            )

        ok = self._approve_pr(owner, repo, number, detail, head_sha, mention_time, key)
        if ok:
            stats.approved += 1
            return True
        stats.errors += 1
        if key not in st["retry_prs"]:
            st["retry_prs"].append(key)
        self.state.save()
        return False

    def _get_repo_id(self, owner: str, repo: str) -> Any:
        full_name = f"{owner}/{repo}"
        st = self.state.data
        rec = st.setdefault("repos", {}).setdefault(full_name, {})
        repo_id = rec.get("repo_id")
        if repo_id is not None:
            return repo_id
        data = self.client.get_repository(owner, repo)
        repo_id = data.get("id") if isinstance(data, dict) else None
        if repo_id is None:
            raise ApiError(None, f"无法获取仓库 {full_name} 的 ID")
        rec["repo_id"] = repo_id
        self.state.save()
        return repo_id

    def _approve_pr(
        self,
        owner: str,
        repo: str,
        number: int,
        detail: dict[str, Any],
        head_sha: str,
        mention_time: datetime,
        key: str,
    ) -> bool:
        assert self.login
        assignees = detail.get("assignees") or []
        reviewers = detail.get("approval_reviewers") or []

        try:
            if not _contains_login(assignees, self.login):
                existing = [
                    login for login in (_item_login(x) for x in assignees) if login
                ]
                self.client.add_assignee(owner, repo, number, self.login, existing)
                logger.info("%s 已将自己加入审查人列表", key)

            if not _contains_login(reviewers, self.login):
                self.client.add_reviewer(owner, repo, number, self.login)
                logger.info("%s 已将自己加入评审人列表", key)
        except ApiError as exc:
            logger.error("%s 加入审查人/评审人失败: %s", key, exc)
            return False

        approved_at = utcnow()
        try:
            self.client.pass_review(owner, repo, number)
            logger.info("%s 已调用审查通过接口", key)
        except ApiError as exc:
            logger.warning("%s 调用审查通过接口失败: %s", key, exc)

        detail_after = self.client.get_pull(owner, repo, number)
        review_ok, approval_ok = _pass_flags(detail_after, self.login)

        repo_id: Any = None
        if not review_ok:
            try:
                repo_id = self._get_repo_id(owner, repo)
                self.client.fallback_pass_review(repo_id, number)
                logger.info("%s 已调用内部审查通过接口", key)
            except ApiError as exc:
                logger.warning("%s 调用内部审查通过接口失败: %s", key, exc)

        if not approval_ok:
            try:
                if repo_id is None:
                    repo_id = self._get_repo_id(owner, repo)
                self.client.pass_approval(repo_id, number)
                logger.info("%s 已调用评审通过接口", key)
            except ApiError as exc:
                logger.warning("%s 调用评审通过接口失败: %s", key, exc)

        if not (review_ok and approval_ok):
            detail_after = self.client.get_pull(owner, repo, number)
            review_ok, approval_ok = _pass_flags(detail_after, self.login)

        if not (review_ok and approval_ok):
            logger.error(
                "%s 审查/评审状态未确认通过（审查=%s，评审=%s），将在下一轮重试",
                key,
                review_ok,
                approval_ok,
            )
            return False

        head_after = str(_nested(detail_after, "head", "sha") or head_sha or "")
        record = self.state.data["prs"].setdefault(key, {})
        record.update(
            {
                "last_approved_at": isoformat_utc(approved_at),
                "last_approved_head_sha": head_after,
                "last_mention_at": isoformat_utc(mention_time),
            }
        )
        if key in self.state.data.get("retry_prs", []):
            self.state.data["retry_prs"].remove(key)
        self.state.save()
        logger.info(
            "%s 审查与评审均已完成（head=%s，通过时间=%s）",
            key,
            head_after[:8],
            isoformat_utc(approved_at),
        )
        return True


# ---------------------------------------------------------------------------
# 入口与配置
# ---------------------------------------------------------------------------


def load_token(token_file: Path) -> str:
    path = token_file.expanduser()
    try:
        text = path.read_text(encoding="utf-8")
    except FileNotFoundError as exc:
        raise RuntimeError(f"找不到 token 文件: {path}") from exc
    except OSError as exc:
        raise RuntimeError(f"读取 token 文件失败: {path}: {exc}") from exc
    token = ""
    for line in text.splitlines():
        line = line.strip()
        if line:
            token = line
            break
    if token.lower().startswith("bearer "):
        token = token[7:].strip()
    if not token:
        raise RuntimeError(f"token 文件为空: {path}")
    return token


def _env_float(name: str, default: float) -> float:
    raw = os.environ.get(name)
    if raw is None or raw == "":
        return default
    try:
        return float(raw)
    except ValueError:
        return default


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="GitCode PR @提及自动审查/评审机器人（每 3 分钟轮询）"
    )
    parser.add_argument(
        "--token-file",
        default=os.environ.get("GITCODE_TOKEN_FILE", DEFAULT_TOKEN_FILE),
        help="GitCode token 文件路径（默认 ~/.gitcode_token）",
    )
    parser.add_argument(
        "--org",
        default=os.environ.get("GITCODE_ORG", DEFAULT_ORG),
        help="GitCode 组织名（默认 Cangjie）",
    )
    parser.add_argument(
        "--repos",
        default=os.environ.get("GITCODE_REPOS", ",".join(DEFAULT_REPOS)),
        help=(
            "关注仓库列表，逗号分隔；可写仓库名或 owner/repo"
            "（默认 cangjie_runtime,cangjie_stdx,cangjie_test）"
        ),
    )
    parser.add_argument(
        "--interval",
        type=float,
        default=_env_float("GITCODE_POLL_INTERVAL", DEFAULT_INTERVAL),
        help="轮询间隔秒数（默认 180，即 3 分钟）",
    )
    parser.add_argument(
        "--full-scan-interval",
        type=float,
        default=_env_float("GITCODE_FULL_SCAN_INTERVAL", DEFAULT_FULL_SCAN_INTERVAL),
        help="周期补扫间隔秒数（默认 300，仅查询上次补扫后的更新）",
    )
    parser.add_argument(
        "--state-file",
        default=os.environ.get("GITCODE_BOT_STATE", DEFAULT_STATE_FILE),
        help="状态文件路径（默认 ~/.gitcode_pr_bot_state.json）",
    )
    parser.add_argument(
        "--once",
        action="store_true",
        help="只执行一轮轮询后退出",
    )
    parser.add_argument(
        "--log-level",
        default=os.environ.get("GITCODE_BOT_LOG_LEVEL", "INFO"),
        help="日志级别：DEBUG/INFO/WARNING/ERROR（默认 INFO）",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    logging.basicConfig(
        level=getattr(logging, str(args.log_level).upper(), logging.INFO),
        format="%(asctime)s %(levelname)s %(message)s",
    )
    if args.interval <= 0:
        logger.error("--interval 必须大于 0")
        return 2

    try:
        token = load_token(Path(args.token_file))
        state = StateStore(Path(args.state_file).expanduser())
    except RuntimeError as exc:
        logger.error("%s", exc)
        return 1

    client = GitCodeClient(token)
    bot = PrBot(
        client,
        state,
        org=args.org,
        repos=args.repos,
        full_scan_interval=args.full_scan_interval,
    )
    try:
        bot.initialize()
    except (ApiError, RuntimeError) as exc:
        logger.error("初始化失败（获取当前用户/校验 token 失败）: %s", exc)
        client.close()
        return 1

    stop = {"flag": False}

    def _handle_signal(signum: int, frame: Any) -> None:
        stop["flag"] = True
        logger.info("收到停止信号(%s)，准备退出...", signum)

    signal.signal(signal.SIGINT, _handle_signal)
    signal.signal(signal.SIGTERM, _handle_signal)

    try:
        while not stop["flag"]:
            started = time.monotonic()
            try:
                stats = bot.poll_once()
                logger.info(
                    "轮询完成：扫描 PR %s 个，发现 @ %s 个，完成审查/评审 %s 个，错误 %s 个",
                    stats.prs_scanned,
                    stats.mentions_found,
                    stats.approved,
                    stats.errors,
                )
            except ApiError as exc:
                logger.error("轮询失败: %s", exc)
            except Exception as exc:  # noqa: BLE001
                logger.exception("轮询出现未预期错误: %s", exc)
            if args.once or stop["flag"]:
                break
            elapsed = time.monotonic() - started
            sleep_for = max(0.0, args.interval - elapsed)
            deadline = time.monotonic() + sleep_for
            while not stop["flag"]:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                time.sleep(min(remaining, 1.0))
    finally:
        client.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
