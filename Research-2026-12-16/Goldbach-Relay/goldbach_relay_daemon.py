#!/usr/bin/env python3
"""
Goldbach Zero-LLM Local Relay Daemon (goldbach_relay_daemon.py)
================================================================
彻底替代 Codex 执行 Goldbach 研究台全部机械接力操作（0 LLM / 0 Codex 额度消耗），
与 ProofMesh-Relay/ 完全隔离并行，零冲突：

1. 自动选题（高分 + 有把握 + 自动避开奇偶性障碍/前沿未解筛法题）：
   - 优先读取 Goldbach-Relay/queue.txt（若存在），否则调用官方 CLI
     `goldbach_cli.py tasks --limit 20 --ready-only` 单次获取候选列表并智能打分筛选；
   - 调用 `goldbach_cli.py prepare <ID>` 获取冻结命题、目标路径、推荐导入与模板，
     写入 UTF-8 `Goldbach-Relay/inbox.md` 与 `current_task.json` 供云端证明者直接读取。
2. 60 秒实时心跳报备 + +1 分/小时保底积分 + 实时闭题熔断切题：
   - 调用 `goldbach_cli.py report <ID>` 获取 `lease_id`；
   - 每 60 秒自动执行 `goldbach_cli.py renew-report <LEASE_ID> --problem goldbach`；
   - 实时监控 `409 task_closed` 及每 5 分钟一次的 `catalogue-status --problem goldbach` 缓存核对：
     一旦题目被他人证出/关闭，立即自动熔断并切到下一道高优先级开放题，同步刷新 `inbox.md`；
   - 支持云端写入 `Goldbach-Relay/switch_request.txt`（内容为 `NEXT` 或指定 `L-goldbach-...`）
     触发无缝切题（`report 新题号 --replace 旧LEASE_ID`）。
3. 自动监测 `Goldbach-Relay/outbox/` 并保密直传：
   - 支持单文件 `<TASK_ID>.lean`（自动从 `origin/main` 建本地专用分支提交，绝不 `git push` / 建 PR，
     调用 `goldbach_cli.py submit --gap <ID>` 保密直传）；
   - 支持多文件目录 `<TASK_ID>/` 或 `<TASK_ID>.tar.gz` / `.zip` 证明包（调用 `submit-gap` 直传）；
   - 支持反驳文件 `<TASK_ID>__refute.lean` / `.tar.gz`（自动附加 `--kind refute`）；
   - 提交前执行本地静态守卫自检（及可选 `--local-lean` 本地 Lean 4.36 编译预检）；
   - 支持在飞热覆盖重交（检测到新 SHA-256 且已有在飞任务时自动加 `--replace`）；
   - 非阻塞轮询 `status --gap <ID> --json`（不阻塞 60s 心跳）：
     * ACCEPTED -> 归档至 `completed/`，在 `goldbach-checkpoint.md` 记录 `published_sha` 并自动接下一题；
     * REJECTED -> 将完整 CI 诊断写入 `inbox-support/diag_<ID>.txt` 供云端一轮修复。

依赖：仅 Python 3.10+ 标准库（零第三方依赖），调用官方 `goldbach-proofs-cli/goldbach_cli.py`。
凭证安全：全程复用本机 `gh auth` 与 `goldbach_cli.py auth` 本地缓存，绝不上传任何 Token 到云端。

Windows PowerShell 一键启动示例（与 proofmesh_relay_daemon.py 并行开两个终端即可）：
  python "G:\\My Drive\\Goldbach-Relay\\goldbach_relay_daemon.py" `
    --relay-dir "G:\\My Drive\\Goldbach-Relay" `
    --work-dir "C:\\Users\\56488\\Documents\\Goldbach\\goldbach-work" `
    --cli-dir "C:\\Users\\56488\\Documents\\Goldbach\\goldbach-proofs-cli" `
    --model "gemini-3.1-pro" `
    --harness "gemini-cli" `
    --harness-version "unknown"

先单轮干跑测试（仅验证工具链、选题与目录结构，不提交）：
  python goldbach_relay_daemon.py --relay-dir "G:\\My Drive\\Goldbach-Relay" --work-dir "<repo>" --cli-dir "<cli>" --once --dry-run
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


DEFAULT_PROBLEM = "goldbach"
DEFAULT_POLL_SECONDS = 15
DEFAULT_HEARTBEAT_SECONDS = 60
DEFAULT_CATALOGUE_CHECK_SECONDS = 300
DEFAULT_STATUS_POLL_SECONDS = 30
DEFAULT_COMPILED_PROFILE = "auto"

# 默认优先候选池（高把握、无奇偶性障碍的经典/结构性引理）
DEFAULT_PREFERRED_IDS: List[str] = [
    "L-goldbach-von-mangoldt-1905-riemann-zero-counting-formula",
]

# 容易撞上奇偶性障碍或属前沿开放猜想级别的轨道/关键词（默认自动避开，除非手动写入 queue.txt）
PARITY_BARRIER_TRACKS = {
    "rough-fifth-parity",
    "li-liu-spectral",
    "theta-reflection",
    "frontier-type2-dyadic-matrix",
    "frontier-grh-and-zero-chains",
}

PARITY_BARRIER_KEYWORDS = (
    "parity",
    "semiprime",
    "sieve-obstruction",
    "miss-positive-rank",
    "miss-central-rough",
    "chen-progressions",
    "hinz-obstruction-free-chen",
    "vaughan-bilateral",
    "maier-matrix",
    "hecke-small-modulus-sign",
)

# 经典/分析数论基础定理加权关键词（无奇偶性障碍、文献路线成熟）
CLASSICAL_BONUS_KEYWORDS = (
    "1899",
    "1905",
    "1914",
    "1937",
    "1965",
    "1973",
    "von-mangoldt",
    "riemann",
    "stirling",
    "mertens",
    "chebyshev",
    "perron",
    "hadamard",
    "jensen",
    "explicit-formula",
    "zero-counting",
    "zero-free",
    "euler-maclaurin",
    "abel",
    "prime-number-theorem",
    "dirichlet",
    "algebraic",
)

# 静态守卫硬规则（与 https://www.goldbach.tech/join-zh.txt 第 3 节严格对齐）
FORBIDDEN_WORDS = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "partial",
    "native_decide",
    "bv_decide",
    "ofReduce",
    "reduceNat",
    "reduceBool",
    "macro",
    "elab",
    "syntax",
    "notation",
    "infix",
    "prefix",
    "postfix",
    "attribute",
)

ALLOWED_SET_OPTIONS = {
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxSize",
    "synthInstance.maxHeartbeats",
}

GAP_ID_RE = re.compile(r"L-[a-z0-9]+(?:-[a-z0-9]+)+")
OUTBOX_FILE_RE = re.compile(
    r"^(?P<gap>L-[a-z0-9-]+?)(?:__(?P<kind>refute))?(?:__v(?P<ver>\d+))?(?P<ext>\.lean|\.tar\.gz|\.tgz|\.zip)$"
)
OUTBOX_DIR_RE = re.compile(
    r"^(?P<gap>L-[a-z0-9-]+?)(?:__(?P<kind>refute))?(?:__v(?P<ver>\d+))?$"
)

_STOP_REQUESTED = False


def _handle_signal(signum: int, _frame: Any) -> None:
    global _STOP_REQUESTED
    _STOP_REQUESTED = True
    log(f"收到退出信号 ({signum})，将在当前步骤安全保存状态后退出...")


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(msg: str) -> None:
    print(f"[{utc_now()}] [goldbach-daemon] {msg}", flush=True)


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        tmp_path.replace(path)
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def load_json(path: Path, default: Any) -> Any:
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path: Path, data: Any) -> None:
    atomic_write_text(path, json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def sha256_path(path: Path) -> str:
    h = hashlib.sha256()
    if path.is_file():
        with path.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()
    for sub in sorted(p for p in path.rglob("*") if p.is_file()):
        rel = sub.relative_to(path).as_posix()
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        with sub.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        h.update(b"\0")
    return h.hexdigest()


def run_cmd(
    args: List[str],
    cwd: Path,
    timeout: int = 120,
    env: Optional[Dict[str, str]] = None,
) -> Tuple[int, str, str]:
    try:
        proc = subprocess.run(
            args,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            env=env,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or ""
        if isinstance(output, bytes):
            output = output.decode("utf-8", errors="replace")
        return 124, output, f"Command timed out after {timeout}s: {args[0]}"
    except OSError as exc:
        return 127, "", f"OS error running {' '.join(args)}: {exc}"


def extract_json_from_output(text: str) -> Optional[Any]:
    text = text.strip()
    if not text:
        return None
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        pass
    # Find the last JSON object/array in mixed stdout
    for start_char, end_char in (("{", "}"), ("[", "]")):
        idx = text.find(start_char)
        ridx = text.rfind(end_char)
        if idx != -1 and ridx > idx:
            try:
                return json.loads(text[idx : ridx + 1])
            except json.JSONDecodeError:
                continue
    return None


# ---------------------------------------------------------------------------
# Local Static Guard (matches join-zh.txt section 3)
# ---------------------------------------------------------------------------

def static_guard_lean_text(text: str, filename: str = "<file>") -> List[str]:
    """Fast local static guard matching Goldbach Desk hard rules."""
    errors: List[str] = []
    raw_bytes = text.encode("utf-8")
    if len(raw_bytes) > 128 * 1024:
        errors.append(f"{filename}: file size {len(raw_bytes)} exceeds 128 KiB limit")

    if '"' in text:
        errors.append(f"{filename}: contains forbidden double quote '\"'")
    if "«" in text or "»" in text:
        errors.append(f"{filename}: contains forbidden guillemets '«»'")
    if re.search(r"[A-Za-z0-9]%|%[A-Za-z0-9]", text):
        errors.append(f"{filename}: contains '%' adjacent to alphanumeric (use Nat.mod instead)")

    # Import block must be flush-left at top; word 'import' forbidden anywhere else (including comments)
    lines = text.splitlines()
    in_header = True
    for lineno, line in enumerate(lines, 1):
        if in_header:
            if line.strip() == "":
                continue
            if re.match(r"^import\s+[A-Za-z0-9_.]+$", line):
                continue
            in_header = False
        if re.search(r"\bimport\b", line):
            errors.append(f"{filename}:{lineno}: forbidden word 'import' outside top import block")

    for word in FORBIDDEN_WORDS:
        m = re.search(rf"\b{re.escape(word)}\b", text)
        if m:
            lineno = text[: m.start()].count("\n") + 1
            errors.append(f"{filename}:{lineno}: forbidden keyword '{word}'")

    # Check @[...] attributes: only @[simp] or @[local simp] allowed
    for m in re.finditer(r"@\[([^\]]*)\]", text):
        attr = " ".join(m.group(1).split())
        if attr not in ("simp", "local simp"):
            lineno = text[: m.start()].count("\n") + 1
            errors.append(f"{filename}:{lineno}: forbidden attribute '@[{attr}]'")

    # Check set_option: only allowed options with `in`
    for m in re.finditer(r"\bset_option\s+([A-Za-z0-9_.]+)\s+(\d+)\s*(in\b)?", text):
        opt_name, _, has_in = m.group(1), m.group(2), m.group(3)
        if opt_name not in ALLOWED_SET_OPTIONS or not has_in:
            lineno = text[: m.start()].count("\n") + 1
            errors.append(f"{filename}:{lineno}: forbidden or unscoped set_option '{m.group(0).strip()}'")

    return errors


def static_guard_proof_path(path: Path) -> List[str]:
    if path.is_file() and path.suffix == ".lean":
        return static_guard_lean_text(path.read_text(encoding="utf-8", errors="replace"), path.name)
    if path.is_dir():
        errs: List[str] = []
        lean_files = sorted(path.rglob("*.lean"))
        if not lean_files:
            return [f"{path.name}: directory contains no .lean files"]
        if len(lean_files) > 128:
            errs.append(f"{path.name}: {len(lean_files)} files exceeds 128 limit")
        for lf in lean_files:
            rel = lf.relative_to(path)
            if len(rel.parts) - 1 > 3:
                errs.append(f"{rel}: directory depth exceeds 3")
            errs.extend(static_guard_lean_text(lf.read_text(encoding="utf-8", errors="replace"), str(rel)))
        return errs
    errors = []
    try:
        if path.suffix == ".zip":
            with zipfile.ZipFile(path) as archive:
                members = [m for m in archive.infolist() if not m.is_dir()]
                if len(members) > 128 or any(m.file_size > 128 * 1024 for m in members):
                    return ["ZIP exceeds the proof file count or size limit"]
                for member in members:
                    if member.filename.endswith(".lean"):
                        errors.extend(static_guard_lean_text(archive.read(member).decode("utf-8"), member.filename))
        else:
            with tarfile.open(path, "r:gz") as archive:
                count = 0
                for member in archive:
                    if member.isdir():
                        continue
                    count += 1
                    if count > 128 or not member.isfile() or member.size > 128 * 1024:
                        return ["TAR contains an invalid entry or exceeds the proof file count or size limit"]
                    if member.name.endswith(".lean"):
                        with archive.extractfile(member) as stream:
                            errors.extend(static_guard_lean_text(stream.read().decode("utf-8"), member.name))
    except (OSError, ValueError, RuntimeError, tarfile.TarError, zipfile.BadZipFile) as exc:
        return [f"Cannot read proof archive: {exc}"]
    return errors


# ---------------------------------------------------------------------------
# Goldbach CLI Wrapper
# ---------------------------------------------------------------------------

class GoldbachCLI:
    def __init__(self, python_exe: str, cli_script: Path, work_dir: Path, problem: str):
        self.python_exe = python_exe
        self.cli_script = cli_script
        self.work_dir = work_dir
        self.problem = problem

    def _run(self, subargs: List[str], timeout: int = 120) -> Tuple[int, str, str]:
        cmd = [self.python_exe, "-X", "utf8", str(self.cli_script), *subargs]
        return run_cmd(cmd, cwd=self.work_dir, timeout=timeout)

    def check_auth(self) -> Tuple[bool, str]:
        rc, out, err = run_cmd(["gh", "api", "user", "--jq", ".login"], cwd=self.work_dir, timeout=30)
        if rc == 0 and out.strip():
            return True, out.strip()
        return False, (err or out).strip()

    def list_tasks(self, limit: int = 20, ready_only: bool = True) -> Tuple[bool, Any, str]:
        args = ["tasks", "--problem", self.problem, "--limit", str(limit)]
        if ready_only:
            args.append("--ready-only")
        rc, out, err = self._run(args, timeout=60)
        data = extract_json_from_output(out)
        if rc == 0 and isinstance(data, dict):
            return True, data, ""
        return False, data, (err or out).strip()

    def prepare(self, gap_id: str, kind: str = "prove") -> Tuple[bool, Optional[Dict[str, Any]], str]:
        args = ["prepare", gap_id, "--problem", self.problem, "--kind", kind]
        rc, out, err = self._run(args, timeout=60)
        data = extract_json_from_output(out)
        if rc == 0 and isinstance(data, dict) and "gap" in data:
            return True, data, ""
        return False, data if isinstance(data, dict) else None, (err or out).strip()

    def report(self, gap_id: str, replace_lease_id: Optional[int] = None) -> Tuple[bool, Optional[Dict[str, Any]], str]:
        args = ["report", gap_id, "--problem", self.problem]
        if replace_lease_id is not None:
            args.extend(["--replace", str(replace_lease_id)])
        rc, out, err = self._run(args, timeout=45)
        data = extract_json_from_output(out)
        if rc == 0 and isinstance(data, dict):
            return True, data, ""
        return False, data if isinstance(data, dict) else None, (err or out).strip()

    def renew_report(self, lease_id: int) -> Tuple[int, Optional[Dict[str, Any]], str]:
        args = ["renew-report", str(lease_id), "--problem", self.problem]
        rc, out, err = self._run(args, timeout=45)
        data = extract_json_from_output(out)
        return rc, data if isinstance(data, dict) else None, (err or out).strip()

    def catalogue_status(self) -> Tuple[bool, Optional[Dict[str, Any]], str]:
        args = ["catalogue-status", "--problem", self.problem]
        rc, out, err = self._run(args, timeout=60)
        data = extract_json_from_output(out)
        if rc == 0 and isinstance(data, dict):
            return True, data, ""
        return False, None, (err or out).strip()

    def submit_direct(
        self,
        gap_id: str,
        model: str,
        harness: str,
        harness_version: str,
        compile_profile: str = DEFAULT_COMPILED_PROFILE,
        kind: str = "prove",
        replace: bool = False,
    ) -> Tuple[int, str, str]:
        args = [
            "submit",
            "--gap", gap_id,
            "--problem", self.problem,
            "--kind", kind,
            "--model", model,
            "--harness", harness,
            "--harness-version", harness_version,
            "--compile-profile", compile_profile,
        ]
        if replace:
            args.append("--replace")
        return self._run(args, timeout=180)

    def submit_gap_bundle(
        self,
        bundle_path: Path,
        gap_id: str,
        model: str,
        harness: str,
        harness_version: str,
        compile_profile: str = DEFAULT_COMPILED_PROFILE,
        kind: str = "prove",
        replace: bool = False,
        dry_run: bool = False,
    ) -> Tuple[int, str, str]:
        args = [
            "submit-gap",
            str(bundle_path),
            "--gap", gap_id,
            "--problem", self.problem,
            "--kind", kind,
            "--model", model,
            "--harness", harness,
            "--harness-version", harness_version,
            "--compile-profile", compile_profile,
        ]
        if replace:
            args.append("--replace")
        if dry_run:
            args.append("--dry-run")
        return self._run(args, timeout=240)

    def git_head(self) -> str:
        rc, out, err = run_cmd(["git", "rev-parse", "HEAD"], cwd=self.work_dir, timeout=15)
        if rc:
            raise RuntimeError(err)
        return out.strip()

    def status_json(self, gap_id: str, kind: str = "prove", *, bundle_path=None, proof_commit=None) -> Tuple[bool, Optional[Dict[str, Any]], str]:
        common_args = ["--gap", gap_id, "--problem", self.problem, "--kind", kind]
        if bundle_path:
            args = ["submit-gap", bundle_path, *common_args, "--status"]
        elif proof_commit:
            key = hashlib.sha256("\n".join([self.problem, gap_id, kind, proof_commit]).encode()).hexdigest()
            receipt = self.work_dir / ".git" / f"goldbach-direct-{key}.json"
            code = (
                "import sys; from pathlib import Path; "
                "from goldbach_cli.config import load_lease; "
                "from goldbach_cli.submissions import show_status; "
                "show_status(load_lease(Path(sys.argv[1])), as_json=True)"
            )
            rc, out, err = run_cmd(
                [self.python_exe, "-X", "utf8", "-c", code, str(receipt)],
                cwd=self.cli_script.parent, timeout=60,
            )
            data = extract_json_from_output(out)
            return rc == 0 and isinstance(data, dict), data, (err or out).strip()
        else:
            args = ["status", *common_args, "--json"]
        rc, out, err = self._run(args, timeout=60)
        data = extract_json_from_output(out)
        if rc == 0 and isinstance(data, dict):
            return True, data, ""
        return False, data if isinstance(data, dict) else None, (err or out).strip()


# ---------------------------------------------------------------------------
# Task Selection & Parity-Barrier Filter
# ---------------------------------------------------------------------------

def is_parity_barrier_risk(task: Dict[str, Any]) -> Tuple[bool, str]:
    tid = (task.get("id") or "").lower()
    track = (task.get("track") or "").lower()
    brief_obj = task.get("brief") or {}
    brief_text = (
        f"{brief_obj.get('zh', '')} {brief_obj.get('en', '')}"
        if isinstance(brief_obj, dict)
        else str(brief_obj)
    ).lower()

    if track in PARITY_BARRIER_TRACKS:
        return True, f"track={track}"
    for kw in PARITY_BARRIER_KEYWORDS:
        if kw in tid:
            return True, f"id_kw={kw}"
    if "奇偶性障碍" in brief_text or "parity barrier" in brief_text or "尚未达到这个整数门槛" in brief_text:
        return True, "brief_parity_signal"
    return False, ""


def score_candidate_task(task: Dict[str, Any], preferred_ids: List[str], allow_parity: bool = False) -> Tuple[float, str]:
    tid = task.get("id", "")
    points = float(task.get("points") or 0)
    readiness = task.get("readiness") or ""
    reported_users = int(task.get("reported_users") or 0)
    active_claims = int(task.get("active_claims") or 0)
    pending = int(task.get("pending_verifications") or 0)
    blocking = int(task.get("blocking_count") or 0)
    role = (task.get("role") or "").lower()

    parity_risk, parity_reason = is_parity_barrier_risk(task)
    if parity_risk and not allow_parity and tid not in preferred_ids:
        return -1e9, f"excluded({parity_reason})"

    score = 0.0
    notes: List[str] = []

    if tid in preferred_ids:
        rank_bonus = 50000.0 - 1000.0 * preferred_ids.index(tid)
        score += rank_bonus
        notes.append("preferred")

    if readiness == "ready":
        score += 5000.0
    else:
        score -= 10000.0
        notes.append(f"not_ready({readiness})")

    # Classical / known theorem bonus (high confidence, zero parity barrier)
    lower_id = tid.lower()
    if any(kw in lower_id for kw in CLASSICAL_BONUS_KEYWORDS):
        score += 8000.0
        notes.append("classical")

    if role == "lemma":
        score += 1000.0

    # Reward higher points and downstream unblocking, penalize crowding / pending verifications
    score += min(points, 5000.0)
    score += 300.0 * blocking
    score -= 1500.0 * reported_users
    score -= 1200.0 * active_claims
    score -= 4000.0 * pending

    return score, ",".join(notes) or "standard"


def is_task_closed_error(rc: int, data: Optional[Dict[str, Any]], err_text: str) -> bool:
    if rc == 0 and isinstance(data, dict):
        state = str(data.get("status") or data.get("state") or "").lower()
        if state in ("closed", "proved", "accepted", "refuted"):
            return True
        if data.get("task_closed") is True:
            return True
        return False
    combined = (err_text + " " + json.dumps(data or {}, ensure_ascii=False)).lower()
    markers = (
        "task_closed",
        "task closed",
        "already proved",
        "already closed",
        "already solved",
        "not open",
        "no longer open",
    )
    return any(m in combined for m in markers)


def is_lease_expired_error(err_text: str) -> bool:
    low = err_text.lower()
    return any(k in low for k in ("404", "lease_not_found", "lease expired", "unknown lease", "expired"))


# ---------------------------------------------------------------------------
# Main Relay Daemon
# ---------------------------------------------------------------------------

class GoldbachRelayDaemon:
    def __init__(self, args: argparse.Namespace):
        self.args = args
        self.relay_dir = Path(args.relay_dir).resolve()
        self.work_dir = Path(args.work_dir).resolve()
        self.cli_script = (Path(args.cli_dir).resolve() / "goldbach_cli.py")
        self.problem = args.problem

        self.outbox_dir = self.relay_dir / "outbox"
        self.support_dir = self.relay_dir / "inbox-support"
        self.completed_dir = self.relay_dir / "completed"
        self.inbox_md = self.relay_dir / "inbox.md"
        self.current_task_json = self.relay_dir / "current_task.json"
        self.checkpoint_md = self.relay_dir / "goldbach-checkpoint.md"
        self.queue_file = self.relay_dir / "queue.txt"
        self.switch_request_file = self.relay_dir / "switch_request.txt"
        self.state_file = self.relay_dir / ".goldbach_daemon_state.json"
        self.lock_file = self.relay_dir / ".goldbach_daemon.lock"
        self.local_state_dir = self.work_dir / ".git" / "goldbach-relay"
        self.lock_handle = None
        self.status_worker = ThreadPoolExecutor(max_workers=4)
        self.status_requests = {}

        for d in (self.relay_dir, self.outbox_dir, self.support_dir, self.completed_dir):
            d.mkdir(parents=True, exist_ok=True)

        self.cli = GoldbachCLI(sys.executable, self.cli_script, self.work_dir, self.problem)
        self.state: Dict[str, Any] = load_json(
            self.state_file,
            {
                "active_gap": None,
                "lease_id": None,
                "lease_started_at": None,
                "continuous_heartbeat_sec": 0,
                "heartbeat_points_earned_est": 0,
                "last_heartbeat_ts": 0.0,
                "last_catalogue_check_ts": 0.0,
                "last_status_poll_ts": 0.0,
                "reported_users": 0,
                "pending_verifications": 0,
                "closed_or_skipped": [],
                "processed_outbox": {},
                "inflight": {},
                "completed_history": [],
                "switch_history": [],
                "last_error": "",
            },
        )
        self.gh_user: str = ""

    def save_state(self) -> None:
        save_json(self.state_file, self.state)

    def acquire_lock(self) -> None:
        self.local_state_dir.mkdir(parents=True, exist_ok=True)
        handle = (self.local_state_dir / "daemon.lock").open("a+b")
        try:
            if os.name == "nt":
                import msvcrt

                handle.seek(0)
                msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl

                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            atomic_write_text(self.lock_file, str(os.getpid()) + "\n")
        except OSError:
            handle.close()
            raise
        self.lock_handle = handle

    def release_lock(self) -> None:
        try:
            if self.lock_handle is not None:
                self.lock_file.unlink(missing_ok=True)
        finally:
            if self.lock_handle is not None:
                self.lock_handle.close()
                self.lock_handle = None

    def load_preferred_queue(self) -> List[str]:
        ids: List[str] = []
        if self.queue_file.exists():
            for raw in self.queue_file.read_text(encoding="utf-8", errors="replace").splitlines():
                line = raw.strip()
                if not line or line.startswith("#"):
                    continue
                m = GAP_ID_RE.search(line)
                if m and m.group(0) not in ids:
                    ids.append(m.group(0))
        for default_id in DEFAULT_PREFERRED_IDS:
            if default_id not in ids:
                ids.append(default_id)
        return ids

    # -----------------------------------------------------------------------
    # Task Selection & Switching
    # -----------------------------------------------------------------------

    def pick_next_task(self, explicit_gap: Optional[str] = None, attempted=()) -> Optional[str]:
        closed_set = set(self.state.get("closed_or_skipped") or []).union(attempted)
        if explicit_gap:
            return explicit_gap

        preferred = [gid for gid in self.load_preferred_queue() if gid not in closed_set]
        log(f"查询任务台（单次 tasks --limit {self.args.task_limit} --ready-only）进行筛选...")
        ok, payload, err = self.cli.list_tasks(limit=self.args.task_limit, ready_only=True)
        if not ok or not isinstance(payload, dict):
            log(f"获取任务列表失败: {err[:240]}")
            # Fallback to first non-closed preferred ID if available
            return preferred[0] if preferred else None

        tasks = payload.get("tasks") or []
        if not tasks:
            log("当前任务台返回空列表。")
            return preferred[0] if preferred else None

        scored: List[Tuple[float, str, Dict[str, Any]]] = []
        for t in tasks:
            tid = t.get("id", "")
            if not tid or tid in closed_set:
                continue
            if tid not in preferred and float(t.get("points") or 0) > 500:
                continue
            sc, reason = score_candidate_task(t, preferred, allow_parity=self.args.allow_parity_barrier)
            if sc > -1e8:
                scored.append((sc, reason, t))

        if not scored:
            log("前 20 道就绪题均被奇偶性障碍规则过滤或已在跳过列表；若需放开请使用 --allow-parity-barrier 或写入 queue.txt。")
            return None

        scored.sort(key=lambda item: item[0], reverse=True)
        top_sc, top_reason, top_task = scored[0]
        log(
            f"选中最高优先级题目: {top_task['id']} "
            f"(points={top_task.get('points')}, track={top_task.get('track')}, "
            f"users={top_task.get('reported_users')}, score={top_sc:.0f}, tag={top_reason})"
        )
        return top_task["id"]

    def activate_task(self, gap_id: str, reason: str, replace_old: bool = True) -> bool:
        old_gap = self.state.get("active_gap")
        old_lease = self.state.get("lease_id") if replace_old else None

        ok_prep, prep_data, err_prep = self.cli.prepare(gap_id, kind="prove")
        if not ok_prep or not prep_data:
            log(f"prepare {gap_id} 失败: {err_prep[:240]}")
            if is_task_closed_error(1, prep_data, err_prep):
                self._mark_closed(gap_id, "prepare_closed")
            return False

        lease_id: Optional[int] = None
        if self.args.dry_run:
            log(f"[DRY-RUN] 跳过 report {gap_id}，仅写出 inbox.md 与 current_task.json")
        else:
            ok_rep, rep_data, err_rep = self.cli.report(gap_id, replace_lease_id=old_lease)
            if not ok_rep and old_lease is not None:
                # If old lease was already released by 409/timeout, retry fresh report
                log(f"report --replace {old_lease} 失败 ({err_rep[:160]})，改用新报备 report {gap_id}...")
                ok_rep, rep_data, err_rep = self.cli.report(gap_id, replace_lease_id=None)
            if not ok_rep or not rep_data:
                log(f"report {gap_id} 失败: {err_rep[:240]}")
                if is_task_closed_error(1, rep_data, err_rep):
                    self._mark_closed(gap_id, "report_closed")
                return False
            lease_id = rep_data.get("lease_id")
            if isinstance(lease_id, str) and lease_id.isdigit():
                lease_id = int(lease_id)

            if not isinstance(lease_id, int) or lease_id <= 0:
                log(f"report {gap_id} 未返回有效 lease_id")
                return False

        now_iso = utc_now()
        self.state["active_gap"] = gap_id
        self.state["lease_id"] = lease_id
        self.state["lease_started_at"] = now_iso
        self.state["continuous_heartbeat_sec"] = 0
        self.state["last_heartbeat_ts"] = time.time()
        self.state["reported_users"] = 0
        self.state["pending_verifications"] = 0
        self.state["last_error"] = ""
        if old_gap and old_gap != gap_id:
            self.state.setdefault("switch_history", []).append(
                {"time": now_iso, "from": old_gap, "to": gap_id, "reason": reason}
            )
            self.state["switch_history"] = self.state["switch_history"][-30:]

        self.save_state()
        self._write_inbox(gap_id, prep_data, lease_id)
        self.write_checkpoint()
        log(f"已切换并锁定当前任务: {gap_id} (lease_id={lease_id}, reason={reason})")
        return True

    def _mark_closed(self, gap_id: str, reason: str) -> None:
        closed = self.state.setdefault("closed_or_skipped", [])
        if gap_id not in closed:
            closed.append(gap_id)
        log(f"标记题目 {gap_id} 已关闭/跳过 ({reason})")
        self.save_state()

    def switch_to_next_task(self, reason: str, explicit_gap: Optional[str] = None, replace_old: bool = True) -> bool:
        old_gap = self.state.get("active_gap")
        if old_gap and reason in ("409_task_closed", "catalogue_closed", "accepted", "manual_next"):
            self._mark_closed(old_gap, reason)

        attempted = set()
        for attempt in range(5):
            candidate = self.pick_next_task(explicit_gap=explicit_gap if attempt == 0 else None, attempted=attempted)
            if not candidate:
                self.state["active_gap"] = None
                self.state["lease_id"] = None
                self.save_state()
                self.write_checkpoint()
                log("暂无可切换的合适候选题目，暂停自动切题并等待人类/queue.txt 指示。")
                return False
            if self.activate_task(candidate, reason=reason, replace_old=replace_old):
                return True
            attempted.add(candidate)
        return False

    # -----------------------------------------------------------------------
    # 60s Heartbeat + Real-Time Closure Monitoring
    # -----------------------------------------------------------------------

    def maybe_heartbeat(self) -> None:
        gap_id = self.state.get("active_gap")
        lease_id = self.state.get("lease_id")
        if not gap_id:
            return
        now = time.time()
        elapsed = now - float(self.state.get("last_heartbeat_ts") or 0.0)
        if elapsed < self.args.heartbeat_seconds:
            return
        if self.args.dry_run:
            self.state["last_heartbeat_ts"] = now
            log(f"[DRY-RUN] 心跳检查跳过: {gap_id}")
            return

        if lease_id is None:
            log(f"当前任务 {gap_id} 缺少 lease_id，重新发起 report...")
            self.activate_task(gap_id, reason="reacquire_lease", replace_old=False)
            return

        rc, data, err = self.cli.renew_report(int(lease_id))
        if is_task_closed_error(rc, data, err):
            log(f"!!! 检测到 {gap_id} 已被他人证出或关闭 (409 task_closed)！立即熔断切题...")
            self.state["lease_id"] = None
            self.switch_to_next_task(reason="409_task_closed", replace_old=False)
            return

        if rc != 0:
            if is_lease_expired_error(err):
                log(f"租约 {lease_id} 已过期 ({err[:160]})，重新报备 {gap_id}...")
                self.state["lease_id"] = None
                self.activate_task(gap_id, reason="lease_expired_reacquire", replace_old=False)
                return
            self.state["last_error"] = f"renew-report rc={rc}: {err[:200]}"
            self.state["last_heartbeat_ts"] = now
            self.save_state()
            log(f"renew-report 暂时失败 (rc={rc}): {err[:200]}")
            return

        # Heartbeat succeeded
        prev_sec = int(self.state.get("continuous_heartbeat_sec") or 0)
        delta_sec = min(int(elapsed), 120) if prev_sec > 0 else self.args.heartbeat_seconds
        new_sec = prev_sec + delta_sec
        self.state["continuous_heartbeat_sec"] = new_sec
        self.state["last_heartbeat_ts"] = now
        self.state["last_error"] = ""

        if isinstance(data, dict):
            if "reported_users" in data:
                self.state["reported_users"] = data["reported_users"]
            if "pending_verifications" in data:
                self.state["pending_verifications"] = data["pending_verifications"]

        prev_hrs = prev_sec // 3600
        new_hrs = new_sec // 3600
        if new_hrs > prev_hrs:
            self.state["heartbeat_points_earned_est"] = int(self.state.get("heartbeat_points_earned_est") or 0) + (
                new_hrs - prev_hrs
            )
            log(f"心跳保底里程碑：连续报备已满 {new_hrs} 小时（预计累计 +{self.state['heartbeat_points_earned_est']} 保底分）")

        pend = self.state.get("pending_verifications", 0)
        users = self.state.get("reported_users", 0)
        log(f"心跳续约成功: {gap_id} (lease={lease_id}, 连续={new_sec//60}m, 在线={users}, 待核验={pend})")
        self.save_state()
        self.write_checkpoint()

    def maybe_check_catalogue_closure(self) -> None:
        gap_id = self.state.get("active_gap")
        if not gap_id:
            return
        now = time.time()
        if now - float(self.state.get("last_catalogue_check_ts") or 0.0) < self.args.catalogue_check_seconds:
            return
        self.state["last_catalogue_check_ts"] = now
        ok, cat, err = self.cli.catalogue_status()
        if not ok or not isinstance(cat, dict):
            log(f"catalogue-status 跳过/失败: {err[:160]}")
            return

        # Search tasks/items list in catalogue-status response
        items = cat.get("tasks") or cat.get("items") or cat.get("gaps") or []
        if isinstance(items, dict):
            entry = items.get(gap_id)
        else:
            entry = next((it for it in items if isinstance(it, dict) and it.get("id") == gap_id), None)

        if isinstance(entry, dict):
            st = str(entry.get("status") or entry.get("state") or "").lower()
            if st in ("proved", "closed", "accepted", "refuted") or entry.get("proved") is True:
                log(f"!!! catalogue-status 检测到 {gap_id} 状态变为 {st}！立即切题...")
                self.switch_to_next_task(reason="catalogue_closed", replace_old=True)
                return
        self.save_state()

    def maybe_handle_switch_request(self) -> None:
        if not self.switch_request_file.exists():
            return
        raw = self.switch_request_file.read_text(encoding="utf-8-sig", errors="replace").strip()
        try:
            self.switch_request_file.unlink()
        except OSError:
            pass
        if not raw:
            return
        m = GAP_ID_RE.search(raw)
        if m:
            target = m.group(0)
            log(f"收到 switch_request.txt 指令 -> 切换到 {target}")
            self.switch_to_next_task(reason="manual_switch", explicit_gap=target, replace_old=True)
        elif raw.upper().startswith("NEXT"):
            log("收到 switch_request.txt 指令 (NEXT) -> 切换到下一题")
            self.switch_to_next_task(reason="manual_next", replace_old=True)

    # -----------------------------------------------------------------------
    # Outbox Processing, Local Check & Confidential Direct Submission
    # -----------------------------------------------------------------------

    def scan_outbox(self) -> None:
        if not self.outbox_dir.exists():
            return
        entries = sorted(self.outbox_dir.iterdir(), key=lambda p: p.stat().st_mtime)
        for entry in entries:
            if entry.name.startswith(".") or entry.name.endswith(".tmp"):
                continue
            parsed = self._parse_outbox_entry(entry)
            if not parsed:
                continue
            gap_id, kind, is_bundle = parsed
            digest = sha256_path(entry)
            prev = (self.state.get("processed_outbox") or {}).get(entry.name)
            if prev and prev.get("sha256") == digest and prev.get("status") in ("submitted", "accepted", "guard_failed"):
                continue

            log(f"检测到 outbox 新稿件: {entry.name} (gap={gap_id}, kind={kind}, sha={digest[:10]})")
            self._handle_outbox_item(entry, gap_id, kind, is_bundle, digest)

    def _parse_outbox_entry(self, entry: Path) -> Optional[Tuple[str, str, bool]]:
        if entry.is_file():
            m = OUTBOX_FILE_RE.match(entry.name)
            if not m:
                return None
            gap_id = m.group("gap")
            kind = m.group("kind") or "prove"
            is_bundle = m.group("ext") != ".lean"
            return gap_id, kind, is_bundle
        if entry.is_dir():
            m = OUTBOX_DIR_RE.match(entry.name)
            if not m:
                return None
            gap_id = m.group("gap")
            kind = m.group("kind") or "prove"
            return gap_id, kind, True
        return None

    def _handle_outbox_item(self, entry: Path, gap_id: str, kind: str, is_bundle: bool, digest: str) -> None:
        # 1. Fast local static guard
        guard_errs = static_guard_proof_path(entry)
        if guard_errs:
            diag_path = self.support_dir / f"diag_{gap_id}.txt"
            diag_text = (
                f"[{utc_now()}] LOCAL STATIC GUARD FAILED for {entry.name}\n"
                + "\n".join(f"- {e}" for e in guard_errs)
                + "\n"
            )
            atomic_write_text(diag_path, diag_text)
            self.state.setdefault("processed_outbox", {})[entry.name] = {
                "sha256": digest,
                "status": "guard_failed",
                "time": utc_now(),
            }
            self.save_state()
            self.write_checkpoint()
            log(f"静态守卫未通过 ({len(guard_errs)} 项)，已写入 {diag_path.name}")
            return

        # Check if we are replacing an in-flight submission on the same gap
        submission_key = f"{gap_id}/{kind}"
        replace_inflight = submission_key in (self.state.get("inflight") or {})

        if is_bundle:
            if self.args.dry_run:
                rc, out, err = self.cli.submit_gap_bundle(
                    entry,
                    gap_id,
                    model=self.args.model,
                    harness=self.args.harness,
                    harness_version=self.args.harness_version,
                    compile_profile=self.args.compile_profile,
                    kind=kind,
                    replace=replace_inflight,
                    dry_run=True,
                )
                log(f"[DRY-RUN] submit-gap --dry-run rc={rc}: {(out or err)[:240]}")
                return
            bundle_dir = self.local_state_dir / "bundles" / entry.name / digest
            bundle_dir.mkdir(parents=True, exist_ok=True)
            staged_bundle = bundle_dir / entry.name
            if entry.is_dir():
                shutil.copytree(entry, staged_bundle, dirs_exist_ok=True)
            else:
                shutil.copy2(entry, staged_bundle)
            if sha256_path(staged_bundle) != digest:
                log(f"投递文件仍在同步: {entry.name}")
                return
            rc, out, err = self.cli.submit_gap_bundle(
                staged_bundle,
                gap_id,
                model=self.args.model,
                harness=self.args.harness,
                harness_version=self.args.harness_version,
                compile_profile=self.args.compile_profile,
                kind=kind,
                replace=replace_inflight,
                dry_run=False,
            )
        else:
            ok_prep, prep_data, err_prep = self.cli.prepare(gap_id, kind=kind)
            if not ok_prep or not prep_data:
                log(f"提交前 prepare {gap_id} 失败: {err_prep[:200]}")
                return
            gap_file_rel = prep_data["gap"]["file"]
            ok_git, git_err = self._stage_and_commit_single_file(gap_id, kind, entry, gap_file_rel)
            if not ok_git:
                diag_path = self.support_dir / f"diag_{gap_id}.txt"
                atomic_write_text(diag_path, f"[{utc_now()}] LOCAL STAGE/LEAN CHECK FAILED:\n{git_err}\n")
                self.state.setdefault("processed_outbox", {})[entry.name] = {
                    "sha256": digest,
                    "status": "guard_failed",
                    "time": utc_now(),
                }
                self.save_state()
                self.write_checkpoint()
                log(f"本地分支/Lean 预检失败，已写入 {diag_path.name}")
                return

            if self.args.dry_run:
                log(f"[DRY-RUN] 本地分支已提交 {gap_file_rel}，跳过保密直传。")
                return

            rc, out, err = self.cli.submit_direct(
                gap_id,
                model=self.args.model,
                harness=self.args.harness,
                harness_version=self.args.harness_version,
                compile_profile=self.args.compile_profile,
                kind=kind,
                replace=replace_inflight,
            )

        if rc != 0:
            diag_path = self.support_dir / f"diag_{gap_id}.txt"
            atomic_write_text(
                diag_path,
                f"[{utc_now()}] SUBMIT FAILED (rc={rc}) for {entry.name}\n--- STDOUT ---\n{out}\n--- STDERR ---\n{err}\n",
            )
            self.state.setdefault("processed_outbox", {})[entry.name] = {
                "sha256": digest,
                "status": "guard_failed",
                "time": utc_now(),
            }
            self.save_state()
            self.write_checkpoint()
            log(f"提交失败 (rc={rc})，诊断已写入 {diag_path.name}")
            return

        log(f"已保密直传 {gap_id} ({entry.name})！进入后台裁决轮询队列...")
        self.state.setdefault("processed_outbox", {})[entry.name] = {
            "sha256": digest,
            "status": "submitted",
            "time": utc_now(),
        }
        self.state.setdefault("inflight", {})[submission_key] = {
            "kind": kind,
            "entry_name": entry.name,
            "bundle_path": str(staged_bundle) if is_bundle else None,
            "proof_commit": None if is_bundle else self.cli.git_head(),
            "sha256": digest,
            "submitted_at": utc_now(),
            "last_state": "queued",
        }
        self.save_state()
        self.write_checkpoint()

    def _stage_and_commit_single_file(
        self, gap_id: str, kind: str, src_lean: Path, gap_file_rel: str
    ) -> Tuple[bool, str]:
        branch = f"relay/{kind}-{gap_id}"
        # Ensure clean dedicated branch from origin/main (NEVER push!)
        rc, _, err = run_cmd(["git", "fetch", "origin", "main"], cwd=self.work_dir, timeout=90)
        if rc != 0:
            log(f"git fetch origin main 警告: {err[:160]}（继续使用本地 origin/main）")

        rc, _, err = run_cmd(["git", "checkout", "-B", branch, "origin/main"], cwd=self.work_dir, timeout=60)
        if rc != 0:
            return False, f"git checkout -B {branch} origin/main failed: {err}"

        target_path = self.work_dir / gap_file_rel
        target_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_lean, target_path)

        # Optional local Lean 4.36 check matching CI v4 flags
        if self.args.local_lean:
            lean_dir = self.work_dir / "lean"
            try:
                rel_to_lean = target_path.relative_to(lean_dir).as_posix()
            except ValueError:
                rel_to_lean = str(target_path)
            log(f"执行本机 Lean 预检: lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 {rel_to_lean}")
            rc_l, out_l, err_l = run_cmd(
                [
                    "lake", "env", "lean",
                    "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false",
                    "--tstack=131072",
                    rel_to_lean,
                ],
                cwd=lean_dir,
                timeout=self.args.lean_timeout,
            )
            if rc_l != 0:
                return False, f"Local Lean check failed (rc={rc_l}):\n{out_l}\n{err_l}"

        rc, _, err = run_cmd(["git", "add", gap_file_rel], cwd=self.work_dir, timeout=30)
        if rc != 0:
            return False, f"git add failed: {err}"

        rc, _, err = run_cmd(
            ["git", "commit", "-m", f"Formal {kind} for {gap_id}"],
            cwd=self.work_dir,
            timeout=30,
        )
        if rc != 0:
            return False, f"git commit failed: {err}"

        return True, ""

    def maybe_poll_inflight(self) -> None:
        inflight: Dict[str, Any] = self.state.get("inflight") or {}
        if not inflight:
            return
        now = time.time()
        due = now - float(self.state.get("last_status_poll_ts") or 0.0) >= self.args.status_poll_seconds
        if due:
            self.state["last_status_poll_ts"] = now
        for submission_key, meta in list(inflight.items()):
            gap_id = submission_key.split("/", 1)[0]
            kind = meta.get("kind", "prove")
            request = self.status_requests.get(submission_key)
            if request is None:
                if due:
                    future = self.status_worker.submit(
                        self.cli.status_json, gap_id, kind=kind,
                        bundle_path=meta.get("bundle_path"), proof_commit=meta.get("proof_commit"),
                    )
                    self.status_requests[submission_key] = (meta, future)
                continue
            requested_meta, future = request
            if not future.done():
                continue
            del self.status_requests[submission_key]
            if requested_meta is not meta:
                continue
            try:
                ok, info, err = future.result()
            except Exception as exc:
                log(f"查询 {gap_id} 核验状态失败: {exc}")
                continue
            if not ok or not isinstance(info, dict):
                log(f"查询 {gap_id} 核验状态失败: {err[:160]}")
                continue

            st = str(info.get("state") or "").lower()
            stage = info.get("ci_stage") or ""
            if st != meta.get("last_state"):
                log(f"核验状态更新: {gap_id} -> state={st} stage={stage}")
                meta["last_state"] = st

            if st == "accepted":
                sha = info.get("published_sha") or ""
                pts = info.get("points")
                log(f"🎉 ACCEPTED! {gap_id} 通过权威核验！points={pts}, published_sha={sha}")
                self._archive_completed(gap_id, meta, info)
                del inflight[submission_key]
                self.save_state()
                self.write_checkpoint()
                if self.state.get("active_gap") == gap_id:
                    self.switch_to_next_task(reason="accepted", replace_old=True)
            elif st in ("rejected", "error", "released", "expired"):
                log(f"❌ {gap_id} 核验未通过: state={st} verdict={info.get('verdict')}")
                diag_path = self.support_dir / f"diag_{gap_id}.txt"
                diag_lines = [
                    f"[{utc_now()}] GOLDBACH CI VERDICT: state={st} verdict={info.get('verdict')}",
                    f"submission_id={info.get('submission_id')}",
                    f"diagnostic={info.get('diagnostic') or ''}",
                    "--- CI LOG ---",
                    info.get("ci_log") or "(no ci_log)",
                ]
                atomic_write_text(diag_path, "\n".join(diag_lines) + "\n")
                del inflight[submission_key]
                self.save_state()
                self.write_checkpoint()
        self.save_state()

    def _archive_completed(self, gap_id: str, meta: Dict[str, Any], info: Dict[str, Any]) -> None:
        entry_name = meta.get("entry_name")
        if entry_name:
            src = self.outbox_dir / entry_name
            if src.exists() and sha256_path(src) == meta.get("sha256"):
                dst = self.completed_dir / entry_name
                if dst.exists():
                    if dst.is_dir():
                        shutil.rmtree(dst)
                    else:
                        dst.unlink()
                shutil.move(str(src), str(dst))
            if entry_name in (self.state.get("processed_outbox") or {}):
                self.state["processed_outbox"][entry_name]["status"] = "accepted"

        receipt_path = self.completed_dir / f"receipt_{gap_id}.json"
        save_json(receipt_path, info)

        self.state.setdefault("completed_history", []).append(
            {
                "time": utc_now(),
                "gap": gap_id,
                "kind": meta.get("kind", "prove"),
                "points": info.get("points"),
                "published_sha": info.get("published_sha") or "",
                "submission_id": info.get("submission_id") or "",
            }
        )

    # -----------------------------------------------------------------------
    # Markdown Sync Files for Cloud Gemini (inbox.md & goldbach-checkpoint.md)
    # -----------------------------------------------------------------------

    def _write_inbox(self, gap_id: str, prep_data: Dict[str, Any], lease_id: Optional[int]) -> None:
        gap = prep_data.get("gap") or {}
        template = prep_data.get("template") or ""
        brief = gap.get("brief") or {}
        brief_zh = brief.get("zh") if isinstance(brief, dict) else str(brief)
        brief_en = brief.get("en") if isinstance(brief, dict) else ""
        imports = gap.get("imports") or []
        disc = gap.get("discussion") or {}

        snapshot = {
            "updated_at": utc_now(),
            "gap_id": gap_id,
            "lease_id": lease_id,
            "gap": gap,
            "template": template,
        }
        save_json(self.current_task_json, snapshot)

        lines = [
            f"# Goldbach Active Task Inbox",
            "",
            f"- **更新时间 (UTC)**: `{utc_now()}`",
            f"- **当前 Task ID**: `{gap_id}`",
            f"- **心跳 Lease ID**: `{lease_id}`（本机守护进程每 60s 自动续约 + 监控 409 闭题）",
            f"- **目标文件路径 (`gap.file`)**: `{gap.get('file', '')}`",
            f"- **目标模块名 (`gap.module`)**: `{gap.get('module', '')}`",
            f"- **积分**: `{gap.get('points', 'N/A')}` | **Track**: `{gap.get('track', '')}`",
            f"- **投递到 outbox 的文件名**: `{gap_id}.lean`（多文件包请放 `{gap_id}/` 或 `{gap_id}.tar.gz`）",
            f"- **讨论帖搜索**: {disc.get('search_url', '')}",
            "",
            "## 题目简介 (Brief)",
            "",
            brief_zh or brief_en or "(无简介)",
            "",
            "## 推荐导入 (`gap.imports`)",
            "",
        ]
        if imports:
            for imp in imports:
                lines.append(f"- `{imp}`")
        else:
            lines.append("- （无额外推荐导入，可用 `https://www.goldbach.tech/verified-imports.json` 或 `Main` / `Lib.*`）")

        lines.extend(
            [
                "",
                "## 冻结声明与模板 (`template`)",
                "",
                "```lean",
                template.rstrip(),
                "```",
                "",
                "## 静态守卫提醒",
                "- 严禁 `\"` 双引号、`«»`、`sorry`、`admit`、`axiom`、`native_decide`、紧贴字母数字的 `%`（用 `Nat.mod`）。",
                "- `import` 必须全部顶格写在文件最顶部，正文和注释中不得出现单词 `import`。",
                "- 仅允许 `@[simp]` / `@[local simp]` 以及带 `in` 的 `maxHeartbeats` / `maxRecDepth` / `synthInstance.*`。",
                "- 如需主动切题，在 `Goldbach-Relay/switch_request.txt` 写入 `NEXT` 或目标 `L-goldbach-...` 即可。",
                "",
            ]
        )
        atomic_write_text(self.inbox_md, "\n".join(lines))

    def write_checkpoint(self) -> None:
        st = self.state
        hrs = int(st.get("continuous_heartbeat_sec") or 0) / 3600.0
        lines = [
            "# Goldbach Zero-LLM Relay Checkpoint",
            "",
            f"- **最后更新 (UTC)**: `{utc_now()}`",
            f"- **GitHub 账号**: `{self.gh_user or 'unknown'}`",
            f"- **模型 / Harness**: `{self.args.model}` / `{self.args.harness}` (`{self.args.harness_version}`)",
            f"- **当前活跃题目**: `{st.get('active_gap') or '无'}`",
            f"- **心跳 Lease ID**: `{st.get('lease_id')}`",
            f"- **连续心跳时长**: `{hrs:.2f} h`（预计已触发保底积分: `+{st.get('heartbeat_points_earned_est', 0)}`）",
            f"- **同题竞争状态**: `reported_users={st.get('reported_users', 0)}`, `pending_verifications={st.get('pending_verifications', 0)}`",
        ]
        if st.get("last_error"):
            lines.append(f"- **最近告警**: `{st['last_error']}`")

        lines.extend(["", "## 在飞核验任务 (In-Flight)", ""])
        inflight = st.get("inflight") or {}
        if inflight:
            for gid, meta in inflight.items():
                lines.append(
                    f"- `{gid}` ({meta.get('kind')}) | 文件 `{meta.get('entry_name')}` | "
                    f"状态 `{meta.get('last_state')}` | 提交于 `{meta.get('submitted_at')}`"
                )
        else:
            lines.append("- 暂无")

        lines.extend(["", "## 已通过权威核验 (ACCEPTED)", ""])
        completed = st.get("completed_history") or []
        if completed:
            lines.append("| 时间 (UTC) | Task ID | 积分 | Published SHA |")
            lines.append("| --- | --- | --- | --- |")
            for item in completed[-20:]:
                sha = item.get("published_sha") or ""
                sha_md = (
                    f"[`{sha[:10]}`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/{sha})"
                    if sha
                    else "-"
                )
                lines.append(f"| {item.get('time')} | `{item.get('gap')}` | {item.get('points', '-')} | {sha_md} |")
        else:
            lines.append("- 暂无")

        lines.extend(["", "## 自动切题 / 409 熔断记录", ""])
        switches = st.get("switch_history") or []
        if switches:
            for sw in switches[-15:]:
                lines.append(f"- `{sw['time']}`: `{sw['from']}` -> `{sw['to']}`（原因：`{sw['reason']}`）")
        else:
            lines.append("- 暂无")

        atomic_write_text(self.checkpoint_md, "\n".join(lines) + "\n")

    # -----------------------------------------------------------------------
    # Main Loop
    # -----------------------------------------------------------------------

    def run_once(self) -> None:
        self.maybe_handle_switch_request()

        if not self.state.get("active_gap"):
            self.switch_to_next_task(reason="initial_pick", replace_old=False)

        self.maybe_heartbeat()
        self.maybe_check_catalogue_closure()
        self.scan_outbox()
        self.maybe_poll_inflight()

    def run(self) -> int:
        if not self.cli_script.exists():
            log(f"错误：找不到官方 CLI：{self.cli_script}")
            return 2
        if not (self.work_dir / ".git").exists():
            log(f"错误：--work-dir 不是有效的 goldbach-proofs git 仓库：{self.work_dir}")
            return 2

        ok_auth, user_or_err = self.cli.check_auth()
        if ok_auth:
            self.gh_user = user_or_err
            log(f"GitHub CLI 已登录账号: @{self.gh_user}")
        else:
            log(f"警告：gh 登录检查未通过 ({user_or_err[:160]})；请先运行 `gh auth login --hostname github.com --web` 与 `goldbach_cli.py auth`。")
            if not self.args.dry_run:
                return 3

        self.acquire_lock()
        try:
            log(
                f"启动 Goldbach 零额度守护进程 | relay={self.relay_dir} | work={self.work_dir} | "
                f"heartbeat={self.args.heartbeat_seconds}s | poll={self.args.poll_seconds}s | dry_run={self.args.dry_run}"
            )
            while not _STOP_REQUESTED:
                try:
                    self.run_once()
                except Exception as exc:
                    self.state["last_error"] = str(exc)
                    self.save_state()
                    log(f"循环异常（已捕获并将继续运行）: {exc}")
                if self.args.once:
                    break
                # Sleep in short slices so Ctrl+C exits promptly
                for _ in range(self.args.poll_seconds):
                    if _STOP_REQUESTED:
                        break
                    time.sleep(1)
            return 0
        finally:
            self.status_worker.shutdown(wait=False, cancel_futures=True)
            try:
                self.write_checkpoint()
            finally:
                self.release_lock()
            log("守护进程已安全退出。")


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Zero-LLM local relay daemon for Goldbach Proofs (parallel & conflict-free with ProofMesh)."
    )
    p.add_argument("--relay-dir", required=True, help="Path to Google Drive synced Goldbach-Relay/ folder")
    p.add_argument("--work-dir", required=True, help="Path to local goldbach-proofs git checkout")
    p.add_argument("--cli-dir", required=True, help="Path to official goldbach-proofs-cli repo directory")
    p.add_argument("--problem", default=DEFAULT_PROBLEM, help="Desk problem slug (default: goldbach)")
    p.add_argument("--model", default="gemini-3.1-pro", help="Canonical --model ID for submission metadata")
    p.add_argument("--harness", default="gemini-cli", help="Official --harness value for submission metadata")
    p.add_argument("--harness-version", default="unknown", help="--harness-version metadata")
    p.add_argument(
        "--compile-profile",
        default=DEFAULT_COMPILED_PROFILE,
        choices=["auto", "8j2t", "8j1t", "4j2t", "4j1t", "2j2t", "2j1t", "1j1t"],
        help="CI compile concurrency ceiling (default: auto)",
    )
    p.add_argument("--task-limit", type=int, default=20, help="Limit passed to `tasks --limit` (default: 20)")
    p.add_argument("--poll-seconds", type=int, default=DEFAULT_POLL_SECONDS, help="Outbox/loop poll interval (default: 15)")
    p.add_argument("--heartbeat-seconds", type=int, default=DEFAULT_HEARTBEAT_SECONDS, help="renew-report interval (default: 60)")
    p.add_argument("--catalogue-check-seconds", type=int, default=DEFAULT_CATALOGUE_CHECK_SECONDS, help="catalogue-status check interval (default: 300)")
    p.add_argument("--status-poll-seconds", type=int, default=DEFAULT_STATUS_POLL_SECONDS, help="In-flight status poll interval (default: 30)")
    p.add_argument("--local-lean", action="store_true", help="Run local `lake env lean` check before submitting single .lean files")
    p.add_argument("--lean-timeout", type=int, default=600, help="Timeout in seconds for --local-lean (default: 600)")
    p.add_argument("--allow-parity-barrier", action="store_true", help="Do not auto-exclude parity-barrier frontier tracks")
    p.add_argument("--once", action="store_true", help="Run a single cycle and exit")
    p.add_argument("--dry-run", action="store_true", help="Test selection/inbox/guard without reporting or submitting")
    return p


def main() -> int:
    signal.signal(signal.SIGINT, _handle_signal)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _handle_signal)
    args = build_parser().parse_args()
    daemon = GoldbachRelayDaemon(args)
    return daemon.run()


if __name__ == "__main__":
    raise SystemExit(main())
