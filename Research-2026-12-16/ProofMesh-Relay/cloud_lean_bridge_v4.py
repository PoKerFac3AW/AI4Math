#!/usr/bin/env python3
"""
Cloud Lean Auto-Compile Bridge v4 (cloud_lean_bridge_v4.py)
===========================================================
零手动操作、双目录并行云服务器编译桥接守护脚本（纯 Python 3.10+ 标准库，零第三方依赖）。

v2 关键加固：
1. SSH 错峰建连（默认 --workers 2，每次 SSH 握手间隔 3 秒），彻底避免触发服务器 2222 端口的
   `kex_exchange_identification: Connection reset` (MaxStartups 并发限流)。
2. 瞬态 SSH 断连自动重试（exit 255 / Connection reset / Connection closed 自动退避重试最多 3 次，
   且不把未连上的 255 永久记为已完成）。
3. 首次启动自动跳过 `outbox/` 中超过 30 分钟的历史旧文件（--outbox-max-age 1800），
   只编译新上传的 `outbox/` 文件与全部 `server-queue/` / `server-queue/promote/` 文件，不再把昨天旧题全跑一遍。
4. 结果原子回写至 `<RelayRoot>/server-results/<stem>.result.md` 与 `latest.md`，Gemini 可直接读取。
"""

from __future__ import annotations

import argparse
from concurrent.futures import Future, ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List, Optional, Tuple


BJT = timezone(timedelta(hours=8))
MAX_LOG_CHARS = 160_000
LATEST_LIMIT = 25
STABLE_WAIT_SECONDS = 1.5
SSH_RETRY_BACKOFFS = (5, 12, 25)
SSH_COOLDOWN_SECONDS = 60.0

DEFAULT_RELAYS = [
    r"G:\我的云端硬盘\ProofMesh-Relay",
    r"G:\我的云端硬盘\Goldbach-Relay",
]


def now_bjt_str() -> str:
    return datetime.now(BJT).strftime("%Y-%m-%d %H:%M:%S+08:00")


def now_utc_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(msg: str) -> None:
    print(f"[{now_bjt_str()}] {msg}", flush=True)


def atomic_write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=path.parent,
        delete=False,
        prefix=".tmp_",
        suffix=".md",
    ) as tmp:
        tmp.write(text)
        tmp_path = Path(tmp.name)
    try:
        tmp_path.replace(path)
    finally:
        tmp_path.unlink(missing_ok=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def is_file_stable(path: Path, wait_sec: float = STABLE_WAIT_SECONDS) -> bool:
    try:
        st1 = path.stat()
        if st1.st_size == 0:
            return False
        time.sleep(wait_sec)
        st2 = path.stat()
        return st1.st_size == st2.st_size and st1.st_mtime_ns == st2.st_mtime_ns
    except OSError:
        return False


def is_transient_ssh_error(exit_code: int, stderr: str) -> bool:
    low = stderr.lower()
    if exit_code == 255:
        return True
    markers = (
        "kex_exchange_identification",
        "connection reset",
        "connection closed by",
        "connection timed out",
        "banner exchange",
    )
    return any(m in low for m in markers)


def trim_log(text: str, limit: int = MAX_LOG_CHARS) -> str:
    if len(text) <= limit:
        return text
    head = limit // 2
    tail = limit - head
    return (
        text[:head]
        + f"\n\n... [truncated {len(text) - limit} chars in middle] ...\n\n"
        + text[-tail:]
    )


def extract_error_summary(stdout: str, stderr: str, exit_code: int) -> str:
    if exit_code == 0:
        return "PASS (0 errors)"
    combined = (stdout + "\n" + stderr).splitlines()
    err_lines = [
        line.strip()
        for line in combined
        if "error" in line.lower()
        or "failed" in line.lower()
        or "timeout" in line.lower()
        or "超过" in line
    ]
    if err_lines:
        return " | ".join(err_lines[:3])[:260]
    non_empty = [line.strip() for line in combined if line.strip()]
    if non_empty:
        return " | ".join(non_empty[-2:])[:260]
    return f"FAIL (exit={exit_code})"


def load_state(state_path: Path) -> Dict[str, Any]:
    if not state_path.exists():
        return {"processed": {}, "history": []}
    try:
        data = json.loads(state_path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return {"processed": {}, "history": []}
        data.setdefault("processed", {})
        data.setdefault("history", [])
        # Drop old exit-255 SSH-reset failures so recent files get cleanly retried
        cleaned = {
            k: v
            for k, v in data["processed"].items()
            if not (isinstance(v, dict) and v.get("exit_code") == 255)
        }
        data["processed"] = cleaned
        return data
    except Exception:
        return {"processed": {}, "history": []}


def save_state(state_path: Path, state: Dict[str, Any]) -> None:
    atomic_write(state_path, json.dumps(state, ensure_ascii=False, indent=2) + "\n")


def render_latest_md(relay_name: str, history: List[Dict[str, Any]]) -> str:
    lines = [
        f"# Cloud Lean Server Compile Dashboard — {relay_name}",
        "",
        f"- Updated: `{now_bjt_str()}` (`{now_utc_str()}`)",
        f"- Total recorded runs: `{len(history)}` (showing latest `{min(len(history), LATEST_LIMIT)}`)",
        "",
        "| Time (+08:00) | File | Source | Status | Sec | Promoted | Result File | Summary |",
        "| --- | --- | --- | --- | ---: | --- | --- | --- |",
    ]
    for item in history[:LATEST_LIMIT]:
        summary = item.get("summary", "").replace("|", "\\|").replace("\n", " ")
        lines.append(
            f"| `{item.get('finished_bjt', '')}` "
            f"| `{item.get('filename', '')}` "
            f"| `{item.get('source_bucket', '')}` "
            f"| **{item.get('status', '')}** "
            f"| {item.get('elapsed_sec', 0):.1f} "
            f"| `{item.get('promoted', '-')}` "
            f"| `{item.get('result_file', '')}` "
            f"| {summary} |"
        )
    lines.append("")
    if history:
        latest = history[0]
        lines.extend(
            [
                "## Latest Run Snapshot",
                "",
                f"- File: `{latest.get('filename', '')}` (`{latest.get('rel_path', '')}`)",
                f"- Status: **{latest.get('status', '')}** (exit `{latest.get('exit_code', '')}`, `{latest.get('elapsed_sec', 0):.1f}s`)",
                f"- SHA-256: `{latest.get('sha256', '')[:16]}`",
                f"- Detailed log: `server-results/{latest.get('result_file', '')}`",
                "",
            ]
        )
    return "\n".join(lines) + "\n"


def render_result_md(
    relay_name: str,
    rel_path: str,
    filename: str,
    source_bucket: str,
    digest: str,
    started_bjt: str,
    finished_bjt: str,
    elapsed_sec: float,
    exit_code: int,
    attempts: int,
    promoted_name: Optional[str],
    stdout: str,
    stderr: str,
) -> str:
    status = "PASS" if exit_code == 0 else "FAIL"
    lines = [
        f"# Cloud Lean Compile Result: `{filename}`",
        "",
        f"- Relay: `{relay_name}`",
        f"- Relative Path: `{rel_path}`",
        f"- Source Bucket: `{source_bucket}`",
        f"- Status: **{status}** (exit code `{exit_code}`, attempts `{attempts}`)",
        f"- Elapsed: `{elapsed_sec:.2f}s`",
        f"- Started: `{started_bjt}`",
        f"- Finished: `{finished_bjt}`",
        f"- SHA-256: `{digest}`",
        f"- Auto-Promoted to outbox: `{promoted_name or 'no'}`",
        "",
        "## STDOUT",
        "",
        "```text",
        trim_log(stdout).rstrip() if stdout.strip() else "(empty)",
        "```",
        "",
        "## STDERR",
        "",
        "```text",
        trim_log(stderr).rstrip() if stderr.strip() else "(empty)",
        "```",
        "",
    ]
    return "\n".join(lines)


class CloudLeanBridge:
    def __init__(
        self,
        relays: List[Path],
        runner_script: Path,
        python_exe: str,
        workers: int,
        poll_sec: float,
        stagger_sec: float,
        timeout_sec: int,
        outbox_max_age_sec: int,
        watch_outbox: bool,
    ) -> None:
        self.relays = relays
        self.runner_script = runner_script
        self.python_exe = python_exe
        self.workers = workers
        self.poll_sec = poll_sec
        self.stagger_sec = stagger_sec
        self.timeout_sec = timeout_sec
        self.outbox_max_age_sec = outbox_max_age_sec
        self.watch_outbox = watch_outbox
        self.stop_event = threading.Event()
        self.lock = threading.Lock()
        self.ssh_launch_lock = threading.Lock()
        self.last_ssh_launch = 0.0
        self._procs_lock = threading.Lock()
        self._active_procs: set = set()
        self.states: Dict[Path, Dict[str, Any]] = {}
        self.inflight: Dict[Tuple[Path, str], str] = {}
        self.cooldown_until: Dict[Tuple[Path, str], float] = {}

        for relay in self.relays:
            self._ensure_dirs(relay)
            self.states[relay] = load_state(relay / ".cloud_lean_bridge_state.json")
            self._seed_historical_outbox(relay)

    def _ensure_dirs(self, relay: Path) -> None:
        (relay / "server-queue").mkdir(parents=True, exist_ok=True)
        (relay / "server-queue" / "promote").mkdir(parents=True, exist_ok=True)
        (relay / "server-results").mkdir(parents=True, exist_ok=True)
        (relay / "outbox").mkdir(parents=True, exist_ok=True)

    def _seed_historical_outbox(self, relay: Path) -> None:
        """Mark old historical files in outbox/ (> outbox_max_age_sec) as skipped so startup doesn't flood SSH."""
        if not self.watch_outbox or self.outbox_max_age_sec <= 0:
            return
        o_dir = relay / "outbox"
        if not o_dir.exists():
            return
        now_ts = time.time()
        skipped = 0
        state = self.states[relay]
        for p in sorted(o_dir.glob("*.lean")):
            if not p.is_file() or p.name.startswith("."):
                continue
            rel_path = p.relative_to(relay).as_posix()
            if rel_path in state["processed"]:
                continue
            try:
                age = now_ts - p.stat().st_mtime
                if age > self.outbox_max_age_sec:
                    digest = sha256_file(p)
                    state["processed"][rel_path] = {
                        "sha256": digest,
                        "status": "SKIPPED_HISTORICAL",
                        "exit_code": 0,
                        "finished_bjt": now_bjt_str(),
                        "promoted": None,
                    }
                    skipped += 1
            except OSError:
                continue
        if skipped:
            save_state(relay / ".cloud_lean_bridge_state.json", state)
            log(
                f"[{relay.name}] Skipped {skipped} historical outbox .lean file(s) older than {self.outbox_max_age_sec}s"
            )

    def _collect_candidates(self, relay: Path) -> List[Tuple[Path, str, bool]]:
        results: List[Tuple[Path, str, bool]] = []
        q_dir = relay / "server-queue"
        p_dir = q_dir / "promote"
        o_dir = relay / "outbox"

        if q_dir.exists():
            for p in sorted(q_dir.glob("*.lean"), key=lambda x: x.stat().st_mtime, reverse=True):
                if p.is_file() and not p.name.startswith("."):
                    auto_promote = p.name.endswith(".promote.lean")
                    results.append((p, "server-queue", auto_promote))

        if p_dir.exists():
            for p in sorted(p_dir.glob("*.lean"), key=lambda x: x.stat().st_mtime, reverse=True):
                if p.is_file() and not p.name.startswith("."):
                    results.append((p, "server-queue/promote", True))

        if self.watch_outbox and o_dir.exists():
            for p in sorted(o_dir.glob("*.lean"), key=lambda x: x.stat().st_mtime, reverse=True):
                if p.is_file() and not p.name.startswith("."):
                    results.append((p, "outbox", False))

        return results

    def _promote_file(self, relay: Path, src_path: Path) -> str:
        name = src_path.name
        if name.endswith(".promote.lean"):
            target_name = name[: -len(".promote.lean")] + ".lean"
        else:
            target_name = name
        dst = relay / "outbox" / target_name
        dst.parent.mkdir(parents=True, exist_ok=True)
        tmp_dst = dst.parent / f".tmp_{target_name}"
        shutil.copy2(src_path, tmp_dst)
        tmp_dst.replace(dst)
        return target_name

    def _pace_ssh_launch(self) -> None:
        with self.ssh_launch_lock:
            now = time.monotonic()
            wait = self.stagger_sec - (now - self.last_ssh_launch)
            if wait > 0:
                time.sleep(wait)
            self.last_ssh_launch = time.monotonic()

    def kill_active_procs(self) -> None:
        with self._procs_lock:
            procs = list(self._active_procs)
        for p in procs:
            try:
                p.kill()
            except Exception:
                pass

    def _invoke_runner(self, file_path: Path) -> Tuple[int, str, str]:
        self._pace_ssh_launch()
        if self.stop_event.is_set():
            return 130, "", "[cloud_lean_bridge] Aborted by user"
        env = os.environ.copy()
        env["PYTHONUTF8"] = "1"
        env["PYTHONIOENCODING"] = "utf-8"
        proc = None
        try:
            proc = subprocess.Popen(
                [self.python_exe, str(self.runner_script), str(file_path)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=env,
            )
            with self._procs_lock:
                self._active_procs.add(proc)
            stdout, stderr = proc.communicate(timeout=self.timeout_sec)
            return proc.returncode, stdout or "", stderr or ""
        except subprocess.TimeoutExpired:
            if proc is not None:
                try:
                    proc.kill()
                except Exception:
                    pass
                stdout, stderr = proc.communicate()
            else:
                stdout, stderr = "", ""
            return 124, stdout or "", (stderr or "") + f"\n[cloud_lean_bridge] Timed out after {self.timeout_sec}s"
        except Exception as exc:
            return 125, "", f"[cloud_lean_bridge] Runner invocation failed: {exc!r}"
        finally:
            if proc is not None:
                with self._procs_lock:
                    self._active_procs.discard(proc)

    def _run_job(
        self,
        relay: Path,
        file_path: Path,
        rel_path: str,
        source_bucket: str,
        auto_promote: bool,
        digest: str,
    ) -> None:
        started_bjt = now_bjt_str()
        t0 = time.monotonic()
        log(f"[{relay.name}] START {rel_path} (sha={digest[:10]}, promote={auto_promote})")

        attempts = 0
        exit_code = 255
        stdout = ""
        stderr = ""

        for attempt_idx in range(len(SSH_RETRY_BACKOFFS) + 1):
            attempts = attempt_idx + 1
            exit_code, stdout, stderr = self._invoke_runner(file_path)
            if exit_code == 0 or not is_transient_ssh_error(exit_code, stderr):
                break
            if attempt_idx < len(SSH_RETRY_BACKOFFS) and not self.stop_event.is_set():
                wait_s = SSH_RETRY_BACKOFFS[attempt_idx]
                log(
                    f"[{relay.name}] SSH transient reset on {rel_path} (attempt {attempts}), retrying in {wait_s}s..."
                )
                self.stop_event.wait(wait_s)

        elapsed = time.monotonic() - t0
        finished_bjt = now_bjt_str()
        status = "PASS" if exit_code == 0 else "FAIL"

        promoted_name: Optional[str] = None
        if exit_code == 0 and auto_promote:
            try:
                promoted_name = self._promote_file(relay, file_path)
                log(f"[{relay.name}] PROMOTED {rel_path} -> outbox/{promoted_name}")
            except Exception as exc:
                stderr += f"\n[cloud_lean_bridge] Auto-promote failed: {exc!r}"

        result_filename = f"{file_path.stem}.result.md"
        result_path = relay / "server-results" / result_filename
        result_md = render_result_md(
            relay_name=relay.name,
            rel_path=rel_path,
            filename=file_path.name,
            source_bucket=source_bucket,
            digest=digest,
            started_bjt=started_bjt,
            finished_bjt=finished_bjt,
            elapsed_sec=elapsed,
            exit_code=exit_code,
            attempts=attempts,
            promoted_name=promoted_name,
            stdout=stdout,
            stderr=stderr,
        )
        atomic_write(result_path, result_md)

        record = {
            "filename": file_path.name,
            "rel_path": rel_path,
            "source_bucket": source_bucket,
            "sha256": digest,
            "status": status,
            "exit_code": exit_code,
            "elapsed_sec": round(elapsed, 2),
            "started_bjt": started_bjt,
            "finished_bjt": finished_bjt,
            "promoted": promoted_name or "-",
            "result_file": result_filename,
            "summary": extract_error_summary(stdout, stderr, exit_code),
        }

        with self.lock:
            state = self.states[relay]
            if is_transient_ssh_error(exit_code, stderr):
                self.cooldown_until[(relay, rel_path)] = time.monotonic() + SSH_COOLDOWN_SECONDS
                log(f"[{relay.name}] Transient SSH error on {rel_path}; will auto-retry in {int(SSH_COOLDOWN_SECONDS)}s")
            else:
                self.cooldown_until.pop((relay, rel_path), None)
                state["processed"][rel_path] = {
                    "sha256": digest,
                    "status": status,
                    "exit_code": exit_code,
                    "finished_bjt": finished_bjt,
                    "promoted": promoted_name,
                }
            if promoted_name:
                state["processed"][f"outbox/{promoted_name}"] = {
                    "sha256": digest,
                    "status": status,
                    "exit_code": exit_code,
                    "finished_bjt": finished_bjt,
                    "promoted": "from-queue",
                }
            history: List[Dict[str, Any]] = state.get("history", [])
            history.insert(0, record)
            state["history"] = history[:200]
            save_state(relay / ".cloud_lean_bridge_state.json", state)
            atomic_write(
                relay / "server-results" / "latest.md",
                render_latest_md(relay.name, state["history"]),
            )
            self.inflight.pop((relay, rel_path), None)

        log(
            f"[{relay.name}] DONE {rel_path} -> {status} "
            f"(exit={exit_code}, attempts={attempts}, {elapsed:.1f}s) -> server-results/{result_filename}"
        )

    def run_forever(self, once: bool = False) -> None:
        log(
            f"Cloud Lean Bridge v3 started | runner={self.runner_script} | "
            f"workers={self.workers} | stagger={self.stagger_sec}s | poll={self.poll_sec}s | "
            f"outbox_max_age={self.outbox_max_age_sec}s"
        )
        for relay in self.relays:
            log(f"Watching relay: {relay}")

        futures: List[Future[Any]] = []
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            while not self.stop_event.is_set():
                for relay in self.relays:
                    if not relay.exists():
                        continue
                    self._ensure_dirs(relay)
                    candidates = self._collect_candidates(relay)
                    for file_path, source_bucket, auto_promote in candidates:
                        rel_path = file_path.relative_to(relay).as_posix()
                        key = (relay, rel_path)
                        with self.lock:
                            if key in self.inflight:
                                continue
                            if time.monotonic() < self.cooldown_until.get(key, 0.0):
                                continue
                            prev = self.states[relay]["processed"].get(rel_path)

                        try:
                            digest = sha256_file(file_path)
                        except OSError:
                            continue

                        if prev and prev.get("sha256") == digest:
                            continue

                        if not is_file_stable(file_path):
                            continue

                        try:
                            digest2 = sha256_file(file_path)
                        except OSError:
                            continue
                        if digest2 != digest:
                            continue

                        with self.lock:
                            if key in self.inflight:
                                continue
                            self.inflight[key] = digest

                        fut = pool.submit(
                            self._run_job,
                            relay,
                            file_path,
                            rel_path,
                            source_bucket,
                            auto_promote,
                            digest,
                        )
                        futures.append(fut)

                futures = [f for f in futures if not f.done()]
                if once:
                    for f in futures:
                        f.result()
                    break

                self.stop_event.wait(self.poll_sec)

        log("Cloud Lean Bridge v3 stopped.")


def parse_args() -> argparse.Namespace:
    default_runner = Path.home() / ".ssh" / "goldbach_lean.py"
    parser = argparse.ArgumentParser(
        description="Auto-watch ProofMesh-Relay & Goldbach-Relay and compile .lean files on cloud server via goldbach_lean.py (v2 with SSH pacing & retry)"
    )
    parser.add_argument(
        "--relay",
        action="append",
        dest="relays",
        help="Relay directory to watch (can specify multiple times).",
    )
    parser.add_argument(
        "--runner",
        default=str(default_runner),
        help=f"Path to goldbach_lean.py (default: {default_runner})",
    )
    parser.add_argument(
        "--python",
        default=sys.executable,
        help="Python executable to run goldbach_lean.py",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=1,
        help="Max parallel cloud server compilations (default: 1 to avoid SSH Connection reset)",
    )
    parser.add_argument(
        "--stagger",
        type=float,
        default=2.0,
        help="Minimum seconds between consecutive SSH connection starts (default: 2.0)",
    )
    parser.add_argument(
        "--poll",
        type=float,
        default=3.0,
        help="Directory poll interval in seconds (default: 3.0)",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=900,
        help="Per-file compile timeout in seconds (default: 900)",
    )
    parser.add_argument(
        "--outbox-max-age",
        type=int,
        default=1800,
        help="On startup, skip historical outbox/ .lean files older than N seconds (default: 1800 = 30 min; 0 disables skipping)",
    )
    parser.add_argument(
        "--no-watch-outbox",
        action="store_true",
        help="Only watch server-queue/ and server-queue/promote/, skip outbox/",
    )
    parser.add_argument(
        "--once",
        action="store_true",
        help="Scan once, compile any pending files, and exit",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    runner_script = Path(args.runner).expanduser()
    if not runner_script.exists():
        log(f"ERROR: runner script not found: {runner_script}")
        return 1

    relay_paths = [Path(r) for r in (args.relays or DEFAULT_RELAYS)]
    bridge = CloudLeanBridge(
        relays=relay_paths,
        runner_script=runner_script,
        python_exe=args.python,
        workers=max(1, args.workers),
        poll_sec=max(1.0, args.poll),
        stagger_sec=max(0.5, args.stagger),
        timeout_sec=max(30, args.timeout),
        outbox_max_age_sec=max(0, args.outbox_max_age),
        watch_outbox=not args.no_watch_outbox,
    )

    def _handle_sig(_signum: int, _frame: Any) -> None:
        log("Ctrl+C received — stopping immediately and terminating active SSH jobs...")
        bridge.stop_event.set()
        bridge.kill_active_procs()
        os._exit(130)

    signal.signal(signal.SIGINT, _handle_sig)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _handle_sig)

    bridge.run_forever(once=args.once)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
