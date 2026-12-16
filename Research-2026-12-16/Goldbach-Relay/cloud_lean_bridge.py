#!/usr/bin/env python3
"""
Cloud Lean Auto-Compile Bridge (cloud_lean_bridge.py)
=====================================================
零手动操作、双目录并行云服务器编译桥接守护脚本（纯 Python 3.10+ 标准库，零第三方依赖）。

核心功能：
1. 同时监听两个 Google Drive 同步目录：
   - G:\\My Drive\\ProofMesh-Relay
   - G:\\My Drive\\Goldbach-Relay
2. 自动扫描以下目录中的新建或更新的 `.lean` 文件（基于 SHA-256 变更检测 + 写完稳定防半包）：
   - `<RelayRoot>/server-queue/*.lean`          -> 仅上传云服务器编译并返回完整日志
   - `<RelayRoot>/server-queue/promote/*.lean`  -> 上传云服务器编译；若通过（exit 0），自动复制到 `<RelayRoot>/outbox/` 触发既有守护脚本提交
   - `<RelayRoot>/outbox/*.lean`                -> （默认开启，可用 `--no-watch-outbox` 关闭）同步上传云服务器快速编译并把结果回传给 Gemini
   - 文件名以 `.promote.lean` 结尾放在 `server-queue/` 根目录时，同样在编译通过后自动去掉 `.promote` 并复制到 `outbox/`。
3. 并发调用本机已配置好的 SSH 上传编译脚本 `C:\\Users\\56488\\.ssh\\goldbach_lean.py`（私钥始终留在本机），
   支持多候选证明与区间拆块同时并行编译（默认 4 并发，可用 `--workers` 调整）。
4. 自动将每次编译结果原子写入 Google Drive，Gemini 可直接读取：
   - `<RelayRoot>/server-results/<stem>.result.md`  -> 单个文件的完整编译报告（状态、耗时、退出码、完整 stdout/stderr）
   - `<RelayRoot>/server-results/latest.md`         -> 最近 25 次编译任务总览表 + 最新报错摘要（Gemini 读这一个文件即可掌握全部结果）

Windows PowerShell 一键启动：
    python "G:\\My Drive\\ProofMesh-Relay\\cloud_lean_bridge.py"

可选参数示例：
    python "G:\\My Drive\\ProofMesh-Relay\\cloud_lean_bridge.py" --workers 4 --poll 3 --timeout 900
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

DEFAULT_RELAYS = [
    r"G:\My Drive\ProofMesh-Relay",
    r"G:\My Drive\Goldbach-Relay",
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
        if "error" in line.lower() or "failed" in line.lower() or "timeout" in line.lower()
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
        f"- Status: **{status}** (exit code `{exit_code}`)",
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
        timeout_sec: int,
        watch_outbox: bool,
    ) -> None:
        self.relays = relays
        self.runner_script = runner_script
        self.python_exe = python_exe
        self.workers = workers
        self.poll_sec = poll_sec
        self.timeout_sec = timeout_sec
        self.watch_outbox = watch_outbox
        self.stop_event = threading.Event()
        self.lock = threading.Lock()
        self.states: Dict[Path, Dict[str, Any]] = {}
        self.inflight: Dict[Tuple[Path, str], str] = {}

        for relay in self.relays:
            self._ensure_dirs(relay)
            self.states[relay] = load_state(relay / ".cloud_lean_bridge_state.json")

    def _ensure_dirs(self, relay: Path) -> None:
        (relay / "server-queue").mkdir(parents=True, exist_ok=True)
        (relay / "server-queue" / "promote").mkdir(parents=True, exist_ok=True)
        (relay / "server-results").mkdir(parents=True, exist_ok=True)
        (relay / "outbox").mkdir(parents=True, exist_ok=True)

    def _collect_candidates(self, relay: Path) -> List[Tuple[Path, str, bool]]:
        """Returns list of (file_path, source_bucket, auto_promote)."""
        results: List[Tuple[Path, str, bool]] = []
        q_dir = relay / "server-queue"
        p_dir = q_dir / "promote"
        o_dir = relay / "outbox"

        if q_dir.exists():
            for p in sorted(q_dir.glob("*.lean")):
                if p.is_file() and not p.name.startswith("."):
                    auto_promote = p.name.endswith(".promote.lean")
                    results.append((p, "server-queue", auto_promote))

        if p_dir.exists():
            for p in sorted(p_dir.glob("*.lean")):
                if p.is_file() and not p.name.startswith("."):
                    results.append((p, "server-queue/promote", True))

        if self.watch_outbox and o_dir.exists():
            for p in sorted(o_dir.glob("*.lean")):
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

        env = os.environ.copy()
        env["PYTHONUTF8"] = "1"
        env["PYTHONIOENCODING"] = "utf-8"

        try:
            proc = subprocess.run(
                [self.python_exe, str(self.runner_script), str(file_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=self.timeout_sec,
                env=env,
            )
            exit_code = proc.returncode
            stdout = proc.stdout or ""
            stderr = proc.stderr or ""
        except subprocess.TimeoutExpired as exc:
            exit_code = 124
            stdout = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
            stderr = (
                ((exc.stderr or "") if isinstance(exc.stderr, str) else "")
                + f"\n[cloud_lean_bridge] Timed out after {self.timeout_sec}s"
            )
        except Exception as exc:
            exit_code = 125
            stdout = ""
            stderr = f"[cloud_lean_bridge] Runner invocation failed: {exc!r}"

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
            state["processed"][rel_path] = {
                "sha256": digest,
                "status": status,
                "exit_code": exit_code,
                "finished_bjt": finished_bjt,
                "promoted": promoted_name,
            }
            if promoted_name:
                # Prevent duplicate recompile when outbox copy appears with identical sha256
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
            f"(exit={exit_code}, {elapsed:.1f}s) -> server-results/{result_filename}"
        )

    def run_forever(self, once: bool = False) -> None:
        log(
            f"Cloud Lean Bridge started | runner={self.runner_script} | "
            f"workers={self.workers} | poll={self.poll_sec}s | watch_outbox={self.watch_outbox}"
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

        log("Cloud Lean Bridge stopped.")


def parse_args() -> argparse.Namespace:
    default_runner = Path.home() / ".ssh" / "goldbach_lean.py"
    parser = argparse.ArgumentParser(
        description="Auto-watch ProofMesh-Relay & Goldbach-Relay and compile .lean files on cloud server via goldbach_lean.py"
    )
    parser.add_argument(
        "--relay",
        action="append",
        dest="relays",
        help="Relay directory to watch (can specify multiple times). Defaults to ProofMesh-Relay and Goldbach-Relay.",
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
        default=4,
        help="Max parallel cloud server compilations (default: 4)",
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
        timeout_sec=max(30, args.timeout),
        watch_outbox=not args.no_watch_outbox,
    )

    def _handle_sig(_signum: int, _frame: Any) -> None:
        log("Shutdown signal received, waiting for active compile jobs...")
        bridge.stop_event.set()

    signal.signal(signal.SIGINT, _handle_sig)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _handle_sig)

    bridge.run_forever(once=args.once)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
