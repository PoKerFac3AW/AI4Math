#!/usr/bin/env python3
r"""
Local Lean 4 Auto-Compile Bridge (ProofMesh-Relay & Goldbach-Relay)
===================================================================
100% 本地编译（不经过任何云服务器/SSH），与 proofmesh_relay_daemon.py 无缝配合：
1. 自动监听 ProofMesh-Relay 与 Goldbach-Relay 的 `server-queue/`、`server-queue/promote/` 及新写入的 `outbox/`。
2. 优先编译体积小的文件（胶水/快拆切片先出结果），使用本机
   `lake env lean -DautoImplicit=false -DwarningAsError=true --trust=0`
   严格核验；若包含 `theorem goal` 则自动核查传递公理仅限 `{propext, Classical.choice, Quot.sound}`。
3. 编译 PASS 后自动将 `server-queue/` 文件提升（复制）到 `outbox/`（默认开启，可用 --no-auto-promote 关闭），
   交由本机守护进程自动提交 ProofMesh，同时把结果写回 `server-results/latest.md` 供云端 Gemini 自动读取。
4. Ctrl+C 秒停：立即终止当前 `lake`/`lean` 子进程树并退出。

Windows PowerShell 启动命令：
    python "G:\My Drive\ProofMesh-Relay\local_lean_bridge.py"
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DEFAULT_LEAN_PROJECT = Path(
    os.environ.get("PROOFMESH_LEAN_PROJECT", r"C:\Users\56488\Documents\ChatGPT\AI4Math")
)

DEFAULT_RELAY_CANDIDATES = [
    r"G:\My Drive\ProofMesh-Relay",
    r"G:\我的云端硬盘\ProofMesh-Relay",
    r"G:\My Drive\Goldbach-Relay",
    r"G:\我的云端硬盘\Goldbach-Relay",
]

STATE_FILENAME = ".local_lean_bridge_state.json"


def now_iso() -> str:
    return datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S%z")


def now_utc() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(msg: str) -> None:
    print(f"[{datetime.now().strftime('%H:%M:%S')}] {msg}", flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_json(path: Path, default: Any) -> Any:
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    tmp.replace(path)


def atomic_bytes(path: Path, payload: bytes) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        stream.write(payload)
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def discover_relays(explicit: List[str]) -> List[Path]:
    found: List[Path] = []
    seen = set()
    candidates = explicit if explicit else DEFAULT_RELAY_CANDIDATES
    for raw in candidates:
        p = Path(raw)
        if p.exists() and p.is_dir():
            key = str(p.resolve()).lower()
            if key not in seen:
                seen.add(key)
                found.append(p)
    return found


def clean_summary(output: str, ok: bool) -> str:
    if ok:
        return "PASS (0 errors, standard axioms)"
    lines = [ln.strip() for ln in output.splitlines() if ln.strip()]
    err_lines = [ln for ln in lines if "error:" in ln or "Error" in ln or "axiom" in ln.lower() or "timeout" in ln.lower()]
    picked = err_lines[:3] if err_lines else lines[-3:]
    text = " | ".join(picked)
    text = text.replace("|", "\\|").replace("\r", "")
    return text[:240] if text else "FAIL (no output)"


def extract_goal_fqn(lean_text: str) -> Optional[str]:
    if not re.search(r"\btheorem\s+goal\b", lean_text):
        return None
    ns_matches = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", lean_text, flags=re.M)
    for ns in reversed(ns_matches):
        if ns.startswith("ProofMesh."):
            return f"{ns}.goal"
    return "goal"


def parse_axioms(output: str) -> Optional[set]:
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", output)
    if not m:
        if "does not depend on any axioms" in output:
            return set()
        return None
    raw = m.group(1).strip()
    if not raw:
        return set()
    return {tok.strip() for tok in raw.split(",") if tok.strip()}


class LocalLeanBridge:
    def __init__(
        self,
        relays: List[Path],
        lean_project: Path,
        workers: int,
        timeout_sec: int,
        outbox_max_age_sec: int,
        watch_outbox: bool,
        lake: str,
        lake_project: Path,
        auto_promote: bool,
    ) -> None:
        self.relays = relays
        self.lean_project = lean_project
        self.lake = lake
        self.lake_project = lake_project
        self.workers = max(1, workers)
        self.timeout_sec = timeout_sec
        self.outbox_max_age_sec = outbox_max_age_sec
        self.watch_outbox = watch_outbox
        self.auto_promote = auto_promote
        self.stop_event = threading.Event()
        self._lock = threading.Lock()
        self._inflight: set[Tuple[str, str]] = set()
        self._active_procs: set[subprocess.Popen] = set()
        self._states: Dict[Path, Dict[str, Any]] = {}
        for r in relays:
            self._ensure_dirs(r)
            self._states[r] = load_json(
                r / "server-results" / STATE_FILENAME,
                {"processed": {}, "history": []},
            )
            self._seed_historical_outbox(r)

    def _ensure_dirs(self, relay: Path) -> None:
        (relay / "server-queue").mkdir(parents=True, exist_ok=True)
        (relay / "server-queue" / "promote").mkdir(parents=True, exist_ok=True)
        (relay / "server-results").mkdir(parents=True, exist_ok=True)
        (relay / "outbox").mkdir(parents=True, exist_ok=True)

    def _seed_historical_outbox(self, relay: Path) -> None:
        if not self.watch_outbox or self.outbox_max_age_sec <= 0:
            return
        o_dir = relay / "outbox"
        if not o_dir.exists():
            return
        now = time.time()
        state = self._states[relay]
        processed = state.setdefault("processed", {})
        skipped = 0
        for p in sorted(o_dir.glob("*.lean")):
            rel_key = f"outbox/{p.name}"
            if rel_key in processed:
                continue
            try:
                st = p.stat()
                if now - st.st_mtime > self.outbox_max_age_sec:
                    processed[rel_key] = {
                        "sha256": sha256_file(p),
                        "status": "SKIP_OLD",
                        "updated_at": now_iso(),
                    }
                    skipped += 1
            except OSError:
                continue
        if skipped:
            save_json(relay / "server-results" / STATE_FILENAME, state)
            log(f"[{relay.name}] 已跳过 {skipped} 个历史 outbox 旧文件（>{self.outbox_max_age_sec}s）")

    def kill_all_active(self) -> None:
        procs = list(self._active_procs)
        for proc in procs:
            try:
                if os.name == "nt":
                    subprocess.run(
                        ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=3,
                    )
                else:
                    proc.kill()
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass

    def _run_cmd(self, cmd: List[str], timeout: int) -> Tuple[int, str]:
        if self.stop_event.is_set():
            return 130, "Interrupted"
        proc = subprocess.Popen(
            cmd,
            cwd=str(self.lean_project),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        with self._lock:
            self._active_procs.add(proc)
        try:
            out, _ = proc.communicate(timeout=timeout)
            return proc.returncode, out or ""
        except subprocess.TimeoutExpired:
            try:
                if os.name == "nt":
                    subprocess.run(
                        ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=3,
                    )
                else:
                    proc.kill()
            except Exception:
                proc.kill()
            out, _ = proc.communicate()
            return 124, (out or "") + f"\n[TIMEOUT after {timeout}s]"
        finally:
            with self._lock:
                self._active_procs.discard(proc)

    def _scan_relay(self, relay: Path) -> List[Tuple[Path, str, bool]]:
        items: List[Tuple[Path, str, bool]] = []
        q_dir = relay / "server-queue"
        p_dir = q_dir / "promote"
        o_dir = relay / "outbox"
        if q_dir.exists():
            for p in q_dir.glob("*.lean"):
                if p.is_file():
                    promote = self.auto_promote or p.name.endswith(".promote.lean")
                    items.append((p, "server-queue", promote))
        if p_dir.exists():
            for p in p_dir.glob("*.lean"):
                if p.is_file():
                    items.append((p, "server-queue/promote", True))
        if self.watch_outbox and o_dir.exists():
            for p in o_dir.glob("*.lean"):
                if p.is_file() and (not self.outbox_max_age_sec or time.time() - p.stat().st_mtime <= self.outbox_max_age_sec):
                    items.append((p, "outbox", False))
        # Sort smallest files first so glue/fast slices finish immediately
        items.sort(key=lambda it: (it[0].stat().st_size if it[0].exists() else 10**12, it[0].name))
        return items

    def _write_result_files(
        self,
        relay: Path,
        src_path: Path,
        source_bucket: str,
        sha: str,
        ok: bool,
        rc: int,
        elapsed: float,
        output: str,
        promoted_name: Optional[str],
    ) -> None:
        res_dir = relay / "server-results"
        res_dir.mkdir(parents=True, exist_ok=True)
        stem = src_path.stem
        res_file = res_dir / f"{stem}.result.md"
        status_str = "PASS" if ok else "FAIL"
        ts = now_iso()
        body = "\n".join(
            [
                f"# Local Lean Compile Result — `{src_path.name}`",
                "",
                f"- Relay: `{relay.name}`",
                f"- Source: `{source_bucket}/{src_path.name}`",
                f"- Status: **{status_str}** (exit `{rc}`, `{elapsed:.1f}s`)",
                f"- SHA-256: `{sha[:16]}`",
                f"- Completed: `{ts}`",
                f"- Auto-Promoted to outbox: `{promoted_name or 'no'}`",
                "",
                "## Output",
                "```text",
                output.strip()[-12000:] if output.strip() else "(empty)",
                "```",
                "",
            ]
        )
        atomic_bytes(res_file, body.encode("utf-8"))

        with self._lock:
            state = self._states[relay]
            rel_key = f"{source_bucket}/{src_path.name}"
            state["processed"][rel_key] = {
                "sha256": sha,
                "status": status_str,
                "exit_code": rc,
                "elapsed_sec": round(elapsed, 1),
                "promoted": promoted_name or "",
                "updated_at": ts,
            }
            if promoted_name:
                state["processed"][f"outbox/{promoted_name}"] = {
                    "sha256": sha,
                    "status": "PASS",
                    "exit_code": 0,
                    "elapsed_sec": round(elapsed, 1),
                    "promoted": promoted_name,
                    "updated_at": ts,
                }
            hist = state.setdefault("history", [])
            hist.insert(
                0,
                {
                    "time": ts,
                    "file": src_path.name,
                    "source": source_bucket,
                    "status": status_str,
                    "sec": round(elapsed, 1),
                    "promoted": promoted_name or "-",
                    "result_file": res_file.name,
                    "summary": clean_summary(output, ok),
                },
            )
            del hist[200:]
            save_json(res_dir / STATE_FILENAME, state)
            self._write_dashboard(relay, state, src_path.name, source_bucket, status_str, rc, elapsed, sha, res_file.name)

    def _write_dashboard(
        self,
        relay: Path,
        state: Dict[str, Any],
        latest_file: str,
        latest_source: str,
        latest_status: str,
        latest_rc: int,
        latest_sec: float,
        latest_sha: str,
        latest_res: str,
    ) -> None:
        hist = state.get("history", [])
        lines = [
            f"# Local Lean Compile Dashboard — {relay.name}",
            "",
            f"- Mode: **LOCAL** (`{self.lean_project}`)",
            f"- Updated: `{now_iso()}` (`{now_utc()}`)",
            f"- Total recorded runs: `{len(hist)}` (showing latest `{min(25, len(hist))}`)",
            "",
            "| Time | File | Source | Status | Sec | Promoted | Result File | Summary |",
            "| --- | --- | --- | --- | ---: | --- | --- | --- |",
        ]
        for row in hist[:25]:
            st_md = f"**{row['status']}**"
            lines.append(
                f"| `{row['time']}` | `{row['file']}` | `{row['source']}` | {st_md} | {row['sec']:.1f} | `{row['promoted']}` | `{row['result_file']}` | {row['summary']} |"
            )
        lines.extend(
            [
                "",
                "## Latest Run Snapshot",
                "",
                f"- File: `{latest_file}` (`{latest_source}/{latest_file}`)",
                f"- Status: **{latest_status}** (exit `{latest_rc}`, `{latest_sec:.1f}s`)",
                f"- SHA-256: `{latest_sha[:16]}`",
                f"- Detailed log: `server-results/{latest_res}`",
                "",
            ]
        )
        atomic_bytes(relay / "server-results" / "latest.md", "\n".join(lines).encode("utf-8"))

    def _compile_one(self, relay: Path, src_path: Path, source_bucket: str, auto_promote: bool, sha: str) -> None:
        key = (str(relay), f"{source_bucket}/{src_path.name}")
        t0 = time.time()
        try:
            log(f"[{relay.name}] START LOCAL {source_bucket}/{src_path.name} ({src_path.stat().st_size // 1024} KB)")
            payload = src_path.read_bytes()
            if hashlib.sha256(payload).hexdigest() != sha:
                return
            text = payload.decode("utf-8-sig")
            denied = re.search(r"(?m)^\s*#(?:eval!?|reduce|run)\b|\b(?:run_cmd|run_meta|run_tac|unsafe|extern|implemented_by|builtin_initialize|initialize)\b", text)
            if denied:
                self._write_result_files(relay, src_path, source_bucket, sha, False, 5, 0,
                                         f"Unsupported executable Lean command: {denied.group().strip()}", None)
                return
            goal = extract_goal_fqn(text)
            with tempfile.TemporaryDirectory(prefix="lean-bridge-") as directory:
                snapshot = Path(directory) / src_path.name
                audit = f"\n#print axioms {goal}\n" if goal else ""
                snapshot.write_text(text + audit, encoding="utf-8")
                cmd = [self.lake, "--dir", str(self.lake_project), "env", "lean",
                       "-j1", "-M8192", "-T400000", "-DautoImplicit=false",
                       "-DwarningAsError=true", "--trust=0", str(snapshot)]
                rc, out = self._run_cmd(cmd, self.timeout_sec)
            if self.stop_event.is_set() or not src_path.exists() or sha256_file(src_path) != sha:
                return
            if goal and rc == 0:
                axioms = parse_axioms(out)
                if axioms is None or not axioms <= ALLOWED_AXIOMS:
                    rc = 3
                    out += f"\n[AXIOM CHECK FAILED] {axioms}"
            ok = rc == 0

            elapsed = time.time() - t0
            promoted_name: Optional[str] = None
            if ok and auto_promote and source_bucket != "outbox":
                target_name = src_path.name
                if target_name.endswith(".promote.lean"):
                    target_name = target_name[: -len(".promote.lean")] + ".lean"
                dst = relay / "outbox" / target_name
                if dst.exists() and sha256_file(dst) != sha:
                    out += "\n[PROMOTION CONFLICT] Existing outbox version was preserved."
                else:
                    if not dst.exists():
                        atomic_bytes(dst, payload)
                    promoted_name = target_name
                    log(f"[{relay.name}] PROMOTED {source_bucket}/{src_path.name} -> outbox/{promoted_name}")

            self._write_result_files(relay, src_path, source_bucket, sha, ok, rc, elapsed, out, promoted_name)
            log(f"[{relay.name}] {'PASS' if ok else 'FAIL'} {src_path.name} ({elapsed:.1f}s)")
        finally:
            with self._lock:
                self._inflight.discard(key)

    def run_forever(self, poll_sec: float, once: bool) -> None:
        log(
            f"Local Lean Bridge 启动 | lean_project={self.lean_project} | workers={self.workers} | "
            f"auto_promote={self.auto_promote} | relays={[str(r) for r in self.relays]}"
        )
        active = set()
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            while not self.stop_event.is_set():
                done = {future for future in active if future.done()}
                for future in done:
                    try:
                        future.result()
                    except (OSError, UnicodeError) as exc:
                        log(f"Queue item deferred: {exc}")
                active -= done
                candidates = [(file.stat().st_size, file.name, relay, file, bucket, promote)
                              for relay in self.relays
                              for file, bucket, promote in self._scan_relay(relay)]
                for _, _, relay, file, bucket, promote in sorted(candidates):
                    if len(active) >= self.workers:
                        break
                    rel_key = f"{bucket}/{file.name}"
                    key = str(relay), rel_key
                    with self._lock:
                        if key in self._inflight:
                            continue
                        try:
                            sha = sha256_file(file)
                        except OSError:
                            continue
                        prev = self._states[relay].get("processed", {}).get(rel_key)
                        if prev and prev.get("sha256") == sha:
                            continue
                        self._inflight.add(key)
                    active.add(pool.submit(self._compile_one, relay, file, bucket, promote, sha))
                if active:
                    wait(active, timeout=poll_sec, return_when=FIRST_COMPLETED)
                elif once:
                    break
                else:
                    self.stop_event.wait(poll_sec)


def main() -> None:
    ap = argparse.ArgumentParser(description="100% Local Lean 4 Auto-Compile Bridge (ProofMesh & Goldbach)")
    ap.add_argument("--relay", action="append", default=[], help="Relay folder path(s)")
    ap.add_argument("--lean-project", type=Path, default=DEFAULT_LEAN_PROJECT, help="Local Lean 4 project directory")
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--lake-project", type=Path)
    ap.add_argument("--log-file", type=Path)
    ap.add_argument("--workers", type=int, default=1, help="Concurrent local Lean workers (default: 1 to avoid OOM)")
    ap.add_argument("--timeout", type=int, default=600, help="Per-file compile timeout in seconds (default: 600)")
    ap.add_argument("--poll", type=float, default=3.0, help="Poll interval in seconds (default: 3.0)")
    ap.add_argument("--outbox-max-age", type=int, default=1800, help="Skip historical outbox files older than N sec on startup")
    ap.add_argument("--no-watch-outbox", action="store_true", help="Only watch server-queue/ and server-queue/promote/")
    ap.add_argument("--no-auto-promote", action="store_true", help="Do not auto-promote PASS files from server-queue/ to outbox/")
    ap.add_argument("--once", action="store_true", help="Run a single pass and exit")
    args = ap.parse_args()

    if args.log_file:
        sys.stdout = sys.stderr = args.log_file.open("a", encoding="utf-8", buffering=1)
    relays = discover_relays(args.relay)
    if args.relay and len(relays) != len(args.relay):
        sys.exit("A configured Drive relay is unavailable")
    if not relays:
        log("未找到 ProofMesh-Relay 或 Goldbach-Relay 目录，请用 --relay 指定路径。")
        sys.exit(1)

    if not args.lean_project.exists():
        log(f"警告: Lean 项目目录不存在: {args.lean_project}，请用 --lean-project 指定。")

    bridge = LocalLeanBridge(
        relays=relays,
        lean_project=args.lean_project,
        workers=args.workers,
        timeout_sec=args.timeout,
        outbox_max_age_sec=max(0, args.outbox_max_age),
        watch_outbox=not args.no_watch_outbox,
        auto_promote=not args.no_auto_promote,
        lake=args.lake,
        lake_project=args.lake_project or args.lean_project,
    )

    def _handle_sig(signum, _frame):
        log(f"收到中断信号 ({signum})，立即终止本地 Lean 进程并退出...")
        bridge.stop_event.set()
        bridge.kill_all_active()
        os._exit(130)

    signal.signal(signal.SIGINT, _handle_sig)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _handle_sig)

    bridge.run_forever(poll_sec=args.poll, once=args.once)


if __name__ == "__main__":
    main()
