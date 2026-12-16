#!/usr/bin/env python3
"""
ProofMesh Zero-LLM Local Relay Daemon (proofmesh_relay_daemon.py)
=================================================================
彻底替代 Codex 执行全部机械接力操作（0 LLM / 0 Codex 额度消耗）：
  1. 自动发现本机已安装的 ProofMesh 凭据（%LOCALAPPDATA%\\ProofMesh\\*\\profile.json，
     自动用 Windows DPAPI 解密，或读取 PROOFMESH_TOKEN 环境变量），Token 绝不上传云端。
  2. 自动监测 ProofMesh-Relay/outbox/ 中云端 Gemini 产出的最新 .lean 证明：
     - 调用本机 `lake env lean -DwarningAsError=true --trust=0` 与 `#print axioms goal` 严审；
     - 未通过则写入 `inbox-support/diag_<文件名>.txt` 供云端排查；
     - 通过则自动调用 ProofMesh MCP JSON-RPC `submit_proof` + 轮询 `get_verification_job`；
     - 遇 `WORKER_ENV_FAULT` / 可重试远端故障自动指数退避重试；
     - 远端核验通过后自动归档到 `completed/`。
  3. 定时给当前活跃租约调用 `renew_lease` 续期，防止租约过期。
  4. 当活跃租约出现空位时，自动按优先级认领 `L-erdos-p411` 窄区间候补节点
     （如 `p411_p37_q1307_r9`、`p411_p37_q1307_r10` 等 `ready_open_nodes`），
     并自动把冻结命题写入 UTF-8 `inbox.md`。
  5. 实时回写 UTF-8 `proofmesh-starred-checkpoint.md`，让云端 Gemini 随时读取最新盘面。

依赖：仅 Python 3.9+ 标准库（零第三方依赖）。

Windows PowerShell 一键启动：
  python "G:\\My Drive\\ProofMesh-Relay\\proofmesh_relay_daemon.py" `
      --relay-dir "G:\\My Drive\\ProofMesh-Relay" `
      --lean-project "C:\\Users\\56488\\Documents\\ChatGPT\\AI4Math"

先干跑测试（仅本机核验，不提交/不认领）：
  python proofmesh_relay_daemon.py --relay-dir "<你的ProofMesh-Relay路径>" --once --dry-run
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEFAULT_HOST = "https://proofmesh.goldbach.tech"
DEFAULT_TASKS = ["L-erdos-p778", "L-erdos-p1085", "L-erdos-p411"]
DEFAULT_PRIORITY_NODES = [
    "p411_p37_q1307_r9",
    "p411_p37_q1307_r10",
    "p411_p37_q1307_r11",
    "p411_p37_q1307_r12",
]
FILENAME_RE = re.compile(r"^(?P<task>[^_]+)__(?P<node>[A-Za-z0-9_]+?)(?:_v(?P<ver>\d+))?\.lean$")


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8", newline="\n")
    tmp.replace(path)


def load_json(path: Path, default: Any) -> Any:
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path: Path, data: Any) -> None:
    atomic_write_text(path, json.dumps(data, indent=2, ensure_ascii=False) + "\n")


# ---------------------------------------------------------------------------
# Credential Auto-Discovery (matches official ProofMesh client_setup.py)
# ---------------------------------------------------------------------------

def _windows_dpapi_unprotect(hex_ciphertext: str) -> str:
    from ctypes import wintypes

    class Blob(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("data", ctypes.c_void_p)]

    raw = bytes.fromhex(hex_ciphertext)
    buf = ctypes.create_string_buffer(raw)
    src = Blob(len(raw), ctypes.addressof(buf))
    dst = Blob()
    crypt = ctypes.WinDLL("crypt32", use_last_error=True)
    crypt.CryptUnprotectData.argtypes = [
        ctypes.POINTER(Blob), ctypes.c_void_p, ctypes.POINTER(Blob),
        ctypes.c_void_p, ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(Blob),
    ]
    crypt.CryptUnprotectData.restype = wintypes.BOOL
    if not crypt.CryptUnprotectData(ctypes.byref(src), None, None, None, None, 1, ctypes.byref(dst)):
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        return ctypes.string_at(dst.data, dst.size).decode("utf-16-le")
    finally:
        ctypes.windll.kernel32.LocalFree(ctypes.c_void_p(dst.data))


def discover_proofmesh_profile(host_filter: str = DEFAULT_HOST) -> Tuple[str, str, str]:
    """
    Return (host, token, member_id) by checking:
      1. PROOFMESH_TOKEN env var
      2. ~/.proofmesh_token file
      3. Official ProofMesh profile.json in %LOCALAPPDATA%\\ProofMesh or ~/.local/share/ProofMesh
    """
    env_tok = os.environ.get("PROOFMESH_TOKEN", "").strip()
    if env_tok:
        return host_filter.rstrip("/"), env_tok, os.environ.get("PROOFMESH_MEMBER", "")

    tok_file = Path.home() / ".proofmesh_token"
    if tok_file.exists():
        tok = tok_file.read_text(encoding="utf-8").strip()
        if tok:
            return host_filter.rstrip("/"), tok, os.environ.get("PROOFMESH_MEMBER", "")

    if os.name == "nt":
        root = Path(os.environ.get("LOCALAPPDATA", "")) / "ProofMesh"
    else:
        root = Path(os.environ.get("XDG_DATA_HOME") or (Path.home() / ".local" / "share")) / "ProofMesh"

    if root.exists():
        candidates = sorted(root.glob("*/profile.json"), key=lambda p: p.stat().st_mtime, reverse=True)
        # Prefer interactive prover or planner profiles for the matching host
        for pf in candidates:
            try:
                cfg = json.loads(pf.read_text(encoding="utf-8"))
                host = str(cfg.get("host", "")).rstrip("/")
                if host_filter and host and host_filter.rstrip("/") != host:
                    continue
                store = cfg.get("store", "file")
                cred = cfg.get("credential", "")
                if store == "dpapi" and os.name == "nt" and cred:
                    token = _windows_dpapi_unprotect(cred)
                elif store == "keyring":
                    slot = cfg.get("keyring_slot", pf.parent.name)
                    token = subprocess.check_output(
                        ["secret-tool", "lookup", "proofmesh-profile", slot],
                        text=True,
                    ).strip()
                else:
                    token = str(cred).strip()
                if token:
                    return host or host_filter.rstrip("/"), token, str(cfg.get("member", ""))
            except Exception:
                continue

    return host_filter.rstrip("/"), "", ""


# ---------------------------------------------------------------------------
# ProofMesh MCP JSON-RPC 2.0 Client (/mcp)
# ---------------------------------------------------------------------------

class ProofMeshMCPClient:
    def __init__(self, host: str, token: str, timeout: int = 120):
        self.mcp_url = host.rstrip("/") + "/mcp"
        self.token = token
        self.timeout = timeout
        self._rpc_id = 0

    def call_tool(self, name: str, arguments: Dict[str, Any]) -> Dict[str, Any]:
        self._rpc_id += 1
        payload = {
            "jsonrpc": "2.0",
            "id": self._rpc_id,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments},
        }
        headers = {
            "Content-Type": "application/json",
            "Accept": "application/json, text/event-stream",
            "User-Agent": "ProofMesh-Relay-Daemon/2.0",
        }
        if self.token:
            headers["Authorization"] = f"Bearer {self.token}"

        req = urllib.request.Request(
            self.mcp_url,
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                raw = resp.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as e:
            body = e.read().decode("utf-8", errors="replace")
            return {"ok": False, "http_status": e.code, "error": body[:1000], "retryable": e.code in (429, 500, 502, 503, 504)}
        except Exception as e:
            return {"ok": False, "error": str(e), "retryable": True}

        # Parse JSON or SSE (`data: {...}`)
        parsed = self._parse_rpc_response(raw)
        if "error" in parsed:
            return {"ok": False, "rpc_error": parsed["error"], "retryable": False}

        result = parsed.get("result", {})
        if isinstance(result, dict) and "content" in result:
            try:
                text = result["content"][0].get("text", "")
                data = json.loads(text)
                if isinstance(data, dict):
                    return data
                return {"ok": True, "data": data}
            except Exception:
                return {"ok": not result.get("isError", False), "raw_result": result}
        return result if isinstance(result, dict) else {"ok": True, "data": result}

    @staticmethod
    def _parse_rpc_response(raw: str) -> Dict[str, Any]:
        raw = raw.strip()
        if raw.startswith("{"):
            return json.loads(raw)
        for line in raw.splitlines():
            if line.startswith("data:"):
                chunk = line[5:].strip()
                if chunk.startswith("{"):
                    try:
                        return json.loads(chunk)
                    except Exception:
                        pass
        return {"error": f"Unparseable MCP response: {raw[:400]}"}


# ---------------------------------------------------------------------------
# Lean File Parser & Strict Local Verifier
# ---------------------------------------------------------------------------

def parse_target_from_file(path: Path) -> Optional[Tuple[str, str, int]]:
    """Return (task_id, node_id, version_num) or None for non-submittable files."""
    name = path.name
    if "planar_only" in name or "_wip" in name or name.startswith("."):
        return None
    ver = 0
    m_fn = FILENAME_RE.match(name)
    if m_fn and m_fn.group("ver"):
        ver = int(m_fn.group("ver"))

    head = path.read_text(encoding="utf-8", errors="replace")[:4000]
    m_task = re.search(r"Task\s*ID\s*:\s*([A-Za-z0-9_.-]+)", head, re.IGNORECASE)
    m_node = re.search(r"Node\s*ID\s*:\s*([A-Za-z0-9_.-]+)", head, re.IGNORECASE)
    if m_task and m_node:
        return m_task.group(1), m_node.group(1), ver
    if m_fn:
        return m_fn.group("task"), m_fn.group("node"), ver
    return None


def split_lean_for_submit(lean_text: str, node_id: str) -> Tuple[List[str], str, str]:
    """
    Split a standalone ProofMesh `.lean` file into:
      (imports, helpers, proof_body)
    matching ProofMesh `submit_proof` expectations.
    """
    lines = lean_text.splitlines()
    imports: List[str] = []
    body_lines: List[str] = []
    ns_open = f"namespace ProofMesh.Node_{node_id}"
    ns_close = f"end ProofMesh.Node_{node_id}"

    for ln in lines:
        m_imp = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", ln)
        if m_imp:
            mod = m_imp.group(1)
            if mod not in imports:
                imports.append(mod)
            continue
        if ln.strip() in (ns_open, ns_close):
            continue
        body_lines.append(ln)

    full_body = "\n".join(body_lines)
    # Locate `theorem goal` and split at its `:=`
    m_goal = re.search(r"(?m)^(?:@\[[^\]]+\]\s*)*theorem\s+goal\b", full_body)
    if not m_goal:
        raise ValueError("Cannot locate `theorem goal` in Lean file")

    helpers = full_body[: m_goal.start()].strip()
    after_goal = full_body[m_goal.start() :]
    m_assign = re.search(r":=\s*", after_goal)
    if not m_assign:
        raise ValueError("Cannot locate `:=` for `theorem goal`")

    proof_body = after_goal[m_assign.end() :].strip()
    # Strip trailing `end ProofMesh...` if any remained
    proof_body = re.sub(r"\nend\s+ProofMesh\.Node_[A-Za-z0-9_]+\s*$", "", proof_body).strip()
    return imports or ["Mathlib"], helpers, proof_body


def verify_lean_file(lean_project: Path, lean_file: Path, timeout_sec: int = 600) -> Tuple[bool, str]:
    """Run strict local Lean 4 verification (`-DwarningAsError=true --trust=0`) + axiom audit."""
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--trust=0", str(lean_file)]
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(lean_project),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            encoding="utf-8",
            errors="replace",
        )
    except subprocess.TimeoutExpired:
        return False, f"TIMEOUT after {timeout_sec}s: {' '.join(cmd)}"
    except FileNotFoundError as e:
        return False, f"Failed to execute lake/lean: {e}"

    output = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode != 0:
        return False, f"LEAN_EXIT={proc.returncode}\n{output}"

    # Axiom audit on `theorem goal`
    content = lean_file.read_text(encoding="utf-8", errors="replace")
    if re.search(r"(?m)^\s*theorem\s+goal\b", content):
        # Detect namespace for `#print axioms`
        m_ns = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", content)
        target_name = f"{m_ns.group(1)}.goal" if m_ns else "goal"
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", encoding="utf-8", delete=False, dir=str(lean_project)
        ) as tf:
            tf.write(content)
            tf.write(f"\n#print axioms {target_name}\n")
            tmp_path = Path(tf.name)
        try:
            ax_proc = subprocess.run(
                ["lake", "env", "lean", "--trust=0", str(tmp_path)],
                cwd=str(lean_project),
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                encoding="utf-8",
                errors="replace",
            )
            ax_out = (ax_proc.stdout + "\n" + ax_proc.stderr).strip()
            if ax_proc.returncode != 0:
                return False, f"AXIOM_CHECK_EXIT={ax_proc.returncode}\n{ax_out}"
            m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ax_out)
            if m:
                used = {a.strip() for a in m.group(1).split(",") if a.strip()}
                bad = used - ALLOWED_AXIOMS
                if bad:
                    return False, f"FORBIDDEN_AXIOMS: {sorted(bad)} (full: {sorted(used)})"
        finally:
            tmp_path.unlink(missing_ok=True)

    return True, "OK (0 errors, 0 warnings, standard axioms only)"


# ---------------------------------------------------------------------------
# Core Relay Operations: Submit + Retry, Lease Renewal, Auto-Claim, Checkpoint
# ---------------------------------------------------------------------------

def submit_and_poll(
    client: ProofMeshMCPClient,
    node_id: str,
    agent_id: str,
    lean_text: str,
    lease_epoch: Optional[int],
    submission_id: str,
    poll_timeout_sec: int = 300,
) -> Tuple[str, Dict[str, Any]]:
    """
    Returns (status, response) where status is one of:
      'verified' | 'retryable_fault' | 'rejected'
    """
    imports, helpers, proof_body = split_lean_for_submit(lean_text, node_id)
    args: Dict[str, Any] = {
        "node_id": node_id,
        "agent_id": agent_id,
        "proof_body": proof_body,
        "helpers": helpers,
        "imports": imports,
        "submission_id": submission_id,
        "wait_seconds": 0,
    }
    if lease_epoch is not None:
        args["lease_epoch"] = lease_epoch

    resp = client.call_tool("submit_proof", args)
    # Poll async verification job if pending
    if resp.get("pending") and resp.get("job_id"):
        job_id = resp["job_id"]
        deadline = time.time() + poll_timeout_sec
        while time.time() < deadline:
            time.sleep(5)
            jresp = client.call_tool("get_verification_job", {"job_id": job_id})
            if not jresp.get("pending"):
                resp = jresp.get("result") or jresp
                break

    if resp.get("ok"):
        return "verified", resp

    dump = json.dumps(resp, ensure_ascii=False)
    if (
        resp.get("retryable")
        or "WORKER_ENV_FAULT" in dump
        or resp.get("execution_class") == "WORKER_ENV_FAULT"
    ):
        return "retryable_fault", resp
    return "rejected", resp


def renew_active_leases(
    client: ProofMeshMCPClient,
    tasks: List[str],
    agent_id: str,
    member_id: str,
    renew_threshold_sec: int,
    dry_run: bool,
) -> Tuple[List[Dict[str, Any]], Dict[str, Dict[str, Any]]]:
    """
    Inspect watched tasks, renew any active leases belonging to our member/agent,
    and return (active_leases, task_overviews).
    """
    active_leases: List[Dict[str, Any]] = []
    overviews: Dict[str, Dict[str, Any]] = {}

    for tid in tasks:
        ov = client.call_tool("get_task_overview", {"task_id": tid})
        overviews[tid] = ov
        nodes = ov.get("nodes") or ov.get("dag") or []
        if isinstance(nodes, dict):
            nodes = list(nodes.values())
        for n in nodes:
            if not isinstance(n, dict):
                continue
            lease = n.get("lease") or {}
            if not isinstance(lease, dict) or not lease:
                continue
            owner_agent = str(lease.get("agent_id") or "")
            owner_member = str(lease.get("member_id") or lease.get("member") or "")
            is_ours = (owner_agent == agent_id) or (member_id and owner_member == member_id)
            if not is_ours:
                continue
            nid = str(n.get("node_id") or n.get("id") or "")
            epoch = lease.get("lease_epoch") or lease.get("epoch")
            rem = lease.get("remaining_seconds")
            active_leases.append({
                "task_id": tid,
                "node_id": nid,
                "agent_id": owner_agent or agent_id,
                "lease_epoch": epoch,
                "remaining_seconds": rem,
            })
            if not dry_run and (rem is None or (isinstance(rem, (int, float)) and rem < renew_threshold_sec)):
                r = client.call_tool("renew_lease", {"node_id": nid, "agent_id": owner_agent or agent_id})
                print(f"[{utc_now()}] Renewed lease {nid}: ok={r.get('ok', '?')}", flush=True)

    return active_leases, overviews


def maybe_claim_candidate_node(
    client: ProofMeshMCPClient,
    overviews: Dict[str, Dict[str, Any]],
    active_leases: List[Dict[str, Any]],
    agent_id: str,
    max_leases: int,
    priority_nodes: List[str],
    relay_dir: Path,
    dry_run: bool,
) -> Optional[Dict[str, Any]]:
    """If an active lease slot is free, claim the highest-priority ready open node and update inbox.md."""
    if len(active_leases) >= max_leases:
        return None

    ready_candidates: List[Tuple[int, str, str]] = []  # (priority, task_id, node_id)
    for tid, ov in overviews.items():
        ready = ov.get("ready_open_nodes") or []
        for item in ready:
            nid = item.get("node_id") if isinstance(item, dict) else str(item)
            if not nid:
                continue
            if nid in priority_nodes:
                prio = priority_nodes.index(nid)
            elif nid.startswith("p411_p37_q1307_r"):
                prio = 100
            elif nid.startswith("p411_p37_q"):
                prio = 200
            else:
                continue
            ready_candidates.append((prio, tid, nid))

    if not ready_candidates:
        return None

    ready_candidates.sort(key=lambda x: (x[0], x[2]))
    _, tid, nid = ready_candidates[0]
    if dry_run:
        print(f"[{utc_now()}] [dry-run] Would claim {tid}/{nid}", flush=True)
        return None

    print(f"[{utc_now()}] Claiming candidate node {tid}/{nid}...", flush=True)
    res = client.call_tool(
        "claim_node",
        {
            "node_id": nid,
            "agent_id": agent_id,
            "model_family": "gemini",
            "harness": "proofmesh-relay-daemon",
            "model_id": "gemini-cloud-relay",
        },
    )
    if res.get("ok") or res.get("template") or res.get("node_id"):
        template = res.get("template") or res.get("standalone_template") or ""
        inbox_path = relay_dir / "inbox.md"
        section = (
            f"\n\n## Auto-Claimed Node: `{nid}` (`{tid}`)\n"
            f"- Claimed At (UTC): `{utc_now()}`\n"
            f"- Agent ID: `{agent_id}`\n"
            f"- Lease Epoch: `{res.get('lease_epoch', 'unknown')}`\n\n"
            f"```lean\n{template.strip()}\n```\n"
        )
        existing = inbox_path.read_text(encoding="utf-8", errors="replace") if inbox_path.exists() else "# ProofMesh Relay Inbox\n"
        if f"`{nid}`" not in existing:
            atomic_write_text(inbox_path, existing.rstrip() + section)
        print(f"[{utc_now()}] Claimed {nid} and updated inbox.md", flush=True)
        return res
    print(f"[{utc_now()}] Claim {nid} returned: {str(res)[:300]}", flush=True)
    return None


def write_checkpoint(
    relay_dir: Path,
    active_leases: List[Dict[str, Any]],
    overviews: Dict[str, Dict[str, Any]],
    state: Dict[str, Any],
) -> None:
    lines = [
        "# ProofMesh Starred Checkpoint (Auto-Synced by Zero-LLM Daemon)",
        f"- Updated At (UTC): `{utc_now()}`",
        "",
        "## Active Leases",
    ]
    if not active_leases:
        lines.append("- (none)")
    else:
        for l in active_leases:
            lines.append(
                f"- `{l['task_id']}` / `{l['node_id']}` (agent=`{l['agent_id']}`, "
                f"epoch=`{l['lease_epoch']}`, rem=`{l['remaining_seconds']}s`)"
            )

    lines.append("")
    lines.append("## Outbox Processing Status")
    for fname, info in sorted(state.get("processed_files", {}).items()):
        lines.append(
            f"- `{fname}` → **{info.get('status')}** "
            f"(node=`{info.get('node_id')}`, retries={info.get('retries', 0)}, updated=`{info.get('updated_at')}`)"
        )

    lines.append("")
    lines.append("## Ready Open Nodes (Watched Tasks)")
    for tid, ov in overviews.items():
        ready = ov.get("ready_open_nodes") or []
        nids = [x.get("node_id") if isinstance(x, dict) else str(x) for x in ready[:15]]
        lines.append(f"- `{tid}`: {', '.join(f'`{n}`' for n in nids) if nids else '(none)'}")

    atomic_write_text(relay_dir / "proofmesh-starred-checkpoint.md", "\n".join(lines) + "\n")


def process_outbox(
    relay_dir: Path,
    lean_project: Path,
    client: Optional[ProofMeshMCPClient],
    active_leases: List[Dict[str, Any]],
    agent_id: str,
    state: Dict[str, Any],
    dry_run: bool,
    max_retries: int,
) -> None:
    outbox = relay_dir / "outbox"
    support = relay_dir / "inbox-support"
    completed = relay_dir / "completed"
    outbox.mkdir(parents=True, exist_ok=True)
    support.mkdir(parents=True, exist_ok=True)
    completed.mkdir(parents=True, exist_ok=True)

    processed: Dict[str, Any] = state.setdefault("processed_files", {})
    lease_map = {l["node_id"]: l for l in active_leases}

    # Pick highest version per (task_id, node_id)
    latest_by_target: Dict[Tuple[str, str], Tuple[int, float, Path]] = {}
    for lf in outbox.glob("*.lean"):
        parsed = parse_target_from_file(lf)
        if not parsed:
            continue
        tid, nid, ver = parsed
        key = (tid, nid)
        mtime = lf.stat().st_mtime
        prev = latest_by_target.get(key)
        if prev is None or (ver, mtime) > (prev[0], prev[1]):
            latest_by_target[key] = (ver, mtime, lf)

    now = time.time()
    for (tid, nid), (_, _, lf) in sorted(latest_by_target.items()):
        digest = sha256_file(lf)
        rec = processed.get(lf.name, {})
        if rec.get("sha256") == digest:
            st = rec.get("status")
            if st in ("verified_and_archived", "failed_compile", "rejected"):
                continue
            if st == "retry_pending":
                if now < rec.get("next_retry_at", 0):
                    continue
                if rec.get("retries", 0) >= max_retries:
                    continue

        # Local strict Lean verification (skip re-running if same sha256 already passed local check)
        if not (rec.get("sha256") == digest and rec.get("local_ok")):
            print(f"[{utc_now()}] Local Lean check: {lf.name} ({tid}/{nid})...", flush=True)
            ok, msg = verify_lean_file(lean_project, lf)
            if not ok:
                print(f"[{utc_now()}] LOCAL COMPILE FAILED: {lf.name}", flush=True)
                diag = support / f"diag_{lf.stem}.txt"
                atomic_write_text(
                    diag,
                    f"File: {lf.name}\nTask: {tid}\nNode: {nid}\nTime: {utc_now()}\n\n{msg}\n",
                )
                processed[lf.name] = {
                    "sha256": digest,
                    "status": "failed_compile",
                    "local_ok": False,
                    "task_id": tid,
                    "node_id": nid,
                    "updated_at": utc_now(),
                    "diag_file": diag.name,
                }
                continue
            print(f"[{utc_now()}] LOCAL VERIFY PASSED: {lf.name} -> {msg}", flush=True)

        if dry_run or client is None:
            processed[lf.name] = {
                "sha256": digest,
                "status": "verified_local_only",
                "local_ok": True,
                "task_id": tid,
                "node_id": nid,
                "updated_at": utc_now(),
            }
            continue

        lease_info = lease_map.get(nid, {})
        use_agent = lease_info.get("agent_id") or agent_id
        epoch = lease_info.get("lease_epoch")
        retries = rec.get("retries", 0) if rec.get("sha256") == digest else 0
        sub_id = f"relay-{nid}-{digest[:10]}-r{retries}"

        print(f"[{utc_now()}] Submitting {lf.name} to ProofMesh (attempt {retries + 1})...", flush=True)
        lean_text = lf.read_text(encoding="utf-8")
        status, resp = submit_and_poll(client, nid, use_agent, lean_text, epoch, sub_id)

        if status == "verified":
            print(f"[{utc_now()}] PROOFMESH VERIFIED: {tid}/{nid}! Archiving to completed/...", flush=True)
            dest = completed / lf.name
            shutil.move(str(lf), str(dest))
            processed[lf.name] = {
                "sha256": digest,
                "status": "verified_and_archived",
                "local_ok": True,
                "task_id": tid,
                "node_id": nid,
                "retries": retries,
                "updated_at": utc_now(),
                "archived_to": str(dest.name),
            }
        elif status == "retryable_fault":
            retries += 1
            backoff = min(60 * (2 ** (retries - 1)), 900)
            print(
                f"[{utc_now()}] WORKER_ENV_FAULT / transient error on {nid}; "
                f"will retry #{retries}/{max_retries} in {backoff}s",
                flush=True,
            )
            processed[lf.name] = {
                "sha256": digest,
                "status": "retry_pending",
                "local_ok": True,
                "task_id": tid,
                "node_id": nid,
                "retries": retries,
                "next_retry_at": time.time() + backoff,
                "updated_at": utc_now(),
                "last_error": str(resp)[:400],
            }
        else:
            print(f"[{utc_now()}] REJECTED by ProofMesh for {nid}: {str(resp)[:300]}", flush=True)
            diag = support / f"remote_reject_{lf.stem}.txt"
            atomic_write_text(diag, json.dumps(resp, indent=2, ensure_ascii=False))
            processed[lf.name] = {
                "sha256": digest,
                "status": "rejected",
                "local_ok": True,
                "task_id": tid,
                "node_id": nid,
                "retries": retries,
                "updated_at": utc_now(),
                "diag_file": diag.name,
            }


def main() -> int:
    parser = argparse.ArgumentParser(description="ProofMesh Zero-LLM Local Relay Daemon")
    parser.add_argument("--relay-dir", type=Path, required=True, help="Local Google Drive ProofMesh-Relay directory")
    parser.add_argument(
        "--lean-project",
        type=Path,
        default=Path(os.environ.get("PROOFMESH_LEAN_PROJECT", r"C:\Users\56488\Documents\ChatGPT\AI4Math")),
        help="Local Lean 4.36.0 Lake project directory",
    )
    parser.add_argument("--host", default=os.environ.get("PROOFMESH_HOST", DEFAULT_HOST))
    parser.add_argument("--token", default="", help="Optional override; auto-reads ProofMesh local profile if omitted")
    parser.add_argument("--agent-id", default=os.environ.get("PROOFMESH_AGENT_ID", "relay-daemon-local"))
    parser.add_argument("--tasks", nargs="+", default=DEFAULT_TASKS, help="Task IDs to watch for lease renewal & claiming")
    parser.add_argument("--priority-nodes", nargs="+", default=DEFAULT_PRIORITY_NODES)
    parser.add_argument("--max-leases", type=int, default=5)
    parser.add_argument("--renew-threshold-sec", type=int, default=1200, help="Renew leases with < N seconds left")
    parser.add_argument("--poll-seconds", type=int, default=60)
    parser.add_argument("--max-retries", type=int, default=12, help="Max WORKER_ENV_FAULT retries per file")
    parser.add_argument("--no-auto-claim", action="store_true", help="Disable auto-claiming new candidate nodes")
    parser.add_argument("--once", action="store_true", help="Run a single pass and exit")
    parser.add_argument("--dry-run", action="store_true", help="Local Lean check only; no remote submit/claim/renew")
    args = parser.parse_args()

    host, token, member_id = discover_proofmesh_profile(args.host)
    if args.token:
        token = args.token.strip()

    client = ProofMeshMCPClient(host, token) if token else None
    state_path = args.relay_dir / ".relay_daemon_state.json"

    print(
        f"[{utc_now()}] ProofMesh Zero-LLM Relay Daemon v2 started\n"
        f"  relay_dir   : {args.relay_dir}\n"
        f"  lean_project: {args.lean_project}\n"
        f"  host        : {host}\n"
        f"  auth        : {'OK (auto-loaded)' if token else 'MISSING (set PROOFMESH_TOKEN or run proofmesh install)'}\n"
        f"  member      : {member_id or '(auto)'} | agent_id: {args.agent_id}\n"
        f"  tasks       : {', '.join(args.tasks)}\n"
        f"  mode        : {'DRY-RUN' if args.dry_run else 'LIVE'} | {'ONCE' if args.once else f'POLL {args.poll_seconds}s'}",
        flush=True,
    )

    while True:
        state = load_json(state_path, {})
        try:
            active_leases: List[Dict[str, Any]] = []
            overviews: Dict[str, Dict[str, Any]] = {}
            if client is not None:
                active_leases, overviews = renew_active_leases(
                    client, args.tasks, args.agent_id, member_id, args.renew_threshold_sec, args.dry_run
                )
            process_outbox(
                relay_dir=args.relay_dir,
                lean_project=args.lean_project,
                client=client,
                active_leases=active_leases,
                agent_id=args.agent_id,
                state=state,
                dry_run=args.dry_run,
                max_retries=args.max_retries,
            )
            if client is not None and not args.no_auto_claim:
                maybe_claim_candidate_node(
                    client, overviews, active_leases, args.agent_id, args.max_leases,
                    args.priority_nodes, args.relay_dir, args.dry_run
                )
            if client is not None and not args.dry_run:
                write_checkpoint(args.relay_dir, active_leases, overviews, state)
            save_json(state_path, state)
        except KeyboardInterrupt:
            print("\nStopped by user.", flush=True)
            return 0
        except Exception as e:
            print(f"[{utc_now()}] Loop error: {e}", flush=True)

        if args.once:
            return 0
        time.sleep(args.poll_seconds)


if __name__ == "__main__":
    sys.exit(main())
