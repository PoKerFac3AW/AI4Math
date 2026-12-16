#!/usr/bin/env python3
"""Relay frozen ProofMesh Lean proofs using the local authenticated account."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


HOST = "https://proofmesh.goldbach.tech"
TASKS = ["L-erdos-p778", "L-erdos-p1085", "L-erdos-p411"]
PRIORITIES = [f"p411_p37_q1307_r{i}" for i in range(9, 13)]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"(?P<task>[\w-]+?)__(?P<node>[A-Za-z0-9_]+?)(?:_v(?P<version>\d+)(?P<revision>[a-z])?)?\.lean")
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+)\s*$", re.M)
GOAL = re.compile(r"^theorem goal\s*:", re.M)
TOKENS = re.compile(r'"(?:\\.|[^"\\])*"|[\w\u2070-\u209f]+|:=|[^\s]')
SPECIAL = re.compile(
    r"#(?!print\b)|\b(?:run_cmd|run_meta|run_tac|initialize|builtin_initialize|"
    r"elab|elab_rules|macro|macro_rules|syntax|unsafe|extern|implemented_by|"
    r"native_decide|native_decide\?|sorry|admit|axiom|constant)\b|\bIO\s*\."
)
HOST_OPTION_LIMITS = {"maxHeartbeats": 400_000, "maxRecDepth": 4096,
                      "synthInstance.maxSize": 256, "synthInstance.maxHeartbeats": 80_000}
HOST_OPTION = re.compile(r"(?m)^\s*set_option\s+(maxHeartbeats|maxRecDepth|synthInstance\.maxSize|synthInstance\.maxHeartbeats)\s+(\d+)\s+in\b")
BEGIN = "<!-- proofmesh-local-daemon:start -->"
END = "<!-- proofmesh-local-daemon:end -->"


def log(message):
    print(f"[{datetime.now(timezone.utc).isoformat(timespec='seconds')}] {message}", flush=True)


def atomic_write(path, text):
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n", dir=path.parent, delete=False) as stream:
        stream.write(text)
        temporary = Path(stream.name)
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}


def save_json(path, data):
    atomic_write(path, json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def local_profile():
    # Use the installed client's own DPAPI implementation and profile lookup.
    profile_root = Path(os.environ["LOCALAPPDATA"]) / "ProofMesh"
    matches = []
    for path in sorted(profile_root.glob("*/profile.json")):
        profile = read_json(path)
        if profile.get("host", "").rstrip("/") == HOST and profile.get("store") == "dpapi":
            matches.append((path, profile))
    if len(matches) != 1:
        raise ValueError("Expected one local ProofMesh DPAPI profile for the configured host")
    path, profile = matches[0]
    sys.path.insert(0, str(path.with_name("client.pyz")))
    try:
        from proofmesh.client_setup import unprotect

        token = unprotect(profile["credential"])
    finally:
        sys.path.pop(0)
    if not token or not profile.get("member"):
        raise ValueError("ProofMesh profile has no member or usable credential")
    return profile["member"], token


class RpcError(RuntimeError):
    pass


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Client:
    def __init__(self, token):
        self.token = token
        self.next_id = 0
        self.opener = urllib.request.build_opener(NoRedirect())

    def call(self, name, **arguments):
        self.next_id += 1
        request = urllib.request.Request(
            HOST + "/mcp",
            json.dumps({"jsonrpc": "2.0", "id": self.next_id, "method": "tools/call",
                        "params": {"name": name, "arguments": arguments}}).encode("utf-8"),
            {"Authorization": f"Bearer {self.token}", "Content-Type": "application/json",
             "Accept": "application/json, text/event-stream"},
        )
        try:
            with self.opener.open(request, timeout=25) as response:
                raw = response.read().decode("utf-8").strip()
        except urllib.error.HTTPError as exc:
            raise RpcError(f"{name} HTTP {exc.code}") from None
        except (OSError, UnicodeError):
            raise RpcError(f"{name} transport error") from None
        events = [line[5:].strip() for line in raw.splitlines() if line.startswith("data:")]
        try:
            for event in events or [raw]:
                packet = json.loads(event)
                if packet.get("id") == self.next_id:
                    break
            else:
                raise ValueError("missing response ID")
            if "error" in packet:
                raise RpcError(f"{name} RPC error {packet['error'].get('code')}")
            result = packet["result"]
            if result.get("isError"):
                message = result.get("content", [{}])[0].get("text", "")
                if self.token in message:
                    message = message.replace(self.token, "[redacted]")
                raise RpcError(f"{name} rejected: {message[:240]}")
            return json.loads(result["content"][0]["text"]) if "content" in result else result
        except (KeyError, ValueError, TypeError, IndexError):
            raise RpcError(f"{name} returned an unexpected response") from None


def lean_without_comments(source):
    """Replace comments with whitespace while retaining source offsets and strings."""
    regular = re.compile(r'"(?:\\.|[^"\\])*"|/-|--[^\n]*', re.S)
    nested = re.compile(r"/-|-/")
    result = list(source)
    offset = 0
    while match := regular.search(source, offset):
        offset = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = nested.search(source, offset)
                if marker is None:
                    raise ValueError("unclosed Lean block comment")
                depth += 1 if marker[0] == "/-" else -1
                offset = marker.end()
        elif match[0].startswith('"'):
            continue
        result[match.start():offset] = ["\n" if char == "\n" else " " for char in source[match.start():offset]]
    return "".join(result)


def template_sections(inbox):
    sections = {}
    for part in re.split(r"(?m)(?=^## )", inbox):
        task = re.search(r"\bL-erdos-p\d+\b", part.split("```lean", 1)[0])
        epoch = re.search(r"\bepoch[ `]+(\d+)", part.split("```lean", 1)[0], re.I)
        for template in re.findall(r"(?ms)^```lean\s*\n(.*?)^```", part):
            node = re.search(r"^namespace ProofMesh\.Node_(\w+)$", template, re.M)
            if task and epoch and node:
                sections[node[1]] = {"task_id": task[0], "lease_epoch": int(epoch[1]), "template": template}
    return sections


def prepare(source, node, frozen):
    clean = lean_without_comments(source)
    masked_strings = re.sub(r'"(?:\\.|[^"\\])*"', '""', clean)
    if SPECIAL.search(masked_strings) or re.search(r"^\s*#print\b", masked_strings, re.M):
        raise ValueError("source contains a placeholder or an executable/non-proof Lean command")
    frozen_goal = GOAL.search(frozen)
    source_goal = GOAL.search(clean)
    end_of_statement = re.search(r":=\s*by\s+sorry\s*\n", frozen)
    if not frozen_goal or not source_goal or not end_of_statement:
        raise ValueError("could not locate the frozen goal and candidate theorem")
    frozen_statement = frozen[frozen_goal.start():end_of_statement.start()]
    expected = TOKENS.findall(frozen_statement)
    source_tokens = TOKENS.finditer(clean, source_goal.start())
    for token in expected:
        actual = next(source_tokens, None)
        if actual is None or actual[0] != token:
            raise ValueError("candidate theorem differs from the frozen statement")
    delimiter = next(source_tokens, None)
    if delimiter is None or delimiter[0] != ":=":
        raise ValueError("missing frozen proof delimiter")
    namespace = f"ProofMesh.Node_{node}"
    opening = re.search(rf"^namespace {re.escape(namespace)}\s*$", clean, re.M)
    closing = re.search(rf"^end {re.escape(namespace)}[ \t]*(?:\n\s*end)?\s*\Z", clean, re.M)
    if not opening or not closing or not opening.end() <= source_goal.start() < closing.start():
        raise ValueError("candidate is not wrapped in the frozen namespace")
    imports = IMPORT.findall(clean)
    if sorted(set(imports)) != sorted(set(IMPORT.findall(frozen))):
        raise ValueError("candidate imports differ from the frozen template")
    prefix = clean[:opening.start()]
    last_section = re.search(r"(?m)^section[ \t]*\s*\Z", prefix)
    if last_section:
        prefix = prefix[:last_section.start()]
    outside = IMPORT.sub("", prefix).strip()
    outside_helpers = ""
    if outside:
        outer_namespace = re.match(r"namespace ([\w.]+)\b", outside)
        if not outer_namespace or not re.search(rf"(?m)^end {re.escape(outer_namespace[1])}[ \t]*\Z", outside):
            raise ValueError("unexpected Lean declarations outside the frozen namespace")
        start = prefix.index(outside.splitlines()[0])
        outside_helpers = source[start:len(prefix)].strip()
    helpers = "\n\n".join(part for part in (outside_helpers, source[opening.end():source_goal.start()].strip()) if part)
    proof = source[delimiter.end():closing.start()].strip()
    if re.search(r"(?m)^section\s*\Z", helpers) and re.search(r"(?m)^end\s*\Z", proof):
        helpers = re.sub(r"(?m)^section\s*\Z", "", helpers).rstrip()
        proof = re.sub(r"(?m)^end\s*\Z", "", proof).rstrip()
    if not proof:
        raise ValueError("empty proof body")
    wrapper = frozen[:frozen_goal.start()] + helpers + "\n" + frozen_statement + " :=\n" + proof
    wrapper += f"\n#print axioms goal\nend {namespace}\nend\n"
    return helpers, proof, wrapper


def check_host_options(source):
    clean = lean_without_comments(source)
    invalid = []
    for match in HOST_OPTION.finditer(clean):
        limit = HOST_OPTION_LIMITS[match[1]]
        if not 1 <= int(match[2]) <= limit:
            line = source.count("\n", 0, match.start(1)) + 1
            invalid.append(f"原稿第 {line} 行 {match[1]}={match[2]}，ProofMesh 允许 1 至 {limit}。")
    if invalid:
        raise ValueError("\n".join(invalid))


def run_lean(args, text):
    env = os.environ.copy()
    env["PATH"] = str(args.lean_bin) + os.pathsep + env["PATH"]
    env.pop("PROOFMESH_TOKEN", None)
    with tempfile.TemporaryDirectory(dir=args.state_dir) as directory:
        source = Path(directory) / "VerifyProof.lean"
        source.write_text(text, encoding="utf-8")
        try:
            proc = subprocess.run(
                [str(args.lean_bin / "lake.exe"), "env", "lean", "-j1", "-M8192", "-T400000",
                 "-DautoImplicit=false", "-DwarningAsError=true", "-DmaxErrors=500", "--trust=0", str(source)],
                cwd=args.lean_project, env=env, capture_output=True, text=True, encoding="utf-8",
                errors="replace", timeout=900,
            )
        except subprocess.TimeoutExpired as exc:
            output = b"\n".join(part or b"" for part in (exc.stdout, exc.stderr)).decode("utf-8", errors="replace")
            return False, f"Local Lean timed out\n{output}"
    output = proc.stdout + proc.stderr
    match = re.search(r"\.goal' depends on axioms:\s*\[([^\]]*)\]", output)
    standard = match is not None and {a.strip() for a in match[1].split(",") if a.strip()} <= AXIOMS
    axiom_free = bool(re.search(r"\.goal' does not depend on any axioms", output))
    return proc.returncode == 0 and (standard or axiom_free), f"Lean exit {proc.returncode}\n{output}"


def draft_candidates(relay, owned):
    chosen = {}
    for path in (relay / "outbox").glob("*.lean"):
        match = NAME.fullmatch(path.name)
        if not match or match["node"] not in owned or owned[match["node"]]["task_id"] != match["task"]:
            continue
        order = (int(match["version"] or 0), match["revision"] or "", path.stat().st_mtime_ns, path.name)
        if match["node"] not in chosen or order > chosen[match["node"]][0]:
            chosen[match["node"]] = order, path
    return [path for _, path in sorted(chosen.values(), reverse=True)]


def state_key(digest, lease):
    return f"{lease['node_id']}:{lease['lease_epoch']}:{digest}"


def live_leases(client, member, templates, args):
    response = client.call("list_active_leases")
    if response.get("member_id") != member or not isinstance(response.get("leases"), list):
        raise RpcError("Authenticated ProofMesh member or lease response did not match")
    owned = {}
    for lease in response["leases"]:
        node = lease["node_id"] if lease.get("lease_type") == "node" else None
        if not node or node not in templates or lease["task_id"] not in args.tasks:
            continue
        agent = lease["agent_id"]
        status = client.call("get_lease_status", node_id=node, agent_id=agent)
        epoch = status.get("lease_epoch")
        if not status.get("lease_active") or epoch != templates[node]["lease_epoch"] or templates[node]["task_id"] != lease["task_id"]:
            continue
        lease.update(lease_epoch=epoch, expires_at=status["lease_expires_at"])
        if not args.dry_run and lease["expires_at"] - time.time() < args.renew_threshold_sec:
            updated = client.call("renew_lease", node_id=node, agent_id=agent)
            lease["expires_at"] = updated["lease_expires_at"]
            log(f"Renewed {node}, epoch {epoch}")
        owned[node] = lease
    return owned, response["counts"]["node"]


def handoff(relay, state):
    inbox_path = relay / "inbox.md"
    current = inbox_path.read_text(encoding="utf-8")
    templates = template_sections(current)
    for node, claimed in state.get("claims", {}).items():
        if templates.get(node, {}).get("lease_epoch", 0) >= claimed["lease_epoch"]:
            continue
        imports = ", ".join(claimed.get("allowed_imports", []))
        prelude = claimed.get("shared_prelude") or "（空）"
        expiry = datetime.fromtimestamp(claimed["lease_expires_at"], timezone.utc).astimezone().isoformat(timespec="seconds")
        entry = (f"\n\n## {node}\n\n- Task ID `{claimed['task_id']}`，Node ID `{node}`，"
                 f"冻结 v{claimed['version']}，epoch `{claimed['lease_epoch']}`，到期 `{expiry}`。\n"
                 f"- 允许导入 `{imports}`。\n- shared_prelude\n\n```lean\n{prelude}\n```\n"
                 + ("- 沿用 Erdős 411 已核验的因子排除和窄区间证书。\n" if claimed['task_id'] == 'L-erdos-p411'
                    else "- 继续核验当前 `outbox/` 中与本节点匹配的最新稿件。\n")
                 +
                 f"- 回传 `outbox/{claimed['task_id']}__{node}.lean`。\n\n"
                 f"```lean\n{claimed['template'].rstrip()}\n```\n")
        atomic_write(inbox_path, current.rstrip() + entry)
        current = inbox_path.read_text(encoding="utf-8")
        log(f"Gemini handoff written for {node}")
    return template_sections(current)


def persist_claim(client, member, state, args, node):
    result = client.call("claim_node", node_id=node, agent_id=member, ready_only=True)
    if result.get("node_id") != node or not result.get("template") or not result.get("lease_epoch"):
        raise RpcError(f"Claim receipt missing required fields for {node}")
    state.setdefault("claims", {})[node] = {key: result[key] for key in (
        "task_id", "template", "lease_epoch", "lease_expires_at", "version", "allowed_imports", "shared_prelude",
    )}
    save_json(args.state_dir / "state.json", state)
    handoff(args.relay_dir, state)
    log(f"Claimed {node}, epoch {result['lease_epoch']}")


def claim_one(client, member, state, args, templates, leases):
    if args.no_auto_claim:
        return
    drafts_by_task = {}
    for file in draft_candidates(args.relay_dir, templates):
        target = NAME.fullmatch(file.name)
        task, node = target["task"], target["node"]
        if task not in args.tasks or node in leases:
            continue
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        rejected = {"failed_compile", "rejected", "verified_and_archived"}
        if any(record.get("node_id") == node and record.get("digest") == digest and record.get("status") in rejected
               for record in state.get("proofs", {}).values()):
            continue
        drafts_by_task.setdefault(task, []).append(node)
    ready_by_task = {}
    for task, nodes in drafts_by_task.items():
        ready_by_task[task] = client.call("list_open_nodes", task_id=task, ready_only=True)
        ready = {entry["node_id"] for entry in ready_by_task[task] if entry.get("status") == "OPEN"}
        for node in nodes:
            if node in ready:
                persist_claim(client, member, state, args, node)
                return
    if "L-erdos-p411" not in args.tasks:
        return
    candidates = ready_by_task.get("L-erdos-p411")
    if candidates is None:
        candidates = client.call("list_open_nodes", task_id="L-erdos-p411", ready_only=True)
    available = {entry["node_id"]: entry for entry in candidates if entry.get("status") == "OPEN"}
    other_narrow = []
    for node in available:
        interval = re.fullmatch(r"p411_p37_q(\d+)_(\d+)", node)
        if re.fullmatch(r"p411_p37_q1307_r\d+", node) or (interval and 0 <= int(interval[2]) - int(interval[1]) <= 500):
            other_narrow.append(node)
    for node in dict.fromkeys(PRIORITIES + sorted(other_narrow)):
        if node not in available or node in templates or node in state.get("claims", {}):
            continue
        persist_claim(client, member, state, args, node)
        return


def preserve_new_leases(client, state, args, owned):
    for node, claim in state.get("claims", {}).items():
        lease = owned.get(node)
        if not lease or claim.get("checkpoint_saved") or lease["lease_epoch"] != claim["lease_epoch"]:
            continue
        reply = client.call("save_checkpoint", agent_id=lease["agent_id"], node_id=node, release=False,
                            note="The frozen goal and latest draft were matched in the Gemini relay. Check the draft and its axiom dependencies with strict Lean locally, then submit only a kernel-verified complete proof.")
        if reply.get("saved") is not True:
            raise RpcError(f"Checkpoint not acknowledged for {node}")
        claim["checkpoint_saved"] = True
        save_json(args.state_dir / "state.json", state)


def checkpoint(args, leases, records, templates):
    path = args.relay_dir / "proofmesh-starred-checkpoint.md"
    heartbeat = datetime.fromtimestamp(int(time.time()) // 300 * 300, timezone.utc).astimezone().isoformat(timespec="minutes")
    mode = "Gemini 云端核验、ProofMesh 正式复核" if args.verification_mode == "cloud" else "本机严格核验"
    lines = [BEGIN, "## 本机守护进程", "", f"- 最近轮询时段 `{heartbeat}`。活跃接力租约 {len(leases)} 个。", f"- 当前模式 {mode}。"]
    for lease in sorted(leases.values(), key=lambda item: item["node_id"]):
        time_local = datetime.fromtimestamp(lease["expires_at"], timezone.utc).astimezone().isoformat(timespec="seconds")
        lines.append(f"- `{lease['task_id']}` / `{lease['node_id']}`，epoch {lease['lease_epoch']}，到期 `{time_local}`。")
    for record in list(records.values())[-20:]:
        label = record["status"]
        receipt = record.get("job_id") or record.get("submission_id") or record.get("diagnostic", "")
        lines.append(f"- `{record['file']}` · {label} · `{receipt}`。")
    unleased = {node: template for node, template in templates.items() if node not in leases and template['task_id'] in args.tasks}
    for draft in draft_candidates(args.relay_dir, unleased)[:5]:
        diagnosis = f"offline_{draft.stem}.txt"
        checked = (args.relay_dir / "inbox-support" / diagnosis).is_file()
        extra = f" 本机诊断 `{diagnosis}`。" if checked else ""
        lines.append(f"- `{draft.name}` · 当前无对应租约，等待 ProofMesh 开放。{extra}")
    new_section = "\n".join(lines + [END])
    old = path.read_text(encoding="utf-8")
    pattern = re.compile(re.escape(BEGIN) + ".*?" + re.escape(END), re.S)
    content = pattern.sub(lambda match: new_section, old) if pattern.search(old) else old.rstrip() + "\n\n" + new_section + "\n"
    if content != old:
        atomic_write(path, content)


def record_result(args, record, response):
    result = response.get("result") or response
    if response.get("status") == "DONE" and result.get("ok") is True and result.get("compiler_checked") is not False:
        archive_verified(args, record)
        return
    if response.get("status") not in ("DONE", "FAILED", "CANCELLED"):
        raise RpcError("Verification did not return a final result")
    if result.get("retryable") or result.get("execution_class") == "WORKER_ENV_FAULT":
        if record["attempt"] >= args.max_retries:
            record["status"] = "retry_exhausted"
        else:
            record["status"] = "retry_pending"
            record["retry_at"] = time.time() + min(60 * 2 ** (record["attempt"] - 1), 900)
    else:
        record["status"] = "rejected"
    diagnostic = f"remote_{Path(record['file']).stem}.json"
    save_json(args.relay_dir / "inbox-support" / diagnostic, response)
    record["diagnostic"] = diagnostic
    log(f"{record['node_id']}: {record['status']}")


def archive_verified(args, record):
    source = args.relay_dir / "outbox" / record["file"]
    recovered = args.state_dir / "drafts" / (record["digest"] + ".lean")
    destination = args.relay_dir / "completed" / source.name
    if destination.exists() and hashlib.sha256(destination.read_bytes()).hexdigest() != record["digest"]:
        destination = destination.with_stem(destination.stem + "-" + record["digest"][:12])
    if not destination.exists():
        shutil.copyfile(recovered, destination)
    if hashlib.sha256(destination.read_bytes()).hexdigest() != record["digest"]:
        raise OSError("Archived proof hash mismatch")
    if source.exists() and hashlib.sha256(source.read_bytes()).hexdigest() == record["digest"]:
        source.unlink()
    record.update(status="verified_and_archived", archived_to=destination.name)
    log(f"ProofMesh verified {record['node_id']} ({record.get('job_id')}); archive {destination.name}")


def advance_submission(client, args, state, record, owned, templates):
    if record["status"] == "pending":
        response = client.call("get_verification_job", job_id=record["job_id"])
        if response.get("pending") or response.get("status") in ("QUEUED", "RUNNING"):
            return
        record_result(args, record, response)
        save_json(args.state_dir / "state.json", state)
        return
    node = record["node_id"]
    lease = owned.get(node)
    if not lease or lease["lease_epoch"] != record["lease_epoch"] or time.time() < record.get("retry_at", 0):
        return
    if lease["expires_at"] < time.time() + 25:
        return
    if record["status"] != "submitting":
        record["attempt"] += 1
        record["submission_id"] = f"relay-{node}-e{record['lease_epoch']}-{record['digest'][:16]}-a{record['attempt']}"
        record["status"] = "submitting"
        save_json(args.state_dir / "state.json", state)
    snapshot = args.state_dir / "drafts" / (record["digest"] + ".lean")
    helpers, proof, _ = prepare(snapshot.read_text(encoding="utf-8-sig"), node, templates[node]["template"])
    response = client.call("submit_proof", node_id=node, agent_id=lease["agent_id"], helpers=helpers,
                           proof_body=proof, lease_epoch=record["lease_epoch"], submission_id=record["submission_id"], wait_seconds=0)
    if response.get("job_id"):
        record["job_id"] = response["job_id"]
    if record.get("job_id") and (response.get("pending") or response.get("status") in ("QUEUED", "RUNNING")):
        record["status"] = "pending"
        log(f"Submitted {node}: {record['job_id']}")
    else:
        record_result(args, record, response)
    save_json(args.state_dir / "state.json", state)


@contextmanager
def single_instance(directory, name="daemon.lock", blocking=False):
    import msvcrt

    with (directory / name).open("a+b") as lock:
        lock.seek(0)
        while True:
            try:
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
                break
            except OSError:
                if not blocking:
                    raise
                time.sleep(2)
        try:
            yield
        finally:
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)


def check_serial(args, wrapper):
    with single_instance(args.state_dir, "lean-worker.lock", blocking=True):
        return run_lean(args, wrapper)


def check_draft_only(args):
    path = args.check_draft.resolve()
    if path.parent != (args.relay_dir / "outbox").resolve():
        raise ValueError("--check-draft expects a draft directly in the relay outbox")
    target = NAME.fullmatch(path.name)
    templates = template_sections((args.relay_dir / "inbox.md").read_text(encoding="utf-8"))
    if not target or target["node"] not in templates or target["task"] != templates[target["node"]]["task_id"]:
        raise ValueError("The file has no matching frozen ProofMesh template")
    source = path.read_bytes()
    _, _, wrapper = prepare(source.decode("utf-8-sig").replace("\r\n", "\n"), target["node"], templates[target["node"]]["template"])
    args.state_dir.mkdir(parents=True, exist_ok=True)
    ok, output = check_serial(args, wrapper)
    report = f"File: {path.name}\nSHA256: {hashlib.sha256(source).hexdigest()}\nLocal verification: {'PASS' if ok else 'FAIL'}\n\n{output}"
    destination = args.relay_dir / "inbox-support" / f"offline_{path.stem}.txt"
    atomic_write(destination, report)
    log(f"{'PASS' if ok else 'FAIL'} {path.name}. Diagnostics: {destination}")
    return 0 if ok else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relay-dir", type=Path, required=True)
    parser.add_argument("--lean-project", type=Path)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--state-dir", type=Path, default=Path(os.environ["LOCALAPPDATA"]) / "ProofMeshRelay")
    parser.add_argument("--log-file", type=Path)
    parser.add_argument("--check-draft", type=Path, help="Strictly check one matching draft without contacting ProofMesh")
    parser.add_argument("--verification-mode", choices=("local", "cloud"))
    parser.add_argument("--tasks", nargs="+", default=TASKS)
    parser.add_argument("--poll-seconds", type=int, default=60)
    parser.add_argument("--renew-threshold-sec", type=int, default=1200)
    parser.add_argument("--max-leases", type=int, default=5)
    parser.add_argument("--max-retries", type=int, default=12)
    parser.add_argument("--no-auto-claim", action="store_true")
    parser.add_argument("--once", action="store_true")
    parser.add_argument("--dry-run", action="store_true", help="Read-only authentication, lease, and queue check")
    args = parser.parse_args()
    if args.log_file and not args.dry_run:
        if args.log_file.exists() and args.log_file.stat().st_size > 8_000_000:
            args.log_file.replace(args.log_file.with_suffix(".previous.log"))
        sys.stdout = sys.stderr = args.log_file.open("a", encoding="utf-8", buffering=1)
    if not args.state_dir.is_absolute() or args.state_dir.resolve().is_relative_to(args.relay_dir.resolve()):
        parser.error("--state-dir must be an absolute local path outside the synced relay directory")
    config = read_json(args.state_dir / "config.json")
    args.verification_mode = args.verification_mode or config.get("verification_mode", "local")
    if args.verification_mode not in {"local", "cloud"}:
        parser.error("verification_mode must be local or cloud")
    if args.lean_project is None or not (args.lean_project / "lean-toolchain").is_file():
        args.lean_project = Path(config["lean_project"]) if config.get("lean_project") else None
    if args.lean_bin is None and config.get("lean_bin"):
        args.lean_bin = Path(config["lean_bin"])
    if args.verification_mode == "local" or args.check_draft:
        if args.lean_bin is None or args.lean_project is None:
            parser.error("Set --lean-bin and --lean-project or use the local config.json")
        if not (args.lean_bin / "lake.exe").is_file() or not (args.lean_project / "lean-toolchain").is_file():
            parser.error("Set --lean-bin and --lean-project to the installed Lake toolchain and project")
    if args.check_draft:
        return check_draft_only(args)
    member, token = local_profile()
    client = Client(token)
    if args.dry_run:
        templates = template_sections((args.relay_dir / "inbox.md").read_text(encoding="utf-8"))
        leases, count = live_leases(client, member, templates, args)
        log(f"Read-only check: authenticated {member}; {len(leases)} relay leases of {count} member node leases")
        for node, lease in leases.items():
            log(f"{node}: epoch {lease['lease_epoch']}")
        for file in draft_candidates(args.relay_dir, leases):
            log(f"Queued for {args.verification_mode} verification: {file.name}")
        return

    args.state_dir.mkdir(parents=True, exist_ok=True)
    (args.state_dir / "drafts").mkdir(exist_ok=True)
    state_path = args.state_dir / "state.json"
    with single_instance(args.state_dir), ThreadPoolExecutor(max_workers=1) as worker:
        state = read_json(state_path)
        records = state.setdefault("proofs", {})
        if args.verification_mode == "cloud":
            for record in records.values():
                if record["status"] == "checking":
                    record["status"] = "awaiting_cloud_review"
            save_json(state_path, state)
        local_check = None
        next_claim_scan = 0
        log(f"Live relay started as {member}, watching {', '.join(args.tasks)} ({args.verification_mode} verification)")
        while True:
            cycle_started = time.monotonic()
            try:
                templates = handoff(args.relay_dir, state)
                leases, count = live_leases(client, member, templates, args)
                preserve_new_leases(client, state, args, leases)
                log(f"Tracking {len(leases)} relay leases of {count} member node leases")
                if local_check and (args.once or local_check[1].done()):
                    record, future = local_check
                    local_check = None
                    ok, output = future.result()
                    unleased = record["lease_epoch"] == 0
                    record["status"] = ("ready_local_only" if unleased else "ready") if ok else "failed_compile"
                    prefix = "offline" if unleased else "diag"
                    diag = f"{prefix}_{Path(record['file']).stem}.txt"
                    report = f"File: {record['file']}\nSHA256: {record['digest']}\nLocal verification: {'PASS' if ok else 'FAIL'}\n\n{output}"
                    atomic_write(args.relay_dir / "inbox-support" / diag, report)
                    record["diagnostic"] = diag
                    save_json(state_path, state)
                    log(f"Local check {record['status']}: {record['file']}")
                for record in records.values():
                    if record["status"] in {"ready", "submitting", "pending", "retry_pending"}:
                        try:
                            advance_submission(client, args, state, record, leases, templates)
                        except RpcError as exc:
                            message = str(exc)
                            if message.startswith("submit_proof rejected:") and "unbalanced 'end'" in message:
                                record.update(status="rejected", error=message)
                                save_json(state_path, state)
                            log(message)
                if local_check is None:
                    busy = {record["node_id"] for record in records.values() if record["status"] in {"ready", "submitting", "pending", "retry_pending"}
                            and leases.get(record["node_id"], {}).get("lease_epoch") == record["lease_epoch"]}
                    audit_only = {node: template for node, template in templates.items() if node not in leases
                                  and template['task_id'] in args.tasks and template['task_id'] != 'L-erdos-p411'}
                    live_drafts = draft_candidates(args.relay_dir, leases)
                    offline_drafts = [] if args.verification_mode == "cloud" else [
                        path for path in draft_candidates(args.relay_dir, audit_only) if time.time() - path.stat().st_mtime < 8 * 3600]
                    for file in live_drafts + offline_drafts:
                        node = NAME.fullmatch(file.name)["node"]
                        if node in busy:
                            continue
                        raw = file.read_bytes()
                        digest = hashlib.sha256(raw).hexdigest()
                        if config.get("require_bridge_pass") and args.verification_mode == "cloud":
                            bridge = read_json(args.relay_dir / "server-results" / ".local_lean_bridge_state.json")
                            result = bridge.get("processed", {}).get(f"outbox/{file.name}", {})
                            if result.get("status") != "PASS" or result.get("sha256") != digest:
                                continue
                        lease = leases.get(node, {"node_id": node, "lease_epoch": 0})
                        key = state_key(digest, lease)
                        if key in records and records[key]["status"] not in {"checking", "awaiting_cloud_review"}:
                            continue
                        # A prior live check of these exact bytes also covers an offline audit.
                        if lease["lease_epoch"] == 0 and any(r.get("digest") == digest and r.get("status") not in {"checking", "submitting"}
                                                             for r in records.values() if r.get("node_id") == node):
                            continue
                        record = {"status": "checking", "file": file.name, "node_id": node, "digest": digest,
                                  "lease_epoch": lease["lease_epoch"], "attempt": 0}
                        records[key] = record
                        try:
                            text = raw.decode("utf-8-sig").replace("\r\n", "\n")
                            _, _, wrapper = prepare(text, node, templates[node]["template"])
                            if args.verification_mode == "cloud":
                                check_host_options(text)
                        except ValueError as exc:
                            record["status"] = "failed_compile"
                            prefix = "diag" if lease["lease_epoch"] else "offline"
                            diag = f"{prefix}_{file.stem}.txt"
                            record["diagnostic"] = diag
                            atomic_write(args.relay_dir / "inbox-support" / diag, str(exc) + "\n")
                            save_json(state_path, state)
                            log(f"Local source check failed for {file.name}: {exc}")
                            continue
                        (args.state_dir / "drafts" / (digest + ".lean")).write_bytes(raw)
                        if args.verification_mode == "cloud":
                            record["status"] = "ready"
                            save_json(state_path, state)
                            log(f"Queued Gemini draft for ProofMesh verification: {file.name}")
                            continue
                        wrapper_digest = hashlib.sha256(wrapper.encode("utf-8")).hexdigest()
                        record["wrapper_digest"] = wrapper_digest
                        prior = records.get(state_key(digest, {"node_id": node, "lease_epoch": 0}), {})
                        if lease["lease_epoch"] and prior.get("status") == "ready_local_only" and prior.get("wrapper_digest") == wrapper_digest:
                            record["status"] = "ready"
                            record["diagnostic"] = prior["diagnostic"]
                            save_json(state_path, state)
                            log(f"Reused strict local verification for {file.name}")
                            continue
                        save_json(state_path, state)
                        local_check = record, worker.submit(check_serial, args, wrapper)
                        log(f"Started strict Lean check for {file.name}")
                        break
                checkpoint(args, leases, records, templates)
                if count < args.max_leases and time.monotonic() >= next_claim_scan:
                    next_claim_scan = time.monotonic() + 300
                    claim_one(client, member, state, args, templates, leases)
                if args.once and local_check is None:
                    return
            except (OSError, ValueError, RpcError) as exc:
                log(str(exc))
                if args.once:
                    raise SystemExit(1) from None
            time.sleep(max(1, args.poll_seconds - (time.monotonic() - cycle_started)))


if __name__ == "__main__":
    sys.exit(main())
