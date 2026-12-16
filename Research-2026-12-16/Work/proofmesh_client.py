import argparse
import json
import os
import re
from pathlib import Path
from queue import Empty, Queue
import subprocess
from threading import Thread
import tomllib


def load_server():
    config_path = Path.home() / ".codex" / "config.toml"
    servers = tomllib.loads(config_path.read_text(encoding="utf-8-sig"))["mcp_servers"]
    matches = [settings for name, settings in servers.items()
               if name.startswith("proofmesh") and settings.get("enabled", True)]
    if len(matches) != 1:
        raise RuntimeError("Expected one enabled ProofMesh connection")
    settings = matches[0]
    command = Path(settings["command"])
    args = settings["args"]
    if command.name.lower() != "python.exe" or not command.is_file():
        raise RuntimeError("Configured ProofMesh client did not resolve to local Python")
    if len(args) < 2 or args[0] != "-I" or Path(args[1]).name != "client.pyz":
        raise RuntimeError("Unexpected ProofMesh client entry point")
    if not Path(args[1]).is_file():
        raise RuntimeError("Configured ProofMesh client archive is missing")
    return [str(command), *args]


def read_stdout(pipe, queue):
    for line in pipe:
        try:
            queue.put(json.loads(line))
        except json.JSONDecodeError:
            continue
    queue.put(None)


def invoke(mode, name, arguments):
    replies = Queue()
    with subprocess.Popen(
        load_server(),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        encoding="utf-8",
        env={**os.environ, "PYTHONUTF8": "1"},
    ) as process:
        Thread(target=read_stdout, args=(process.stdout, replies), daemon=True).start()

        def send(method, params=None, request_id=None):
            message = {"jsonrpc": "2.0", "method": method}
            if params is not None:
                message["params"] = params
            if request_id is not None:
                message["id"] = request_id
            process.stdin.write(json.dumps(message, ensure_ascii=False) + "\n")
            process.stdin.flush()

        def receive(request_id, timeout):
            try:
                while (reply := replies.get(timeout=timeout)) is not None:
                    if reply.get("id") == request_id:
                        return reply
            except Empty as exc:
                raise TimeoutError("ProofMesh response timed out") from exc
            raise RuntimeError("ProofMesh connection closed before its reply")

        try:
            send("initialize", {"protocolVersion": "2024-11-05", "capabilities": {},
                "clientInfo": {"name": "Codex", "version": "1"}}, 1)
            result = receive(1, 35)
            if "error" in result:
                error = result["error"]
                detail = str(error.get("message", ""))
                detail = re.sub(r"(?:Bearer\s+)?[A-Za-z0-9_.-]{24,}", "[redacted]", detail)
                raise RuntimeError(f"ProofMesh initialization failed ({error.get('code')}): {detail[:300]}")
            send("notifications/initialized")
            if mode == "call":
                send("tools/call", {"name": name, "arguments": arguments}, 2)
                result = receive(2, 120)
            else:
                send("tools/list", request_id=2)
                result = receive(2, 35)
                if mode == "schema":
                    result = [tool for tool in result.get("result", {}).get("tools", [])
                              if tool["name"] in name.split(",")]
                else:
                    result = {"server": result.get("result", {}).get("meta", {}).get("name", "ProofMesh"),
                              "tools": [tool["name"] for tool in result.get("result", {}).get("tools", [])]}
            print(json.dumps(result, ensure_ascii=False))
        finally:
            process.kill()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("list", "schema", "call"))
    parser.add_argument("name", nargs="?")
    parser.add_argument("--arguments", type=Path)
    args = parser.parse_args()
    data = json.loads(args.arguments.read_text(encoding="utf-8-sig")) if args.arguments else {}
    invoke(args.mode, args.name, data)
