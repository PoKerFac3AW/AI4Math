"""Blue's stdio launcher for an existing ProofMesh provider slot."""
import json
import os
import sys
from pathlib import Path
from urllib.parse import urlsplit

import proofmesh_client

def main():
    if len(sys.argv) != 2 or sys.argv[1] not in {"1", "2", "3", "4"}:
        raise SystemExit("Specify one of the four existing slots, 1-4.")
    slot = sys.argv[1]
    argv = proofmesh_client.load_server()
    if len(argv) != 5 or argv[3] != "mcp":
        raise SystemExit("Unexpected existing ProofMesh stdio configuration.")
    sys.path.insert(0, argv[2])
    from proofmesh import client_setup, mcp_stdio

    profile = Path(argv[4])
    config = json.loads((profile / "profile.json").read_text(encoding="utf-8-sig"))
    host = config["host"].rstrip("/")
    parsed = urlsplit(host)
    if parsed.scheme != "https" or parsed.hostname != "proofmesh.goldbach.tech" or parsed.path or parsed.username or parsed.password or parsed.query or parsed.fragment:
        raise SystemExit("Configured profile does not use the expected official HTTPS Host.")
    os.environ["PROOFMESH_TOKEN"] = client_setup.read_credential(profile, config)
    sys.argv = [sys.argv[0], "--url", host + "/mcp", "--agent-slot", slot]
    return mcp_stdio.main()

if __name__ == "__main__":
    raise SystemExit(main())
