"""Run this project's skeptic with the last free Codex slot reserved for queued review."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(os.environ['LOCALAPPDATA']) / 'Programs/Relic/plugins/relic'))
from relic_core import research_calls as calls, research, research_budget
from relic_core.store import Store

ORG, PROJECT = 'org_d621f5', 'main'
running_on = calls.running_on


def occupied(store, account):
    count = running_on(store, account)
    reviewer = calls.runner_row(store, ORG, PROJECT, 'reviewer')
    if not reviewer or not reviewer['alive'] or reviewer['state'] not in ('waiting', 'starting', 'running'):
        return count
    if reviewer['state'] == 'waiting' and 'already run on this account' not in reviewer['reason']:
        return count
    project = research.get_project(store, ORG, PROJECT)
    if calls.seat_config(project, 'reviewer')['account'] != account:
        return count
    limit = int(research_budget.rule_for(project, account)['max_concurrent'])
    if count != limit - 1:
        return count
    latest = calls.calls(store, ORG, PROJECT, 'reviewer', limit=1)
    if latest and latest[0]['status'] == 'started':
        return count
    return count + 1


if __name__ == '__main__':
    # Only this process uses the reservation. Relic still enforces its budget and pauses.
    calls.running_on = occupied
    calls.run(Store(), ORG, PROJECT, 'skeptic', mode='continuous')
