import json
import os
import re
import socket
import subprocess
import time
import urllib.error
import urllib.request
from pathlib import Path
from textwrap import dedent, indent


ROOT = Path(__file__).resolve().parent
LEAN_PROJECT = Path.home() / '.codex/worktrees/ai4math-normalized-budget/goldbach-work/lean'
LEAN = next(ROOT.glob('lean-*/bin/lean.exe'))
SERVER = next((ROOT / 'llama').rglob('llama-server.exe'))
MODEL_FILES = {
    'kimina': 'Kimina-Prover-RL-1.7B.Q4_K_M.gguf',
    'pythagoras': 'Pythagoras-Prover-4B.q4_k_m.gguf',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BLOCK = re.compile(r'```(?:lean(?:\s*4)?|tactics?)?[ \t]*\r?\n(.*?)```', re.S | re.I)
FORBIDDEN = re.compile(
    r'\b(?:sorry|admit|sorryAx|unsafe|run_tac|run_elab|native_decide|elab|macro|IO|Lean|'
    r'import|axiom|def|theorem|lemma|example|namespace|set_option)\b|[#`"“”]', re.I
)
HOLE = re.compile(r'(?m)^([ ]+)sorry[ ]*$')


def smoke(statement):
    return f'import Mathlib\nnamespace Benchmark\ntheorem goal : {statement} := by\n  sorry\nend Benchmark\n'


def cases():
    yield 'nat_le', smoke('∀ n : ℕ, n ≤ n + 1'), 'intro n\nomega'
    yield 'square', smoke('∀ x y : ℤ, (x + y)^2 = x^2 + 2*x*y + y^2'), 'intro x y\nring'
    for folder, filename in [
        ('odd_perfect', 'proofmesh-opn-red-b-claim-9.json'),
        ('erdos195', 'proofmesh-first-claim.json'),
        ('erdos629', 'proofmesh-p629-claim-14.json'),
    ]:
        record = json.loads((ROOT.parent / filename).read_text(encoding='utf-8-sig'))
        yield folder, record['template'], None


def tactic_body(output):
    output = output.rsplit('</think>', 1)[-1].strip()
    blocks = BLOCK.findall(output)
    body = (blocks[-1] if blocks else output).strip('\r\n')
    declaration = re.search(r'(?m)^[ \t]*(?:theorem|lemma)\s+goal\b', body)
    if declaration:
        body = re.split(r'(?m)^end(?:\s+[^\n]+)?\s*$', body[declaration.start():], maxsplit=1)[0]
    header = re.match(r'\s*(?:(?:theorem|lemma)\s+goal\b.*?:=\s*)?by\b', body, re.S)
    if header:
        body = body[header.end():]
    body = dedent(body.strip('\r\n')).strip()
    if not body or FORBIDDEN.search(body):
        raise ValueError('empty, incomplete, or unsupported tactic output')
    return body


def verify(template, body, path):
    (hole,) = list(HOLE.finditer(template))
    (namespace,) = re.findall(r'(?m)^namespace ([\w.]+)$', template)
    theorem = f'{namespace}.goal'
    path.write_text(template[:hole.start()] + indent(body, hole[1]) + template[hole.end():]
                    + f'\n#print axioms {theorem}\n', encoding='utf-8')
    build_dirs = [p / '.lake/build/lib/lean' for p in (LEAN_PROJECT / '.lake/packages').iterdir()]
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(str(p) for p in build_dirs if p.is_dir())}
    start = time.monotonic()
    try:
        result = subprocess.run([str(LEAN), '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', str(path)],
                                cwd=LEAN_PROJECT, env=env, capture_output=True, text=True,
                                encoding='utf-8', errors='replace', timeout=150)
        log = result.stdout + result.stderr
    except subprocess.TimeoutExpired:
        return False, 'Lean timeout', time.monotonic() - start
    match = re.search(re.escape(f"'{theorem}' depends on axioms: [") + r'([^\]]*)\]', log)
    clean = match is not None and {x.strip() for x in match[1].split(',')} <= ALLOWED_AXIOMS
    clean = clean or f"'{theorem}' does not depend on any axioms" in log
    return result.returncode == 0 and clean, log, time.monotonic() - start


def request(url, data=None, timeout=15):
    payload = json.dumps(data).encode() if data else None
    req = urllib.request.Request(url, data=payload, headers={'Content-Type': 'application/json'})
    with urllib.request.urlopen(req, timeout=timeout) as response:
        return json.load(response)


def run_case(url, template, destination, budget=512):
    prompt = 'Complete the frozen Lean 4 theorem. Output only tactics after by. No sorry or new axioms.\n' + template
    if budget > 512:
        prompt = f'Think about and solve the following problem step by step in Lean 4.\n# Formal statement:\n```lean4\n{template}\n```'
    start = time.monotonic()
    try:
        response = request(url + '/v1/chat/completions', {
            'model': 'local', 'messages': [{'role': 'user', 'content': prompt}],
            'max_tokens': budget, 'temperature': 0, 'seed': 42,
            'chat_template_kwargs': {'enable_thinking': False},
        }, timeout=150 if budget > 512 else 60)
    except (TimeoutError, urllib.error.URLError) as error:
        return {'phase': 'model', 'status': 'failed', 'detail': str(error)}
    message = response['choices'][0]['message']
    output = message.get('content') or message.get('reasoning_content') or ''
    destination.with_suffix('.txt').write_text(output, encoding='utf-8')
    stats = {'tokens': response.get('usage', {}).get('completion_tokens'),
             'decode_tok_s': response.get('timings', {}).get('predicted_per_second'),
             'request_s': round(time.monotonic() - start, 2),
             'finish_reason': response['choices'][0].get('finish_reason')}
    try:
        body = tactic_body(output)
    except ValueError as error:
        return {**stats, 'phase': 'extraction', 'status': 'failed', 'detail': str(error)}
    passed, log, elapsed = verify(template, body, destination.with_suffix('.lean'))
    destination.with_suffix('.log').write_text(log, encoding='utf-8')
    detail = next((line for line in log.splitlines() if 'error:' in line or 'axioms' in line), log)
    return {**stats, 'phase': 'lean', 'lean_s': round(elapsed, 2),
            'status': 'passed' if passed else 'failed', 'detail': detail[:300]}


def main():
    extended = '--kimina-extended' in os.sys.argv
    results = []
    for case, template, known in cases():
        if known:
            passed, log, elapsed = verify(template, known, ROOT / f'control_{case}.lean')
            results.append({'model': 'known', 'case': case, 'status': 'passed' if passed else 'failed',
                            'lean_s': elapsed, 'detail': log.strip()})
            if not passed:
                raise RuntimeError(log)
    for model, filename in MODEL_FILES.items():
        if extended and model != 'kimina':
            continue
        variant = 'kimina_extended' if extended else model
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        with (ROOT / f'{variant}_server.log').open('w', encoding='utf-8') as log, subprocess.Popen(
            [str(SERVER), '-m', str(ROOT / filename), '--alias', 'local', '--host', '127.0.0.1',
             '--port', str(port), '-t', '8', '-tb', '8', '-c', '4096', '--parallel', '1', '--jinja'],
            stdout=log, stderr=subprocess.STDOUT, cwd=SERVER.parent,
        ) as process:
            try:
                for _ in range(60):
                    try:
                        if request(url + '/health', timeout=2).get('status') == 'ok':
                            break
                    except (TimeoutError, urllib.error.URLError):
                        if process.poll() is not None:
                            raise RuntimeError(f'{model} server exited, see its log')
                        time.sleep(0.5)
                else:
                    raise RuntimeError(f'{model} server did not become ready')
                for case, template, _ in cases():
                    if extended and case not in {'square', 'odd_perfect'}:
                        continue
                    row = {'model': variant, 'case': case, **run_case(url, template, ROOT / f'{variant}_{case}', 1536 if extended else 512)}
                    results.append(row)
                    print(json.dumps(row, ensure_ascii=True), flush=True)
                    name = 'results_extended.json' if extended else 'results.json'
                    (ROOT / name).write_text(json.dumps(results, indent=2), encoding='utf-8')
            finally:
                process.terminate()


if __name__ == '__main__':
    main()

