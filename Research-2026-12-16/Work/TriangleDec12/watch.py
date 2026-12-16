import time,subprocess,json,pathlib,sys
cli='C:/AI4Math/Codex研究/work/goldbach-proofs-cli/goldbach_cli.py'
task='L-goldbach-centered-triangle-log-saving'
while not pathlib.Path('stop.poll').exists():
    try:
        data=json.loads(subprocess.check_output([sys.executable,cli,'v3','show',task],timeout=40))
        status=data['status']
        record=f"{time.strftime('%H:%M:%S')} {status} {data.get('canonical_submission_id')}"
        print(record,flush=True)
        with open('monitor.log','a') as out: print(record,file=out)
        if status!='open' or data.get('verified_proof') or data.get('canonical_submission_id'):
            pathlib.Path('STOP.json').write_text(json.dumps(data))
            break
    except Exception as err: print(err,flush=True)
    time.sleep(15)
