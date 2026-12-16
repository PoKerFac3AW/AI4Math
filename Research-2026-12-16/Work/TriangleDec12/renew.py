import os,time,sys,json,pathlib,subprocess
os.environ['GOLDBACH_SITE']='https://www.goldbach.tech'
lease=json.loads((pathlib.Path(os.environ['TEMP'])/'triangle_dec12_report.json').read_text(encoding='utf-8-sig'))['lease_id']
while not any(pathlib.Path(p).exists() for p in ['STOP.json','stop.poll']):
    start=time.monotonic()
    try:
        data=json.loads(subprocess.check_output([sys.executable,'C:/AI4Math/Codex研究/work/goldbach-proofs-cli/goldbach_cli.py','renew-report',str(lease),'--problem','goldbach'],timeout=38))
        with open('renew.log','a') as out: print(time.strftime('%H:%M:%S'),data.get('gap_status'),data.get('pending_verifications'),file=out)
        if data.get('task_closed') or data.get('gap_status')=='proved':
            pathlib.Path('STOP.json').write_text('{"task_closed":true}')
            break
    except Exception as err: print(type(err).__name__,flush=True)
    time.sleep(max(0,60-time.monotonic()+start))

