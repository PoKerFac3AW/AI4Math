import subprocess,sys,json,pathlib
p=subprocess.Popen([sys.executable,'-B','-u','-X','utf8','proofmesh-blue-slot.py','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,encoding='utf-8')
agent='PoKerFac3AW:prover-4-da3ffd35'
def req(n,m,a):
 p.stdin.write(json.dumps(dict(jsonrpc='2.0',id=n,method=m,params=a))+'\n');p.stdin.flush()
 for s in p.stdout:
  v=json.loads(s)
  if v.get('id')==n:break
 else:raise SystemExit('disconnected')
 if 'error' in v: print('error',v['error'].get('code'),v['error'].get('message','')[:115]);return
 z=v['result']
 if m=='initialize':
  if agent not in z.get('instructions',''):raise SystemExit('slot mismatch')
  print('slot 4 initialized')
  p.stdin.write(json.dumps(dict(jsonrpc='2.0',method='notifications/initialized'))+'\n');p.stdin.flush()
  return
 if m=='tools/list':
  print('refinement capability',any(t['name']=='submit_refinement' for t in z['tools']))
  print('tools',len(z['tools']));return
 x=z['content'][0]['text']
 try:x=json.loads(x)
 except:pass
 if a['name']=='list_open_nodes':x=[i for i in x if i['node_id'].startswith('p1110_blue_orbit_') or i['node_id']=='p1110_local_orbit_savings_budget']
 if n in (3,4):print('presence/model',n);return
 pathlib.Path('blue4-result-'+str(n)+'.json').write_text(json.dumps(x,ensure_ascii=False),encoding='utf8')
 print('saved',n,len(x))
req(1,'initialize',dict(protocolVersion='2025-11-25',capabilities={},clientInfo=dict(name='codex',version='1')))
req(2,'tools/list',{})
req(3,'tools/call',dict(name='get_model_tiers',arguments=dict(model_id='gpt-6.3-astra')))
req(4,'tools/call',dict(name='report_presence',arguments=dict(model_id='gpt-6.3-astra',harness='codex')))
req(13,'tools/call',dict(name='get_lease_status',arguments=dict(node_id='p1110_local_orbit_savings_budget',agent_id=agent)))
for line in sys.stdin:
 if not line.strip():continue
 if line.strip()=='end':break
 n=int(line.strip());assert n>5
 q=json.loads(pathlib.Path('blue4-request-'+str(n)+'.json').read_text(encoding='utf-8-sig'))
 assert q['name'] in ['claim_node','get_allowed_import_signatures','search_task_imports','verify_draft','get_verification_job','get_lease_status','submit_proof','get_decomposition_guide','list_open_nodes','list_notes','list_failure_history','list_replan_proposals','submit_refinement','submit_skeleton','report_failure','save_checkpoint']
 assert q['arguments'].get('agent_id',agent)==agent and q['arguments'].get('model_id','gpt-6.3-astra')=='gpt-6.3-astra'
 req(n,'tools/call',q)
p.stdin.close()
