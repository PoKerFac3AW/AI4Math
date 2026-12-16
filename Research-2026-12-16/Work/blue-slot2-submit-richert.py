import json,subprocess,sys,pathlib,hashlib,time
P=pathlib.Path
r=P('blue-slot2-RichertB-e1.json').read_bytes()
assert hashlib.sha256(r).hexdigest()=='655d3c0a9cee4a5397c66c464e57bef72673bf978782da9677ca0244533df51c'
prepared=json.loads(r.decode('utf-8-sig'))['final']
node='richert_q_high_power_tail_2'
agent='PoKerFac3AW:prover-2-675ce9df'
assert prepared['node_id']==node and prepared['agent_id']==agent
assert prepared['proof_body'] in P('blue-slot2-RichertB.lean').read_text('utf-8-sig').replace('\r\n','\n')
p=subprocess.Popen([sys.executable,'-B','-u','-X','utf8','proofmesh-blue-slot.py','2'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,encoding='utf-8')
def rpc(i,m,a):
 p.stdin.write(json.dumps(dict(jsonrpc='2.0',id=i,method=m,params=a))+'\n'); p.stdin.flush()
 for line in p.stdout:
  v=json.loads(line)
  if v.get('id')==i: break
 else: raise SystemExit('connection closed')
 if 'error' in v: raise RuntimeError(str(v['error']['code'])+': '+str(v['error'].get('message',''))[:130])
 return v['result']
def tool(i,method,args):
 assert method in ('get_lease_status','claim_node','submit_proof','get_verification_job','list_open_nodes','get_model_tiers')
 result=rpc(i,'tools/call',dict(name=method,arguments=args))
 return json.loads(result['content'][0]['text'])
def save(name,data):
 P('blue-slot2-RichertB-'+name+'.json').write_text(json.dumps(data,ensure_ascii=False),encoding='utf8')
def main():
 assert agent in rpc(1,'initialize',dict(protocolVersion='2025-11-25',capabilities={},clientInfo=dict(name='Codex',version='1')))['instructions']
 p.stdin.write(json.dumps(dict(jsonrpc='2.0',method='notifications/initialized'))+'\n'); p.stdin.flush()
 assert 'submit_proof' in [t['name'] for t in rpc(2,'tools/list',{})['tools']]
 print('slot 2 connected')
 tool(3,'get_model_tiers',dict(model_id='gpt-6.3-astra'))
 c=tool(4,'claim_node',dict(agent_id=agent,node_id=node,model_id='gpt-6.3-astra',model_family='gpt',harness='codex',available_minutes=30,ready_only=True))
 assert c['node_id']==node and c['statement']==json.loads(P('blue-slot2-split-e31.json').read_text('utf-8-sig'))['child_specs'][1]['statement']
 epoch=c['lease_epoch']
 print('epoch',epoch)
 sid='blue2-richert-tail-proof-e'+str(epoch)+'-20261212-a'
 args=dict(agent_id=agent,node_id=node,lease_epoch=epoch,submission_id=sid,proof_body=prepared['proof_body'],wait_seconds=30)
 save(sid+'-request',args)
 x=tool(5,'submit_proof',args)
 for i in range(6,38):
  save(sid+'-receipt',x)
  print(sid,str(x)[:620])
  if not x.get('pending'): break
  time.sleep(12)
  x=tool(i,'get_verification_job',dict(job_id=x['job_id']))
main()
for line in sys.stdin:
 if line.strip()=='end': break
p.stdin.close()

