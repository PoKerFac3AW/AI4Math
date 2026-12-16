import json,pathlib,re,sys
def rd(i):return json.loads(pathlib.Path(f'blue4-result-{i}.json').read_text(encoding='utf8'))
j=rd(30);assert j['lease_epoch']==31 and j['node_id']=='p1097_high_row_sum_link_excess'
s=pathlib.Path('MeshP1097Gemini.lean').read_text(encoding='utf-8-sig')
p=j['statement']
sec=s.split('theorem relay_p1097_excess_double_count')[1].split('/--')[0].strip()
ty,pr=sec.split(' := by\n',1)
bind,eq=ty.split(' :\n    let link :=',1)
hU=bind.split('(hU : ')[1][:-1]
subexpr='''let pres := fun (q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ))) =>
      ({(q.1.1.1, q.1.1.2), (q.1.1.1, q.1.2), (q.2.1.1, q.2.1.2), (q.2.1.1, q.1.2)} : Finset (ℤ × ℤ))
    let ledges := fun (q : (((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ))) =>
      ((A.filter (fun x => (x, q.1.2) ∈ G ∧ x + (q.2.1.2 - q.1.1.1) ∈ A)) \\
        {q.1.1.1, q.2.1.1}).image (fun x => (x, q.1.2))'''
eq=eq.replace('relayP1097Prescribed','pres').replace('relayP1097LinkEdges A G','ledges')
st1='∀ '+bind.strip()+',\n    '+subexpr+'\n    let link :='+eq
st2=p[:p.rindex('U.card * mass + C*h')]+subexpr.replace('\n    ','\n')+'\n(∑ F ∈ G.powersetCard f,\n  (U.filter (fun q => pres q ⊆ F ∧ T - 1 ≤ (F ∩ ledges q).card)).card) + C*h ≤ C*Nat.nthRoot 5 (n^16)'
helper=s[s.index('theorem relay_p1097_collision_edges_distinct'):s.index('theorem relay_p1097_excess_double_count')];helper=re.sub(r'/\-.*?\-/','',helper,flags=re.S).strip()
assert 'sorry' not in helper
pr1='by\n  intro A B G hGB U f T hU\n  exact relay_p1097_excess_double_count A B G hGB U f T hU'
helper=helper+'\n\ntheorem relay_p1097_excess_double_count '+sec
glue='''by
  classical
  intro A E n e d s D M mark clean V J cross T highRest hn hEA hmid hinj hne hdeg hexp B hBE hsize hclean hnS hnJ row L top K H G f C R hits h U link below mass hrow hbig
  have hGB : G ⊆ B := Finset.filter_subset _ _
  have hU : '''+hU+''' := by
    intro q hq
    obtain ⟨hqR, hnh⟩ := Finset.mem_sdiff.mp hq
    have hqJ : q ∈ J G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqR).1).1
    have nc : cross q ∉ B.image d := fun hh => hnh (Finset.mem_filter.mpr ⟨hqJ, Or.inr hh⟩)
    obtain ⟨hv, heq⟩ := Finset.mem_filter.mp hqJ
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hv
    obtain ⟨ha,h1,h2⟩ := Finset.mem_filter.mp hl
    obtain ⟨hb,h3,h4⟩ := Finset.mem_filter.mp hr
    obtain ⟨h12,hc⟩ := Finset.mem_product.mp ha
    obtain ⟨h11,h22⟩ := Finset.mem_product.mp h12
    obtain ⟨h34,_⟩ := Finset.mem_product.mp hb
    obtain ⟨h33,h44⟩ := Finset.mem_product.mp h34
    obtain ⟨hsum, hlast⟩ := Prod.mk.inj heq
    exact ⟨h11,h22,hc,h33,h44,hsum,h1,h2,h3,hlast.symm ▸ h4,nc⟩
  have eqn := blue1097_subset_identity A B G hGB U f T hU
  have est := blue1097_subset_total A E hn hEA hmid hinj hne hdeg hexp B hBE hsize hclean hnS hnJ hrow hbig
  dsimp only at eqn est
  change _ + C*h ≤ C*Nat.nthRoot 5 (n^16) + _
  exact le_trans (congrArg (· + C*h) eqn).le
    ((Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left est _).trans (Nat.add_comm _ _).le))'''
def indent(t):return t.replace('\n','\n  ')
draft='by\n  have blue1097_subset_identity : (\n    '+indent(st1)+'\n  ) := '+indent(pr1)+'\n  have blue1097_subset_total : (\n    '+indent(st2)+'\n  ) := by sorry\n'+glue[3:]
base=dict(node_id=j['node_id'],agent_id='PoKerFac3AW:prover-4-da3ffd35',lease_epoch=31)
def save(n,name,**args):pathlib.Path(f'blue4-request-{n}.json').write_text(json.dumps(dict(name=name,arguments={**base,**args}),ensure_ascii=False),encoding='utf8')
n=int(sys.argv[1])
save(n,'verify_draft',proof_body=draft,helpers=helper,submission_id=f'blue4-p1097-e31-d{n}',wait_seconds=25)
save(n+100,'submit_refinement',glue_proof=glue,submission_id=f'blue4-p1097-e31-r{n}',child_specs=[dict(node_id='blue1097_subset_identity',statement=st1,difficulty='hard',preferred_tier='A'),dict(node_id='blue1097_subset_total',statement=st2,difficulty='hard',preferred_tier='S')])
pathlib.Path('blue4-1097-identity.lean').write_text('import Mathlib\nnamespace Blue1097\n'+helper+'\n\ntheorem identity1097 : (\n  '+st1+'\n) := '+pr1+'\nend Blue1097\n',encoding='utf8')
print(len(helper),len(st1),len(st2),len(glue))
