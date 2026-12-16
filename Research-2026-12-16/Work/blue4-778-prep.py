import pathlib,json
s=json.loads(pathlib.Path('blue4-short-778.json').read_text(encoding='utf8'))[0]['statement']
hdr=s[:s.index('  let ahead')]
covered=s[s.index('  let covered'):s.index('  let defend')]
small=covered.replace('let covered','let small').replace('u ∈ S →','S.card ≤ 6 → u ∈ S →')
term=hdr+covered+small+'  ∀ G C, dominates (U \\ C) C → small G C → covered G C'
termproof=r'''by
  intro n hn he u v K U d clique dominates covered small G C hdom hsmall S hu hv hS
  have hred : clique (U \ C) (S.erase u) := by
    intro a ha b hb hab
    obtain ⟨hau, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbu, hbS⟩ := Finset.mem_erase.mp hb
    obtain ⟨heK, heC⟩ := Finset.mem_sdiff.mp (hS a haS b hbS hab)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, heK⟩, heC⟩
    intro h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact hau h'.1
    · exact hbu h'.2
  obtain ⟨T, ht, htC⟩ := hdom _ hred
  have hi : (S ∩ T).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haS,haT⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbS,hbT⟩ := Finset.mem_inter.mp hb
    by_contra hne
    exact (Finset.mem_sdiff.mp (hS a haS b hbS hne)).2 (htC a haT b hbT hne)
  have hsize := Finset.card_union_add_card_inter S T
  have htot : (S ∪ T).card ≤ n := by
    simpa using Finset.card_le_univ (S ∪ T)
  rw [Finset.card_erase_of_mem hu] at ht
  exact hsmall S (by omega) hu hv hS'''
sl=s[:s.index('  let canTie')]+small+r'''  let force := Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (fun _ G C => safe G C ∨ (dominates (U \ C) C ∧ small G C))
    (fun _ prev red G C => safe G C ∨ (if red then ∀ e ∈ G, prev false (G.erase e) C
      else ∃ e ∈ G, prev true (G.erase e) (insert e C)))
  ¬ W ahead (d-1) false U ∅ →
    ∃ e ∈ U, force (U.erase e).card true (U.erase e) {e}'''
glue=r'''by
  intro n hn he u v K U d clique dominates ahead W pattern shelter early safe canTie covered defend hw
  '''+small.strip()+r'''
  let force := Nat.rec (motive := fun _ => Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (fun _ G C => safe G C ∨ (dominates (U \ C) C ∧ small G C))
    (fun _ prev red G C => safe G C ∨ (if red then ∀ e ∈ G, prev false (G.erase e) C
      else ∃ e ∈ G, prev true (G.erase e) (insert e C)))
  have merge (k : ℕ) (turn : Bool) (G C : Finset (Sym2 (Fin n))) :
      force k turn G C → canTie k turn G C ∧ defend k turn G C := by
    induction k generalizing turn G C with
    | zero =>
      intro h
      change safe G C ∨ (dominates (U \ C) C ∧ small G C) at h
      change (safe G C ∨ dominates (U \ C) C) ∧ (safe G C ∨ covered G C)
      rcases h with hs | ⟨hd, hc⟩
      · exact ⟨.inl hs, .inl hs⟩
      exact ⟨.inr hd, .inr (blue778_terminal_six n hn he G C hd hc)⟩
    | succ k ih =>
      cases turn with
      | false =>
        intro h
        change safe G C ∨ ∃ e ∈ G, force k true (G.erase e) (insert e C) at h
        change (safe G C ∨ ∃ e ∈ G, canTie k true (G.erase e) (insert e C)) ∧
          (safe G C ∨ covered G C ∨ ∃ e ∈ G, canTie k true (G.erase e) (insert e C) ∧ defend k true (G.erase e) (insert e C))
        rcases h with hs | ⟨e,hg,hf⟩
        · exact ⟨.inl hs,.inl hs⟩
        have hb := ih true _ _ hf
        exact ⟨.inr ⟨e,hg,hb.1⟩,.inr (.inr ⟨e,hg,hb⟩)⟩
      | true =>
        intro h
        change safe G C ∨ ∀ e ∈ G, force k false (G.erase e) C at h
        change (safe G C ∨ ∀ e ∈ G, canTie k false (G.erase e) C) ∧
          (safe G C ∨ covered G C ∨ ∀ e ∈ G, defend k false (G.erase e) C)
        rcases h with hs | hf
        · exact ⟨.inl hs,.inl hs⟩
        exact ⟨.inr (fun e hg => (ih false _ _ (hf e hg)).1),
          .inr (.inr (fun e hg => (ih false _ _ (hf e hg)).2))⟩
  obtain ⟨e,heU,hf⟩ := blue778_single_tree n hn he hw
  exact ⟨e, heU, (merge _ true _ _ hf).2⟩'''
def indent(t):return t.replace('\n','\n  ')
draft='by\n  have blue778_terminal_six : (\n  '+indent(term)+'\n  ) := '+indent(termproof)+'\n  have blue778_single_tree : (\n  '+indent(sl)+'\n  ) := by sorry\n'+glue[3:]
pathlib.Path('blue4-terminal6.lean').write_text('import Mathlib\n\ntheorem blue778_terminal_six : (\n'+term+'\n) := '+termproof+'\n',encoding='utf8')
pathlib.Path('blue4-778-plan.json').write_text(json.dumps(dict(draft=draft,glue=glue,term=term,termproof=termproof,sl=sl),ensure_ascii=False),encoding='utf8')
j=json.loads(pathlib.Path('blue4-result-43.json').read_text(encoding='utf8'));assert j['statement']==s and j['lease_epoch']==1
base=dict(node_id=j['node_id'],agent_id='PoKerFac3AW:prover-4-da3ffd35',lease_epoch=1)
def req(k,name,**args):pathlib.Path(f'blue4-request-{k}.json').write_text(json.dumps(dict(name=name,arguments={**base,**args}),ensure_ascii=False),encoding='utf8')
n=45
req(n,'verify_draft',proof_body=draft,submission_id=f'blue4-p778-e1-d{n}',wait_seconds=26)
req(n+100,'submit_refinement',glue_proof=glue,submission_id=f'blue4-p778-e1-r{n}',child_specs=[dict(node_id='blue778_terminal_six',statement=term,difficulty='normal',preferred_tier='B'),dict(node_id='blue778_single_tree',statement=sl,difficulty='hard',preferred_tier='S',hypothesis_changes=[dict(kind='added',before='Nested canTie and defend strategies',after='One force tree, safe or a tie plus checking cliques with at most six vertices at leaves',generalization_reason='A sufficient uniform strategy; simultaneous induction produces both original predicates. Terminal domination of the deleted-edge graph bounds the deficient clique by six via the one-point intersection bound.')])])
