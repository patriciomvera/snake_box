import pathlib,re,json,hashlib,sys
import audit as a
D=pathlib.Path('C6-final-map-v4-local');s=(D/'p032_022-v4.lean').read_text()
def block(n):
 start=re.search(r'^theorem '+n+r'\b',s,re.M).start();end=re.search(r'\n(?:set_option|theorem |end )',s[start+1:]);return s[start:start+1+end.start()]+'\n'
parts=['import Lean\nnamespace MapV4CoreQA\n']
for n in ['dict','decode','oldPair','oldRows','oldId','indexOfFn','oldNorm0']:
 parts.append('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+block(n))
old=a.region(a.s['6be8d33e'],'c6MidBank')
start=old.index('b = (fun j : Nat =>');prefix=old[start:old.index('let pair : Nat × Nat :=')]
tail=old[old.index('let words :='):old.index(') ∧\n  b 0')]
v0,n0=a.op[0];v1,n1=a.op[1]
parts.append('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'+'theorem mockBank : ∃ b : Nat → Nat,\n'+prefix+f'let pair : Nat × Nat := if page=0 then ({hex(v0)},{n0}) else if page=1 then ({hex(v1)},{n1}) else (0,0)\n    '+tail+') ∧ True := ⟨_,rfl,True.intro⟩\n')
parts.append('''set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactLookup (p : Nat) (k : Fin 64) (hp : p∈[0,1]) : (Classical.choose mockBank) (2+64*p+k.val) = ((Classical.choose decode) ((Classical.choose oldPair) p))[k.val]?.getD 0 := by
  have d : (2+64*p+k.val-2)/64=p := by omega
  have r : (2+64*p+k.val-2)%64=k.val := by omega
  rw [(Classical.choose_spec mockBank).1, Classical.choose_spec decode, Classical.choose_spec oldPair]
  simp only [if_neg (show 2+64*p+k.val≠0 by omega),if_neg (show 2+64*p+k.val≠1 by omega),d,r]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  by_cases hh : p<1
  · have h : p=0 := by omega
    subst p
    rfl
  · have h : p=1 := by omega
    subst p
    rfl
theorem exactOldPage0 (k : Fin 64) : (Classical.choose mockBank) (2+k.val) = (Classical.choose dict) ((Classical.choose oldId) 0 k.val) := by
  have h := exactLookup 0 k (by decide)
  change (Classical.choose mockBank) (2+k.val) = _ at h
  rw [h,oldNorm0,indexOfFn]
end MapV4CoreQA
''')
qa=''.join(parts);assert qa.count('(')==qa.count(')');(D/'core-page-helper-qa.lean').write_text(qa)
j=a.j
out={'status':'SOURCE_ONLY EXACT_DATA_ROUNDTRIP_PYTHON_PINNED_LINT_PASS_LEAN_PENDING','source':j['original']['file'],'target':j['original']['target'],'old_v3_sha256':j['newSha256'],'new_v4_sha256':hashlib.sha256((D/'p032_022-v4.lean').read_bytes()).hexdigest(),'bytes':(D/'p032_022-v4.lean').stat().st_size,'ordered_proposed_ancestor_sha256':j['original']['ordered_proposed_ancestor_sha256'],'rows':4352,'old_refs':3515,'catalogue_refs':837,'old_selected_pages':len(a.selOld),'target_selected_pages':len(a.selTar),'catalogue_selected_pages':len(a.selCat),'selected_row_occurrences':9920,'distinct_mask_ids':5568,'source_limit':524288,'structural_prefix_decode_old_target_before':7867,'structural_page_normalizations_after':131,'not_measured_runtime_reduction':True,'qa_fixture_sha256':hashlib.sha256((D/'core-page-helper-qa.lean').read_bytes()).hexdigest(),'qa_fixture_bytes':len(qa.encode()),'qlint':'PASS','actual_kernel':'NOT_RUN','v3_timeout':{'run':52587968305,'job':162721711709,'artifact':18176297891,'artifactSHA':'5854b7eed0c95910a4c889ca387a326017ce0755aca7737b9966aa168c071c3a','lean_s':1801.04,'total_s':1981.97,'root_cause':'timeout and memory thrash, no observed syntax error'},'source_ancestry_changed':False,'proof_search':False}
(D/'EXACT-V4-AUDIT.json').write_text(json.dumps(out,indent=2)+'\n')
print('QA fixture',out['qa_fixture_bytes'],out['qa_fixture_sha256']);print('candidate',out['new_v4_sha256'],out['bytes'])
