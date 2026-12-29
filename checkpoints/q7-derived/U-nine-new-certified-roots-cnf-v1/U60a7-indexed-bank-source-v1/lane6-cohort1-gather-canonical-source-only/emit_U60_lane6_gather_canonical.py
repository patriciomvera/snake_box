import pathlib,json,hashlib,re
P=pathlib.Path;H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
assert H(P('U60a7-exact-new-LRAT-52361236499.zip').read_bytes())=='ae18591dc3678cf54c83c803a80a549a50cfcea79e30fbba78e98695f55d1310'
exec(P('plan_U60a7_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
v7=P('emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])
ld=P('U60a7-lane6-balanced-continuation-source-only');a=json.load(open(ld/'SOURCE-AUDIT.json'));c=a['cohorts'][0];g=json.load(open('U60a7-lane6-first-gather-source-only/SOURCE-AUDIT.json'))
assert (c['inputCut'],c['outputCut'],c['inputRows'],c['outputRows'])==(65362,66489,6938,6937)
bi=bank(c['inputCut']);orig=bank(g['inputCut'])+[n for n,m,h in nodes[g['inputCut']:g['outputCut']]];ix={x:i for i,x in enumerate(orig)};refs=[ix[x]for x in bi];assert len(bi)==6938 and len(orig)==7932 and H(','.join(map(str,refs)).encode())==g['gatherRefSHA'] and H(','.join(map(str,bi)).encode())==c['inputIdsSHA'];assert all(orig[j]==x and mask(orig[j])==mask(x)for j,x in zip(refs,bi))
prev=c['prior'];target=c['target'];rr=target+'.R1';N=ns(rr);gNS=c['inputBank'].rsplit('.',1)[0]; canonical=N+'.u60Canonical65362';old=g['inputRows'];out=P('U60a7-lane6-cohort1-gather-canonical-source-only');files={}
def emit(kind,t,s):
 f=out/kind/(t+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s);assert f.stat().st_size<=524288 and len(f.name.encode())<=255;files[str(f.relative_to(out))]=dict(sha256=H(f.read_bytes()),bytes=f.stat().st_size)
s=f'{imp(prev)}\nimport Mathlib\nnamespace {N}\n{opt}theorem u60Canonical65362 : ∃ b : Nat → Nat, b = {decode(bi)} := ⟨_,rfl⟩\n'
s+=f'def H1 : Prop := ∀ f : Nat → Bool, ({valid(c["inputBank"],len(bi))}) → {valid(canonical,len(bi))}\ndef H2 : Prop := ∀ f : Nat → Bool, ({valid(canonical,len(bi))}) → {valid(c["outputBank"],c["outputRows"])}\n{opt}theorem main : H1 → H2 → {ns(prev)}.H{target.rsplit(".H",1)[1]} := by\n  intro h1 h2 f hf\n  exact h2 f (h1 f hf)\nend {N}\n';emit('reductions',rr,s)
M=rr+'.H1.R1';MN=ns(M);cut=((len(bi)+255)//256)*64;ranges=[(0,cut),(cut,2*cut),(2*cut,3*cut),(3*cut,len(bi))]
s=f'{imp(rr)}\nimport Mathlib\nnamespace {MN}\n'
for q,(lo,hi) in enumerate(ranges,1):
 s+=f'def H{q} : Prop := ∀ f : Nat → Bool, ({valid(c["inputBank"],len(bi))}) → ∀ i : Nat, {lo} ≤ i → i < {hi} → ∃ k, ((Classical.choose {canonical}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)\n'
s+=f'{opt}theorem main : H1 → H2 → H3 → H4 → {N}.H1 := by\n  intro a b c d f hf i hi\n  by_cases q1 : i < {cut}\n  · exact a f hf i (by omega) q1\n  by_cases q2 : i < {2*cut}\n  · exact b f hf i (by omega) q2\n  by_cases q3 : i < {3*cut}\n  · exact c f hf i (by omega) q3\n  exact d f hf i (by omega) hi\nend {MN}\n';emit('reductions',M,s)
# Compare once, by independently exact indexed finite-page identities. No replay.
rw=[c['inputBank'],gNS+'.u60GatherRef',*[gNS+f'.u25State{j}'for j in range(g['packetCount'],0,-1)],re.search(r'stateWitness',json.dumps(g)) and c['inputBank']]
rw=rw[:-1]
oldBank=json.load(open('U60a7-balanced-eight-lanes-source-only/SOURCE-AUDIT.json'))['lanes'][5]['inputBank'];rw += [oldBank,*[gNS+f'.u25Fresh{j}'for j in range(1,g['packetCount']+1)],canonical]
for j,(lo,hi) in enumerate(ranges,1):
 s=f'{imp(M)}\nimport Mathlib\nnamespace U60GatherCanonical\n'
 cond=lambda i:f'(Classical.choose {c["inputBank"]}) ({i}) = (Classical.choose {canonical}) ({i})'
 pg,dp=paged('eq',lo,hi,lambda x,n:f'theorem eqPg{x} : ∀ k : Fin {n}, {cond(str(x)+"+k.val")} := by\n  rw ['+', '.join('Classical.choose_spec '+r for r in rw)+']\n  decide +kernel');s+=pg+'\n'+opt+f'theorem eqAt (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'end U60GatherCanonical\nopen U60GatherCanonical\n{opt}theorem OMA.solution : {MN}.H{j} := by\n  intro f hf i hl hi\n  rw [← eqAt i hl hi]\n  exact hf i (by omega)\n';emit('proofs',M+f'.H{j}',s)
d=dict(status='SOURCE_ONLY genuine gather-to-canonical identity then exact remaining interval; no checker',previousSkeleton='8484d86944dcafa0065d8cf68b2117f26bbf46b1',actualPriorFirstStage='a9dabfe40c598d66fb4fe325b98611ef01f8b4f0',archiveArtifact=18076394014,archiveSHA='ae18591dc3678cf54c83c803a80a549a50cfcea79e30fbba78e98695f55d1310',traceSHA=sha.hexdigest(),target=target,sourceParent=c['prior'],sourceParentSHA=next(x['sourceSHA']for x in a['roots']if P(x['file']).stem==prev),inputCut=c['inputCut'],outputCut=c['outputCut'],inputBank=canonical,inputRows=len(bi),outputBank=c['outputBank'],outputRows=c['outputRows'],exactGatherRefSHA=g['gatherRefSHA'],exactCanonicalIdsSHA=c['inputIdsSHA'],identityRanges=ranges,remainingTarget=rr+'.H2',files=files)
(out/'SOURCE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print('gather identity',len(files),max(v['bytes']for v in files.values()))
