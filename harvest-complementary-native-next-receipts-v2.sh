#!/usr/bin/env bash
# Read-only exact P127-NATIVE accepted receipt harvest; output only explicitly allowlisted public-safe checker evidence.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
python3 - <<'PY'
import pathlib,hashlib,json,gzip,base64,re
w=pathlib.Path('/tmp/q7-g033-native.xxV7rm'); p=w/'complementary-native-pkg'; r=w/'checkwork-complementary-next'/'receipts'
cases={"R1221121_inherited":{"file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean","sha":"3edcb4c41311d6dc04c3dbab16ac1afdc165f19ac83754862bdeae98d08e305c","target":"OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1","ancestors":[["ancestry/SnakeInBox.snake_small_dimensions.R1.lean","2562a471370c120a333cac3126d5f5868d58b5ddd97e4d27b84507ae33292b1c"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.lean","58e47cde9dfd4920576dfad3d757bd88245a0262b666ae15b15b1867febf28e9"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.lean","c758ec39cd02deca765582e03f860f1318f0d7a14890e037131b1e343fb4fc13"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.lean","89fa317bb5ba8fc8e9ca4bfa2ef00b785948df74a559a1aac727cad7630c6417"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","69c3cfbba6462c409597d2150336e76bbfa8b9ac00f48daaa0538a7fab611102"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean","9ce04d68576ee51989e62e25e1fe6a53464829aba2dee762d2f94ff53f66cd21"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.lean","adba87c049c996007f0ba4c6bcb5908f37959d091feea0588f36e6ee5c9e7b4c"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.lean","a1d3cbf3103ad2eebc99e681a23a45e3043619afccfacbdcdb8bb7c810553e1d"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.lean","8cf2f11b7847057ed192a9f521cf97e253bb2f26ba833a19c2a513b5f98adca7"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.lean","284b33daeecdb777258b3050cfc55ffc3d3a0570730f623e361f5375b62ffa90"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.lean","5339d29936c6acba0e8f08a3153829a989116f85c8cfdaca5ef30d51055d06d3"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.lean","dd75f45b035d9beffca7e8296c1fa75522fd6d2d8352d5379e78a8dc730621c0"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean","85dcc8e3f50f8b33a310ae31e8c93d58c97ac12302039116c5445cfe55f8b013"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean","78d05c98b1d6f56510e5f6ecc88229f1c630bdcdc4922f20aca43c83a842852e"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","5afb6777d2fe4ed3718d5b836c1bd9a3db2d2ab2b177b8464dbbcd8e94953c7d"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean","91b8b0f33a01a980bc13b3e2a78afca238569d91f60afe6cadac9bdb928fd08a"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean","1ad699679483ccb91201868e32b19313a8cb41677f455c0343e8ea1971b67293"]],"type":"step","hypotheses":0,"parentModule":"OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1","rows":0},"R1222111_root":{"file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean","sha":"0460cdccd331daf3702693bbdcf24de21a13bb1df378fe2601f63b8e5883cc82","target":"OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1","ancestors":[["ancestry/SnakeInBox.snake_small_dimensions.R1.lean","2562a471370c120a333cac3126d5f5868d58b5ddd97e4d27b84507ae33292b1c"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.lean","58e47cde9dfd4920576dfad3d757bd88245a0262b666ae15b15b1867febf28e9"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.lean","c758ec39cd02deca765582e03f860f1318f0d7a14890e037131b1e343fb4fc13"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.lean","89fa317bb5ba8fc8e9ca4bfa2ef00b785948df74a559a1aac727cad7630c6417"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","69c3cfbba6462c409597d2150336e76bbfa8b9ac00f48daaa0538a7fab611102"],["ancestry/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean","9ce04d68576ee51989e62e25e1fe6a53464829aba2dee762d2f94ff53f66cd21"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.lean","adba87c049c996007f0ba4c6bcb5908f37959d091feea0588f36e6ee5c9e7b4c"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.lean","a1d3cbf3103ad2eebc99e681a23a45e3043619afccfacbdcdb8bb7c810553e1d"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.lean","8cf2f11b7847057ed192a9f521cf97e253bb2f26ba833a19c2a513b5f98adca7"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.lean","284b33daeecdb777258b3050cfc55ffc3d3a0570730f623e361f5375b62ffa90"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.lean","5339d29936c6acba0e8f08a3153829a989116f85c8cfdaca5ef30d51055d06d3"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.lean","dd75f45b035d9beffca7e8296c1fa75522fd6d2d8352d5379e78a8dc730621c0"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean","85dcc8e3f50f8b33a310ae31e8c93d58c97ac12302039116c5445cfe55f8b013"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean","db495edac4b2fa594d3469a6f72a3e605068a49d289a193cbaca79f6ae6f30cc"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean","59d21f378b3cc9f9eb4be8bc44f9bc5e2c528b530ba21f6a07d6132a92d1dad0"],["reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","1c0fc8bdf99a7493ff4477d1ecad20ac0b23d62cd3fe0d5e0e5bf6e1e5f2784a"]],"type":"reduction","hypotheses":2,"parentModule":"OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1","rows":0}}
sha=lambda b:hashlib.sha256(b).hexdigest()
log=(w/'runner-complementary-next.log').read_text()
assert all(('ACTUAL_ACCEPTED '+k+' '+v['sha']) in log for k,v in cases.items())
# Never read arbitrary directories or any other candidate. No credentials or workspace metadata.
allow={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
mandatory={'lineage.json','lint.json','lint.log','verdict.json','check.log','checked.sha256'}
results={}
for key,c in cases.items():
 d=r/key
 if not (d/'checked.sha256').is_file():
  print('Q7_NATIVE_NOT_READY',key);continue
 assert sha((p/c['file']).read_bytes())==c['sha']
 for rel,h in c['ancestors']: assert sha((p/rel).read_bytes())==h
 files={x.name for x in d.iterdir() if x.is_file()}
 assert mandatory<=files<=allow
 assert all(not (d/f).is_symlink() and (d/f).stat().st_size<5*1024**2 for f in files)
 blobs={f:(d/f).read_bytes() for f in files}
 index={}
 for line in blobs['checked.sha256'].decode().splitlines():
  h,n=line.split('  ',1);assert n in files and n!='checked.sha256' and n not in index;index[n]=h
 assert set(index)==files-{'checked.sha256'} and all(sha(blobs[n])==h for n,h in index.items())
 line=json.loads(blobs['lineage.json']); lint=json.loads(blobs['lint.json']);verdict=json.loads(blobs['verdict.json'])
 assert line['checkerRevision']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and line['sourceSHA']==c['sha'] and line['orderedAncestors']==c['ancestors'] and line['target']==c['target'] and not line['present']
 assert lint['ok'] and lint['target']==c['target'] and lint['type']==c['type'] and lint['imports']==c['parentModule'] and len(lint.get('hypotheses',[]))==c['hypotheses']
 m=re.search(re.escape("'"+verdict['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',verdict.get('log',''))
 assert verdict['ok'] and verdict['verdict']=='accepted' and verdict['target']==c['target'] and 'OMA guard: ok' in verdict['log'] and m and set(filter(None,re.split(r',\s*',m[1].strip())))<={'propext','Classical.choice','Quot.sound'}
 marker=re.findall(r'^ACTUAL_ACCEPTED '+re.escape(key)+r' '+re.escape(c['sha'])+r' ([0-9a-f]{64})\s*
 assert 'ACTUAL_ACCEPTED '+key+' '+c['sha']+' '+sha(blobs['verdict.json']) in log
 # Exactly the same authoritative receipt bytes, no private files.
 payload=gzip.compress(json.dumps({k:base64.b64encode(v).decode() for k,v in blobs.items()},sort_keys=True,separators=(',',':')).encode(),mtime=0)
 dg=sha(payload);enc=base64.b64encode(payload).decode();chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
 for i,ch in enumerate(chunks,1):print('Q7_TRI_RECEIPT',key,dg,f'{i}/{len(chunks)}',ch)
 results[key]={'sourceSHA':c['sha'],'verdictSHA':sha(blobs['verdict.json']),'rawSHA':dg,'orderedAncestors':c['ancestors']}
 print('Q7_NATIVE_HARVEST_ACCEPTED',key,c['sha'],sha(blobs['verdict.json']))
assert len(results)==2;print('Q7_NATIVE_HARVEST_COUNT',len(results))
PY
,log,re.M)
 assert len(marker)==1 and sha(blobs['verdict.json'])==marker[0],(key,'runner verdict hash mismatch')
 assert 'ACTUAL_ACCEPTED '+key+' '+c['sha']+' '+sha(blobs['verdict.json']) in log
 # Exactly the same authoritative receipt bytes, no private files.
 payload=gzip.compress(json.dumps({k:base64.b64encode(v).decode() for k,v in blobs.items()},sort_keys=True,separators=(',',':')).encode(),mtime=0)
 dg=sha(payload);enc=base64.b64encode(payload).decode();chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
 for i,ch in enumerate(chunks,1):print('Q7_TRI_RECEIPT',key,dg,f'{i}/{len(chunks)}',ch)
 results[key]={'sourceSHA':c['sha'],'verdictSHA':sha(blobs['verdict.json']),'rawSHA':dg,'orderedAncestors':c['ancestors']}
 print('Q7_NATIVE_HARVEST_ACCEPTED',key,c['sha'],sha(blobs['verdict.json']))
assert len(results)==2;print('Q7_NATIVE_HARVEST_COUNT',len(results))
PY
