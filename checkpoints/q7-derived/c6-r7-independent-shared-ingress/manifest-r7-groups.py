from pathlib import Path
import json,hashlib,re,sys
p=Path.cwd();H=lambda b:hashlib.sha256(b).hexdigest();hand=p.parent/'c6triangle-recovery-0000/R7-global-independent-eighth-roots-math-handoff';hc=json.load(open(hand/'cases.json'));hmap={Path(x['file']).stem:x for x in hc.values()}
for i in map(int,sys.argv[1:]):
 out=p/f'R7-shared-balanced-p{i:03d}-{i+7:03d}-source-only';out=out if (out/'SOURCE-AUDIT.json').exists()else p/f'R7-shared-balanced-p{i:03d}-{i+3:03d}-source-only';a=json.load(open(out/'SOURCE-AUDIT.json'));lint=json.load(open(out/'STATIC-LINT.json'));files=a['sourceFiles'];assert set(files)==set(lint)
 lookup={Path(f).stem:f for f in files if f.startswith('reductions/')};alias=lambda t:t.replace('.','_');mods={alias(t):t for t in [*lookup,*hmap]}
 def line(t):
  if t in hmap:
   x=hmap[t];l=[dict(path=f,sha256=s,ref='a2423ec614a91edb79967508cde6e8451dbc5b71')for f,s in zip(x['inputs'],x['ordered_proposed_ancestor_sha256'])];assert all(H((hand/q['path']).read_bytes())==q['sha256']for q in l);l.append(dict(path=x['file'],sha256=x['sha256'],ref='a2423ec614a91edb79967508cde6e8451dbc5b71'));return l
  f=lookup[t];s=(out/f).read_text();par=re.match(r'import OMAReductions.R_(\S+)',s)[1];return line(mods[par])+[dict(path=f,sha256=files[f]['sha256'],ref='THIS_SOURCE_COHORT')]
 cases={}
 for f,s in files.items():
  source=(out/f).read_text();par=mods[re.match(r'import OMAReductions.R_(\S+)',source)[1]];pins=line(par);t=Path(f).stem
  cases[t]=dict(target=t if f.startswith('proofs/')else t.rsplit('.R',1)[0],file=f,sha256=s['sha256'],bytes=s['bytes'],orderedInputs=pins,subgoals=len(re.findall(r'^def H[1-4] : Prop',source,re.M)),lint='PASS',status='SOURCE_ONLY_NOT_ACCEPTED')
 d=dict(status='SOURCE_ONLY exact independent R7 shared-catalogue source; no runtime',archiveSHA=a['archiveSHA'],planSHA=a['planSHA'],sourceAuditSHA=H((out/'SOURCE-AUDIT.json').read_bytes()),staticLintSHA=H((out/'STATIC-LINT.json').read_bytes()),actualParentRootStage='a2423ec614a91edb79967508cde6e8451dbc5b71',firstEighthExcluded=True,packetRange=[a["startPacket"],a["endPacket"]],archiveOps=a['archiveOps'],catalogueCount=a['catalogueCount'],externalSeedCount=a['externalSeedCount'],cases=cases)
 (out/'EXACT-HANDOFF.json').write_text(json.dumps(d,indent=2)+'\n');print('handoff',i,L if False else len(cases),H((out/'EXACT-HANDOFF.json').read_bytes()),flush=True)
