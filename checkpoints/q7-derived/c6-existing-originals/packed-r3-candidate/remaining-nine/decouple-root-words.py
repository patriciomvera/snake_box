import re,json,hashlib
from pathlib import Path
p=Path('.');q=p/'mathlib-fixed-v2';d=p/'literal-root-words-pending';d.mkdir(exist_ok=True);(d/'proofs').mkdir(exist_ok=True)
cases=json.loads((q/'CORRECTED-11-LEAVES.json').read_text());out={}
for k,c in cases.items():
 if k in ('pair6_delivery24111141113','pair6_common411_r3_h1_split_2'):continue # active H3 and known old seventh architecture excluded.
 tags=[(k,j)for j in range(6)] if k=='pair6_common411_r3_h1_split_1' else [(k,0)]
 # first-six exact projected sources use original H1 packed prefix.
 if k=='pair6_common411_r3_h1_split_1':tags=[('pair6_common411_r3_h1',j)for j in range(6)]
 datas=[json.load(open(f'packed-{tt}-{j}.json'))for tt,j in tags]
 source=(q/c['file']).read_text();assert hashlib.sha256(source.encode()).hexdigest()==c['sha256']
 decoder=16 if max((int(w,16).bit_length()+10)//11 for z in datas for w in z['root_words'])<=16 else 40
 if decoder==16:source=source.replace('Replay.readBits 40','Replay.readBits 16')
 # Each case namespace has a literal identical input word array, separate checked projection equality.
 for (tt,j),data in zip(tags,datas):
  start=source.index(f'namespace Case{j}\n');end=source.index(f'end Case{j}\n',start);a=source[start:end]
  pat=r'private def store : Replay.Store := C6Projection.mkStore (\d+) \(rows.map Prod.snd\)'
  m=re.search(pat,a);assert m;depth=m[1]
  replacement='private def rootWords : List Nat := ['+','.join(data['root_words'])+']\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\nprivate theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel\nprivate def store : Replay.Store := C6Projection.mkStore '+depth+' rootWords'
  a=a[:m.start()]+replacement+a[m.end():]
  old='  have claims : Replay.Claims (Higher.Six.model p d w) store :=\n    C6Projection.mkClaims '+depth+' (rows.map Prod.snd) (by decide +kernel) r'
  new='  rw [rowsWords] at r\n  have claims : Replay.Claims (Higher.Six.model p d w) store :=\n    C6Projection.mkClaims '+depth+' rootWords (by decide +kernel) r'
  assert a.count(old)==1;a=a.replace(old,new)
  source=source[:start]+a+source[end:]
 oldSha=c['sha256'];c['sha256']=hashlib.sha256(source.encode()).hexdigest();c['sourceBytes']=len(source.encode());c['priorV2Sha256']=oldSha;c['rootWordDecoderBound']=decoder;assert c['sourceBytes']<=524288
 dest=d/c['file'];dest.write_text(source);out[k]=c
 print(k,c['sourceBytes'],c['sha256'],'decoder',decoder)
(d/'CASES.json').write_text(json.dumps(out,indent=2)+'\n')
