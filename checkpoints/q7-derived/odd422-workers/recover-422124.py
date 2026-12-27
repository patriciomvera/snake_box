"""Verify and reconstruct the exact receipt files for one candidate from job stdout.
Usage: python3 recover.py 422124 A.log NEW_OUTPUT_DIR
"""
import base64,gzip,hashlib,json,re,sys
from pathlib import Path
if len(sys.argv)!=4 or not __debug__:raise SystemExit(__doc__)
key=sys.argv[1].removeprefix("odd4_delivery")
assert re.fullmatch(r"422124[1-4]*",key)
table=Path(__file__).with_name("422124.tsv")
_,_,source,chain=next(row.split('\t') for row in table.read_text().splitlines() if row.split('\t')[1]==key)
label="odd4_delivery"+key
files={"checked.sha256","verdict.json","check.log","lint.log","tests/identifier","tests/ancestors.json","tests/lint.json","tests/lineage.json"}
chunks={f:{} for f in files};sizes={};counts={}
lineage=accepted=False
for line in Path(sys.argv[2]).read_text(errors='replace').splitlines():
 m=re.search(r'\b(Q7_HF_HASH|Q7_HF_RECEIPT|Q7_HF_ACCEPTED|Q7_HF_UNVERIFIED|Q7_LINEAGE) '+label+r'(?=\s|$)',line)
 if not m:continue
 values=line[m.end():].split()
 if m[1]=='Q7_LINEAGE':
    assert values==[source,*chain.split(',')]
    lineage=True
 elif m[1]=='Q7_HF_HASH':
    f,n,digest=values;assert f in files
    assert sizes.setdefault(f,(int(n),digest))==(int(n),digest)
 elif m[1]=='Q7_HF_RECEIPT':
    f,i,n,data=values;i=int(i);n=int(n)
    assert f in files and 1<=i<=n and counts.setdefault(f,n)==n
    assert chunks[f].setdefault(i,data)==data
 elif m[1]=='Q7_HF_ACCEPTED':accepted=True
 else:raise ValueError("unverified attempt in input log")
assert lineage and accepted and set(sizes)==set(counts)==files
raw={}
for f in files:
 assert len(chunks[f])==counts[f]
 data=''.join(chunks[f][i] for i in range(1,counts[f]+1))
 b=gzip.decompress(base64.b64decode(data,validate=True))
 assert (len(b),hashlib.sha256(b).hexdigest())==sizes[f]
 raw[f]=b
assert dict((f,h) for h,f in (l.split() for l in raw["checked.sha256"].decode().splitlines()))=={f:sizes[f][1] for f in files if f!="checked.sha256"}
v=json.loads(raw['verdict.json']);lint=json.loads(raw['tests/lint.json'])
assert json.loads(raw['tests/lineage.json'])['sha256']==source and json.loads(raw['tests/ancestors.json'])['ok']
assert all(v.get(k)==lint.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
assert Path(v['file']).stem==raw['tests/identifier'].decode().strip()
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
out=Path(sys.argv[3]);out.mkdir(exist_ok=False)
for f,b in raw.items():
 p=out/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
print(label,source,sizes['verdict.json'][1])
