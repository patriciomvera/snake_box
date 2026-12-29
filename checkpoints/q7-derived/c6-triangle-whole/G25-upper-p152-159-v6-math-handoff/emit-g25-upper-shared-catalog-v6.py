"""New source-only G25 upper2-right shared-catalogue compression from the exact archived source.
No SAT or search; preserve original ordered rows and hypotheses. Not a kernel verdict.
"""
from pathlib import Path
import re,json,hashlib,sys
p=Path.cwd();stage=p/'G25-original-archive';A=json.load(open(stage/'SOURCE-ONLY-AUDIT.json'))['files'];sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((p/'G25-PARTIAL-370-source-only.zip').read_bytes())=='5a8a354a53b6977e1e59e86c64722f6597057f9f3f5d25300610034f6befe07a'
helper=(p/'recovered-G33-build-descendants.py').read_text();assert sha(helper.encode())=='09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c'
exec(helper[helper.index('def decode_bank'):helper.index('def encode_tokens')])
def read(i):
 a=A[i];s=(stage/a['file']).read_bytes();assert sha(s)==a['sha256'];return s.decode()
def bank(i):
 s=read(i);n=int(re.search(r'→ ∀ i<(\d+), ∃ k, \(\(Classical.choose c6MidBank\)',s)[1]);return decode_bank(s,n)
def tree(xs):
 def f(a,b):
  if b-a==1:return xs[a]
  m=(a+b)//2;return f'(if page < {m} then {f(a,m)} else {f(m,b)})'
 return f(0,len(xs))
def idx(xs,bits):
 pages=[sum(v<<(bits*j)for j,v in enumerate(xs[i:i+64]))for i in range(0,len(xs),64)]
 assert all(((pages[i//64]>>(bits*(i%64)))&((1<<bits)-1))==v for i,v in enumerate(xs))
 return f'let page := i/64\n  let v : Nat := {tree(list(map(hex,pages)))}\n  (v >>> ({bits}*(i%64))) &&& {(1<<bits)-1}'
def catalogue(ms):
 codes=[]
 for m in ms:
  bits=[j+1 for j in range(m.bit_length())if m>>j&1];assert len(bits)<=64 and max(bits,default=0)<8192
  w=sum(v<<(13*j)for j,v in enumerate(bits));assert sum(1<<(v-1)for j in range(64)if (v:=(w>>(13*j))&8191))==m;codes.append(w)
 pairs=[]
 for q in range(0,len(codes),64):
  b=o=k=0;cs=codes[q:q+64]
  for j,w in enumerate(cs):
   o|=k<<(16*j);b|=w<<k;k+=max(1,w.bit_length());assert k<65536
  o|=k<<(16*len(cs));pairs.append((b,o))
  for j,w in enumerate(cs):
   a=(o>>(16*j))&65535;e=(o>>(16*(j+1)))&65535;assert (b>>a)&((1<<(e-a))-1)==w
 return f'''let page := i/64
  let pair : Nat × Nat := {tree([f'({hex(b)},{hex(o)})'for b,o in pairs])}
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let e := (pair.2 >>> (16*(k+1))) &&& 65535
  let code := (pair.1 >>> a) &&& ((1 <<< (e-a))-1)
  (List.range 64).foldl (fun m j => let x := (code >>> (13*j)) &&& 8191
                                   if x=0 then m else m ||| (1 <<< (x-1))) 0'''
def name(i):return 'OMA.R_'+Path(A[i]['file']).stem.replace('.','_')
lo=int(sys.argv[1]);assert 128<=lo<=240 and lo%8==0;first=A[256+lo];top=next(i for i,r in enumerate(A[:256]) if r['file']==first['ordered_relative_ancestors'][5]);parent=next(i for i,r in enumerate(A[:256]) if r['file']==first['ordered_relative_ancestors'][4]);assert len(A[top]['ordered_relative_ancestors'])==5;out=p/f'G25-p{lo}-{lo+7}-shared-v6-source-only';out.mkdir(exist_ok=True)
rows=[]
for top,indices in [(top,list(range(top,top+7)))]:
 banks={i:bank(i)for i in indices};orig=bank(parent);rootbank=bank(0) if False else None
 # Catalogue includes all internal midpoint masks, external upper midpoint and all genuine pivot literals.
 # The upper initial boundary input from the donor root (bank0) is kept canonical, deliberately not remapped.
 special={0}
 for i in [parent]+indices:
  s=read(i); h=s[s.index('def H1'):];special.update(int(x,16)for x in re.findall(r'else (0x[0-9a-f]+)',h))
 ms=sorted(set().union(*[set(v)for v in banks.values()],set(orig),special),key=lambda m:tuple(j for j in range(m.bit_length())if m>>j&1));lookup={m:i for i,m in enumerate(ms)};bits=max(1,(len(ms)-1).bit_length());cat=catalogue(ms)
 cat_name='c6SharedCatalogue';cat_ref=name(top)+'.'+cat_name
 opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
 for i,ms0 in banks.items():
  s=read(i);ids=[lookup[m]for m in ms0];assert [ms[j]for j in ids]==ms0
  a=s.index('set_option maxHeartbeats',s.index('namespace '));b=s.index('theorem c6MidBank',a);end=s.index('\n\nset_option',b)
  old=s[b:end];tail=old[old.index(' ∧\n  b 0 ='):old.index(' := by\n  refine')]
  qual=cat_name if i==top else cat_ref
  intro=''
  if i==top:intro=opt+f'theorem {cat_name} : ∃ b : Nat → Nat, b=(fun i : Nat => {cat}) := ⟨_,rfl⟩\n\n'
  intro+=opt+f'theorem c6BankIds : ∃ b : Nat → Nat, b=(fun i : Nat => {idx(ids,bits)}) := ⟨_,rfl⟩\n\n'
  intro+=opt+f'theorem c6MidBank : ∃ b : Nat → Nat,\n  b = (fun j : Nat => (Classical.choose {qual}) ((Classical.choose c6BankIds) j))'+tail+f' := by\n  refine ⟨_,rfl,?_⟩\n  rw [Classical.choose_spec {qual}, Classical.choose_spec c6BankIds]\n  decide +kernel'
  text=s[:a]+intro+s[end:];assert text[text.index('def H1'):]==s[s.index('def H1'):];assert len(text.encode())<=524288
  f=out/A[i]['file'];f.parent.mkdir(parents=True,exist_ok=True);f.write_text(text)
  rows.append(dict(archive_index=i,original_source_sha256=A[i]['sha256'],file=A[i]['file'],sha256=sha(text.encode()),bytes=len(text.encode()),count=len(ids),catalogue_size=len(ms),catalogue_sha256=sha(json.dumps(list(map(hex,ms)),separators=(',',':')).encode()),all_masks_exact=True,all_H_main_bytes_exact=True,ordered_ancestor_source_only=True))
 print(top,len(ms),sum(map(len,banks.values())),len(cat.encode()))
(out/'SOURCE-AUDIT.json').write_text(json.dumps(dict(status='NEW source-only genuine upper bridge alternative; not kernel or official accepted',rows=rows),indent=2)+'\n')
print(len(rows),max(r['bytes'] for r in rows),sum(r['bytes']for r in rows))
