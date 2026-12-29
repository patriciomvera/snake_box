"""Exact public p056 row/page reference audit and bounded opaque dictionary helper QA. No Lean invocation."""
import sys,hashlib,json,pathlib,collections,statistics,re
sys.path.insert(0,'C6-final-map-v5-whole-p056');import audit as a
D=pathlib.Path('C6-v6-page-local-source-only')
old=[x for p in a.selOld for x in a.old[p]]
pages=[a.old[i] for i in a.selOld]+[a.tar[i] for i in a.selTar]+[a.cats[i] for i in a.selCat]
seq=list(dict.fromkeys([x for p in pages for x in p]+[0,*a.oldhead,*a.tarhead,a.pivot]))
ids={x:i for i,x in enumerate(seq)}
assert len(old)==len(set(old))==18113 and a.selOld==list(range(284))
assert all(ids[x]==64*p+k for p in a.selOld for k,x in enumerate(a.old[p]))
for i,r in enumerate(a.refs):
 k=r//2;x=(a.cats[k//64][k%64] if r%2 else (a.pivot if k==18115 else a.at(a.oldhead,a.old,k)))
 assert ids[x]==ids[a.at(a.tarhead,a.tar,i)]
def pack(x,w):return sum(v<<(w*i) for i,v in enumerate(x))
def sparse(p):
 w=max(1,max(x.bit_length().bit_length() for x in p));words=[];off=[0]
 for x in p:words.extend(i+1 for i in range(x.bit_length()) if x>>i&1);off.append(w*len(words))
 value=pack(words,w);offset=pack(off,16)
 for i,x in enumerate(p):
  lo=(offset>>(16*i))&65535;hi=(offset>>(16*(i+1)))&65535;v=(value>>lo)&((1<<(hi-lo))-1)
  assert sum(1<<(((v>>(w*k))&((1<<w)-1))-1) for k in range((hi-lo)//w))==x
 return f'({w},{hex(value)},{hex(offset)})'
# Independently roundtrip exact sparse payload of every global dictionary page.
for i in range(0,len(seq),64):sparse(seq[i:i+64])
# One exact target page with max four dictionary pages, involving old full and fresh mixed page.
p=4;row=a.tar[p];rowids=[ids[x] for x in row];ps=sorted({x//64 for x in rowids});assert len(ps)==4 and any(i>=18113 for i in rowids)
w=(len(seq)-1).bit_length();mask=(1<<w)-1
S=lambda n:f'(Classical.choose {n})'
opts='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
L=['import Lean\nnamespace C6OpaquePageQA\n']
# Opaque local page witness: global selector sees only theorem names, never the sparse data of other pages.
for i in ps:
 v=sparse(seq[64*i:64*i+64]);L.append(opts+f'''theorem dictP{i} : ∃ f : Nat → Nat, f=(fun k =>
 let pair : Nat × Nat × Nat := {v}
 let a := (pair.2.2 >>> (16*k)) &&& 65535
 let b := (pair.2.2 >>> (16*(k+1))) &&& 65535
 let w := (pair.2.1 >>> a) &&& ((1 <<< (b-a))-1)
 (List.range ((b-a)/pair.1)).foldl (fun m j => let t := (w >>> (pair.1*j)) &&& ((1 <<< pair.1)-1); if t=0 then m else m ||| (1 <<< (t-1))) 0) := ⟨_,rfl⟩
''')
L.append(opts+f'theorem localDict : ∃ f : Nat → Nat, f=(fun i=>'+''.join(f'if i/64={i} then {S("dictP"+str(i))} (i%64) else ' for i in ps)+'0) := ⟨_,rfl⟩\n')
decoder=a.region(a.s['f63ee7cc'],'c6MidBank');decoder=decoder[decoder.index('let words :='):decoder.index('st.2.2.2.2.reverse[k]?.getD 0')]+'st.2.2.2.2.reverse'
L.append(opts+'theorem decode : ∃ f : (Nat × Nat) → List Nat, f=(fun pair =>\n '+decoder+') := ⟨_,rfl⟩\n')
u,n=a.tp[p];L.append(opts+f'theorem targetPair : ∃ v : Nat × Nat, v=({hex(u)},{n}) := ⟨_,rfl⟩\n')
L.append(opts+f'theorem localRows : ∃ f : Nat → Nat, f=(fun k=>({hex(pack(rowids,w))} >>> ({w}*k)) &&& {mask}) := ⟨_,rfl⟩\n')
L.append(opts+f'''theorem exactNorm : {S("decode")} {S("targetPair")} = List.ofFn (fun k : Fin 64 => {S("localDict")} ({S("localRows")} k.val)) := by
  rw [Classical.choose_spec decode,Classical.choose_spec targetPair,Classical.choose_spec localRows,Classical.choose_spec localDict,'''+','.join(f'Classical.choose_spec dictP{i}' for i in ps)+''']
  decide +kernel
''')
L.append('end C6OpaquePageQA\n')
s=''.join(L);(D/'exact-four-page-qa.lean').write_text(s)
# Negative control differs one deterministic dictionary ID in actual exact representative, no proof credit.
mut=rowids.copy();mut[0]=ids[next(x for x in seq if x!=row[0])];assert seq[mut[0]]!=row[0]
bad=s.replace(hex(pack(rowids,w)),hex(pack(mut,w)),1);assert s!=bad
# negative control local selector may return zero outside selected; choose alternate actual ID in same page instead.
for i in range(64):
 x=64*(rowids[0]//64)+i
 if x<len(seq) and seq[x]!=row[0]:mut[0]=x;break
bad=s.replace(hex(pack(rowids,w)),hex(pack(mut,w)),1);assert bad!=s
(D/'negative-one-id.lean').write_text(bad)
def stats(seq):
 idx={x:i for i,x in enumerate(seq)}
 return {n:{'pairs':sum(v),'max':max(v),'median':statistics.median(v)} for n,b,pp in [('old',a.old,a.selOld),('target',a.tar,a.selTar),('cat',a.cats,a.selCat)] for v in [[len({idx[x]//64 for x in b[p]})for p in pp]]}
j={'status':'SOURCE_ONLY_CORE_QA_NOT_EXECUTED','whole_rows':20131,'old_unique_rows':18113,'contiguous_old_pages':284,'old_id_formula':'64*p+k (for actual existing rows; last page 1 row)','dict_masks':len(seq),'sorted_incidence':stats(sorted(seq)),'old_first_incidence':stats(seq),'representative_target_page':p,'exact_dictionary_pages':ps,'row_count':64,'fresh_rows':sum(x>=18113 for x in rowids),'positiveSHA':hashlib.sha256(s.encode()).hexdigest(),'positiveBytes':len(s.encode()),'negativeSHA':hashlib.sha256(bad.encode()).hexdigest(),'actual_kernel':'NOT_RUN'}
(D/'EXACT-PAGE-AUDIT.json').write_text(json.dumps(j,indent=2)+'\n');print(json.dumps(j,indent=2))
