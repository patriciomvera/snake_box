#!/usr/bin/env python3
'''Static-only exact packet9 on two-cut aggregate, grouped origins avoid full nested state decoder.''' 
import pathlib,json,re,hashlib,collections
exec(pathlib.Path('emit_U25_aggregate_6534_7962.py').read_text());src=pathlib.Path('emit_U25_sixth_complete.py').read_text();exec(src[src.index('def concrete_state(q):'):src.index('for node in planNodes:\n if node[\'kind\']!=\'proof\'')]);q=9;node=next(x for x in planNodes if x.get('packet')==q);target=node['target'];pp=node['prev'];qa,qb=packets[q-1];rows=local[qa:qb];rowset={i for i,_,_ in rows};external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);groups=collections.defaultdict(list)
for i,x in enumerate(external):groups[next(j for j,c in enumerate(counts)if ix[x]<c)].append(i)
assert sum(len(v)for v in groups.values())==len(external) and all(v==list(range(v[0],v[-1]+1))for v in groups.values());source=packet_body(q,target,pp)
# Exact genuine path to packet9; do not emit other leaves or change first representative.
path=[];cur=pp
while cur!=r:
 pn=next(x for x in planNodes if x['kind']=='reduction' and pathlib.Path(x['file']).stem==cur);path.append(pn);cur=pn['prev']
for z in reversed(path):
 aa,mm,bb=z['inputState'],z['mid'],z['outputState'];rr=pathlib.Path(z['file']).stem;t=z['target'];prev=z['prev'];nn=ns(rr);ss=f'''{imp(prev)}
import Mathlib
namespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[aa],counts[aa])}) → {valid(states[mm],counts[mm])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mm],counts[mm])}) → {valid(states[bb],counts[bb])}
{opt}theorem main : H1 → H2 → {ns(prev)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';f='reductions/'+rr+'.lean';
 if f in files:assert (output/f).read_text()==ss
 else:emit('reductions',rr,ss)
# Remove repeated full bankIn re-decoding. Retain exact local ws/ts/os, seedRef and out proof bytes.
bankstart=source.index('def bankIn :');bankend=source.index('def ws :',bankstart);source=source[:bankstart]+source[bankend:];seedstart=source.index(opt+'theorem seedPg');seedend=source.index(opt+'theorem checkOK',seedstart);extra='';cnt=counts[q-1];state=states[q-1];auditgroups=[]
for j,positions in groups.items():
 lo,hi=positions[0],positions[-1]+1;off=0 if j==0 else counts[j-1];lim=counts[j];origin=inBank if j==0 else N+f'.u25Fresh{j}';assert all(off<=ix[external[i]]<lim for i in positions);assert all(data[external[i]]==data[ids[ix[external[i]]]]for i in positions)
 # Choose once from exact origin bank, never rewrite full nested state. Arithmetic bounds are checked by kernel.
 cond=lambda i:f'{off} ≤ seedRef ({i}) ∧ seedRef ({i}) < {lim} ∧ seedMask ({i}) = (Classical.choose {origin}) (seedRef ({i})-{off})';prefix=f'origin{j}';pg,dp=paged(prefix,lo,hi,lambda st,n:f'theorem {prefix}Pg{st} : ∀ k : Fin {n}, {cond(str(st)+"+k.val")} := by\n  rw [Classical.choose_spec {origin}]\n  decide +kernel');extra+=pg+'\n'+opt+f'theorem {prefix}Eq (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {cond("i")} := by\n'+dp+'\n'
 extra+=f'{opt}theorem {prefix}Lift (i : Nat) (hl : {off} ≤ i) (hi : i < {lim}) : (Classical.choose {state}) i = (Classical.choose {origin}) (i-{off}) := by\n'
 for k in range(q-1,j,-1):extra+=f'  rw [{N}.u25Inherited{k} i (by omega)]\n'
 if j==0:extra+='  simp only [Nat.sub_zero]\n'
 else:extra+=f'  simpa only [show {off}+(i-{off})=i by omega] using {N}.u25FreshAt{j} (i-{off}) (by omega)\n'
 auditgroups.append(dict(origin=j,seedRange=[lo,hi],ordinalRange=[off,lim],seedCount=hi-lo))
extra+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {state}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
'''
# Balanced dispatch over the exact sorted origin segments, each case discharges its own range by omega.
gs=list(groups.items())
def dispatch(a,b,indent):
 if b-a==1:
  j,pos=gs[a];pre=' '*indent;return [pre+f'obtain ⟨lo,hi,eq⟩ := origin{j}Eq i (by omega) (by omega)',pre+f'have v := h (seedRef i) (by omega)',pre+f'rw [origin{j}Lift (seedRef i) lo hi, ← eq] at v',pre+'unfold seedMask at v',pre+'rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v',pre+'exact v']
 m=(a+b)//2;cut=gs[m][1][0];pre=' '*indent;l=dispatch(a,m,indent+2);rr=dispatch(m,b,indent+2);return [pre+f'by_cases hs{cut} : i < {cut}',pre+'· '+l[0].lstrip(),*l[1:],pre+'· '+rr[0].lstrip(),*rr[1:]]
extra+='\n'.join(dispatch(0,len(gs),2))+'\n';source=source[:seedstart]+extra+source[seedend:];f=emit('proofs',target,source);a=json.loads((output/'SOURCE-AUDIT.json').read_text());a.update(sourceOnlyAggregate=True,originProbe=dict(packet=q,target=target,groups=auditgroups,oldSeedCount=len(external),inputCount=cnt,newProofBytes=f.stat().st_size,sourceSHA=H(f.read_bytes()),noNestedBankDecoder=True,exactSameRUPRows=True),files=files);(output/'SOURCE-AUDIT.json').write_text(json.dumps(a,indent=2)+'\n');print('ORIGIN_PROBE',a['originProbe'])
