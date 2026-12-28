#!/usr/bin/env python3
"""Exact deterministic source-only occupancy split of a packed Store4 proof.
Each new proof retains original root bank and physical proof terms. No solver."""
from decode import decode,res,flatten_program,sha
import re,json,pathlib,heapq,collections,sys
def bits(m):
    out=[]
    while m:
        q=m&-m;out.append(q.bit_length()-1);m^=q
    return out
def occupied(v):
    assert 1<=v<=128
    x=(v-1)%64;s=(v-1)//64;op='=' if s==0 else '≠'
    return x,s,op,f'∃ i : Fin 52, (z i).2.val = {x} ∧ (z i).1 {op} (z 0).1'
def proof_hyps(text,h):
    m=re.search(r'^def H'+str(h)+r' : Prop :=\s*(.*?)(?=\ndef H|\ntheorem main)',text,re.M|re.S)
    assert m
    body=m[1].rstrip();assert body.endswith('→ False')
    hs=[]
    for q in re.finditer(r'\(\(∃ i : Fin 52, \(z i\)\.2\.val = (\d+) ∧ \(z i\)\.1 ([=≠]) \(z 0\)\.1\) ↔ (True|False)\)',body):
        v=1+int(q[1])+(64 if q[2]=='≠' else 0);hs.append((v,q[3]=='True'))
    assert len(hs)==len(set(v for v,val in hs))
    return body,hs
def restrict(d,v,val):
    true=1<<(2*v+(0 if val else 1));false=1<<(2*v+(1 if val else 0))
    out=[];rep={}
    for i,x in enumerate(d['nodes']):
        if i not in d['live']:continue
        m=x['mask'];allowed=m|false
        if m&true:rep[i]=None;continue
        if 'root_slot'in x:
            rep[i]=len(out);out.append(dict(x));continue
        aa,bb=(rep[z]for z in x['parents'])
        opts=[k for k in [aa,bb]if k is not None and not(out[k]['mask']&~allowed)]
        if opts:
            rep[i]=min(opts,key=lambda k:(out[k]['mask'].bit_count(),k));continue
        if aa is None or bb is None:return None
        mm,p,f=res(out[aa]['mask'],out[bb]['mask'],d['mask'])
        if mm&~allowed or mm&true:return None
        rep[i]=len(out);out.append({'mask':mm,'parents':(aa,bb),'pivot':p})
    goal=rep[d['goal_id']]
    if goal is None:return None
    live=set();todo=[goal]
    while todo:
        a=todo.pop()
        if a in live:continue
        live.add(a);todo.extend(out[a].get('parents',()))
    m=out[goal]['mask'];assert not(m&~(d['goal']|false)) and not(m&true)
    return {'nodes':out,'goal_id':goal,'goal':m,'live':live,'steps':sum('parents'in out[i] for i in live),'depth':d['depth'],'n':d['n'],'mask':d['mask']}
def compile_prog(p):
    nodes=p['nodes'];live=p['live'];steps=[i for i,x in enumerate(nodes)if i in live and 'parents'in x]
    roots={i:nodes[i]['root_slot']for i in live if 'root_slot'in nodes[i]}
    assert len(set(roots.values()))==len(roots)
    slot_of=dict(roots);free=[i for i in range(4**p['depth'])if i not in roots.values()];heapq.heapify(free)
    last={}
    for si,i in enumerate(steps):
        for k in nodes[i]['parents']:last[k]=si
    toks=[];acc=None;maxslot=max(roots.values(),default=-1)+1
    def tok(slot,tag):
        nonlocal maxslot
        assert 0<=slot<8192 and slot<4**p['depth']
        maxslot=max(maxslot,slot+1);toks.append((slot<<2)|tag)
    if not steps:
        tok(slot_of[p['goal_id']],1);acc=p['goal_id']
    for si,i in enumerate(steps):
        a,b=nodes[i]['parents'];av,bv=nodes[a]['mask'],nodes[b]['mask'];want=nodes[i]['mask']
        assert res(av,bv,p['mask'])[0]==want
        if acc==a:tok(slot_of[b],2)
        elif acc==b and res(bv,av,p['mask'])[0]==want:tok(slot_of[a],2)
        else:tok(slot_of[a],1);tok(slot_of[b],2)
        acc=i
        for k in set((a,b)):
            if last[k]==si and k in slot_of:
                heapq.heappush(free,slot_of.pop(k))
        if i!=p['goal_id']:
            assert i in last
            only_next=False
            if last[i]==si+1 and si+1<len(steps):
                nxt=nodes[steps[si+1]];a1,b1=nxt['parents'];other=b1 if a1==i else a1
                only_next=(a1==i and b1!=i)or(b1==i and a1!=i and res(nodes[i]['mask'],nodes[other]['mask'],p['mask'])[0]==nxt['mask'])
            if not only_next:
                assert free
                slot=heapq.heappop(free);slot_of[i]=slot;tok(slot,3)
    assert acc==p['goal_id']
    return toks,maxslot
def encode(toks):
    assert all(0<=t<32768 for t in toks)
    t=list(toks)
    while len(t)%16:t.append(0)
    if not t:t=[0]*16
    groups=[];i=0
    while i<len(t):
        n=min(64,1<<(((len(t)-i)//16).bit_length()-1));chunk=t[i:i+16*n]
        word=sum(v<<(15*j)for j,v in enumerate(chunk));groups.append(f'(ReplayFast.packedGroup {n.bit_length()-1} 0x{word:x})');i+=16*n
    def join(x):
        if len(x)==1:return x[0]
        m=len(x)//2;return f'(q {join(x[:m])} {join(x[m:])})'
    expr=join(groups);assert flatten_program(expr)==t
    return expr
def mod(k):return 'R_'+k.replace('.','_')
def layer_block(v,val,j):
    x,s,op,pred=occupied(v)
    if val:
        return f"""  · change Q7.OrbitH7.ext p d {v} ≠ false
    have hv : Q7.OrbitH7.ext p d {v} = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := {x}) (s := {s}) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j{j}.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]"""
    lp=("have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he" if s==0 else
        "have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne")
    return f"""  · change Q7.OrbitH7.ext p d {v} ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := {x}) (s := {s}) (by decide) (by decide)).mp hv
    have hpred : ({pred}) :=
      ⟨i, (hcol i).symm.trans hi, by
        {lp}⟩
    exact (j{j}.mp hpred)"""
def layer_fix(block):
    old='by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]'
    if old not in block:return block
    m=re.search(r'\(s := ([01])\)',block);assert m
    s=int(m[1]);pred=next(x for x in block.splitlines()if 'have hpred' in x)
    assert ('≠' in pred)==(s==1)
    new=("by\n        have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he" if s==0 else "by\n        have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne")
    return block.replace(old,new,1)
def child_source(src,d,p,key,v,val,parent_body,hs):
    k=key+'.R1.H'+str(2 if val else 1);pm=mod(key+'.R1')
    toks,maxslot=compile_prog(p);expr=encode(toks)
    # All root proofs remain byte-identical; only the packed replay and final target proof change.
    s=re.sub(r'^private def pr : ReplayFast.Prog := .+$','private def pr : ReplayFast.Prog := '+expr,src,count=1,flags=re.M)
    oldhex='0x'+format(d['goal'],'x');newhex='0x'+format(p['goal'],'x')
    s=s.replace(').2 = '+oldhex+' := by rfl',').2 = '+newhex+' := by rfl',1).replace('Replay.Sat f '+oldhex+' :=','Replay.Sat f '+newhex+' :=',1)
    oldimport=s.splitlines()[0];assert oldimport.startswith('import OMAReductions.')
    s=s.replace(oldimport,'import OMAReductions.'+pm,1)
    # Update theorem before reusing the old physical model prefix. Keep all prior assumptions exact.
    s=re.sub(r'^theorem OMA.solution : .+ := by$','theorem OMA.solution : OMA.'+pm+'.H'+str(2 if val else 1)+' := by',s,count=1,flags=re.M)
    s=re.sub(r'(^  intro z inj adj ends l holes seen dbl[^\n]*)',lambda m:m[1]+' j'+str(len(hs)),s,count=1,flags=re.M)
    head='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
    if 'set_option maxHeartbeats 4000000 in\n'+head not in s:
        s=s.replace(head,'set_option maxHeartbeats 4000000 in\n'+head,1)
    oldline=re.search(r'^  have hsat : Replay.Sat \(Q7.OrbitH7.ext p d\) (0x[0-9a-f]+) := TripleBLeaf.last .*$',s,re.M)
    assert oldline and oldline[1]==oldhex
    prefix=s[:oldline.start()]
    peelstart=src.index('  refine peel_all ')
    peelend=src.index('\n',peelstart)
    oldbits=json.loads(re.search(r'peel_all (\[[^\]]*\])',src[peelstart:peelend])[1]);assert oldbits==bits(d['goal'])
    tail=src[peelend+1:]
    blocks=re.findall(r'^  · change[\s\S]*?(?=^  · change|\Z)',tail,re.M)
    assert len(blocks)==len(oldbits)
    bm={b:layer_fix(z.rstrip()) for b,z in zip(oldbits,blocks)}
    newbits=bits(p['goal'])
    newbit=2*v+(1 if val else 0)
    assert set(newbits)<=set(oldbits)|{newbit}
    bm[newbit]=layer_block(v,val,len(hs))
    s=prefix+f'  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) {newhex} := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc\n'
    if not newbits:s+=f'  exact peel_all [] {newhex} hsat (by intro k hk; cases hk) (by rfl)\n'
    else:
        s+=f'  refine peel_all {newbits} {newhex} hsat ?_ (by rfl)\n  intro k hk\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n  rcases hk with '+(' | '.join(['rfl']*len(newbits)))+'\n'
        s+='\n'.join(bm[b]for b in newbits)+'\n'
    q=decode(s);assert q['goal']==p['goal'] and q['steps']==p['steps'] and q['max_slot']==maxslot
    # The only changes before original program are exact import line; root bank text identical.
    oldbank=src[src.index('namespace TripleBLeaf'):src.index('private abbrev q := ReplayFast.Prog.seq')]
    assert s[s.index('namespace TripleBLeaf'):s.index('private abbrev q := ReplayFast.Prog.seq')]==oldbank
    return k,s,dict(actual_steps=q['steps'],max_live_slots=q['max_slot'],bytes=len(s.encode()),sha256=sha(s.encode()),final_bits=newbits)
def reduction(key,v,body,hs):
    pm=mod(key.rsplit('.H',1)[0]);field='H'+key.rsplit('.H',1)[1];rmod=mod(key+'.R1')
    _,_,_,pred=occupied(v);bodies=[body[:-len('False')]+f'(({pred}) ↔ {b}) → False'for b in ['False','True']]
    assert max(map(len,bodies))<=2000
    js=' '.join('j'+str(i)for i in range(len(hs)));js=(' '+js)if js else ''
    s=f'''import OMAReductions.{pm}
import Mathlib
namespace OMA.{rmod}
def H1 : Prop :=
{bodies[0]}
def H2 : Prop :=
{bodies[1]}
theorem main : H1 → H2 → OMA.{pm}.{field} := by
  intro h1 h2 z inj adj ends l holes seen dbl{js}
  by_cases e0 : {pred}
  · exact h2 z inj adj ends l holes seen dbl{js} (by simp only [e0, iff_true, iff_false])
  · exact h1 z inj adj ends l holes seen dbl{js} (by simp only [e0, iff_true, iff_false])
end OMA.{rmod}
'''
    return s,bodies
def split_once(src,parent,key,expected_step=None,expected_slot=None):
    d=decode(src)
    if expected_step is not None:assert d['steps']==expected_step and d['max_slot']==expected_slot
    body,hs=proof_hyps(parent,key.rsplit('.H',1)[1])
    assigned={v for v,_ in hs}
    counts=collections.Counter(x['pivot']for i,x in enumerate(d['nodes'])if i in d['live'] and x.get('pivot')is not None and 1<=x['pivot']<=128 and x['pivot']not in assigned)
    best=None
    for v,_ in counts.most_common(6):
        a,b=restrict(d,v,False),restrict(d,v,True)
        if a is None or b is None:continue
        score=max(a['steps'],b['steps'])+.3*(a['steps']+b['steps'])
        if best is None or score<best[0]:best=(score,v,a,b)
    assert best,'no deterministic exact projection pivot'
    _,v,a,b=best
    assert max(a['steps'],b['steps'])<d['steps']
    r,bodies=reduction(key,v,body,hs)
    children=[child_source(src,d,p,key,v,val,body,hs)for p,val in [(a,False),(b,True)]]
    return r,children,v
def main():
    srcp=pathlib.Path(sys.argv[1]);pp=pathlib.Path(sys.argv[2]);key=sys.argv[3];out=pathlib.Path(sys.argv[4]);out.mkdir(exist_ok=True)
    src=srcp.read_text();par=pp.read_text()
    r,ch,v=split_once(src,par,key,int(sys.argv[5]),int(sys.argv[6]))
    (out/'reduction.lean').write_bytes(r.encode())
    for i,(k,s,info)in enumerate(ch):
        (out/f'child{i+1}.lean').write_bytes(s.encode());print(json.dumps(info|{'target':k}))
    print('SPLIT',v)
if __name__=='__main__':main()

