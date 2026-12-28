#!/usr/bin/env python3
"""Decode existing source-only ReplayFast packedGroup into exact local binary DAG.
No search, no Lean execution. Verify exact program target and source hash first."""
import re,hashlib,json,sys,pathlib
def sha(b):return hashlib.sha256(b).hexdigest()
def read_bits(v,n=16,base=2048):
    m=0
    for _ in range(n):
        if not v:break
        m|=1<<(v%base);v//=base
    assert not v
    return m
def parse_tree(s,defs):
    toks=re.findall(r'\(|\)|\.fork|leaf|st[A-Z]+|0x[0-9a-fA-F]+|[0-9]+',s)
    assert re.sub(r'\s+','',s)==''.join(toks)
    i=0
    def f():
        nonlocal i
        t=toks[i];i+=1
        if t=='(':
            x=f();assert toks[i]==')';i+=1;return x
        if t=='.fork':return ('fork',f(),f())
        if t=='leaf':
            v=int(toks[i],0);i+=1;return ('leaf',read_bits(v))
        assert t in defs,t
        return defs[t]
    r=f();assert i==len(toks);return r
def get_tree(t,i):
    while t[0]=='fork':
        t=t[2] if i%2 else t[1];i//=2
    return t[1]
def flatten_program(s):
    toks=re.findall(r'\(|\)|\bq\b|ReplayFast\.packedGroup|0x[0-9a-fA-F]+|[0-9]+',s)
    assert re.sub(r'\s+','',s)==''.join(toks)
    i=0;groups=[]
    def f():
        nonlocal i
        t=toks[i];i+=1
        if t=='(':
            f();assert toks[i]==')';i+=1;return
        if t=='q':f();f();return
        assert t=='ReplayFast.packedGroup',t
        d=int(toks[i]);w=int(toks[i+1],0);i+=2
        assert 0<=d<=6 and w.bit_length()<=240*(1<<d)
        groups.append((d,w))
    f();assert i==len(toks)
    out=[]
    for d,w in groups:
        start=w
        for _ in range(16*(1<<d)):
            out.append(w & 32767);w >>=15
        assert w==0
        assert sum(v<<(15*j) for j,v in enumerate(out[-16*(1<<d):]))==start
    return out
def res(x,y,mask):
    q=x&(y>>1)&mask
    if q:
        z=q&-q;return (x^z)|(y^(z<<1)),z.bit_length()//2,False
    q=(x>>1)&y&mask
    if q:
        z=q&-q;return (y^z)|(x^(z<<1)),z.bit_length()//2,True
    return x|y,None,False
def decode(s):
    start=s.index('namespace TripleALeaf')
    block=s[start:s.index('end TripleALeaf',start)]
    defs={}
    for name,body in re.findall(r'^private def (st[A-Z]+) : Replay.Store := (.+)$',block,re.M):
        assert name not in defs
        defs[name]=parse_tree(body,defs)
    tree=parse_tree(re.search(r'^def s0 : Store := (.+)$',block,re.M).group(1),defs)
    prog=re.search(r'^private def pr : ReplayFast.Prog := (.+)$',block,re.M).group(1)
    toks=flatten_program(prog)
    m=re.search(r'^private theorem ok : \(ReplayFast.runProg (\d+) \(ReplayFast.evenMask (\d+)\) .*\)\.2 = (0x[0-9a-f]+) := by rfl$',block,re.M)
    assert m
    depth,n,goal=int(m[1]),int(m[2]),int(m[3],16)
    assert re.search(r'^theorem last .* : Replay.Sat f '+re.escape(m[3])+r' :=$',block,re.M)
    mask=((1<<(128*n))-1)//3
    nodes=[];roots={};slots={}
    def get(i):
        assert 0<=i<4**depth
        if i in slots:return slots[i]
        if i not in roots:
            roots[i]=len(nodes);nodes.append({'mask':get_tree(tree,i),'root_slot':i})
        return roots[i]
    acc=get(0);steps=0;max_slot=0;union=0
    for tok in toks:
        tag=tok&3;slot=tok>>2
        if not tag:assert tok==0;continue
        assert slot<4**depth
        max_slot=max(max_slot,slot+1)
        if tag==1:acc=get(slot)
        elif tag==3:slots[slot]=acc
        else:
            y=get(slot);x=acc
            out,piv,flip=res(nodes[x]['mask'],nodes[y]['mask'],mask)
            if piv is None:union+=1
            elif flip:
                assert nodes[y]['mask']&(1<<(2*piv)) and nodes[x]['mask']&(2<<(2*piv))
            else:assert nodes[x]['mask']&(1<<(2*piv)) and nodes[y]['mask']&(2<<(2*piv))
            nodes.append({'mask':out,'parents':(x,y),'pivot':piv})
            acc=len(nodes)-1;steps+=1
    assert nodes[acc]['mask']==goal
    live=set();todo=[acc]
    while todo:
        i=todo.pop()
        if i in live:continue
        live.add(i);todo.extend(nodes[i].get('parents',()))
    return dict(tree=tree,toks=toks,nodes=nodes,root_slots=roots,depth=depth,n=n,mask=mask,goal=goal,goal_id=acc,steps=steps,max_slot=max_slot,live=live,union=union)
def main():
    p=pathlib.Path(sys.argv[1]);b=p.read_bytes();assert sha(b)==sys.argv[2]
    d=decode(b.decode('utf8'))
    print(json.dumps({k:d[k] for k in ['steps','max_slot','goal','goal_id','depth','n','union']}|{'nodes':len(d['nodes']),'root_slots':len(d['root_slots']),'live':len(d['live'])}))
if __name__=='__main__':main()

