from pathlib import Path
from zipfile import ZipFile
import os,sys,hashlib,json,re,io,lzma,gzip
from emit_c4 import packed
from prune import compact
def sha(b):return hashlib.sha256(b).hexdigest()
root=Path(__file__).resolve().parent
em=root/'em'
regs=json.loads((root/'cases.json').read_text())
cases={k[14:]:v for k,v in {**regs,**json.loads((em/'cases.json').read_text())}.items() if k.startswith('even4_delivery')}
def text(v):
 b=(em/v['file']).read_bytes();assert sha(b)==v['sha256']
 return b.decode()
def parent_text(key):
 s=text(cases[key[:-1]])
 return s.split('namespace ')[1].splitlines()[0],re.split(r'(?m)^(?:def H|section|theorem)',s.split('def H'+key[-1]+' : Prop :=\n')[1])[0].strip()
def holes(prefix):
 return sorted([k+i for k,v in cases.items() if k.startswith(prefix) for i in '1234'[:v['subgoals']] if k+i not in cases],key=lambda k:(-len(k),k))
def prepare(code):
 bank=(root/'raw/Q7-budgets-22-24.zip').read_bytes()
 assert sha(bank)=='5a7047b8b44396fe3e54e111f04d472a9fc9309eb5c6e7e408d482f937364dad'
 b=ZipFile(io.BytesIO(bank)).read('Q7-'+code+'.zip')
 assert sha(b)=={'000356':'c34376cdd03f318c075d6edb0bf7a1749f35652292f41f3684c63d1274b7de40','112256':'c9bcb6a9bab58056bb473360d8436cad2655c82fcf84f4cf281f308c14798443'}[code]
 z=ZipFile(io.BytesIO(b))
 for l in z.read('SOURCE.sha256').decode().splitlines():
    h,f=l.split(None,1);assert sha(z.read(f))==h
 p=root/'private'/code;p.mkdir(parents=True,exist_ok=True)
 for n in ['root_ids','p.cnf','trim.log','p.lrat']:
    d=z.read(n) if n!='p.lrat' else lzma.decompress(z.read(n+'.xz'))
    if (p/n).exists():assert (p/n).read_bytes()==d
    else:(p/n).write_bytes(d)
 rules=re.findall(r'\(m\.\w+.*?\(by decide\)\)',z.read('Z'+code+'Link.lean').decode())
 orig=text(cases[{'000356':'424222111131','112256':'424223114412'}[code]])
 parts=orig[orig.index('namespace Q7'):orig.index('namespace Replay')]+orig[orig.index('namespace Cert'+code,orig.index('end Replay.Compact')):orig.rindex('namespace Cert'+code)]
 tail=(root/'tmpl').read_text().split('open Q7.Orbit003456 Cert003456')[-1].replace('003456',code)
 tmpl=parts+f'\nopen Q7.Orbit{code} Cert{code}\n'+tail
 return p,rules,tmpl
def export(tmpl,code):
 def fragment(a,b):return tmpl[tmpl.index(a):tmpl.index(b)]
 g=fragment('private theorem partition (','def columns ').split('-- true indexes odd holes')[0]
 l=fragment('theorem lsb_pow2 (','def evenMask ')
 assert g.count('theorem ')==2 and l.count('theorem ')==1
 return tmpl.replace(g,'').replace(l,''),f'\nnamespace Q7.Orbit{code}\n'+g.replace('private theorem ','theorem ')+f'end Q7.Orbit{code}\nnamespace ReplayFast\n'+l+'end ReplayFast\n'
def setup(code):
 p,rules,tmpl=prepare(code)
 base,m,A,B,K,vis,goal,roots=graph(p,None)
 assert len(roots)==len(rules)
 names=dict(zip((i for i,r in roots),rules))
 for group in holes({'000356':'424222','112256':'424223'}[code]):
    folder=root/'build'/group;folder.mkdir(exist_ok=True,parents=True)
    os.chdir(folder)
    if Path('out/manifest.json').exists():continue
    ns,typ=parent_text(group)
    initial=[(int(i)+1+64*(eq=='≠'),b=='True') for i,eq,b in re.findall(r'∃ i,\(z i\).2.val=(\d+) ∧ \(z i\).1([≠=])\(z 0\).1\) ↔ (True|False)',typ)]
    assert len(initial)==typ.count('↔')-2 and initial,(group,len(initial),typ[-110:])
    pre=typ.split('((∃ i,')[0].strip()+'\n let f := fun n : Nat => if n ≤ 128 then\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\n else n-129=(z 0).2.val ∨ n-129=(z 51).2.val'
    a=sum(1<<(2*i+int(b)) for i,b in initial)
    lift='  intro '+' '.join('in'+str(i) for i,b in initial)+'\n'
    for i,b in initial:
        expr=f'((∃ i,(z i).2.val={(i-1)%64} ∧ (z i).1'+('≠' if i>64 else '=')+'(z 0).1)'
        lift+=f'  have h{i} : '+('' if b else '¬')+f'f {i} := by\n    have t : '+('' if b else '¬')+expr+') := '+(f'in{i}.mpr trivial' if b else f'fun t => in{i}.mp t')+'\n    simpa [f] using t\n'
    print('convert',group,len(initial),flush=True)
    convert(code,base,A,B,K,roots,goal,names,group,ns,pre,a,lift,tmpl)
def convert(code,base,A,B,K,roots,goal,names,group,ns,pre,start,lift,full):
 tmpl,helpers=export(full,code)
 E=sum(1<<(2*i) for i in range(220))
 def flip(a):return ((a&E)<<1)|((a>>1)&E)
 import collections
 def restrict(a,t,old=None):
    u={}
    def reduce(i,r):
        v=r&~a
        e='Z'+str(i)
        for j in bits(r^v):
            h=j//2
            e=f'(R {e} u{h} {h})' if j%2==0 else f'(R u{h} {e} {h})'
        return e
    while True:
        b=a
        for i,r in roots:
            v=r&~a
            if not v:return {},{},(reduce(i,r),u),None
            if v.bit_count()==1 and not a&flip(v):
                u[(v.bit_length()-1)//2]=reduce(i,r)
                a|=flip(v)
        if a==b:break
    tasks={t};order=[]
    for i in (reversed(old) if old is not None else range(t,len(base)-1,-1)):
        if i not in tasks:continue
        x,y,p=old[i] if old is not None else (A[i],B[i],K[i])
        n=2*p
        if not a>>(n+1)&1:tasks.add(x)
        if not a>>n&1:tasks.add(y)
        order.append((i,x,y,p))
    D={i:(i,r&~a) for i,r in roots}
    edges={}
    tbl={}
    for i,L,R,p in reversed(order):
        n=2*p
        if a>>n&1:D[i]=D[L];continue
        if a>>(n+1)&1:D[i]=D[R];continue
        x,v=D[L];y,w=D[R]
        if not v>>n&1:D[i]=(x,v);continue
        if not w>>(n+1)&1:D[i]=(y,w);continue
        r=(v^(1<<n))|(w^(2<<n))
        if r not in tbl:tbl[r]=i;edges[i]=(x,y,p)
        D[i]=(tbl[r],r)
        if not r:break
    z,r=D[i]
    assert not r
    used=set();q=[z]
    while q:
        w=q.pop()
        if w in used:continue
        used.add(w)
        if w in edges:q.extend(edges[w][:2])
    return {i:e for i,e in edges.items() if i in used},{i:(r&~a,reduce(i,r)) for i,r in roots if i in used},(z,u),D
 def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b
 import re,heapq
 out=Path('out');out.mkdir(exist_ok=True)

 def clause(a):return '('+''.join(('¬' if b%2==0 else '')+f'f {b//2} → ' for b in bits(a))+'False)'
 def terminal(name,a,edges,src,z,u):
    imports='import OMAReductions.'+name[4:].rsplit('.',1)[0]+'\nimport Mathlib\n'
    body=['  intro z inj adj a b c d e len hb hc hd sh he','  have ord : Good z := ⟨inj,adj⟩','  have witness := physicalSet len ord sh hb hc hd he','  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2','  have m := witness.model cut','  let f := assign z','  dsimp only']
    direct=(name==ns+'.H'+group[-1])
    if direct:
        body=body[:-2]+['  '+('let f := '+pre.split('\n let f := ')[1]).replace('\n','\n  '),lift.rstrip(),'  let f := assign z']
    req=' '.join(v for r,v in src.values()) if edges else z
    need=set(map(int,re.findall(r'u(\d+)',req)))
    for i,e in reversed(u.items()):
        if i in need:need.update(map(int,re.findall(r'u(\d+)',e)))
    req+=' '+' '.join(e for i,e in u.items() if i in need)
    for i in sorted(set(map(int,re.findall(r'Z(\d+)',req)))):
        body.append(f'  have Z{i} := {names[i]}')
    if not direct:body.append('  intro '+' '.join('h'+str(b//2) for b in bits(a)))
    for b in bits(a):
        i=b//2
        if i not in need:continue
        assert 1<=i<=192
        cell=f'(cell (p:=z) (x:={(i-1)%64}) (s:={(i-1)//64}) (by decide) (by decide))' if i<=128 else f'(endpointIff z {i-129} (by decide))'
        term=f'posOk (f:=f) (i:={i}) ({cell}.mpr h{i})' if b%2 else f'negOk (f:=f) (i:={i}) (fun eq => h{i} ({cell}.mp eq))'
        body.append(f'  have u{i} := {term}')
    for i,e in u.items():
        if i in need:body.append(f'  have u{i} := {e}')
    defs=''
    if not edges:body.append(f'  exact Cert{code}.empty f {z}')
    else:
        slots={i:j for j,i in enumerate(src)}
        count=collections.Counter(v for x,y,p in edges.values() for v in (x,y))
        free=[];cap=len(src);tokens=[];val={i:r for i,(r,e) in src.items()}
        acc=None
        for i,(x,y,p) in edges.items():
            l,r=val[x],val[y];n=2*p
            assert l>>n&1 and r>>(n+1)&1
            assert (l&(r>>1)&E)==1<<n and not (r&(l>>1)&E)
            val[i]=(l^(1<<n))|(r^(2<<n))
            if acc==y:x,y=y,x
            if acc!=x:tokens.append(4*slots[x]+1)
            tokens.append(4*slots[y]+2)
            for v in (x,y):
                count[v]-=1
                if not count[v]:heapq.heappush(free,slots[v])
            if not free:free.append(cap);cap+=1
            slots[i]=heapq.heappop(free)
            if i!=z:tokens.append(4*slots[i]+3)
            acc=i
        assert acc==z and val[z]==0 and cap<=8192
        depth=((cap-1).bit_length()+1)//2
        def tree(v):
            if len(v)==1:
                r,e=v[0]
                assert r and r.bit_count()<=64
                return '(lf '+str(sum(b<<(13*j) for j,b in enumerate(bits(r))))+')',e
            q=list(zip(*(tree(v[i::4] or v[:1]) for i in range(4))))
            return '(node '+' '.join(q[0])+')','⟨'+','.join(q[1])+'⟩'
        store,good=tree(list(src.values()))
        tokens.extend([0]*(-len(tokens)%16))
        words=[hex(sum(tokens[i+j]<<(15*j) for j in range(4))) for i in range(0,len(tokens),4)]
        prog=['(w '+' '.join(words[i:i+4])+')' for i in range(0,len(words),4)]
        while len(prog)>1:prog=[f'(q {prog[j]} {prog[j+1]})' if j+1<len(prog) else prog[j] for j in range(0,len(prog),2)]
        defs=f'''set_option maxRecDepth 65536 in
private def s{z} : Store4 := {store}
set_option maxRecDepth 65536 in
private def p{z} : Prog := {prog[0]}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok{z} : (runProg {depth} (evenMask 217) (s{z},get4 s{z} 0) p{z}).2 = 0 := by rfl'''
        body.extend([f'  have good : Claims4 f s{z} := {good}',f'  exact refute (finish_target {depth} 217 (init4 good) p{z} ok{z})'])
    return imports+(full if direct else tmpl).replace('@@',defs)+f'theorem OMA.solution : {name} := by\n'+'\n'.join(body)+'\n'
 meta={}
 def save(key,name,src,cl,ops):
    if ops:src,digest=packed(compact(src))
    b=src.encode()
    assert len(b)<=524288
    import gzip,shutil
    assert shutil.disk_usage('.').free>1500000000
    dest=out/(key+'.lean.gz')
    if dest.exists():assert gzip.decompress(dest.read_bytes())==b
    else:
        tmp=dest.with_suffix('.part');tmp.write_bytes(gzip.compress(b,compresslevel=1,mtime=0));tmp.rename(dest)
    with open('done.log','a') as stream:print(key,name,len(b),hashlib.sha256(b).hexdigest(),ops,len(cl),file=stream)
    meta[key]=[name,len(b),hashlib.sha256(b).hexdigest(),ops,len(cl)]
 def visit(key,name,items):
    if (out/(key+'.complete')).exists():return
    build(key,name,items)
    (out/(key+'.complete')).touch()
 def build(key,name,items):
    cl=' ∧ '.join(clause(a) for t,a,old in items)
    assert len(pre)+2+len(cl)<=2000
    if len(items)==1:
        t,a,old=items[0]
        edges,src,(z,u),D=restrict(a,t,old)
        del D,old,items
        items=[(t,a,None)]
        cand=terminal(name,a,edges,src,z,u) if len(edges)<91000 else None
        if cand and (not edges or len(packed(compact(cand))[0].encode())<=524288):
            save(key,name,cand,cl,len(edges))
            return
        p=collections.Counter(e[2] for e in edges.values() if e[2]<=192).most_common(1)[0][0]
        assert not (a>>(2*p)&3)
        children=[];routes={}
        for d in range(2):
            ax=a|(1<<(2*p+d))
            if len(key)<10:
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
                continue
            sub,initial,(target,proof),detail=restrict(ax,z,edges)
            del detail
            test=terminal(name,ax,sub,initial,target,proof) if len(sub)<91000 else None
            if test and (not sub or len(packed(compact(test))[0].encode())+16<=524288):
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
            else:
                pivot=collections.Counter(e[2] for e in sub.values() if e[2]<=192).most_common(1)[0][0]
                assert not ax>>(2*pivot)&3
                children.extend([[(target,ax|(1<<(2*pivot+q)),sub)] for q in range(2)])
                routes[d]=(pivot,len(children)-1)
    else:
        n=min(4,len(items))
        children=[items[i*len(items)//n:(i+1)*len(items)//n] for i in range(n)]
    mod=name.replace('.H','_H')+'_R1'
    s='import OMAReductions.'+name[4:].rsplit('.',1)[0]+'\nimport Mathlib\nnamespace '+mod+'\n'
    for j,child in enumerate(children,1):
        s+=f'def H{j} : Prop :=\n'+pre+'\n '+' ∧ '.join(clause(a) for t,a,old in child)+'\n'
    s+='section\nset_option maxHeartbeats 8000000 in\ntheorem main : '+''.join('H'+str(i+1)+' → ' for i in range(len(children)))+name+' := by\n  intro '+''.join('g'+str(i+1)+' ' for i in range(len(children)))+'z inj adj a b c d e len hb hc hd sh he\n'
    args=' z inj adj a b c d e len hb hc hd sh he'
    if len(items)>1:
        ids=[]
        for j,child in enumerate(children,1):
            labels=['v'+str(len(ids)+i) for i in range(len(child))]
            ids+=labels
            s+=('  obtain ⟨'+','.join(labels)+'⟩' if len(labels)>1 else '  have '+labels[0])+f' := g{j}'+args+'\n'
        s+='  exact ⟨'+','.join(ids)+'⟩\n'
    else:
        s+='  '+('let f := '+pre.split('\n let f := ')[1]).replace('\n','\n  ')+'\n'
        s+=(lift if key==group else '  dsimp only\n  intro '+' '.join('h'+str(b//2) for b in bits(a))+'\n')+f'  by_cases h{p} : f {p}\n'
        def apply(j):
            return f'exact g{j}'+args+' '+' '.join('h'+str(b//2) for b in bits(children[j-1][0][1]))+'\n'
        for d in (1,0):
            pivot,start=routes[d]
            if pivot is None:s+='  · '+apply(start)
            else:s+=f'  · by_cases h{pivot} : f {pivot}\n    · '+apply(start+1)+'    · '+apply(start)
    s+='end\nend '+mod+'\n'
    assert len((mod[4:]+'.olean.private.hash').encode())<=255,(key,mod)
    if key==group:s+=helpers
    save(key,name,s,cl,None)
    if len(items)==1:
        del edges,src
        if len(key)>=10:del sub,initial
    for j,child in enumerate(children,1):visit(key+str(j),mod+'.H'+str(j),child)
 visit(group,ns+'.H'+group[-1],[(goal,start,None)])
 for line in Path('done.log').read_text().splitlines():
    a,b,c,d,e,f=line.split()
    meta[a]=[b,int(c),d,None if e=='None' else int(e),int(f)]
 (out/'manifest.json').write_text(json.dumps(meta,sort_keys=True,indent=1))
 print(len(meta),max(v[1] for v in meta.values()),max(map(len,meta)),flush=True)

from array import array
from pathlib import Path
from tempfile import TemporaryFile
from mmap import mmap
import hashlib


def file_sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def mask(lits):
    return sum(1 << (2*abs(x)+(x < 0)) for x in set(lits))


class Masks:
    def __init__(self, n, width, scratch):
        self.width = width
        self.data=mmap(-1,n*width)
        self.n=0

    def __getitem__(self, i):
        assert 0 <= i < self.n
        return int.from_bytes(self.data[i*self.width:(i+1)*self.width], "little")

    def __setitem__(self, i, m):
        assert 0 <= i < self.n
        self.data[i*self.width:(i+1)*self.width] = m.to_bytes(self.width, "little")

    def append(self, m):
        self.n += 1
        self[self.n-1] = m

    def close(self):
        self.data.close()
        self.file.close()


def graph(p, scratch):
    with (p/"p.cnf").open() as f:
        _, _, variables, count = next(f).split()
        variables = int(variables)
        base = [0] + [mask(map(int, row.split()[:-1])) for row in f]
        assert len(base) == int(count)+1
    log = (p/"trim.log").read_text().splitlines()
    expected = int(log[1].split()[1])
    ids, offsets, refs = array("I"), array("I", [0]), array("I")
    targets = []
    with (p/"p.lrat").open("rb") as f:
        for row in f:
            fields = row.split()
            if fields[1] == b"d":
                continue
            h = fields.index(b"0")
            ids.append(int(fields[0]))
            targets.append(mask(map(int, fields[1:h])))
            refs.extend(map(int, fields[h+1:-1]))
            offsets.append(len(refs))
    use = {ids[-1]}
    for j in reversed(range(len(ids))):
        if ids[j] in use:
            use.update(refs[offsets[j]:offsets[j+1]])
    print(p.name, "reachable LRAT", len(use), flush=True)
    masks = Masks(expected+1, (variables*2+9)//8, scratch)
    A, B, K = (array("I", [0])*len(base) for _ in range(3))
    slots = (expected*2).bit_length()
    cache = array("Q", [0]) * (1 << slots)
    def locate(m):
        # Fold the high bits too. Hash hits always compare the complete clause.
        key = hash(m.to_bytes(masks.width, "little")) & ((1 << 64)-1)
        tag = key >> 32
        h = key & (len(cache)-1)
        while (word := cache[h]):
            i = word & 0xffffffff
            if word >> 32 == tag and masks[i] == m:
                return h, tag, i
            h = (h+1) & (len(cache)-1)
        return h, tag, 0
    for i, m in enumerate(base):
        masks.append(m)
        if i:
            h, tag, _ = locate(m)
            cache[h] = (tag << 32) | i
    out = dict(enumerate(range(len(base))))
    even = sum(1 << (2*i) for i in range(variables+1))
    for j, target in enumerate(targets):
        if ids[j] not in use:
            continue
        stack, ass = [], target
        for r in refs[offsets[j]:offsets[j+1]]:
            idx = out[r]
            u = masks[idx]
            v = u & ~ass
            if not v:
                break
            assert v.bit_count() == 1
            q = v << 1 if v & even else v >> 1
            if not q & ass:
                stack.append((idx, v, q))
                ass |= q
        else:
            raise ValueError(ids[j])
        for b, v, q in reversed(stack):
            if not q & u:
                continue
            u = (u ^ q) | (masks[b] ^ v)
            h, tag, old = locate(u)
            if old:
                idx = old
                continue
            a, b = (idx, b) if q & even else (b, idx)
            idx = len(A)
            masks.append(u)
            cache[h] = (tag << 32) | idx
            A.append(a)
            B.append(b)
            K.append((v.bit_length()-1)//2)
        assert not u & ~target
        out[ids[j]] = idx
    goal = out[ids[-1]]
    assert goal == expected == len(A)-1 and masks[goal] == 0
    vis = bytearray(len(A))
    vis[goal] = 1
    for i in reversed(range(len(base), len(A))):
        if vis[i]:
            vis[A[i]] = vis[B[i]] = 1
    roots = [(i, m) for i, m in enumerate(base) if vis[i]]
    assert dict(roots) == dict(tuple(map(int, row.split())) for row in (p/"root_ids").read_text().splitlines())
    print(p.name, "matched", goal, len(roots), flush=True)
    return base, masks, A, B, K, vis, goal, roots


if __name__=='__main__':setup(sys.argv[1])

