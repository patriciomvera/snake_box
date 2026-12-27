from donors import *
import numpy as np, ctypes,inspect,convert as cv
lib=ctypes.CDLL(str(root/'restrict.so'))
fn=lib.project
fn.argtypes=[ctypes.c_uint]*2+[ctypes.c_void_p]*5
fn.restype=ctypes.c_uint
class File:
 def __init__(self,b):self.b=b
 def open(self,m='r'):return io.BytesIO(self.b) if m=='rb' else io.StringIO(self.read_text())
 def read_text(self):return self.b.decode()
def decode(b):
 a=m=0
 for x in b:
    a|=(x&127)<<m
    if x<128:yield a;a=m=0
    else:m+=7
 assert m==0
def unpack(b):
 v=decode(lzma.decompress(b));n=7852;f=io.BytesIO()
 for x in v:
    n+=1;row=[n]
    while x:row.append(-(x//2) if x%2 else x//2);x=next(v)
    row.append(0)
    while (x:=next(v)):row.append(x if x<=7852 else 7852+n-x)
    f.write((' '.join(map(str,row))+' 0\n').encode())
 return f.getvalue()
class Bank:
 def __init__(self,c):self.name=c;self.z=bank(c)
 def __truediv__(self,n):
    if n=='p.lrat' and n not in self.z.namelist():
        return File(unpack(self.z.read('p.rup.xz')) if 'p.rup.xz' in self.z.namelist() else lzma.decompress(self.z.read(n+'.xz')))
    return File(self.z.read(n))
def native(old,a):
 if old is None:old=fullgraph
 out=np.zeros_like(old);used=np.zeros(k,dtype='u4');ass=a.to_bytes(56,'little')
 n=fn(len(old),k,old.ctypes.data,maskbase.ctypes.data,ctypes.c_char_p(ass),out.ctypes.data,used.ctypes.data)
 assert n>k
 out.resize((n,3),refcheck=False)
 return out,np.flatnonzero(used)
def pick(edges):
 if type(edges)==dict:return cv.collections.Counter(e[2] for e in edges.values() if e[2]<=192).most_common(1)[0][0]
 counts=np.bincount(edges[k:,2],minlength=217)
 p=int(counts[:193].argmax());assert p
 return p
def G(code):
 global k,maskbase,fullgraph
 p=Bank(code);z=p.z
 if code=='001247':
    expected=int(re.search(r'node(\d+) f h',module(z,'Refutation'))[1])
    assert expected==1997889
    source=inspect.getsource(cv.graph).replace('log = (p/"trim.log").read_text().splitlines()','').replace('expected = int(log[1].split()[1])','expected = '+str(expected))
    ns=dict(vars(cv));exec(source,ns);graph=ns['graph']
 else:graph=cv.graph
 base,m,A,B,K,vis,goal,roots=graph(p,None)
 m.data.close()
 rules=re.findall(r'\(m\.\w+.*?\(by decide\)\)',module(z,'Link'))
 assert len(rules)==len(roots),(len(rules),len(roots))
 names=dict(zip((i for i,r in roots),rules))
 k=len(base);maskbase=np.frombuffer(b''.join(i.to_bytes(56,'little') for i in base),'u8')
 fullgraph=np.column_stack([np.frombuffer(x,'u4') for x in (A,B,K)])
 group,ns,typ=targets[code]
 pre=typ[:-5]+'\n let f := fun n : Nat => if n ≤ 128 then\n  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\n else n-129=(z 0).2.val ∨ n-129=(z 51).2.val'
 assert pre.split('\n let')[0].strip().endswith('→')
 folder=root/'build'/group;folder.mkdir(parents=True,exist_ok=True);os.chdir(folder)
 convert(code,base,A,B,K,roots,goal,names,group,ns,pre,0,'',template(code,z))

def export(tmpl,code):
 def fragment(a,b):return tmpl[tmpl.index(a):tmpl.index(b)]
 g=fragment('private theorem partition (','def columns ' if code!='001247' else 'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 4096 in\ntheorem geometry ').split('-- true indexes odd holes')[0]
 l=fragment('theorem lsb_pow2 (','def evenMask ')
 assert g.count('theorem ')==2 and l.count('theorem ')==1
 return tmpl.replace(g,'').replace(l,''),f'\nnamespace Q7.Orbit{code}\n'+g.replace('private theorem ','theorem ')+f'end Q7.Orbit{code}\nnamespace ReplayFast\n'+l+'end ReplayFast\n'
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
    edges,used=native(old,a)
    used=set(map(int,used))
    assert used<=dict(roots).keys()
    return edges,{i:(r&~a,reduce(i,r)) for i,r in roots if i in used},(len(edges)-1,u),None
 def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b
 import re,heapq
 out=Path('out');out.mkdir(exist_ok=True)

 def clause(a):return '('+''.join(('¬' if b%2==0 else '')+f'f {b//2} → ' for b in bits(a))+'False)'
 def terminal(name,a,edges,src,z,u):
    if type(edges)!=dict:edges=dict(enumerate(map(tuple,edges[k:].tolist()),k))
    imports='import OMAReductions.'+name[4:].rsplit('.',1)[0]+'\nimport Mathlib\n'
    body=['  intro z inj adj a b c d e len hb hc hd sh he','  have ord : Good z := ⟨inj,adj⟩','  have witness := physicalSet len ord sh hb hc hd he','  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2','  have m := witness.model cut'+('.1 cut.2.2.1 cut.2.2.2' if code=='001247' else ''),'  let f := assign z','  dsimp only']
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
        cand=terminal(name,a,edges,src,z,u) if len(edges)<91000+k else None
        if cand and (not len(edges) or len(packed(compact(cand))[0].encode())<=524288):
            save(key,name,cand,cl,len(edges)-k if len(edges) else 0)
            return
        p=pick(edges)
        assert not (a>>(2*p)&3)
        children=[];routes={}
        for d in range(2):
            ax=a|(1<<(2*p+d))
            if len(key)<9:
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
                continue
            sub,initial,(target,proof),detail=restrict(ax,z,edges)
            del detail
            test=terminal(name,ax,sub,initial,target,proof) if len(sub)<91000+k else None
            if test and (not len(sub) or len(packed(compact(test))[0].encode())+16<=524288):
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
            else:
                pivot=pick(sub)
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
        if len(key)>=9:del sub,initial
    for j,child in enumerate(children,1):visit(key+str(j),mod+'.H'+str(j),child)
 visit(group,ns+'.H'+group[-1],[(goal,start,None)])
 for line in Path('done.log').read_text().splitlines():
    a,b,c,d,e,f=line.split()
    meta[a]=[b,int(c),d,None if e=='None' else int(e),int(f)]
 (out/'manifest.json').write_text(json.dumps(meta,sort_keys=True,indent=1))
 print(len(meta),max(v[1] for v in meta.values()),max(map(len,meta)),flush=True)


if __name__=='__main__':G(sys.argv[1])
