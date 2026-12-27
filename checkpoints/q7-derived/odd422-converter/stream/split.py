import re,json,sys,math,hashlib
from pathlib import Path
def pack(v):
    b=0;j=0
    while v:
        l=v&-v;b|=(l.bit_length()-1)<<j;j+=13;v-=l
    assert 0<j<=13*64
    return b
def unpack(v):
    r=0
    while v:r|=1<<(v&8191);v>>=13
    return r
def res(x,y):
    e=((1<<434)-1)//3
    m=x&(y>>1)&e
    if not m:x,y=y,x;m=x&(y>>1)&e
    assert m
    p=m&-m
    return (x^p)|(y^(2*p))
def program(res):
    res=res+[0]*(-len(res)%16)
    words=[hex(sum(res[i+j]<<(15*j) for j in range(4))) for i in range(0,len(res),4)]
    prog=['(w '+' '.join(words[i:i+4])+')' for i in range(0,len(words),4)]
    while len(prog)>1:prog=[f'(q {prog[j]} {prog[j+1]})' if j+1<len(prog) else prog[j] for j in range(0,len(prog),2)]
    return prog[0]
def split(src,cap):
    z,d=re.search(r'private theorem ok(\d+) : \(runProg (\d+)',src).groups()
    orig=re.search(r'(?m)^private def p\d+ : Prog := (.+)$',src)[1]
    ts=[(int(h,16)>>b)&32767 for h in re.findall(r'0x[a-f0-9]+',orig) for b in (0,15,30,45)]
    init=re.search(r'(?m)^private def s\d+ : Store4 := (.+)$',src)[1]
    it=iter(re.findall(r'node|lf \d+',init))
    def tree():
        t=next(it)
        return [tree() for j in range(4)] if t=='node' else unpack(int(t[3:]))
    tr=tree()
    def get(i):
        v=tr
        while isinstance(v,list):v=v[i%4];i>>=2
        return v
    chunks=[];cnt=0;start=0
    for i,t in enumerate(ts):
        if t%4==1 and cnt>=cap:chunks.append(ts[start:i]);start=i;cnt=0
        if t%4==2:cnt+=1
    chunks.append(ts[start:])
    if len(chunks)==1:return src
    state={};acc=get(0);defs='';body='  have baseGood := init4 good\n';prev='baseGood';s='s'+z
    opt='set_option maxRecDepth 65536 in\n'
    for j,c in enumerate(chunks):
        assert c[0]%4==1
        for t in c:
            i=t//4
            if t%4==1:acc=state.get(i,get(i))
            if t%4==2:acc=res(acc,state.get(i,get(i)))
            if t%4==3:state[i]=acc
        defs+=opt+f'private def prog{j} : Prog := '+program(c)+'\n'
        stmt=f'(runProg {d} (evenMask 217) ({s},get4 {s} 0) prog{j})'
        proof=opt+'set_option maxHeartbeats 400000000 in\n'+f'private theorem ready{j} : '
        if j+1==len(chunks):
            assert acc==0
            defs+=proof+stmt+'.2 = 0 := by rfl\n'
            body+=f'  exact refute (finish_target {d} 217 {prev} prog{j} ready{j})'
            break
        # Preserve all slots read before replacement in this or subsequent chunks.
        need=set()
        for later in reversed(chunks[j+1:]):
            for t in reversed(later):
                if t%4==3:need.discard(t//4)
                elif t%4 in [1,2]:need.add(t//4)
        delta={i:state[i] for i in sorted(need & state.keys()) if state[i]!=get(i)}
        data=','.join(f'({i},{pack(x)})' for i,x in delta.items())
        defs+=opt+f'private def delta{j} : List (Nat × Nat) := [{data}]\n'
        defs+=proof+f'fits4 {stmt}.1 delta{j} = true := by rfl\n'
        defs+=opt+f'private def bank{j} : Store4 := carry4 {d} s{z} delta{j}\n'
        body+=f'  have checked{j} : Good4 f bank{j} := spliceBase (depth:={d}) (n:=217) (p:=prog{j}) (a:=delta{j}) baseGood {prev} ready{j}\n'
        state=delta;prev=f'checked{j}';s=f'bank{j}'
    src=src[:src.index(opt+'private def p'+z)]+defs+'\n'+src[src.index('theorem endpointIff'):]
    lemma=src[src.index('theorem splice4'):src.index('theorem finish_prog')].replace('theorem splice4','theorem spliceBase').replace('{s : Store4} (hs','{s base : Store4} (hb : Good4 f base) (hs').replace('carry4 depth s a','carry4 depth base a').replace('nil => exact hs','nil => exact hb')
    src=src.replace('theorem finish_prog',lemma+'theorem finish_prog')
    return src[:src.rindex('  exact refute (finish_target')]+body+'\n'
if __name__=='__main__':
 m=json.loads(Path('stage/manifest.json').read_text())
 for k in sys.argv[2:] or m:
    v=m[k]
    if (v['resolutions'] or 0)<=int(sys.argv[1]):continue
    s=split((Path('stage')/v['file']).read_text(),int(sys.argv[1]))
    print(k,len(s.encode()),[len(x) for x in s.splitlines() if x.startswith('private def delta')],flush=True)
    if sys.argv[2:]:Path('seg'+k+'.lean').write_text(s)

