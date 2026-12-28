from pathlib import Path
import re,json,hashlib,subprocess,os
base=Path('c6triangle-recovery/triangle-root')
stage=base/'G33-quarter-dormant'
out=base/'G33-045-inherited-map-source-only'
D=json.loads((out/'PRIVATE-MAP.json').read_text())
A=json.loads((out/'AUDIT.json').read_text())
C=json.loads((stage/'cases.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def decode_bank(s,count):
    s=s[s.index('theorem c6MidBank'):];s=s[:s.index('let words :=')]
    a,b=map(lambda x:int(x,16),re.search(r'if j=0 then (0x[0-9a-f]+) else if j=1 then (0x[0-9a-f]+)',s).groups())
    masks=[a,b]
    for code,n in re.findall(r'\((0x[0-9a-f]+),(\d+)\)',s):
        d=int(code,16).to_bytes(int(n),'little');v=0;w=1;words=[]
        for x in d:
            v+=w*(x%128)
            if x<128:words.append(v);v=0;w=1
            else:w*=128
        assert w==1;prev=[];p=0
        while p<len(words):
            pre,n=words[p:p+2];p+=2;cur=prev[:pre];assert len(cur)==pre
            for i in range(n):cur.append((cur[-1]if cur else 0)+words[p]);p+=1
            assert len(set(cur))==len(cur);masks.append(sum(1<<i for i in cur));prev=cur
    assert len(masks)==count,(len(masks),count);return masks
def decode_expr(expr,count):
    m=re.fullmatch(r'\(Classical.choose (\S+).c6MidBank\) i',expr)
    if m:
        name=m[1][6:].replace('SnakeInBox_snake_small_dimensions_', 'SnakeInBox.snake_small_dimensions.').replace('_R',' .R').replace('_H',' .H').replace(' ','')
        f=stage/'reductions'/f'{name}.lean'
        return decode_bank(f.read_text(),count)
    m=re.fullmatch(r'if i<(\d+) then \(Classical.choose (\S+).c6MidBank\) i else (0x[0-9a-f]+)',expr);assert m,expr
    return decode_expr(f'(Classical.choose {m[2]}.c6MidBank) i',int(m[1]))+[int(m[3],16)]
def encode_tokens(tok):
    tok=tok+[0]*((-len(tok))%16);ps=[];i=0
    while i<len(tok):
        d=min(6,((len(tok)-i)//16).bit_length()-1);n=16*2**d
        seg=tok[i:i+n];i+=n
        ps.append(f'ReplayFast.packedGroup {d} {hex(sum(x<<(17*j) for j,x in enumerate(seg)))}')
    def tree(v):
        if len(v)==1:return v[0]
        k=len(v)//2;return f'(ReplayFast.Prog.seq ({tree(v[:k])}) ({tree(v[k:])}))'
    return tree(ps)
def sparse(m):
    ix=[i for i in range(m.bit_length()) if m>>i&1];assert len(ix)<=64 and max(ix,default=0)+1<8192 and min(ix,default=2)>=2
    return hex(sum((x+1)<<(13*j) for j,x in enumerate(ix)))
def packet(key,left):
    case=C[key];s=(stage/case['file']).read_text();assert sha(s.encode())==case['sha256']
    N=int(re.search(r'theorem seedBound : ∀ i : Fin \d+, seedIdx i.val < (\d+)',s)[1]);M=int(re.search(r'theorem passBound : ∀ i : Fin (\d+)',s)[1]);seedN=int(re.search(r'theorem seedBound : ∀ i : Fin (\d+)',s)[1])
    inp=re.search(r'noncomputable def inBank : Nat→Nat := fun i : Nat => (.*)',s)[1];op=re.search(r'noncomputable def outBank : Nat→Nat := fun i : Nat => (.*)',s)[1]
    ins=decode_expr(inp,N);outs=decode_expr(op,M)
    def fields(k,n):
        ws=[int(x,16)for x in re.findall('0x[0-9a-f]+',re.search(r'def '+k+r'Words : List Nat := \[(.*)\]',s)[1])]
        bits=int(re.search(r'def '+k+r'Idx \(i : Nat\) : Nat := field '+k+r'Words (\d+)',s)[1]);return [(ws[i//64]>>(bits*(i%64)))&((1<<bits)-1) for i in range(n)]
    seed=fields('seed',seedN);refs=fields('out',M)
    tok=[]
    for d,w in re.findall(r'ReplayFast.packedGroup (\d+) (0x[0-9a-f]+)',s):
        x=int(w,16);tok.extend((x>>(17*j))&131071 for j in range(16*2**int(d)))
    tok=[x for x in tok if x];assert tok[0]%4==1
    if left:
        new=[i for i,r in enumerate(D['refs'])if r%2]; new.sort(key=lambda i:D['refs'][i]//2)
        assert [hex(outs[i])for i in new]==D['fresh'];refs=[refs[i]for i in new];outs=[outs[i]for i in new];assert all(r%2 for r in refs)
    else:assert [hex(m)for m in ins[:-1]]==D['old_midpoint']
    maxslot=max(max(x>>2 for x in tok),seedN-1)+1
    # every original token retained; only exact live writes transferred across independent carry block boundary
    starts=[0];last=0
    for j,x in enumerate(tok):
        if x%4==1 and j-last>=1200:starts.append(j);last=j
    starts.append(len(tok));needed={r//2 for r in refs if r%2};live=[]
    for a,b in reversed(list(zip(starts,starts[1:]))):
        live.append(needed.copy())
        for x in reversed(tok[a:b]):
            k=x>>2;t=x%4
            if t==3:needed.discard(k)
            elif t in [1,2]:needed.add(k)
    live.reverse()
    even=((1<<(2*1088))-1)//3;state=[ins[seed[0]]]*4096
    for i,j in enumerate(seed):state[i]=ins[j]
    blocks=[];ops=0
    for a,b in zip(starts,starts[1:]):
        temp=state.copy();acc=temp[0];wr=set()
        for x in tok[a:b]:
            k=x>>2;t=x%4
            if t==1:acc=temp[k]
            elif t==2:
                u,v=acc,temp[k];h=u&(v>>1)&even
                if not h:u,v=v,u;h=u&(v>>1)&even
                assert h and not h&(h-1);acc=(u^h)|(v^(h<<1));ops+=1
            else:temp[k]=acc;wr.add(k)
        rows=sorted((k,temp[k])for k in wr&live[len(blocks)])
        for k,m in rows:state[k]=m
        blocks.append({'program':encode_tokens(tok[a:b]),'carry':[(k,sparse(m))for k,m in rows]})
    assert all((ins[r//2]if r%2==0 else state[r//2])==m for r,m in zip(refs,outs))
    assert len(set(r for r in refs if r%2))==sum(r%2 for r in refs)
    return {'summary':{'exact_ops':ops,'blocks':len(blocks),'seed_count':seedN,'new_outputs':sum(r%2 for r in refs),'inherited_outputs':sum(1-r%2 for r in refs),'max_slot':maxslot,'depth':6,'all_actual_block_masks_exact':True},'input_count':N,'output_count':len(outs),'seed_ids':seed,'seed_masks':list(map(hex,[ins[i]for i in seed])),'outrefs':refs,'blocks':blocks,'output_masks_sha256':sha(json.dumps(list(map(hex,outs))).encode()),'input_expr':inp,'output_expr':op}
L=packet('g33_045',True);R=packet('g33_046',False)
for name,v in [('left',L),('right',R)]:
    (out/f'PRIVATE-{name}-packet.json').write_text(json.dumps(v,separators=(',',':')))
    print(name,v['summary'])
