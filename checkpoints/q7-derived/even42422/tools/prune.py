import re
def compact(src):
 orig=re.search(r'(?m)^private def p\d+ : Prog := (.+)$',src)[1]
 ts=[(int(h,16)>>b)&32767 for h in re.findall(r'0x[a-f0-9]+',orig) for b in (0,15,30,45)]
 def decode(ts):
    graph=[];s={};acc=-1
    for t in ts:
        op=t%4; i=t//4
        if op==1:acc=s.get(i,-i-1)
        elif op==2:graph.append((acc,s.get(i,-i-1)));acc=len(graph)
        elif op==3:s[i]=acc
    return graph,acc
 live=set();res=[];a=0
 for t in reversed(ts):
    op=t%4;i=t//4
    if op in (1,2):live.add(i)
    elif op==3:
        a+=1
        if i not in live:continue
        live.remove(i)
    if op:res.append(t)
 res.reverse()
 assert decode(ts)==decode(res)

 res.extend([0]*(-len(res)%16))
 words=[hex(sum(res[i+j]<<(15*j) for j in range(4))) for i in range(0,len(res),4)]
 prog=['(w '+' '.join(words[i:i+4])+')' for i in range(0,len(words),4)]
 while len(prog)>1:prog=[f'(q {prog[j]} {prog[j+1]})' if j+1<len(prog) else prog[j] for j in range(0,len(prog),2)]
 b=src.replace(orig,prog[0]).encode()

 return b.decode()
