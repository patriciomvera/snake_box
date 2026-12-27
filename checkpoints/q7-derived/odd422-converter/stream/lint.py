"""Finalize a streamed tree and lint each exact target against the upstream pin.
Run from conv/ with arguments GROUP PATH_TO_PINNED_OMA PATH_TO_LOCAL_GIT.
Use a dedicated OMA scratch checkout with ancestors staged in reductions.
No dispatch, SAT, private inputs in Git or checker changes.
"""
import sys,json,os,gzip,subprocess,re,hashlib,time,shutil
from pathlib import Path
from split import split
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
def sha(b):return hashlib.sha256(b).hexdigest()
group,oma,repo=sys.argv[1:]
base=Path(group)
parent={"4221":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1","4222":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2","4223":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3","42241":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1"}[group[:-1]]
pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert subprocess.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
def git(*args,input=None):return subprocess.check_output(['git','-C',repo,*args],input=input)
ledger=base/'verified.jsonl'
records={}
if ledger.exists():
 for line in ledger.read_text().splitlines():
    row=json.loads(line);records[row['key']]=row
def check(k,name,n,h,ops,cl):
 if k in records:
    assert records[k]['raw']==h
    return
 assert shutil.disk_usage('.').free>1250000000
 ops=None if ops=='None' else int(ops)
 target=parent+'.R1'+''.join('.H'+x+'.R1' for x in k[len(group)-1:])[:-3]
 assert name=='OMA.R_'+target[:-3].replace('.','_')+target[-3:]
 path=('proofs/'+target if ops is not None else 'reductions/'+target+'.R1')+'.lean'
 raw=gzip.decompress((base/'out'/(k+'.lean.gz')).read_bytes())
 assert sha(raw)==h
 from reuse import factor
 s=factor(group,k,raw.decode(),ops is not None)
 if ops is None and '  by_cases h' in s:
    s=s.replace('  intro h','  dsimp only\n  intro h')
 if ops:
    s=compact(s)
    if ops>5100:
        for lim in (5100,5600,6100,6800):
            bounded=split(s,lim)
            if len(bounded.encode())<=524288:break
        s=bounded
 b=s.encode()
 assert len(b)<=524288,(k,len(b))
 assert all(k[:i] in records for i in range(len(group),len(k)))
 f=Path(oma)/path
 if f.exists():assert f.read_bytes()==b
 else:
    with f.open('xb') as fp:fp.write(b)
 r=subprocess.run(['python3','-I','tools/lint.py',path,'data/catalog.json'],cwd=oma,capture_output=True,env=dict(os.environ,OMA_LINT_BASE=pin))
 assert r.returncode==0 and json.loads(r.stdout)['ok'],(k,r.stderr[:240],r.stdout[:550])
 v=json.loads(r.stdout)
 assert v['target']==name
 blob=git('hash-object','-w','--stdin',input=b).decode().strip()
 assert git('cat-file','blob',blob)==b
 if ops is not None:f.unlink()
 row=dict(key=k,file=path,target=target,sha256=sha(b),blob=blob,raw=h,bytes=len(b),resolutions=ops,ancestors=[records[k[:i]]['sha256'] for i in range(len(group),len(k))],lint='pass',subgoals=len(v.get('hypotheses') or []))
 with ledger.open('a') as stream:print(json.dumps(row,separators=(',',':')),file=stream)
 records[k]=row
with (base/'done.log').open() as stream:
 while True:
    start=stream.tell()
    line=stream.readline()
    if line.endswith('\n'):
        check(*line.split());continue
    stream.seek(start)
    if (base/'out/manifest.json').exists():break
    if (base/'errors.log').exists() and (base/'errors.log').stat().st_size:raise RuntimeError('conversion error')
    if time.time()-(base/'done.log').stat().st_mtime>1200:raise RuntimeError('conversion stalled')
    time.sleep(2)
assert set(records)==set(json.loads((base/'out/manifest.json').read_text()))
for k,row in records.items():
 assert sorted(t for t in records if t[:-1]==k)==[k+str(j+1) for j in range(row['subgoals'])]
print('lint verified',len(records),flush=True)

