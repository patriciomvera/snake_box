import pathlib,importlib.util,json,hashlib,bisect
from array import array
D=pathlib.Path(__file__).parent;s=importlib.util.spec_from_file_location('x',D/'extract-collective-packet.py');x=importlib.util.module_from_spec(s);s.loader.exec_module(x)
cnf=D/'subset.cnf';lr=D/'subset.lrat.gz';p=json.loads((D/'lastleaf-private.json').read_text());assert x.sha(cnf)==p['inputCNFSHA'] and x.sha(lr)==p['inputLRATSHA'];n,roots=x.read_cnf(cnf);aa,bb,pv,known,end,stats=x.expand(n,roots,lr);g=x.graph_sha(aa,bb,pv);assert g==p['graphSHA'];R=len(roots)
seen=bytearray(len(aa));seen[end]=1;stack=[end]
while stack:
 i=stack.pop()
 if i<R:continue
 for j in (aa[i],bb[i]):
  if not seen[j]:seen[j]=1;stack.append(j)
act=array('I',(i for i in range(R,len(aa)) if seen[i]));assert len(act)==3508379
plan=json.loads((D/'full-balanced-plan.json').read_text())['plan'];pack=[z for z in plan if z['kind']=='packet'];bounds={z['mid'] for z in pack};last=array('I',[0])*len(aa)
for pos,i in enumerate(act,1):
 for j in (aa[i],bb[i]):last[j]=pos
front={};alive=set()
for k,i in enumerate(act):
 if k in bounds:front[k]=sorted(alive)
 for j in (aa[i],bb[i]):
  if j>=R and last[j]==k+1:alive.discard(j)
 if last[i]>k+1:alive.add(i)
assert not alive
packets={};wanted=set();terminals=[]
for z in pack:
 mid,stop=z['mid'],z['stop'];rows=list(act[mid:stop]);cuts=sorted(set(front[mid])|{j for i in rows for j in (aa[i],bb[i]) if j<R});assert len(cuts)==z['cutCount'],(z['name'],len(cuts),z['cutCount']);packets[z['name']]=(cuts,rows);wanted.update(cuts);wanted.update(rows)
# Every node target follows exact H1/H2 parent semantics. Inputs and outputs tracked by actual node IDs.
contexts={'R':{'input':None,'output':None,'target':'root'}};q=[]
for z in plan:
 name=z['name'];ctx=contexts[name]
 if z['kind']=='packet':
  contexts[name+'1']={'input':ctx['input'],'output':[name,'prefix'],'target':name+'H1'}
  contexts[name+'2']={'input':[name,'all'],'output':ctx['output'],'target':name+'H2'}
  continue
 lo,hi=z['lo'],z['hi'];rows=act[lo:hi];first=rows[0];lastId=rows[-1];pred=sorted({j for i in rows for j in (aa[i],bb[i]) if j<first});assert len(pred)==z['predCount'],(name,len(pred),z['predCount'])
 inp=[] if ctx['input'] is None else sum((list(y)for y in packets[ctx['input'][0]]),[])
 inSet=set(inp);assert all(j<R or j in inSet for j in pred),(name,'missing input')
 if ctx['output'] is None:
  assert hi==len(act);outs=[end];other=[]
 else:
  outs=packets[ctx['output'][0]][0];other=[j for j in outs if not (first<=j<=lastId and seen[j])];assert all(j<R or j in inSet for j in other),(name,'missing carry output')
 own=[j for j in outs if first<=j<=lastId and seen[j]];assert len(set(own)|set(other))==len(outs)
 terminals.append(dict(name=name,lo=lo,hi=hi,input=ctx['input'],output=ctx['output'],exactPredCount=len(pred),exactOutputCount=len(outs),generatedOutputs=len(own),inheritedOutputs=len(other),predIdsSHA=hashlib.sha256(array('I',pred).tobytes()).hexdigest(),outputIdsSHA=hashlib.sha256(array('I',outs).tobytes()).hexdigest()))
print('exact graph',g,'packets',len(pack),'terminalMappings',len(terminals),'wanted',len(wanted),'missing',len(wanted-set(known)),flush=True)
(D/'balanced-tree-contexts-private.json').write_text(json.dumps(dict(contexts=contexts,terminalMappings=terminals,graphSHA=g),separators=(',',':'))+'\n')
if wanted-set(known):
 del aa,bb,pv,known
 aa,bb,pv,known,end2,_=x.expand(n,roots,lr,wanted);assert end2==end and x.graph_sha(aa,bb,pv)==g and wanted<=set(known)
out=D/'balanced-packets-private';out.mkdir(exist_ok=True)
for name,(cuts,rows) in packets.items():
 rr=[]
 for i in rows:
  a,b,k=aa[i],bb[i],pv[i];s,t=known[a],known[b];u=1<<(2*k);assert s&u and t&(u<<1) and ((s^u)|(t^(u<<1)))==known[i];rr.append(dict(id=i,a=a,b=b,pivot=k,mask=hex(known[i])))
 path=out/(name+'.json');path.write_text(json.dumps(dict(rootCount=R,graphSHA=g,inputCNFSHA=p['inputCNFSHA'],inputLRATSHA=p['inputLRATSHA'],cut=[dict(id=i,mask=hex(known[i]),root=i<R) for i in cuts],rows=rr),separators=(',',':'))+'\n')
print('all exact packets persisted',len(packets),sum(f.stat().st_size for f in out.glob('*.json')),flush=True)
