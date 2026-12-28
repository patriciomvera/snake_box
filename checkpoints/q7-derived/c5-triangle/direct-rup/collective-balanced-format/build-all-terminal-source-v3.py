import pathlib,importlib.util,json,hashlib,subprocess,tempfile,sys,os
from array import array
D=pathlib.Path(__file__).parent
spec=importlib.util.spec_from_file_location('x',D/'extract-collective-packet.py');x=importlib.util.module_from_spec(spec);spec.loader.exec_module(x)
spec=importlib.util.spec_from_file_location('em',D/'gen-collective-terminal-v3-dynamic.py');em=importlib.util.module_from_spec(spec);spec.loader.exec_module(em)
p=json.loads((D/'lastleaf-private.json').read_text());cnf=D/'subset.cnf';lr=D/'subset.lrat.gz';assert x.sha(cnf)==p['inputCNFSHA'] and x.sha(lr)==p['inputLRATSHA'];n,roots=x.read_cnf(cnf);aa,bb,pv,known,end,stats=x.expand(n,roots,lr);g=x.graph_sha(aa,bb,pv);assert g==p['graphSHA'];del known;R=len(roots);seen=bytearray(len(aa));seen[end]=1;stack=[end]
while stack:
 i=stack.pop()
 if i<R:continue
 for j in (aa[i],bb[i]):
  if not seen[j]:seen[j]=1;stack.append(j)
act=array('I',(i for i in range(R,len(aa))if seen[i]));assert len(act)==3508379
ct=json.loads((D/'balanced-tree-contexts-private.json').read_text());plan=ct['terminalMappings'];names=sys.argv[1:];assert names;remaining={z['name']for z in json.loads((D/'balanced-terminal-source-v2/terminal-results-all.json').read_text()) if z['status']!='source-ready'};selected=[z for z in plan if z['name']in remaining]if names==['remaining'] else [x for x in plan if x['name']in names];assert len(selected)==(len(remaining) if names==['remaining']else len(names));out=D/'balanced-terminal-source-v3';out.mkdir(exist_ok=True);results=[]
for z in selected:
 name=z['name'];srcname=em.nodes[name]['file'];dest=out/srcname
 if name=='R2222222':
  src=(D/'pure-right-spine'/srcname).read_bytes();dest.write_bytes(src);results.append(dict(name=name,file=srcname,sourceSHA=hashlib.sha256(src).hexdigest(),bytes=len(src),preservedRight=True,status='source-ready',rows=z['hi']-z['lo']));continue
 rows=act[z['lo']:z['hi']];first=rows[0];last=rows[-1];pred=sorted({j for i in rows for j in (aa[i],bb[i]) if j<first});assert hashlib.sha256(array('I',pred).tobytes()).hexdigest()==z['predIdsSHA']
 ins=z['input'];outs=z['output'];inProto={}if ins is None else {a['id']:(i,int(a['mask'],16))for i,a in enumerate(em.bank(ins[0]))};outputIds=[end]if outs is None else [a['id']for a in em.packet(outs[0])['cut']];outProto={end:0}if outs is None else {a['id']:int(a['mask'],16)for a in em.packet(outs[0])['cut']};assert hashlib.sha256(array('I',outputIds).tobytes()).hexdigest()==z['outputIdsSHA'];inherited=[i for i in outputIds if not(first<=i<=last and seen[i])];seed=pred;generated=[i for i in outputIds if first<=i<=last and seen[i]];assert generated;assert all(i<R or i in inProto for i in seed)
 idx={i:k for k,i in enumerate(seed)};masks={i:roots[i] if i<R else inProto[i][1]for i in seed};dag=[dict(mask=hex(masks[i]))for i in seed];even=((1<<(2*n+2))-1)//3
 def neg(v):return ((v&even)<<1)|((v&~even)>>1)
 for i in rows:
  a,b,k=aa[i],bb[i],pv[i];u=1<<(2*k);ma,mb=masks[a],masks[b];assert ma&u and mb&(u<<1) and ((ma&neg(mb))|(mb&neg(ma)))==(u|(u<<1))
  v=(ma^u)|(mb^(u<<1));idx[i]=len(dag);masks[i]=v;dag.append(dict(i=idx[a],j=idx[b],k=k,mask=hex(v)))
 assert all(masks[i]==outProto[i]for i in generated);assert all((roots[i] if i<R else inProto[i][1])==outProto[i]for i in inherited)
 dg=dict(roots=len(seed),nodes=dag,final=len(dag)-1,outputs=[idx[i]for i in generated]);assert len(dag)-len(seed)==len(rows)
 with tempfile.TemporaryDirectory(prefix='q7-collective-leaf-')as tmp:
  F=pathlib.Path(tmp);dp=F/'dag.json';pp=F/'packed.json';dp.write_text(json.dumps(dg,separators=(',',':')));run=subprocess.run(['node',str(D/'liveness-store4-collective.mjs'),str(dp),str(pp),'1024',str(n+1)],text=True,capture_output=True)
  if run.returncode:
   rec=dict(name=name,file=srcname,status='normalizer-diagnostic',error=run.stderr[-1000:],roots=len(seed),rows=len(rows),outputs=len(outputIds));results.append(rec);print(json.dumps(rec),flush=True);continue
  packed=json.loads(pp.read_text());assert packed['ops']==len(rows) and len(packed['outputSlots'])==len(generated)
  try:s=em.emit(name,dg,seed,outputIds,roots,inProto,outProto,packed,generated)
  except (AssertionError,ValueError) as e:
   rec=dict(name=name,file=srcname,status='emit-diagnostic',error=str(e),rows=len(rows),roots=len(seed),outputs=len(outputIds));results.append(rec);print(json.dumps(rec),flush=True);continue
  b=s.encode();rec=dict(name=name,file=srcname,sourceSHA=hashlib.sha256(b).hexdigest(),bytes=len(b),rows=len(rows),roots=len(seed),outputs=len(outputIds),generatedOutputs=len(generated),maxSlots=packed['max_slots'],stores=packed['stores'],loads=packed['loads'],carries=packed['verified_carries'],depth=packed['depth'],status='source-ready'if len(b)<=524288 else 'oversize-format-only')
  if len(b)<=524288:dest.write_bytes(b)
  results.append(rec);print(json.dumps(rec),flush=True)
(out/('terminal-results-'+('-'.join(names))+'.json')).write_text(json.dumps(results,indent=2)+'\n');print('complete',len(results),flush=True)
