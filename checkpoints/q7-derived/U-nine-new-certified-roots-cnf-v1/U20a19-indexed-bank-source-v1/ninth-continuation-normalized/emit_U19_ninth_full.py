import pathlib,json,hashlib,re,sys
P=pathlib.Path;mode=sys.argv[1];assert mode in ['left','right'];h=lambda b:hashlib.sha256(b).hexdigest()
base=P('U19-ninth-input');parent=(base/'parent.lean').read_text();helper=P('emit_U25_V7_appendonly_chronological.py').read_text();engine=P('U25-C5-actual-Q7Rup-engine.leanfrag').read_text();plan=json.load(open(base/'plan.json'));gather=json.load(open(base/'gather.json'));parentfile=re.search(r'^namespace OMA.R_(\S+)',parent,re.M)[1].replace('_','.') # exact dotted filename below, don't infer underscore
parentfile='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean'
payload=dict(helper=helper,engine=engine,plan=plan,gatherAudit=gather,parentFile=parentfile,parentSource=parent,parentSHA=h(parent.encode()))
s=(base/'representative.py').read_text();s=s[:s.index('# Complete exact map metadata')]
s=s.replace("payload=json.loads(''.join(x.rstrip('\\n')for x in iter(sys.stdin.readline,'END\\n'))); TRACE=","TRACE=")
# independently exact ordered RUP replay, raw zip receipts unchanged.
s=s.replace('z=zipfile.ZipFile(TRACE)','z=zipfile.ZipFile(TRACE)\nassert z.testzip() is None and hashlib.sha256(TRACE.read_bytes()).hexdigest()=="64a30e1e65c7c719786d4e9b4dc25b428b9670abea73a6e9aef6d31d4172afb1"\nfor ln in z.read("receipt.sha256").decode().splitlines():\n hsh,fn=ln.split(maxsplit=1);assert hashlib.sha256(z.read(fn.removeprefix("./"))).hexdigest()==hsh')
if mode=='right':
 s=s.replace("plan['cuts'][8]['cut'],plan['cuts'][9]['cut']","plan['cuts'][9]['cut'],plan['cuts'][10]['cut']").replace('(7101,7866)','(7866,8500)').replace('len(rootids)==3879 and len(outids)==4062','len(rootids)==4062 and len(outids)==4189').replace("target=prev+'.H1'","target=prev+'.H2'").replace("r'^def H1 : Prop :=\\n(.*?)\\n^def H2'","r'^def H2 : Prop :=\\n(.*?)\\nset_option'").replace("'u19Bank7101' in stmt and 'u19Bank7866'","'u19Bank7866' in stmt and 'u19Bank8500'").replace("choose ([^ )]*u19Bank7101)","choose ([^ )]*u19Bank7866)").replace("outBank=re.search(r'Classical.choose ([^ )]*u19Bank7866)'","outBank=re.search(r'Classical.choose ([^ )]*u19Bank8500)'").replace('{ns(prev)}.H1 := by','{ns(prev)}.H2 := by')
 start=s.index("g=payload['gatherAudit']");end=s.index('states=[inBank]',start);s=s[:start]+'bankExpr=decode(rootids);rw=[inBank]\n'+s[end:]
exec(s)
# Original representative byte-preservation, all additional packets using exact chronological same ABI.
seedExpr=bankExpr;seedRw=rw[:];R=r
six=P('emit_U25_sixth_complete.py').read_text();block=six[six.index('def concrete_state(q):'):six.index('for node in planNodes:\n if node[\'kind\']!=\'proof\'')].replace('u25Fresh','u19Fresh').replace('U25NextBalanced','U19NextBalanced').replace('expr=decode(rootids);rw=[inBank]','expr=seedExpr;rw=seedRw[:]')
exec(block)
firstPath=str(lp.relative_to(output));expectedFirst=sources[firstPath]
for nd in planNodes:
 if nd['kind']=='reduction':
  aa,mm,bb=nd['inputState'],nd['mid'],nd['outputState'];rr=P(nd['file']).stem;tt=nd['target'];par=nd['prev'];nn=ns(rr);ss=f'{imp(par)}\nimport Mathlib\nnamespace {nn}\ndef H1 : Prop := ∀ f : Nat → Bool, ({valid(states[aa],counts[aa])}) → {valid(states[mm],counts[mm])}\ndef H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mm],counts[mm])}) → {valid(states[bb],counts[bb])}\n{opt}theorem main : H1 → H2 → {ns(par)}.H{tt.rsplit(".H",1)[1]} := by\n  intro h1 h2 f hf\n  exact h2 f (h1 f hf)\nend {nn}\n'
  if nd['file'] in sources:assert sources[nd['file']]==ss
  else:emit('reductions',rr,ss)
 else:
  q=nd['packet'];tt=nd['target'];par=nd['prev'];ss=packet_body(q,tt,par);f='proofs/'+tt+'.lean'
  if f in sources:assert sources[f]==ss,(q,H(sources[f].encode()),H(ss.encode()))
  else:emit('proofs',tt,ss)
  records[q-1].update(leaf=f,sourceSHA=files[f]['sha256'],bytes=files[f]['bytes'])
assert sources[firstPath]==expectedFirst
mapout=[ix[x]for x in outids];assert all(ids[j]==x and mask(ids[j])==mask(x)for x,j in zip(outids,mapout))
# Four exact final-map ranges. No proof replay; same canonical output as prior midpoint.
mapblock=six[six.index('# Exact final transfer from all append states'):six.index('oldmeta.update(status=')]
mapblock=mapblock.replace('960','1024').replace('1920','2048').replace('2880','3072').replace('==23','==2*len(packets)+5').replace("mapout=oldmeta['finalMapOrdinals'];","").replace('U25NextBalancedFinalMap','U19NinthFinalMap')
exec(mapblock)
out=P('U19-ninth-'+mode+'-complete-source-only');out.mkdir(exist_ok=True)
for f,v in sources.items():
 p=out/f;p.parent.mkdir(exist_ok=True);p.write_text(v);assert H(p.read_bytes())==files[f]['sha256']
d=dict(status='SOURCE_ONLY complete exact U19 ninth '+mode+'; prior representative unchanged, no runtime',archiveArtifact=18077073521,archiveSHA='64a30e1e65c7c719786d4e9b4dc25b428b9670abea73a6e9aef6d31d4172afb1',traceSHA=sha.hexdigest(),parentSourceSHA=payload['parentSHA'],parentFile=parentfile,inputCut=a0,outputCut=b0,inputRows=old,outputRows=len(outids),originalAdds=len(local),originalHints=sum(len(hh)for _,_,hh in local),mapOrdinalsSHA=H(','.join(map(str,mapout)).encode()),allExactMasks=True,sourceFiles=files,records=records,balancedPlan=planNodes,sharedRoot=str(rp.relative_to(output)),firstAncestors=ances,firstLeaf=firstPath,finalMapRoot=M,finalMapRanges=ranges,maxSourceBytes=max(x['bytes']for x in files.values()),totalFiles=len(files))
(out/'SOURCE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print(mode,len(files),len(packets),'adds',len(local),'hints',d['originalHints'],'max',d['maxSourceBytes'],'rep',files[firstPath]['sha256'])
