from pathlib import Path
import sys,json,hashlib,gzip,base64
from collections import Counter
assert __debug__ and sys.byteorder=='little'
g=sys.argv[1]
depth=int(sys.argv[2])
assert 1<=depth<=6 and (g,depth)!=('G11',6)
emitdir=Path(sys.argv[3]) if len(sys.argv)>3 else None
def record(data):
 if emitdir:
  with (emitdir/(H(data)+'.lean')).open('xb') as f:f.write(data)
assert g in ['G7','G11']
D=Path(__file__).resolve().parent
dag=json.loads((D/'DAG-148.json').read_text())[g]
H=lambda b:hashlib.sha256(b).hexdigest()
for f,h in {"make123.py":"880e86400cf4df6044eb9e2c049e1ff83152f554481b96d71181894b8a564dd5","r2.py":"ba22dbbb2a134b9206bf0d812ad5cc447195e2ad4b6a1e21b22b3c1d2a5eb8da","helper.py":"09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c","v5.py":"2d1c4852706923b5aa875cf673a2b269295edaf29b3e801f99b757feee47ab7b","right.lean":"8515c714dc0f89557224a846a55581eb189cc1786da59236e79b65ab275c3aeb","physical.json":"7b7c745dc77405a81f4223c312da60c090fd7eb2c4b92e8f9549f85d28f1678f"}.items():assert H(Path(f).read_bytes())==h
manifest=json.loads((D/'CHRONO-PLAN-190.json').read_bytes())
row190=next(r for r in manifest['roots'] if (r['g'],r['d'])==(g,depth))
def decode190(s):return json.loads(gzip.decompress(base64.b64decode(s)))
expected190=decode190(row190['plan'])
proofs190=decode190(row190['proofs'])
for key,digest in dag['files'].items():assert H(Path(g+'.'+key).read_bytes())==digest
# Preserve the historical generator for the first six authenticated ancestors.
source=Path('make123.py').read_text().split("info=json.load(open('lineage123.json'))")[0]
source=source.replace("g='G7'","g="+repr(g))
source=source.replace("if target.startswith(selected):Path('bundle123',key+'.lean').write_bytes(z)","if target.startswith(selected):globals()['lastSource']=z")
source=source.replace(" cross=[i for i in range(a,m)", " if target.startswith(selected):m=midpoint[target]\n cross=[i for i in range(a,m)")
source=source.replace("if len(key)>=len(g+'cLL'):", "if target.startswith(selected) or len(key)>=len(g+'cLL'):")
source=source.replace("and len(key)-len(g+'c')-2>=(6 if g=='G7' else 2):","and (target.startswith(selected) or len(key)-len(g+'c')-2>=(6 if g=='G7' else 2)):")
source=source.replace("and (g=='G11' or len(key)-len(g+'c')-2>=7)","and (target.startswith(selected) or g=='G11' or len(key)-len(g+'c')-2>=7)")
# Never change the source limit. Report violations in the offline inventory.
source=source.replace("assert len(z)<=524288,(key,len(z))","assert len(z)<=524288")
source=source.replace("assert slots<=4096","assert slots<=16384").replace("assert Q and s.count","assert s.count").replace("  rw [{outrw}]","  rw [{outrw}]")
exec(source)
def sparse(m):
 ix=indices(m)
 assert len(ix)<=64 and max(ix,default=0)+1<8192 and min(ix,default=2)>=2
 return hex(sum((x+1)<<(13*j) for j,x in enumerate(ix)))
converter=compile("def candidate(src):\n    a=src.index('set_option maxRecDepth',src.index('def outRef '))\n    b=src.index('def seedCode ')\n    s=src[a:b]\n    opt='set_option maxRecDepth 65536 in\\nset_option maxHeartbeats 90000000 in\\n'\n    assert s.startswith(opt)\n    marks=[]\n    def mark(k):\n        marks.append(k)\n        return ''\n    out=mark('helpers')+'''def rhsOf {α : Sort u} {a b : α} (_ : a=b) : α := b\ntheorem mapTwo {a b c d : Nat → Nat}\n    (F : (Nat → Nat) → (Nat → Nat) → Nat → Nat)\n    (h : a = b) (k : c = d) : F a c = F b d := by\n  cases h\n  cases k\n  rfl\n'''\n    out+='''theorem ptrWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩\nnoncomputable def ptr (v : Nat → Nat) : Nat → Nat := Classical.choose (ptrWitness v)\ntheorem rrBankChoiceEq (v : Nat → Nat) : ptr v = v := Classical.choose_spec (ptrWitness v)\n'''\n    aliases={}\n    consumed=''\n    for i in range(len(names)):\n        name='bank'+str(i)\n        head=opt+'noncomputable def '+name+' : Nat → Nat := '\n        body=s.split(head,1)[1].split('\\n'+opt,1)[0]\n        decl=opt+'theorem '+name+'Eq : '\n        statement=s.split(decl,1)[1].split(' := by\\n',1)[0]\n        spec=s.split(decl,1)[1].split('  rw [',1)[1].split('] <;> rfl',1)[0]\n        consumed+=head+body+'\\n'+decl+statement+' := by\\n  rw ['+spec+'] <;> rfl\\n'\n        deps=list(dict.fromkeys(re.findall(r'\\bbank\\d+\\b',body)))\n        assert spec.split(',')[1:]==[d+'Eq' for d in deps] and len(deps)<=2\n        assert len(deps)==len(set(deps))\n        term=spec.split(',')[0]\n        out+=mark(name)\n        if deps:\n            f='route'+str(i)\n            args=' '.join(deps)\n            out+=opt+'def '+f+' ('+args+' : Nat → Nat) : Nat → Nat := '+body+'\\n'\n            out+=head+f+' '+args+'\\n'\n            original=f+' '+' '.join('orig'+d[4:] for d in deps)\n            term='Eq.trans (rrBankChoiceEq ('+original+')) ('+('congrArg' if len(deps)==1 else 'mapTwo')+' '+f+' '+' '.join(d+'Eq' for d in deps)+')'\n        else:\n            out+=head+'rhsOf ('+term+')\\n'\n            original=name\n            if i:term='rrBankChoiceEq '+name\n        lhs,rhs=statement.split(' = ')\n        assert rhs==name and lhs.startswith('Classical.choose OMA.')\n        alias='orig'+str(i)\n        aliases[lhs]=alias\n        out+=opt+'noncomputable def '+alias+' : Nat → Nat := '+('ptr ('+original+')' if i else lhs)+'\\n'\n        out+=mark(name+'Eq')+decl+alias+' = '+name+' :=\\n  '+term+'\\n'\n    assert consumed==s\n    mark('finish')\n    assert len(marks)==2*len(names)+2 and out.count('rhsOf (')>=1\n    suffix=src[b:]\n    for lhs,alias in aliases.items():suffix=suffix.replace('('+lhs+') i',alias+' i')\n    assert 'Classical.choose' not in suffix\n    solution=suffix.split('theorem OMA.solution : ')[1].split(' := by')[0]\n    assert solution.endswith('.H'+target[-1])\n    suffix=suffix.replace('theorem OMA.solution : '+solution+' := by',f'theorem endToEnd : ∀ f : Nat → Bool, (∀ i<{inputs}, Replay.Sat f (rootMask i)) → '+(f'∀ i<{outputs}, Replay.Sat f (wantedMask i)' if outBank else 'False')+' := by')\n    suffix+='\\n'+opt+'theorem OMA.solution : '+solution+' := endToEnd\\n'\n    result=src[:a]+out+suffix\n    assert f'rootMask (i : Nat) : Nat := orig{inp[4:]} i' in result and (not outBank or f'wantedMask (i : Nat) : Nat := orig{outBank[4:]} i' in result)\n    assert src.split('def p0 : Prog')[1].split('end C6NextNew')[0]==result.split('def p0 : Prog')[1].split('end C6NextNew')[0]\n    assert result.count('theorem OMA.solution')==1\n    assert not re.search(r'\\b(sorry|admit|axiom|unsafe|native_decide)\\b|#eval|profiler|BANK_TIME',result)\n    return result.encode()\n\n\n\nreq=set(re.findall(r'Classical.choose_spec (OMA\\.\\w+\\.\\w+)',s))\nnames={}\ndefs=''\n\n\nfor k in chain:\n x=read(k)\n assert hashlib.sha256(x.encode()).hexdigest() in row[5]\n ns=re.search(r'namespace (OMA\\.R_\\w+)',x)[1]\n for m in re.finditer(r'theorem (c6\\w+) : ∃ b : Nat → Nat,\\s*b = (\\(fun .*?\\))(?= := ⟨_| := by exact bankWitness _| ∧\\n  b 0)',x,re.S):\n  q=ns+'.'+m[1]\n  if q not in req:continue\n  body=m[2]\n  deps=[]\n  def sub(r):\n   t=r[1] if '.'in r[1] else ns+'.'+r[1]\n   if t not in deps:deps.append(t)\n   return names[t]\n  body=re.sub(r'\\(Classical.choose ([\\w.]+)\\)',sub,body)\n  n='bank'+str(len(names))\n  spec='(Classical.choose_spec '+q+').1' if m[1]=='c6RootBank' else 'Classical.choose_spec '+q\n  names[q]=n\n  defs+=opt+'noncomputable def '+n+' : Nat → Nat := '+body+'\\n'\n  defs+=opt+'theorem '+n+'Eq : Classical.choose '+q+' = '+n+' := by\\n  rw ['+','.join([spec]+[names[z]+'Eq' for z in deps])+'] <;> rfl\\n'\nassert set(names)==req,req-set(names)\nbankNames=[names[z] for z in re.findall(r'noncomputable def \\w+ \\(i : Nat\\) : Nat := \\(Classical.choose ([\\w.]+)\\)',s)]\ninp=bankNames[0]\noutBank=bankNames[1] if len(bankNames)==2 else None\nout=outBank or '(fun _ : Nat => 0)'\ns=s[:s.index('def newAt')]+defs+s[s.index('def seedCode '):]\npages=[]\nfor start in range(0,seeds,64):\n count=min(64,seeds-start)\n pages.append(opt+f'''theorem seedPage{start} : ∀ j : Fin {count}, rawSeed ({start}+j.val) = {inp} (refAt ({start}+j.val)) := by decide +kernel\n''')\npages.append(opt+f'''theorem seedBridge (i : Nat) (hi : i<{seeds}) : rawSeed i = {inp} (refAt i) := by\n''')\nfor start in range(0,seeds,64):\n count=min(64,seeds-start)\n pages.append(f'''  by_cases h{start} : i<{start+count}\n  · have step := seedPage{start} ⟨i-{start},by omega⟩\n    have e : {start}+(i-{start})=i := by omega\n    change rawSeed ({start}+(i-{start})) = {inp} (refAt ({start}+(i-{start}))) at step\n    rw [e] at step\n    exact step\n''')\npages.append('  omega\\n')\ns=s[:s.index(opt+'theorem seedAll')]+''.join(pages)+opt+f'''theorem refBound : ∀ j : Fin {seeds}, refAt j.val<{inputs} := by decide +kernel\ntheorem seedEq (i : Nat) (hi : i<{seeds}) : refAt i<{inputs} ∧ rawSeed i=rootMask (refAt i) := by\n  refine ⟨refBound ⟨i,hi⟩,?_⟩\n  unfold rootMask\n  rw [{inp}Eq]\n  exact seedBridge i hi\n\n'''+s[s.index(opt+'theorem seedOk'):]\noutput=[]\nfor ix in range(0,outputs,64):\n width=min(64,outputs-ix)\n output.append(opt+f'''theorem outputBatch{ix} :\n    List.ofFn (fun j : Fin {width} => {out} ({ix}+j.val)) =\n    List.ofFn (fun j : Fin {width} => get4 s{steps} (outRef ({ix}+j.val)/2)) := by\n  decide +kernel\n\n''')\noutput.append('''theorem byIndex {n : Nat} (a b : Fin n → Nat)\n    (h : List.ofFn a = List.ofFn b) (j : Fin n) : a j = b j := by\n  have e := congrArg (fun xs : List Nat => xs[j.val]?) h\n  simpa [j.isLt] using e\n\n''')\noutput.append(opt+f'''theorem newAll : ∀ j : Fin {outputs}, wantedMask j.val=get4 s{steps} (outRef j.val/2) := by\n  intro j\n  unfold wantedMask\n  {('rw ['+out+'Eq]') if outBank else 'skip'}\n  have hj := j.isLt\n''')\nfor ix in range(0,outputs,64):\n width=min(64,outputs-ix)\n output.append(f'''  by_cases c{ix} : j.val < {ix+width}\n  · have e := byIndex (fun k : Fin {width} => {out} ({ix}+k.val)) (fun k : Fin {width} => get4 s{steps} (outRef ({ix}+k.val)/2)) outputBatch{ix} ⟨j.val-{ix},by omega⟩\n    change {out} ({ix}+(j.val-{ix})) = get4 s{steps} (outRef ({ix}+(j.val-{ix}))/2) at e\n    rw [show {ix}+(j.val-{ix}) = j.val by omega] at e\n    exact e\n''')\noutput.append('  omega\\\\n'.replace('\\\\n',chr(10)))\ns=s[:s.index(opt+'theorem newAll')]+''.join(output)+s[s.index('end C6NextNew'):]\n\nproof=candidate(s)\n","projection","exec")
catalog={}
for f in Path('derived').glob(g+'*.lean'):
 if f.stem.startswith(g+'c') or f.stem==g+'root':
  catalog[H(f.read_bytes())]=f
def read(key):
 rec=catalog[key]
 return rec.read_text() if isinstance(rec,Path) else rec.decode()
def assemble(nd):
 global lastSource
 emit(*nd)
 target=nd[0]
 stats=leaves[target];s=lastSource.decode()
 if stats['slots']>4096:
  for k in ('build4','carry4','runProg'):s=s.replace(k+' 6 ',k+' 7 ')
 assert '(by decide)' not in s or 'by decide +kernel' in s
 chain=nd[7][5:]
 assert all(pin in catalog for pin in chain)
 opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
 env=dict(globals(),s=s,row=cases[target],target=target,chain=chain,opt=opt,seeds=stats['seedRefs'],inputs=stats['inputs'],outputs=stats['outputs'],steps=stats['programBlocks'])
 exec(converter,env)
 z=env['proof']
 assert stats['slots']<=16384 and len(z)<=1850*1024,(target,len(z))
 return z

selected='unused';leaves={};checks={};midpoint={};roots=[]
for x in dag['intervals'][:6]:
 node,r=cut(*node)
 assert (x['target'],x['lo'],x['hi'],x['parent'])==(r[0],r[1],r[2],r[7][-1])
 roots.append(r)
def weight(seeds,outputs,ops):
 return 55+(29*seeds+36*outputs)//100+(38*ops)//10000
def op(a,b):return starts[b-B]-starts[a-B]-2*(b-a)
def row(i):return t[starts[i-B]+1:starts[i-B+1]]
def choose(a,b,outs):
 # extLast is local to this interval. Include all carried inputs, independent of mask coincidences.
 first={};extLast={}
 for i in range(a,b):
  for j in row(i):
   if j<a:first.setdefault(j,i)
   extLast[j]=i
 n=len(first);count=weight(n,len(outs),op(a,b))
 if count<=1150 and n<=2850 and len(outs)<=1150 and op(a,b)<=79000 and b-a+n<=12000:
  return n,count,None
 add=Counter(first.values());drop=Counter(extLast.values())
 expires=Counter(last[j] for j in range(a,b))
 best=None;left=0;right=n;carry=0;tail=len(outs)
 for i in range(a,b-1):
  m=i+1
  left+=add[i];right+=int(i in extLast)-drop[i]
  carry+=int(last[i]>=m)-expires[i]
  tail-=int(last[i]>=b)
  if tail<=0:continue
  l=weight(left,carry,op(a,m));r=weight(right,tail,op(m,b))
  key=(max(l,r),l+r,m)
  if best is None or key<best:best=key
 assert best
 return n,count,best[2]
def hlist(v):return H(array('I',v).tobytes())
def packrecord(v):return base64.b64encode(gzip.compress(json.dumps(v,separators=(',',':')).encode(),mtime=0)).decode()
def plan(root,x):
 global selected
 selected=root[0]
 result={}
 todo=[(root,'')]
 while todo:
  nd,code=todo.pop()
  target,a,b,ins,outs,P,Q,anc,key=nd
  assert len(ins)==len(set(ins))
  assert set(outs)=={j for j in range(a,b) if last[j]>=b or j==len(masks)-1}
  trueSeeds={j for i in range(a,b)for j in row(i) if j<a}
  assert trueSeeds<=set(ins)
  n,cost,m=choose(a,b,outs)
  assert n==len(trueSeeds)
  if g=='G11' and x['depth']==6:m=21561 if not code else None
  tag=[a,b,op(a,b),n,len(outs),cost,hlist(ins),hlist(outs)]
  if m is None:
   if not (g=='G11' and x['depth']==6):
    z=assemble(nd)
    assert proofs190[code][:2]==[H(z),len(z)]
    record(z)
    proofs[code]=[H(z),len(z),leaves[target]['programSHA']]
   result[code]=tag
   continue
  midpoint[target]=m
  l,r=cut(*nd)
  _,key,sha,q,arity,pins,size=cases[target]
  assert arity==2 and pins==anc and q==target+'.R1'
  assert l[7]==r[7]==anc+[sha] and l[0]==q+'.H1' and r[0]==q+'.H2'
  assert (a,m,b)==(l[1],l[2],r[2]) and r[1]==m
  assert r[3]==ins+l[4] and l[3]==ins
  assert l[4]==[i for i in outs if i<m]+[i for i in range(a,m) if m<=last[i]<b]
  assert r[4]==[i for i in outs if i>=m]
  assert size==len(lastSource) and sha==H(lastSource)
  if g=='G11' and x['depth']==6:assert sha=='cbc72b7e9023838b0f3ea5da07e0ccc51c89fbcccd0fdb19a6e494536586f17a'
  assert expected190['tree'][code][9:11]==[sha,size] and size<=524288
  record(lastSource)
  catalog[sha]=lastSource
  result[code]=tag+[m,sha,size,checks[target][-2],checks[target][-1]]
  todo.extend([(r,code+'R'),(l,code+'L')])
 leaves1=sorted(v for v in result.values() if len(v)==8)
 assert leaves1[0][0]==root[1] and leaves1[-1][1]==root[2]
 assert all(y[1]==z[0] for y,z in zip(leaves1,leaves1[1:]))
 assert sum(y[2] for y in leaves1)==x['ops'] and len(result)==2*len(leaves1)-1
 return dict(target=selected,ancestors=root[7],tree=result)
for x,root in zip(dag['intervals'][:6],roots):
 if x['depth']!=depth:continue
 if emitdir:emitdir.mkdir(exist_ok=False)
 proofs={}
 ans=plan(root,x)
 assert ans==expected190 and proofs==proofs190
 print("MATCH",g,depth,len(ans['tree']),"offline only")
