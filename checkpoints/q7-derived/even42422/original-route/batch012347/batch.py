# Run with python3 -I -B from the public staging directory
from pathlib import Path
import json,subprocess,sys,hashlib,re,collections,traceback
base=Path("batch012347")
assert __debug__
exec((base/'select.py').read_text())
assert sha(Path('rows.json').read_bytes())=='738e00f9c88840f42ae5be4a3ea2428b3133dc1f1be54fa5c3879a816e81608d'
assert sha(Path('materialize.py').read_bytes())=='3cee081c4eb5ce5619bca3dddb35ed9893817274094da807807589f21c5a1c9c'
assert sha(Path('banks.jsonl').read_bytes())=='16c6ffe18aecf58493c0c70a8be1705bcf29fe759382a86a041c6eda588d20cd'
audit={j:[m[j]['sha256'],m[j]['blob'],m[j]['resolutions'],s[j]]for j in s if any(j.startswith(k) or k.startswith(j) for k in selected)}
def dump(x):return json.dumps(x,sort_keys=True,separators=(',',':'))+'\n'
(base/'input.json').write_text(dump(dict(rows=audit)))
ref=Path('bank3/kit')/json.load(open('bank3/kit/scope.json'))['rows']['424224423143121']['file']
assert sha(ref.read_bytes())=='f587603eda3480ec0485459162ec1c689eae40454c56ff34d957c6c3c405c65f'
def convert(x,n,old,new):
 y=0
 for i in range(n):
  a=x%2**old;x>>=old;assert a<2**new
  y+=a<<(new*i)
 assert x==0
 return y
def tok(m):
 d=int(m[1]);x=int(m[2],16);n=16<<d;y=convert(x,n,15,14)
 assert convert(y,n,14,15)==x
 return 'packedGroup '+str(d)+' '+hex(y)
def lf(m):
 x=int(m[1]);y=convert(x,64,13,9);assert convert(y,64,9,13)==x
 return 'lf '+str(y)
def data(s):return 'private def s'+s.split('private def s',1)[1].split('theorem endpointIff',1)[0]
def packstore(s):
 def unit(m):return '(L '+' '.join(m.groups())+')'
 s=re.sub(r'\(node \(lf (\d+)\) \(lf (\d+)\) \(lf (\d+)\) \(lf (\d+)\)\)',unit,s)

 return s.replace('ReplayFast.packedGroup','packedGroup').replace('(node ','(N ')

def group(suffix):
 r='424224423'+suffix
 def read(k):
  b=Path('ready'+suffix+'/'+k+'.lean').read_bytes()
  assert sha(b)==audit[k][3][0]
  return b.decode()
 parent=read(r)
 cases=[read(r+str(i+1)) for i in range(audit[r][3][3])]
 hdr=ref.read_text().split('\n',1)[1].split('private abbrev L (a b c d : Nat)')[0]
 hdr=parent.splitlines()[0]+'\n'+hdr+'private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)\nprivate abbrev N := Store4.node\n'
 ds='';leaves=[];res=0
 for ordinal,s in enumerate(cases):
  assert s.count('  have good : Claims4')==1
  assert s.count('\n  intro h')==1
  assert not re.search(r'\b[WUVB] ',s.split('  have m := witness.model cut\n')[1])
  if ordinal:
   s=re.sub(r'\b(part|check|tab|after)(\d+)\b',lambda mm:'branch'+str(ordinal)+mm[0],s)
  raw=data(s)
  assert not re.search(r'\(w \d',raw)
  if 'v &&& 8191' in s:
   raw=re.sub(r'packedGroup (\d) (0x[\da-f]+)',tok,raw)
   raw=re.sub(r'lf (\d+)',lf,raw)
  for d,w in re.findall(r'packedGroup (\d) (0x[\da-f]+)',raw):
   x=int(w,16)
   for i in range(16<<int(d)):res+=int(x%4==2);x>>=14
   assert x==0
  ds+='set_option maxRecDepth 524288 in\n'+packstore(raw)
  z={}
  for k,t in re.findall(r'^  have (Z\d+)\s*:=\s*(.*)$',s,re.M):
   if t.startswith('('):t=t[1:-1]
   z[k]='('+t+')'
  tail=s.split('  dsimp only\n')[-1].split('  intro h')[-1].split('\n',1)[1]
  tail=re.sub(r'\bZ\d+\b',lambda m:z[m[0]],tail).replace(', ',',')
  leaves.append(tail.strip('\n').splitlines())
 assert len(set(re.findall(r'private (?:def|theorem) (\w+)',ds)))==len(re.findall(r'private (?:def|theorem) (\w+)',ds))
 assert res==sum(audit[r+str(i+1)][2] for i in range(len(cases)))
 A=cases[0]
 body='theorem endpointIff'+A.split('theorem endpointIff',1)[1].split('theorem OMA.solution',1)[0]
 body=body.replace('64000000','2000000000').replace('25000','524288')
 body+='theorem OMA.solution : '+parent.split('theorem main : ')[1].split(' → ')[len(cases)].splitlines()[0]+'\n'
 body+='  intro z inj adj a b c d e len hb hc hd sh he\n  have ord : Good z := ⟨inj,adj⟩\n  have witness := physicalSet len ord sh hb hc hd he\n  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2\n  have m := witness.model cut\n  let f := assign z\n  dsimp only\n'
 decision=parent.split('  dsimp only\n')[1].split('\nend')[0].splitlines()
 body+=decision[0]+'\n'
 aliases={'upC':'zu','lowC':'zl','poolC':'zp','bitC':'zb','pinC':'zi','sepC':'zs','conC':'zc'}
 def normalize(x):
  for k,v in aliases.items():x=x.replace('m.'+k+' ',v+' ')
  return x
 leaves=[[normalize(x) for x in xs]for xs in leaves]
 known=set(re.findall(r'h\d+',decision[0]));common=[]
 for line in leaves[0][:-2]:
  if not all(line in xs[:-2] for xs in leaves):continue
  key=line.split()[1]
  if set(re.findall(r'\b(?:u|h|bk)\d+\b',line.split(':=',1)[1]))<=known:common.append(line);known.add(key)
 proof='\n'.join(common)+'\n'
 assert sorted(map(int,re.findall(r'exact g(\d)',parent)))==list(range(1,len(cases)+1))
 for line in decision[1:]:
  if 'by_cases' in line:
   n=int(re.search(r'by_cases h(\d+)',line)[1]);assert 1<=n<=128
   proof+=line.replace(' : f '+str(n),f' : (∃ i, (z i).2.val={(n-1)%64} ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)={(n-1)//64})')+'\n'
  else:
   i=int(re.search(r'exact g(\d)',line)[1])-1
   assert line.split(' he ')[1]==cases[i].split('  intro h')[-1].splitlines()[0].join(['h',''])
   lead=line.split('exact')[0]
   proof+=lead+('\n'+' '*len(lead)).join(t.strip() for t in leaves[i] if t not in common)+'\n'
 for k,v in aliases.items():
  if v+' ' in proof:body+='  have '+v+' := m.'+k+'\n'
 pat=r'\(z[ulpbisc] [^()]*?\(by decide\)\)|\bbk\d+(?:\.[12])+'
 counts=collections.Counter(re.findall(pat,proof))
 abc='abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
 names={k:'X'+abc[i//52]+abc[i%52] for i,(k,v) in enumerate(counts.most_common()) if (v-1)*(len(k)-3)>14 and (not k.startswith("bk") or k.split(".")[0] in known)}
 p=re.sub(pat,lambda m:names.get(m[0],m[0]),proof)
 expand={v:k for k,v in names.items()}
 assert re.sub(r'\bX[a-zA-Z]{2}\b',lambda m:expand[m[0]],p)==proof
 defs=''.join('  have '+v+':='+k[1:-1]+'\n'for k,v in names.items() if k.startswith('('))
 banks=''.join('  have '+v+':='+k+'\n'for k,v in names.items() if not k.startswith('('))
 assert all(k.split('.')[0] in known for k in names if k.startswith('bk'))
 p=p.replace('  by_cases',banks+'  by_cases',1)
 result=hdr+ds+body+defs+p

 b=result.encode()
 if len(b)<=524288:(base/(r+'.lean')).write_bytes(b)
 return dict(status="emitted" if len(b)<=524288 else "over-cap",size=len(b),source=sha(b),common=len(common),aliases=len(names),resolutions=res)
report={}
for k in selected:
 suffix=k[len(donor):];dest=Path('ready'+suffix)
 if not (dest/'rows.json').exists():
  subprocess.run([sys.executable,'-I','-B','materialize.py','banks.jsonl','build',str(dest),donor,k,'--emit'],check=True,stdout=subprocess.DEVNULL)
 rows=json.load(open(dest/'rows.json'))
 assert all(j in s and s[j]==row and sha((dest/(j+'.lean')).read_bytes())==row[0] for j,row in rows.items())
 try:
  assert not json.load(open(dest/'issues.json'))
  report[k]=group(suffix)
 except (AssertionError,ValueError,IndexError,KeyError,AttributeError) as e:
  report[k]=dict(status='retain',line=traceback.extract_tb(e.__traceback__)[-1].lineno,error=type(e).__name__)
 print(k,report[k],flush=True)
 (base/'report.json').write_text(dump(report))

