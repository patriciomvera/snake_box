from pathlib import Path
import re,hashlib,json,collections,sys,subprocess as sp,os
sha=lambda x:hashlib.sha256(x).hexdigest()
root=sys.argv[1]
dest=Path('wide/bounded')
d=Path('collective/whole22')
r=json.load(open('batch012347/sibling.json'))['rows']
assert sha(Path('batch012347/sibling.json').read_bytes())=='91fdddf7f2d2230160e11649999ca5738e685a30f72a5ce0d356b063a3058e38'
def read(k):
 b=(Path("collective/whole22")/(k+'.lean')).read_bytes();assert sha(b)==r[k]['source'];return b.decode()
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


ks=sorted(k for k in r if k.startswith(root))
cases=[read(k) for k in ks if not r[k]['children']]
parent=read(root)
A=next(s for s in cases if 'v &&& 511' in s)
hdr=parent.splitlines()[0]+'\n'+A.split('\n',1)[1].split('set_option maxRecDepth 524288 in\nprivate def s')[0]
assert 'private def s' not in hdr
hdr+='private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)\nprivate abbrev N := Store4.node\n'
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
   assert 'private def tab' not in raw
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
def branches(k):
 if not r[k]['children']:return [k]
 t=read(k);lines=t.split('  dsimp only\n')[1].split('\nend')[0].splitlines()
 out=[]
 for l in lines[1:]:
  if 'by_cases' in l:out.append(l);continue
  idx=re.search('exact g([1-4]) ',l)[1]
  child=k+idx
  assert l.split(' he ')[1]=='h'+read(child).split('  intro h')[-1].splitlines()[0]
  if not r[child]['children']:
   out.append(l.split('exact')[0]+'exact g'+str(terminals.index(child)+1)+' '+l.split('exact g'+idx+' ')[1]);continue
  prefix=l.split('exact')[0]
  for i,sub in enumerate(branches(child)):
   assert sub.startswith('  ')
   out.append((prefix if i==0 else ' '*len(prefix))+sub[2:])
 return out
terminals=[k for k in ks if not r[k]['children']]
decision=[parent.split('  dsimp only\n')[1].splitlines()[0]]+branches(root)
assert len(terminals)<=9
if True:
 body='theorem endpointIff'+A.split('theorem endpointIff',1)[1].split('theorem OMA.solution',1)[0]
 body=body.replace('64000000','2000000000').replace('25000','524288')
 body+='theorem OMA.solution : '+parent.split('theorem main : ')[1].split(' → ')[len(r[root]['children'])].splitlines()[0]+'\n'
 body+='  intro z inj adj a b c d e len hb hc hd sh he\n  have ord : Good z := ⟨inj,adj⟩\n  have witness := physicalSet len ord sh hb hc hd he\n  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2\n  have m := witness.model cut\n  let f := assign z\n  dsimp only\n'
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
 assert sorted(map(int,re.findall(r'exact g(\d)','\n'.join(decision))))==list(range(1,len(cases)+1))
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
 names={k:'X'+(abc[i//2704] if i>=2704 else '')+abc[i//52%52]+abc[i%52] for i,(k,v) in enumerate(counts.most_common()) if (v-1)*(len(k)-3)>14 and (not k.startswith("bk") or k.split(".")[0] in known)}
 p=re.sub(pat,lambda m:names.get(m[0],m[0]),proof)
 expand={v:k for k,v in names.items()}
 assert re.sub(r'\bX[a-zA-Z]{2,3}\b',lambda m:expand[m[0]],p)==proof
 defs=''.join('  have '+v+':='+k[1:-1]+'\n'for k,v in names.items() if k.startswith('('))
 banks=''.join('  have '+v+':='+k+'\n'for k,v in names.items() if not k.startswith('('))
 assert all(k.split('.')[0] in known for k in names if k.startswith('bk'))
 p=p.replace('  by_cases',banks+'  by_cases',1)
 result=hdr+ds+body+defs+p


b=result.encode()
print(root,len(ks),len(b),res,len(ds),len(proof),len(p))
if len(b)<=1894400:
 (dest/(root+'.lean')).write_bytes(b)
 (dest/(root+'.json')).write_text(json.dumps(dict(target=r[root]['target'],source=sha(b),size=len(b),ordered_inputs=r[root]['ancestors'],consumed={k:r[k]['source'] for k in ks},operations=res),indent=2)+'\n')

