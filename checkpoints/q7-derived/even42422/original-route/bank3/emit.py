from pathlib import Path
import re,json,hashlib,collections
audit=json.load(open('bank3/input.json'))['rows']
sha=lambda x:hashlib.sha256(x).hexdigest()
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
 hdr=readhdr=Path('ready143121/4242244231431211.lean').read_text().split('\n',1)[1].split('set_option maxRecDepth 524288 in\nprivate def s',1)[0]
 assert sha(Path('ready143121/4242244231431211.lean').read_bytes())==audit['4242244231431211'][3][0]
 hdr=parent.splitlines()[0]+'\n'+hdr+'private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)\nprivate abbrev N := Store4.node\n'
 ds='';leaves=[];res=0
 for s in cases:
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
 print(r,len(common),len(names),res,[len(i.encode()) for i in [hdr,ds,body,defs,p,result]])
 Path('bank3/'+r+'.lean').write_text(result)
for suffix in ['1132223','123123','143121']:group(suffix)
