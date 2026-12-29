from pathlib import Path
import re,hashlib,json,collections,sys
kit=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
r='42422442314424'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((kit/'SHA256SUMS').read_bytes())=='c7f3007e783679230e3c977fd8bb6ec522d35d74650ac0d253dd59e76a2f8ae4'
pins={p:h for h,p in (l.split() for l in (kit/'SHA256SUMS').read_text().splitlines())}
def read(p):
 b=(kit/p).read_bytes();assert sha(b)==pins[p];return b.decode()
rows=json.loads(read('scope.json'))['rows']
parent,A,B=[read(rows[r+k]['file']) for k in ['','1','2']]
assert rows[r]['children']==[r+'1',r+'2']
assert all(rows[r+i]['ancestors']==rows[r]['ancestors']+[rows[r]['source']] for i in '12')
assert '(¬f 24' not in parent and ' h24 : f 24' in parent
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
 assert '(lf ' not in s
 return s.replace('ReplayFast.packedGroup','packedGroup').replace('(node ','(N ')
a=data(A);b=data(B)
assert not re.search(r'\(w \d',b)
b=re.sub(r'packedGroup (\d) (0x[\da-f]+)',tok,b)
b=re.sub(r'lf (\d+)',lf,b)
hdr=parent.splitlines()[0]+'\n'+A.split('\n',1)[1].split('set_option maxRecDepth 524288 in\nprivate def s',1)[0]
assert hdr.endswith('private abbrev q := ReplayFast.Prog.seq\n')
hdr+='private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)\nprivate abbrev N := Store4.node\n'
data1=''.join('set_option maxRecDepth 524288 in\n'+packstore(x) for x in [a,b])
body='theorem endpointIff'+A.split('theorem endpointIff',1)[1].split('theorem OMA.solution',1)[0]
body=body.replace('64000000','2000000000').replace('25000','524288')
body+='theorem OMA.solution : '+parent.split('theorem main : H1 → H2 → ')[1].splitlines()[0]+'\n'
body+=A[A.index('  intro z inj adj a b c d e len hb hc hd sh he'):A.index('  have Z18:=')].replace('  have zu := m.upC\n  have zp := m.poolC\n  have zl := m.lowC\n  have zb := m.bitC\n','')
body+='  intro h8 '+parent.split('  intro h8 ')[1].splitlines()[0]+'\n'
def compact(s):
 s=s.replace(', ',',')
 for n,f in [('zu','upC'),('zb','bitC'),('zp','poolC'),('zl','lowC')]:s=re.sub(r'\b'+n+r' ', 'm.'+f+' ',s)
 s=re.sub(r'(m\.(?:upC|lowC|bitC|poolC|pinC|sepC|conC) [^\n()]*?) \(by decide\)',r'\1',s)
 return s
def roots(s):
 z={}
 for k,t in re.findall(r'^  have (Z\d+)\s*:=\s*(.*)$',s,re.M):
  if t.startswith('('):t=t[1:-1]
  z[k]='('+compact(t)+')'
 return z
def split(s):
 z=roots(s); tail='  have u8 :='+s.split('  have u8 :=',1)[1]
 def expand(x):return re.sub(r'\bZ\d+\b',lambda m:z[m[0]],compact(x))
 return [expand(x) for x in tail.splitlines() if x.strip()]
x,y=split(A),split(B)
common=[t for t in x[:-2] if t in y[:-2]]
assert all('u24 ' not in t for t in common)
def branch(w):
 return '  · '+('\n    '.join(t.strip() for t in w if t not in common))+'\n'
proof='\n'.join(common)+'\n  by_cases h24 : (∃ i, (z i).2.val=23 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)\n'+branch(y)+branch(x)
pat=r'\(m\.(?:upC|lowC|bitC|poolC|pinC|sepC|conC) [^()]*?\)'
counts=collections.Counter(re.findall(pat,proof))
names={k:'X'+str(i) for i,(k,v) in enumerate(counts.most_common()) if v>1 and (v-1)*(len(k)-6)>17}
p=re.sub(pat,lambda m:names.get(m[0],m[0]),proof)
expand={v:k for k,v in names.items()}
assert re.sub(r'\bX\d+\b',lambda m:expand[m[0]],p)==proof
defs=''.join('  have '+v+':='+k+'\n' for k,v in names.items())
# Keep the original explicit proof arguments. Shorten repeated names only.
aliases={'upC':'zu','lowC':'zl','poolC':'zp','bitC':'zb','pinC':'zi','sepC':'zs','conC':'zc'}
alias=''.join('  have '+v+' := m.'+k+'\n' for k,v in aliases.items())
def explicit(m):
 return '('+aliases[m[1]]+' '+m[2]+' (by decide))'
tail=re.sub(r'\(m\.(upC|lowC|bitC|poolC|pinC|sepC|conC) ([^()]*?)\)',explicit,defs+p)
assert tail.count(' (by decide))')>=2000
tail=re.sub(r'(?m)^(  have X\d+:=)\((.*)\)$',r'\1\2',tail)
result=hdr+data1+body+alias+tail
print(len(result.encode()),len(names),len(common))
(out/'direct.lean').write_text(result)
