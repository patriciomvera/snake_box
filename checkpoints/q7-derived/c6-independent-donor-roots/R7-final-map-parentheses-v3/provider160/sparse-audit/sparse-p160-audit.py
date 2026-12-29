#!/usr/bin/env python3
"""Deterministic exact archive row dictionary audit, no Lean proof credit."""
import pathlib,json,re,functools,operator,hashlib,sys
p=pathlib.Path(sys.argv[1]);C=json.loads((p/'cases.json').read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
def checked(c,f,h):
 b=(p/f).read_bytes();assert H(b)==h;return b.decode()
def table_owner(c,name):
 for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256']):
  b=checked(c,f,h);m=re.search(r'^namespace (.+)$',b,re.M)
  if m and name.startswith(m[1]+'.') and ('theorem '+name.rsplit('.',1)[1]+' :')in b:return b,h
 raise ValueError(name)
def pairs(b,cat=False):
 l=next(l for l in b.splitlines()if 'let pair : Nat × Nat :=' in l)
 fmt=r'\((0x[0-9a-f]+),\s*(0x[0-9a-f]+)\)' if cat else r'\((0x[0-9a-f]+),\s*(\d+)\)'
 return [(int(a,16),int(b,16 if cat else 10))for a,b in re.findall(fmt,l)]
def bank(b):
 P=pairs(b);head=next(l for l in b.splitlines()if 'b = (fun j' in l)
 h=[int(x,16)for x in re.findall('0x[0-9a-f]+',head)];assert len(h)==2
 pages=[]
 for payload,n in P:
  words=[];v=0;mul=1
  for i in range(n):
   x=(payload>>(8*i))&255
   if x<128:words.append(v+mul*x);v=0;mul=1
   else:v+=mul*(x%128);mul*=128
  assert mul==1
  mode=0;prev=[];cur=[];out=[];left=0
  for x in words:
   if mode==0:mode=1;cur=prev[:x];left=0
   elif mode==1:
    if x==0:mode=0;prev=cur;cur=[];out.append(functools.reduce(operator.or_,(1<<i for i in prev),0))
    else:mode=2;left=x
   else:
    cur.append((cur[-1]if cur else 0)+x)
    if left==1:mode=0;left=0;prev=cur;cur=[];out.append(functools.reduce(operator.or_,(1<<i for i in prev),0))
    else:left-=1
  assert mode==0 and 0<len(out)<=64;pages.append(out)
 return h,pages,P
def lookup(t,i):
 if i<2:return t[0][i]
 page,k=divmod(i-2,64);P=t[1];return P[page][k]if page<len(P)and k<len(P[page])else 0
def cat(b):
 P=pairs(b,True);pages=[]
 for w,offs in P:
  out=[]
  for k in range(64):
   a=(offs>>(16*k))&65535;z=(offs>>(16*(k+1)))&65535
   # Last partial pages are zero-padded; accepted catalogue bounds never access padding.
   if z<a:out.append(0);continue
   v=(w>>a)&((1<<(z-a))-1)
   out.append(functools.reduce(operator.or_,(1<<(x-1) for j in range(128)if (x:=(v>>(13*j))&8191)),0))
  pages.append(out)
 return pages
def bits(n):return [i+1 for i in range(n.bit_length())if n>>i&1]
def pack(L,w):return sum(v<<(w*i)for i,v in enumerate(L))
def catalogue(values):
 D=sorted(set(values));assert len(D)<8192 and max(D).bit_length()<2048
 ID={x:i for i,x in enumerate(D)};cat=[]
 for slot in range(0,len(D),64):
  offs=[0];fields=[]
  for n in D[slot:slot+64]:
   b=bits(n);fields.extend(b);offs.append(11*len(fields))
  assert max(offs)<65536
  payload=pack(fields,11);pOff=pack(offs,16);cat.append([hex(payload),hex(pOff)])
  for j,n in enumerate(D[slot:slot+64]):
   a=(pOff>>(16*j))&65535;z=(pOff>>(16*(j+1)))&65535
   t=(payload>>a)&((1<<(z-a))-1)
   out=0
   for k in range((z-a)//11):
    x=t>>(11*k)&2047;assert x>0;out|=1<<(x-1)
   assert out==n
 return D,ID,cat
out={}
for k,c in C.items():
 b=checked(c,c['file'],c['sha256']);lines=[l for l in b.splitlines()if l.startswith('theorem finalPg')]
 names=re.findall(r'OMA\.R_[\w]+\.c6MidBank',lines[0]);assert len(set(names))==2
 nn,nh=table_owner(c,names[0]);oo,oh=table_owner(c,names[1])
 cn=re.search(r'OMA\.R_[\w]+\.c6SharedCatalogue',lines[0])[0];cc,ch=table_owner(c,cn)
 rn=re.search(r'OMA\.R_[\w]+\.c6FinalRef',lines[0])[0];rr,rh=table_owner(c,rn)
 ref=rr.split('theorem c6FinalRef',1)[1];vline=next(x for x in ref.splitlines()if 'let v : Nat :=' in x);width=int(re.search(r'>>> \((\d+)\*\(i%64\)\)',ref)[1]);rwords=[int(x,16)for x in re.findall('0x[0-9a-f]+',vline)];refs=[v>>(width*j)&((1<<width)-1)for v in rwords for j in range(64)]
 old=bank(oo);new=bank(nn);catalog=cat(cc)
 sign=re.search(r'<(\d+) then \(Classical.choose .*?\.c6MidBank\).*? else (0x[0-9a-f]+)\)',lines[0]);assert sign;oldn=int(sign[1]);special=int(sign[2],16)
 ids=[]
 for l in lines:
  a=int(re.search(r'c6FinalRef\) \((\d+)\+j.val\)',l)[1]);n=int(re.search(r'Fin (\d+)',l)[1]);ids.extend(range(a,a+n))
 O=set();N=set();A=set();checks=[]
 for i in ids:
  r=refs[i];j=r//2;v=lookup(new,i)
  if i>=2:N.add((i-2)//64)
  if r%2==0:
   assert j<=oldn
   if 2<=j<oldn:O.add((j-2)//64)
   a=lookup(old,j)if j<oldn else special
  else:
   page,slot=divmod(j,64);A.add(page);a=catalog[page][slot]
  assert v==a,(k,i,r)
  checks.append((i,r,H(v.to_bytes((v.bit_length()+7)//8,'big'))))
 rows=[row for x in O for row in old[1][x]]+[row for x in N for row in new[1][x]]+[row for x in A for row in catalog[x]]+old[0]+new[0]+[special,0]
 D,ID,catwords=catalogue(rows)
 def page_table(P,subset):
  return {str(i):hex(pack([ID[x]for x in P[i]],13))for i in sorted(subset)}
 table={'old':page_table(old[1],O),'new':page_table(new[1],N),'catalogue':page_table(catalog,A),'sparse':catwords,'special':{'old0':ID[old[0][0]],'old1':ID[old[0][1]],'new0':ID[new[0][0]],'new1':ID[new[0][1]],'oldLast':ID[special]}}
 raw=json.dumps(table,separators=(',',':')).encode()
 out[k]={'sourceSHA256':c['sha256'],'orderedSources':{'old':oh,'new':nh,'catalogue':ch,'reference':rh},'exactRowCount':len(ids),'allExactEqual':True,'rowRelationSHA256':H(json.dumps(checks,separators=(',',':')).encode()),'oldPages':len(O),'newPages':len(N),'cataloguePages':len(A),'uniqueSparseRows':len(D),'packedTableJSONBytes':len(raw),'packedTableSHA256':H(raw),'sourceLimitBytes':524288,'status':'SOURCE_ONLY_DATA_AUDIT_NO_LEAN'}
 print(k,out[k],flush=True)
 if len(sys.argv)>2:
  q=pathlib.Path(sys.argv[2]);q.mkdir(exist_ok=True);(q/(k+'.sparse.json')).write_bytes(raw)
print(json.dumps(out,indent=2))
