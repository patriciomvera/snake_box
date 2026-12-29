import json,pathlib,re,collections,hashlib,sys
def region(s,name):
 x=s[s.index('theorem '+name):];return re.split(r'\n(?:set_option|def H|theorem c6)',x[8:],maxsplit=1)[0]
def bank(st):
 t=region(st,'c6MidBank');head=[int(x,16) for x in re.findall(r'if j=[01] then 0x([a-f0-9]+)',t)];pairs=[(int(v,16),int(n)) for v,n in re.findall(r'\(0x([0-9a-f]+),(\d+)\)',t)];pages=[]
 for v,n in pairs:
  words=[];val=0;pow=1
  for b in v.to_bytes(n,'little'):
   if b<128:words.append(val+pow*b);val=0;pow=1
   else:val+=pow*(b%128);pow*=128
  assert val==0 and pow==1
  p=[];prev=[];mode=0;left=0;cur=[]
  for x in words:
   if mode==0:cur=prev[:x];mode=1
   elif mode==1:
    if x==0:prev=cur;p.append(sum(1<<k for k in cur));cur=[];mode=0
    else:mode=2;left=x
   else:
    cur=cur+[(cur[-1] if cur else 0)+x]
    if left==1:prev=cur;p.append(sum(1<<k for k in cur));cur=[];mode=0
    else:left-=1
  assert mode==0 and len(p)<=64
  pages.append(p)
 return head,pages,pairs
def cat(st):
 t=region(st,'c6SharedCatalogue');pairs=[(int(v,16),int(o,16)) for v,o in re.findall(r'\(0x([a-f0-9]+),0x([a-f0-9]+)\)',t)];pages=[]
 for v,o in pairs:
  page=[]
  for k in range(64):
   a=(o>>(16*k))&65535;b=(o>>(16*(k+1)))&65535
   w=(v>>a)&((1<<max(0,b-a))-1)
   page.append(sum(1<<(x-1) for i in range(128) if (x:=(w>>(13*i))&8191)))
  pages.append(page)
 return pages,pairs

p=pathlib.Path(sys.argv[1]);c=next(iter(json.loads((p/'cases.json').read_text()).values()));s={}
for f,h in zip(c['inputs'],c['ordered_proposed_ancestor_sha256']):
 b=(p/f).read_bytes();assert hashlib.sha256(b).hexdigest()==h;s[h[:8]]=b.decode()
cohort=str(sys.argv[2])
cfg={'108':('96398fef','cb8dfdc4','c9bc7986',25581,25609,'9002010100002100000152000000008020010002000000020000010002000020'),'104':('459aa231','96398fef','330d2d12',25609,25672,'18002a10280000100402142000104008022000000010001000100000002000120'),'080':('04e39b9d','1c799702','3dd16bcc',23598,22261,'401100020000012002000000000200000000000000025202000000008000000000020100000080')}[cohort]
oh,th,ch,N,B,ph=cfg
oldhead,old,op=bank(s[oh]);tarhead,tar,tp=bank(s[th]);cats,cp=cat(s[ch])
v=[int(x,16) for x in re.findall(r'0x([a-f0-9]+)',region(s[ch],'c6FinalRef'))];refs=[(v[i//64]>>(16*(i%64)))&65535 for i in range(N)]
pivot=int(ph,16)
def at(h,p,i):return h[i] if i<2 else p[(i-2)//64][(i-2)%64]
for i,r in enumerate(refs):
 k=r//2;x=(cats[k//64][k%64] if r%2 else (pivot if k==B else at(oldhead,old,k)));assert x==at(tarhead,tar,i),(i,r,x,at(tarhead,tar,i))
selOld=sorted({(r//2-2)//64 for r in refs if r%2==0 and r//2>=2 and r//2<B});selTar=sorted({(i-2)//64 for i in range(2,N)});selCat=sorted({(r//2)//64 for r in refs if r%2});pages=[old[i] for i in selOld]+[tar[i] for i in selTar]+[cats[i] for i in selCat];masks=sorted(set(x for pg in pages for x in pg)|set(tarhead+oldhead+[pivot]));width=(len(masks)-1).bit_length()
print('rows',len(refs),'old',sum(r%2==0 for r in refs),'cat',sum(r%2==1 for r in refs),'special',collections.Counter(r//2 for r in refs if r%2==0 and (r//2<2 or r//2>=B)))
print('pages',len(selOld),len(selTar),len(selCat),'length',collections.Counter(map(len,pages)),'masks',len(masks),'width',width)
print('dict packed hex lower bytes',sum(2*max(1,max(x.bit_length().bit_length()for x in masks[i:i+64]))*sum(x.bit_count()for x in masks[i:i+64])//8+260 for i in range(0,len(masks),64)))
print('page pair hex bytes',sum(len(hex(op[i][0]))for i in selOld)+sum(len(hex(tp[i][0]))for i in selTar),'ID hex bytes',sum((len(pg)*width+3)//4 for pg in pages))
def var(n):
 r=1
 while n>=128:r+=1;n//=128
 return r
def prefix_size(ms):
 total=0
 for i in range(0,len(ms),64):
  prev=[]
  for m in ms[i:i+64]:
   cur=[k for k in range(m.bit_length()) if m>>k&1];j=0
   while j<min(len(prev),len(cur)) and prev[j]==cur[j]:j+=1
   total+=var(j)+var(len(cur)-j)+sum(var(k-(cur[n-1] if n else 0))for n,k in enumerate(cur)if n>=j)
   prev=cur
 return total*2
print('prefix dict hex bytes',prefix_size(masks))
print('identical source pair exact',len(set(op[i]for i in selOld)&set(tp[i]for i in selTar)))
print('old/cat masks outside output',len(set(x for i in selOld for x in old[i])|set(x for i in selCat for x in cats[i]))-len(set(x for i in selTar for x in tar[i])))
