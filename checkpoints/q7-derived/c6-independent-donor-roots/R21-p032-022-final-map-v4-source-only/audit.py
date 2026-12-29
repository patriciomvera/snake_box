import json,pathlib,re,collections,hashlib
j=json.load(open('C6-final-map-v3/R21-FINAL-MAP-OVERLAY-MANIFEST.json'))['records']['r21_eighth032_022'];d=pathlib.Path('C6-final-map-v3/static-r21_eighth032_022')
s={}
for x,h in zip(j['original']['inputs'],j['original']['ordered_proposed_ancestor_sha256']):
 b=(d/'reductions'/pathlib.Path(x).name).read_bytes();assert hashlib.sha256(b).hexdigest()==h
 if h.startswith(('87abf44','d64e3c4','6be8d33')):s[h[:8]]=b.decode()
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
oldhead,old,op=bank(s['6be8d33e']);tarhead,tar,tp=bank(s['d64e3c4d']);cats,cp=cat(s['87abf44c'])
v=[int(x,16) for x in re.findall(r'0x([a-f0-9]+)',region(s['87abf44c'],'c6FinalRef'))];refs=[(v[i//64]>>(15*(i%64)))&32767 for i in range(4352)]
fb=pathlib.Path('C6-final-map-v3/r21_eighth032_022.lean').read_bytes();assert hashlib.sha256(fb).hexdigest()==j['newSha256'];f=fb.decode();pivot=int(re.search(r'else (0x[0-9a-f]+)\) else \(Classical.choose',f)[1],16)
def at(h,p,i):return h[i] if i<2 else p[(i-2)//64][(i-2)%64]
for i,r in enumerate(refs):
 k=r//2;x=(cats[k//64][k%64] if r%2 else (pivot if k==16337 else at(oldhead,old,k)));assert x==at(tarhead,tar,i),(i,r,x,at(tarhead,tar,i))
selOld=sorted({(r//2-2)//64 for r in refs if r%2==0 and r//2>=2 and r//2<16337});selTar=sorted({(i-2)//64 for i in range(2,4352)});selCat=sorted({(r//2)//64 for r in refs if r%2})
def enc(page):return sum(13*x.bit_count() for x in page)
if __name__=='__main__':
 print('exact',len(refs),'oldpages',len(old),'targetpages',len(tar),'catpages',len(cats),'selected pages',len(selOld),len(selTar),len(selCat))
 print('target+old raw hex bytes',sum(len(hex(x)) for p in [old[i] for i in selOld]+[tar[i] for i in selTar] for x in p))
 print('target+old direct packed hex bytes',sum((enc(p)+3)//4+4*65 for p in [old[i] for i in selOld]+[tar[i] for i in selTar]))
 print('old original compact hex',sum(len(hex(op[i][0])) for i in selOld),'target',sum(len(hex(tp[i][0]))for i in selTar),'cat',sum(len(hex(cp[i][0]))+len(hex(cp[i][1])) for i in selCat))
