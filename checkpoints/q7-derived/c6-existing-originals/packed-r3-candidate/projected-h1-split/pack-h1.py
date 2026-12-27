import json,glob,collections,heapq,math,pathlib
def enc(mask):
  v=0;bits=[i for i in range(mask.bit_length())if(mask>>i)&1]
  assert len(bits)<=40 and max(bits,default=0)<2048
  for i in reversed(bits):v=v*2048+i
  return v
def packed(p):
 d=json.load(open(p));root={i:int(w)for i,w in d['roots']};ops=[tuple(r)for r in d['ops']];final=d['info']['final']
 count=collections.Counter(v for _,a,b,k in ops for v in [a,b]);count[final]+=1
 slot={i:j for j,i in enumerate(root)};avail=[];slots=len(slot);maxslots=slots
 tok=[];cur=None
 values=root.copy()
 for j,(i,a,b,k)in enumerate(ops):
  p=1<<(2*k);q=p<<1;x,y=values[a],values[b]
  assert x&p and y&q
  z=(x^p)|(y^q);values[i]=z
  if cur==a:other=b
  elif cur==b:other=a
  else:
   assert a in slot
   tok.append(slot[a]*4+1);other=b
  assert other in slot
  tok.append(slot[other]*4+2)
  for v in (a,b):
   count[v]-=1
   if count[v]==0 and v in slot:heapq.heappush(avail,slot.pop(v))
  # Only omit a write when the sole surviving use is next in accumulator.
  nextuses=0 if j+1==len(ops)else int(ops[j+1][1]==i)+int(ops[j+1][2]==i)
  if count[i]>nextuses and i!=final:
   if avail:s=heapq.heappop(avail)
   else:s=slots;slots+=1;maxslots=max(maxslots,slots)
   slot[i]=s;tok.append(s*4+3)
  cur=i
 assert cur==final and values[cur]==0
 assert maxslots<=8192 and max(tok,default=0)<32768
 words=[]
 for j in range(0,len(tok),4):words.append(sum(v<<(15*i)for i,v in enumerate(tok[j:j+4])))
 # bounded groups of 256 words, base d<=6, tree balanced. round-trip exactly.
 W=[];p=0
 while p<len(words):
  n=min(256,len(words)-p);power=math.ceil(math.log2(max(1,math.ceil(n/4))));cap=4*2**power
  assert power<=6;data=sum(v<<(60*i)for i,v in enumerate(words[p:p+n]))
  assert [(data>>(60*i))&((1<<60)-1)for i in range(n)]==words[p:p+n]
  W.append(f"ReplayFast.packedGroup {power} {hex(data)}");p+=n
 def join(xs):
  if len(xs)==1:return xs[0]
  i=len(xs)//2;return f"(.seq ({join(xs[:i])}) ({join(xs[i:])}))"
 # independent emulator with exact lowercase complement semantics for every token.
 even=sum(1<<(2*i)for i in range(1024));store=list(root.values())+[0]*(maxslots-len(root));a=store[0]
 for t in tok:
  tag=t&3;s=t>>2
  if tag==1:a=store[s]
  elif tag==2:
   b=store[s];ab=(a&(b>>1))&even;ba=((a>>1)&b)&even;both=ab|ba
   if both:
    bit=both&-both
    a=((a^bit)|(b^(bit<<1)))if ab&bit else ((a^(bit<<1))|(b^bit))
   else:a|=b
  elif tag==3:store[s]=a
 assert a==0
 result={'info':{**d['info'],'maxslots':maxslots,'tokens':len(tok),'programBytes':len(join(W)),'groups':len(W),'width':max(1,math.ceil(max(v.bit_length()for v in values.values())/128))},'root_ids':list(root),'root_words':[hex(enc(x))for x in root.values()],'program':join(W)}
 return result
report=[]
for p in sorted(glob.glob('projection-pair6_common411_r3_h1-*.json')):
 d=packed(p);pathlib.Path(p.replace('projection-','packed-')).write_text(json.dumps(d,separators=(',',':')))
 row=d['info'];report.append(row)
 print(row['k'],row['index'],row['resolutions'],'slots',row['maxslots'],'tokens',row['tokens'],'programBytes',row['programBytes'],'rootWordBytes',sum(len(x)+1 for x in d['root_words']))
pathlib.Path('h1-packed-audit.json').write_text(json.dumps(report,indent=2))
