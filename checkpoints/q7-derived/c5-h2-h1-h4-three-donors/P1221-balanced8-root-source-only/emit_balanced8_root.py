import zipfile,gzip,json,collections,hashlib,base64,sys
H=lambda x:hashlib.sha256(x).hexdigest()
g='P1221'
z=zipfile.ZipFile('Q7-five-P1221-archived-roots-regenerated-LRAT.zip')
m=json.loads(z.read(g+'/verified-rup.json')); n=m['root_count']
cnf=z.read(g+'/subset.cnf');gz=z.read(g+'/subset.lrat.gz')
assert H(cnf)==m['cnf_sha256']=='aa41d18041b9b80f584ffed6cb8a85f26c78441af58ac50e369e72b7e411d723' and H(gz)==m['lrat_gz_sha256']=='b9e8b139b3f94e16ec23f00087d6c7839193b00bd14ff67bc3436c80286864ce'
hs={};ls={i+1:tuple(map(int,l.split()[:-1])) for i,l in enumerate(cnf.decode().splitlines()[1:])}
with gzip.GzipFile(fileobj=z.open(g+'/subset.lrat.gz')) as f:
 for b in f:
  a=b.split();k=int(a[0])
  if a[1]==b'd':continue
  r=list(map(int,a[1:]));s=r.index(0);hs[k]=r[s+1:-1];ls[k]=tuple(r[:s])
seen=set();todo=[m['empty_clause_id']];roots=set()
while todo:
 k=todo.pop()
 if k<=n:roots.add(k);continue
 if k in seen:continue
 seen.add(k);todo.extend(hs[k])
order=sorted(seen);last={}
for i,k in enumerate(order):
 for h in hs[k]:last[h]=i
expire=collections.defaultdict(list)
for k,i in last.items():expire[i].append(k)
active=set(roots);totalh=sum(len(hs[k]) for k in order);cum=0;nd=1;cuts={}
for i,k in enumerate(order):
 active.add(k);active.difference_update(expire[i]);cum+=len(hs[k])
 if nd<8 and cum>=totalh*nd/8:
  cuts[nd]=(i+1,k,sorted(active));nd+=1
assert len(cuts)==7 and len(order)==152213 and totalh==4472989
# Balanced genuine DFS reduction names, intervals 0..8.
BASE='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1'
def ns(p):return 'OMA.R_'+p.replace('.','_')
nodes={}
def visit(a,b,par,h,anc):
 if b-a==1:return
 c=(a+b)//2; here=par+'.H'+str(h)+'.R1'; nodes[c]=(a,b,par,h,here,anc)
 visit(a,c,here,1,anc+[c]);visit(c,b,here,2,anc+[c])
visit(0,8,BASE,2,[])
cut=int(sys.argv[1]);a,b,par,h,here,anc=nodes[cut]
def bank_ref(j):
 if j==0:return ns(BASE)+'.p1221Roots',5962,32
 _,_,ids=cuts[j]; return ns(nodes[j][4])+'.p1221BankCut'+str(j),len(ids),max(len(set(ls[k])) for k in ids)
idx,lastid,ids=cuts[cut]; rows=[tuple(sorted(set(2*abs(l)+(l<0) for l in ls[k]))) for k in ids];maxlen=max(map(len,rows))
words=[]; pages=[]
for row in rows:
 assert all(0<=l<8191 for l in row)
 w=sum((l+1)<<(13*i) for i,l in enumerate(row));assert tuple(((w>>(13*i))&8191)-1 for i in range(len(row)))==row
 words.append((w,len(row)*13))
for off in range(0,len(words),64):
 ww=words[off:off+64]; data=0; offset=0; ix=[0]
 for w,width in ww:
  data|=w<<offset;offset+=width;ix.append(offset)
 ix.extend([offset]*(65-len(ix)));assert len(ix)==65 and offset<65536
 packedix=sum(k<<(16*i) for i,k in enumerate(ix));pages.append((data,packedix))
 for k,(w,width) in enumerate(ww):
  aa=(packedix>>(16*k))&65535;bb=(packedix>>(16*(k+1)))&65535
  assert ((data>>aa)&((1<<(bb-aa))-1))==w and bb-aa==width
def tree(i,j):
 if j-i==1:
  a,b=pages[i];return '(0x'+format(a,'x')+', 0x'+format(b,'x')+')'
 m=(i+j)//2;return '(if page < '+str(m)+' then '+tree(i,m)+' else '+tree(m,j)+')'
bank='p1221BankCut'+str(cut)
def valid(j):
 r,n,m=bank_ref(j)
 return '(∀ j < '+str(n)+', ∃ k, ((dec'+str(j)+' ((Classical.choose '+r+') j)) : Nat).testBit k ∧ f (k/2) = (k%2 == 0))'
def prop(arg,out):
 used=sorted(set([0]+arg+([out] if out!=8 else [])));lets=''.join('  let dec'+str(j)+' := fun w : Nat => (List.range '+str(bank_ref(j)[2])+').foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0\n' for j in used)
 return '  ∀ f : Nat → Bool,\n'+lets+'  '+ ' → '.join([valid(j) for j in [0]+arg]+(['False'] if out==8 else [valid(out)]))+'\n'
prefix=[a] if a else []
s='import OMAReductions.R_'+par.replace('.','_')+'\nimport Mathlib\n\nnamespace '+ns(here)+'\n\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem '+bank+' : ∃ b : Nat → Nat,\n  b = (fun j : Nat => let page := j/64; let pair : Nat × Nat := if page < '+str(len(pages))+' then '+tree(0,len(pages))+' else (0,0); let k := j%64; let a := (pair.2 >>> (16*k)) &&& 65535; let b := (pair.2 >>> (16*(k+1))) &&& 65535; (pair.1 >>> a) &&& ((1 <<< (b-a))-1)) ∧ b 0 = 0x'+format(words[0][0],'x')+' := by\n  refine ⟨_,rfl,?_⟩\n  decide +kernel\n\ndef H1 : Prop :=\n'+prop(prefix,cut)+'\ndef H2 : Prop :=\n'+prop(prefix+[cut],b)+'\ntheorem main : H1 → H2 → '+ns(par)+'.H'+str(h)+' := by\n  intro h1 h2\n  unfold '+ns(par)+'.H'+str(h)+'\n  intro f\n  dsimp only\n  intro hr'+(' ha' if a else '')+'\n  exact h2 f hr'+(' ha' if a else '')+' (h1 f hr'+(' ha' if a else '')+')\n\nend '+ns(here)+'\n'
bb=s.encode();assert len(bb)<524288
print(json.dumps(dict(cut=cut,startLane=a,endLane=b,trimmedIndex=idx,cutID=lastid,bankRows=len(ids),maxLen=maxlen,sourceSHA=H(bb),bytes=len(bb),file='reductions/'+here+'.lean',parent=par,ancestorCuts=anc,sourceBase64=base64.b64encode(bb).decode(),bankIDsSHA=H(('\n'.join(map(str,ids))+'\n').encode()),bankMasksSHA=H(('\n'.join(str(sum(1<<q for q in row)) for row in rows)+'\n').encode()),rootBankCNFSHA='228a3150fd4384663efeb9023f64d151525e640ae19f2f8d8be94217354c4f4b',rootSourceSHA='853c034bf0f6545ce19152baf0507da729486718a61cd81bfc42d051592375f4',sourceOrigin='verified replacement archive, trimmed last-use order',noKernel=True)))