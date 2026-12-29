#!/usr/bin/env python3
"""Exact public accepted H2 reduction root-bank audit. No solver invoked.
Input is either immutable public Lean source at the two pinned SHA256s.
Output only JSON audit metadata. Canonical DIMACS remains in memory.
The canonical bytes are NEW; archived literal text order is not recovered.
"""
import pathlib,sys,hashlib,io,contextlib,json
assert len(sys.argv)==2
payload=pathlib.Path(sys.argv[1]).read_bytes()
h=hashlib.sha256(payload).hexdigest()
expected={
"853c034bf0f6545ce19152baf0507da729486718a61cd81bfc42d051592375f4":("878cbd13cdf2aa063bed0c581ceb0ba4d20ffe419ac264b5369d21c7b82499b6","228a3150fd4384663efeb9023f64d151525e640ae19f2f8d8be94217354c4f4b",5962),
"bded506d36d7440c66c6f6a4edfc4189007a5041ca307427bb990575085dc563":("96bd39f8c442550b51c5b1ca938ff59d75e9c3b50b7585d9fd51a2f5cc6c646e","6d0eded5a3534869c737c6a515a6c82a55d653da4cdf9dd8c8d6083f449aacab",5323)}
assert h in expected
src=payload.decode("utf-8")
def audited_decoder(code):
 old=sys.argv
 try:
  sys.argv=["decoder",src]
  out=io.StringIO()
  with contextlib.redirect_stdout(out): exec(code,{})
  return json.loads(out.getvalue())
 finally:
  sys.argv=old
A="import sys,re,hashlib,json\nsrc=sys.argv[1]\nN=int(re.search(r'∀ j < (\\d+)',src).group(1))\nexpr=src.split('let pair : Nat × Nat := ',1)[1].split('\\n      let k',1)[0]\ntok=re.findall(r'0x[0-9a-f]+|\\d+|if|page|then|else|[(),<]',expr)\np=0\ndef expect(x):\n global p\n assert tok[p]==x,(p,tok[p],x)\n p+=1\ndef parse():\n global p\n t=tok[p];p+=1\n if t=='if':\n  expect('page');expect('<');n=int(tok[p]);p+=1;expect('then');a=parse();expect('else');b=parse();return ('if',n,a,b)\n assert t=='(',t\n if tok[p]=='if':\n  a=parse();expect(')');return a\n a=int(tok[p],0);p+=1;expect(',');b=int(tok[p],0);p+=1;expect(')');return (a,b)\ntree=parse()\nassert p==len(tok)\ndef at(t,i):\n while len(t)==4:t=t[2] if i<t[1] else t[3]\n return t\nmaskrows=[];literalrows=[];pages=(N+63)//64\nassert at(tree,pages)==(0,0)\nfor j in range(N):\n w,offs=at(tree,j//64);k=j%64;a=(offs>>(16*k))&65535;b=(offs>>(16*(k+1)))&65535\n assert b>a and b-a<=416\n v=(w>>a)&((1<<(b-a))-1);codes=[(v>>(13*i))&8191 for i in range((b-a+12)//13)]\n assert all(2<=c-1<=5461 for c in codes)\n bits=[c-1 for c in codes]\n assert len(set(bits))==len(bits)\n lits=[(-1 if x%2 else 1)*(x//2) for x in bits]\n assert all(x!=0 and abs(x)<=2730 for x in lits)\n mask=sum(1<<x for x in bits)\n assert sum(1<<(2*abs(l)+(l<0)) for l in lits)==mask\n literalrows.append(lits);maskrows.append(mask)\n assert ((sum(c<<(13*i) for i,c in enumerate(codes))))==v\ndef sha(s):return hashlib.sha256(s).hexdigest()\ndef cnf(rows):return ('p cnf 2730 %d\\n'%N+'\\n'.join(' '.join(map(str,l))+' 0' for l in rows)+'\\n').encode()\ntargets=[sha(cnf(literalrows)),sha(cnf([sorted(x,key=lambda l:(abs(l),l<0)) for x in literalrows]))]\nprint(json.dumps(dict(N=N,pages=pages,sourceSHA=sha(src.encode()),literalCount=sum(map(len,literalrows)),maxVar=max(abs(l) for x in literalrows for l in x),duplicates=len(maskrows)-len(set(maskrows)),orderMaskSHA=sha(('\\n'.join(map(str,maskrows))+'\\n').encode()),cnfSHA=targets[0],canonicalSortedSHA=targets[1],cnfBytes=len(cnf(literalrows)),firstLits=literalrows[0],lastLength=len(literalrows[-1]))))\n"
B="import sys,re,hashlib,json\nsrc=sys.argv[1]\njmax=int(re.search(r'∀ j < (\\d+)',src).group(1))\nbanks=[(int(a,16),int(b,16)) for a,b in re.findall(r'\\((0x[0-9a-f]+), (0x[0-9a-f]+)\\)',src.split('let k := j%64',1)[0])]\nassert len(banks)==(jmax+63)//64\nout=[];cl=[]\nfor j in range(jmax):\n p,q=banks[j//64];i=j%64\n offsets=[(q>>(16*k))%65536 for k in range(65)]\n assert offsets==sorted(offsets)\n a,b=offsets[i:i+2];word=(p>>a)%2**(b-a)\n m=0\n for k in range(32):\n  t=(word>>(13*k))%8192\n  if t:m|=1<<(t-1)\n out.append(m)\n lits=[(-1 if k%2 else 1)*(k//2) for k in range(2,m.bit_length()) if m>>k&1]\n cl.append(' '.join(map(str,lits))+' 0')\ns=('p cnf 2730 %d\\n'%jmax+'\\n'.join(cl)+'\\n').encode()\nprint(json.dumps({'masksSHA':hashlib.sha256(('\\n'.join(map(str,out))+'\\n').encode()).hexdigest(),'cnfSHA':hashlib.sha256(s).hexdigest(),'cnfBytes':len(s),'count':len(out)}))"
x=audited_decoder(A)
y=audited_decoder(B)
assert (x["orderMaskSHA"],x["cnfSHA"],x["N"])==expected[h]
assert (y["masksSHA"],y["cnfSHA"],y["count"])==expected[h]
x.pop("firstLits")
print(json.dumps({"sourceSHA":h,"ASTAudit":x,"independentAudit":y,"archivalBytesRecovered":False,"solverRun":False},indent=2))
