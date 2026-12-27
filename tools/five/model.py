from pathlib import Path
import json,sys
n=sys.argv[1];p=json.load(open('plans.json'))[n];root=p['root'];possible=p['keep']
s=Path('../bridge/slim5.py').read_text()
s=s[:s.index('root=')]+s[s.index('C=[]'):]
s=s[:s.index('possible=')]+s[s.index('add(*[281'):]
s=s[:s.index('for x,y in it.combinations([x')]+'''for x in range(64):
 if x not in root+possible:add(-1-x,-65-x)
'''+s[s.index('for x,y in it.combinations([x'):]
s=s[:s.index("print('p cnf'")]
if root[1]==40:
 s=s[:s.index('for x,y in it.combinations(R')]+'''for k in [2,3]:
 for xs in it.combinations(R,k):
  if sum(max(1,mul(x)-1) for x in xs)<3:continue
  if k==3 and any(mul(x)>2 for x in xs):continue
  for us in it.product(*map(reg,xs)):add(*sum(us,[]))
'''
exec(s)
exec(Path('../bridge/count5.py').read_text().split('\n',1)[1])
