from pathlib import Path as P
import re,json,ast
stats=json.loads(P('distribution.json').read_text())['3']
donors=set()
for i in range(1,5):
 root=P('../../q7-terminal')
 c=json.loads((root/'cases.json').read_bytes())[f'c3_block3_{i}']
 s=(root/c['file']).read_text()
 d=stats[i-1]
 pool={ast.literal_eval(v)[0] for v in re.findall(r'theorem donorAt\d+ : goodPair (.*?) = true :=',s)}
 assert sorted(pool)==sorted(d['donors'])
 assert donors.isdisjoint(pool)
 donors.update(pool)
 a,b=map(int,re.search(r'def pass \(e : Row\) := FastBand.band (\d+) (\d+)',s).groups())
 assert list(range(a,b+1))==d['ranks']
 images={v[0]:v[1] for l in re.findall('^def images[0-9]+ .* := (.*)$',s,re.M) for v in ast.literal_eval(l)}
 assert set(images.values())<=pool
 assert set(images).isdisjoint(pool)
 m=[v for l in re.findall('^def e[0-9]+ : Row := .*?,(\\[.*\\])\\)$',s,re.M) for v in ast.literal_eval(l)]
 assert set(m)==pool|set(images)
 assert sorted(int(v) for v in re.findall(r'theorem coverAt\d+ : pass \(e(\d+)\)',s))==list(range(348))
 print(i,a,b,len(pool),len(images),len(m),len(s.encode()))
assert len(donors)==805
