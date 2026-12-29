"""Preflight only. Never invokes Lean or dispatches a workflow."""
from pathlib import Path
import hashlib,json,sys,subprocess
src=Path(__file__).resolve().parent
branch=sys.argv[1]
assert branch in ('012347','333356')
case='even4_delivery'+('4242244232223' if branch=='012347' else '4242244423233')
kit=src/('kit' if branch=='012347' else 'sidekit')
audit=src/('audit' if branch=='012347' else 'sideaudit')
def sha(x):return hashlib.sha256(x).hexdigest()
def read(x):return json.loads(x.read_bytes())
prior=src.parent/'children4/actual-52595907716'
check=src.parent/'collective/grouped/actual-52599600030'
proof=read(src/'preflight'/(case+'.json'))
assert subprocess.check_output([sys.executable,'-I','-B',str(prior/'verify.py'),proof['prior']])==(prior/(proof['prior']+'.json')).read_bytes()
parent=read(prior/(proof['prior']+'.json'))
if branch=='012347':
 b=subprocess.check_output([sys.executable,'-I','-B',str(check/'verify.py')])
 assert b==(check/'accepted.json').read_bytes() and sha(b)=='4628a297823f40a7c4331b0919e094cbd20021302eb880ef5f6a8c6c26f311b1'
 parent=json.loads(b)[proof['root']]
pin='802f9f5af5322212e4719d7f482b750c29cf6ea6'
assert (kit/'oma-main.txt').read_text().strip()==pin
assert sha((kit/'SHA256SUMS').read_bytes())=={'012347':'7a62d6c0ede3166f01026abf983b24f257d1d4b70b1762aec36713b10567d4ed','333356':'35dff0c6ea71586730c66f87bf61c8d7acaf010fe79076c512efbeba807c4d54'}[branch]
pins={f:h for h,f in (l.split()for l in (kit/'SHA256SUMS').read_text().splitlines())}
for f,h in pins.items():assert sha((kit/f).read_bytes())==h
expected=['8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488']+parent['inputs']+[parent['source']]
spec=read(kit/'cases.json')[case]
assert spec==proof['step'] and list(read(kit/'cases.json'))==[case]
previous=proof['root'];order=[]
for c in proof['ordered_reductions']:
 k=c['scope'];lp=src/'preflight'/(k+'.json')
 assert sha(lp.read_bytes())==c['lint'] and read(lp)['ok'] and read(lp)['target']==c['target']
 assert k[:-1]==previous and c['file']==spec['inputs'][len(expected)] and c['ancestors']==expected
 assert pins[c['file']]==c['source'] and (kit/c['file']).stat().st_size<=524288
 assert int(k[-1])<=len(parent['children']) if not order else int(k[-1])<=len(read(src/'preflight'/(previous+'.json'))['hypotheses'])
 print('HELD_REDUCTION',k,c['source'],'REQUIRES',previous)
 order.append(k);previous=k;expected.append(c['source'])
assert case.split('delivery')[1][:-1]==previous
assert [pins[x]for x in spec['inputs']]==expected==read(audit/'lineage.json')['ancestors']
assert pins[spec['file']]==spec['sha256'] and (kit/spec['file']).stat().st_size<=1894400
assert read(audit/'lint.json')['ok'] and read(audit/'static-merged.json')['ok']
print('HELD_STEP',case,spec['sha256'],'REQUIRES',previous)
print('PLAN_ONLY_OK',branch)

