from pathlib import Path
import hashlib,json,subprocess as sp,concurrent.futures
pin='8f43c56bfc228130222492b5849f251146aee947'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin+'/checkpoints/q7-derived/even42422/original-route/wide802f/sidekit/'
def sha(b):return hashlib.sha256(b).hexdigest()
def fetch(f,h):
 b=sp.check_output(['curl','-q','-fsSL','--retry','2','--max-time','90',url+f]);assert sha(b)==h,f
 return b
raw=fetch('SHA256SUMS','35dff0c6ea71586730c66f87bf61c8d7acaf010fe79076c512efbeba807c4d54')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
with concurrent.futures.ThreadPoolExecutor(5) as pool:files=dict(zip(pins,pool.map(lambda f:fetch(f,pins[f]),pins)))
assert files['oma-main.txt'].decode().strip()=='802f9f5af5322212e4719d7f482b750c29cf6ea6'
cases=json.loads(files['cases.json'])
key='even4_delivery4242244423233'
assert list(cases)==[key]
c=cases[key]
assert c['file']=='proofs/'+c['target']+'.lean' and pins[c['file']]==c['sha256'] and c['subgoals']==0 and len(files[c['file']])<=1894400
assert set(pins)==set(c['inputs']+[c['file'],'cases.json','oma-main.txt','oma-objects.txt'])
h=[pins[x]for x in c['inputs']]
assert len(h)==16 and h[0]=='8b103844a382f6772ca00c6641d5fcb34b4e6c69367e306e4c6fe6d6c5425488'
print('Q7_LINEAGE',key,c['sha256'],*h)
print('Q7_PLAN',key)
print('PLAN_ONLY_OK',key)

