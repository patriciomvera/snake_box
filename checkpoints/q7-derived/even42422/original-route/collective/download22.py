from pathlib import Path
import json,subprocess,concurrent.futures,hashlib
r=json.load(open('batch012347/sibling.json'))['rows']
d=Path("collective/whole22")
d.mkdir(exist_ok=True)
url='https://raw.githubusercontent.com/patriciomvera/snake_box/02bcdef00d61fcde47eacc453a22e82936f52fe9/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244232/kit/'
def fetch(k):
 p=d/(k+'.lean')
 b=p.read_bytes() if p.exists() else subprocess.check_output(['curl','-q','-fsSL','--retry','2','--max-time','60',url+r[k]['file']])
 assert hashlib.sha256(b).hexdigest()==r[k]['source']
 if not p.exists():p.write_bytes(b)
 return len(b)
print(sum(concurrent.futures.ThreadPoolExecutor(6).map(fetch,[k for k in r if k.startswith('42422442322')])))
