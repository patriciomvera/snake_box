import argparse,pathlib,hashlib,json,subprocess,re,time
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--fixture',type=pathlib.Path,required=True);a=p.parse_args()
v=subprocess.run([a.lean,'--version'],capture_output=True,text=True,check=True,timeout=10).stdout.strip()
assert '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v,v
r={}
for n in ('positive.lean','negative.lean'):
 f=a.fixture/n;start=time.monotonic();z=subprocess.run([a.lean,str(f)],capture_output=True,text=True,timeout=120);log=z.stdout+z.stderr
 assert (z.returncode==0)==(n=='positive.lean'),(n,log[:5000])
 if n=='negative.lean':assert 'error:' in log and re.search(r'(false|decide|not true)',log,re.I),log
 else:assert 'error:' not in log and 'sorry' not in log.lower(),log
 r[n]={'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'exit':z.returncode,'wall_s':round(time.monotonic()-start,3),'diagnostic':log[:3000]}
print(json.dumps({'status':'ACTUAL_CORE_ROUTER_QA_PASS_NO_OFFICIAL_CREDIT','lean_version':v,'cases':r},indent=2))
