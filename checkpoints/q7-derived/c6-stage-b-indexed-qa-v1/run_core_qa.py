#!/usr/bin/env python3
"""Verify only previously generated expression-regression files using pinned Lean core."""
import argparse,hashlib,json,pathlib,re,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--regression',type=pathlib.Path,required=True);a=p.parse_args()
v=subprocess.run([a.lean,'--version'],capture_output=True,text=True,check=True,timeout=10).stdout.strip()
assert re.search(r'\bversion 4\.33\.1\b',v),v
rows={}
for file in ['positive.lean','negative_external.lean','negative_final.lean']:
 start=time.monotonic();source=a.regression/file
 r=subprocess.run([a.lean,str(source)],capture_output=True,text=True,timeout=120)
 log=r.stdout+r.stderr
 assert (r.returncode==0)==(file=='positive.lean'),(file,log[:3000])
 if file=='negative_external.lean':assert re.search(r'(application type mismatch|type mismatch)',log,re.I),log
 if file=='negative_final.lean':assert re.search(r'(rfl|not definitionally equal|type mismatch)',log,re.I) and 'error:' in log,log
 if file=='positive.lean': assert 'error:' not in log,log
 rows[file]={'sourceSHA256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit':r.returncode,'wall_s':round(time.monotonic()-start,3),'stdout_stderr_sha256':hashlib.sha256(log.encode()).hexdigest(),'diagnostic':log[:3000]}
print(json.dumps({'status':'ACTUAL_CORE_ONLY_QA_PASS_NO_OFFICIAL_PROOF_CREDIT','lean_version':v,'cases':rows},indent=2))
