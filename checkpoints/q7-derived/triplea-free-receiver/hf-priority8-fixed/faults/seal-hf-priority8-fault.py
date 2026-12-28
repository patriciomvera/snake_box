import json,sys,hashlib,re,gzip,base64
from pathlib import Path
p=json.load(open('hf-priority8-fixed-plan.json'));key=sys.argv[1];job=sys.argv[2];log=Path(sys.argv[3]).read_text();h={};chunks={};lineage=None
for l in log.splitlines():
 m=re.search(r'Q7_A_(HASH|RECEIPT|LINEAGE|UNVERIFIED) ('+key+r')\b(.*)',l)
 if not m:continue
 kind,k,tail=m.groups();a=tail.split()
 if kind=='HASH':f,n,s=a;h[f]=(int(n),s)
 elif kind=='RECEIPT':f,i,n,b=a;chunks[f,int(i)]=(int(n),b)
 elif kind=='LINEAGE':lineage=a
sha=lambda b:hashlib.sha256(b).hexdigest()
c=p['cases'][key];fix=p['corrections'][key];assert lineage==[fix['corrected_sha256']]+[p['pins'][f]['sha256']for f in c['inputs']]
raw={}
for f,(n,s)in h.items():
 N=chunks[f,1][0];b=gzip.decompress(base64.b64decode(''.join(chunks[f,i][1]for i in range(1,N+1)),validate=True));assert len(b)==n and sha(b)==s;raw[f]=b
guard=json.loads(raw['memory-guard.json']);t=j=json.loads(raw['tests/lineage.json']);assert t['sha256']==fix['corrected_sha256'] and t['rev']==p['checker']
print('guard',guard);print('last check log',raw['check.log'].decode()[-3500:])
out={'schema':'q7-triplea-priority8-resource-fault-v1','key':key,'job':job,'source_sha256':fix['corrected_sha256'],'original_sha256':fix['original_sha256'],'ordered_lineage':lineage[1:],'hashed_raw_files':{f:{'bytes':len(b),'sha256':sha(b),'gzip_b64':base64.b64encode(gzip.compress(b,mtime=0)).decode()}for f,b in raw.items()},'guard':guard,'status':'RESOURCE OR TRANSPORT FAULT ONLY; NO ACCEPTED VERDICT OR ORIGINAL CREDIT'}
Path('hf-priority8-'+key+'-fault.json').write_text(json.dumps(out,indent=2)+'\n')
