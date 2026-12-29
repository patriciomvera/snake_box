import json,sys,pathlib,hashlib
p=pathlib.Path(sys.argv[1]);C=json.loads((p/'ALL-CASES.json').read_bytes());rootk=next(iter(C)); root=C.pop(rootk)
assert len(C)==40 and rootk in ('r7_p032_shared_depth4','r7_p048_shared_depth4')
assert root['sha256'] in ('11bb5fcab5cc2fcd4a9b999809b1619baad81fc473268a6d6835799302dbf8c5','f63ee7cc0fd6dd803459e9cbc88aa68bdc323bf588764258d85ee0ab8e414fde')
# Root is external actual, never an execution key. Every other exact ancestor must precede its consumer.
seen=set()
for k,c in C.items():
 assert rootk in c['requires'] and set(c['requires'])-{rootk}<=seen
 c['requires']=[x for x in c['requires'] if x!=rootk]
 seen.add(k)
(p/'ROOT-CASE.json').write_text(json.dumps({rootk:root},indent=2)+'\n')
(p/'cases.json').write_text(json.dumps(C,indent=2)+'\n')
print('R7_HOT_SCOPE40_SOURCE_ONLY',rootk,*C,flush=True)
