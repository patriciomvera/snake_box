import time,sys,resource,json,subprocess
start=time.monotonic()
with open(sys.argv[1]+'.log','w') as f:
 p=subprocess.run(sys.argv[2:],stdout=f,stderr=subprocess.STDOUT)
stats=dict(exit=p.returncode,seconds=round(time.monotonic()-start,3),peakKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
print(stats)
open(sys.argv[1]+'.json','w').write(json.dumps(stats)+'\n')
sys.exit(p.returncode)
