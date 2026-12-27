from donors import *
import time
from lint_groups import lint
def stage(g):
 p=root/'build'/g;p.mkdir(exist_ok=True)
 out=p/'out';out.mkdir(exist_ok=True)
 b=routing_sources[g].encode()
 name=parent_text(g)[0]+'.H'+g[-1]
 lst={g:[name,len(b),sha(b),None,0]}
 f=out/(g+'.lean.gz')
 if not f.exists():f.write_bytes(gzip.compress(b,mtime=0))
 assert gzip.decompress(f.read_bytes())==b
 complete=True
 for h,_,_ in targets.values():
    if h[:-1]!=g:continue
    d=root/'build'/h
    if not (d/'out/manifest.json').exists():complete=False
    if (d/'done.log').exists():
        for line in (d/'done.log').read_text().splitlines(keepends=True):
            if not line.endswith('\n'):continue
            a,b,c,digest,e,r=line.split()
            row=[b,int(c),digest,None if e=='None' else int(e),int(r)]
            if a in lst:assert lst[a]==row
            lst[a]=row
            dest=out/(a+'.lean.gz')
            src=d/'out'/dest.name
            if not dest.exists():os.link(src,dest)
 (p/'done.log').write_text(''.join(' '.join(map(str,[a]+v))+'\n' for a,v in lst.items()))
 if complete:(out/'manifest.json').write_text(json.dumps(lst))
 lint(g)
if __name__=='__main__':
 for g in routing_sources:stage(g)
