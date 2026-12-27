"""Check private ZIP integrity and traverse import closures without extracting files."""
from pathlib import Path
from zipfile import ZipFile
import json,hashlib,sys,re
base=Path(sys.argv[1])
pins=Path(__file__).with_name('packages.sha256')
def digest(s):
    with s:return hashlib.file_digest(s,'sha256').hexdigest()
for line in pins.read_text().splitlines():
    want,name=line.split()
    path=base/name
    if digest(path.open('rb'))!=want:raise ValueError(name)
    with ZipFile(path) as z:
        manifest=z.read('SHA256SUMS').decode().splitlines()
        listed={'SHA256SUMS'}
        for row in manifest:
            h,n=row.split('  ',1)
            n=n.removeprefix('./')
            if n in listed or digest(z.open(n))!=h:raise ValueError(n)
            listed.add(n)
        if len(listed)!=len(z.namelist()) or listed!=set(z.namelist()):raise ValueError(name)
        print(name,'verified',len(manifest),flush=True)

def walk(graph,files,roots,allow=()):
    seen=set()
    missing=set()
    def visit(m):
        if m in seen or m.split('.')[0] in {'Mathlib','Init','Std','Lean'}:return
        if m not in graph:
            missing.add(m)
            return
        seen.add(m)
        for dep in graph[m]:visit(dep)
    for m in roots:visit(m)
    if missing!=set(allow):raise ValueError(missing)
    print('modules',len(seen),'source bytes',sum(files[m] for m in seen),'missing',sorted(missing))
    return seen

def sizes(z,prefix):
    return {Path(i.filename).stem:i.file_size for i in z.infolist() if i.filename.startswith(prefix) and i.filename.endswith('.lean')}
with ZipFile(base/'Q7-upper-sources.zip') as z:
    g=json.loads(z.read('upper/graph.json'))
    sizesU=sizes(z,'upper/src/')
    public=z.read('upper/exports.txt').decode().splitlines()
    def imports(m):
        return re.findall(r'(?m)^import (Batch\w+)$',z.read('upper/face/'+m+'.lean').decode())
    for label,roots in [('C5',imports('ApiFive')),('C6',['ApiSix']),('C7',imports('ApiSeven')),('Upper',public)]:
        print(label,end=' ')
        result=walk(g,sizesU,roots)
    if set(g)!=result or set(g)!=set(sizesU):raise ValueError('upper')
with ZipFile(base/'Q7-lower-sources.zip') as z,ZipFile(base/'Q7-lower-C3-supplement.zip') as a:
    g=json.loads(a.read('merged-graph.json'))
    sizesL=sizes(z,'lower/src/')
    extra=sizes(a,'src/')
    if set(sizesL)&set(extra):raise ValueError('overlap')
    sizesL.update(extra)
    for label,roots,gaps in [('C3',['ThreeClosed'],[]),('C4',['ApiFour'],[]),('Lower',['ApiThree','ApiFour'],['Q7TwoCrossingsFinal'])]:
        print(label,end=' ')
        result=walk(g,sizesL,roots,gaps)
    if set(g)!=result or set(g)!=set(sizesL):raise ValueError('lower')
