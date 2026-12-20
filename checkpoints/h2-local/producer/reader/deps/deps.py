"""Trace Linux Lean 4.33.1 imports using the compacted ModuleData.imports fields.

Only for pinned local inputs. Reads metadata, no Lean call or theorem check.
LEAN_PATH order matches nativeNext/drive.py, private import mode. Inputs
provided by Higher-base.zip are matched and left out of extra.sha256.
"""
import argparse,hashlib,mmap,struct
from contextlib import ExitStack
from pathlib import Path
from zipfile import ZipFile

here=Path(__file__).resolve().parent
roots=['lts-counts/units/highmod/join56','lts-counts/units/highmod/pin','lts-counts/units/diag','lts-counts/verified','shared-counts/diagnostic','lts-counts/local-base/bobjs','shared-counts/private-defs','continue-863/pair-restore/objects']
lean_rev='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
base_digest='5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1'

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def imports(p,raw=None):
    # ModuleData: 5 object fields, first is imports. The bool isModule is
    # stored after them. In private mode read imports from last part,
    # resolving pointers against earlier parts too. No object is executed.
    with ExitStack() as stack:
        regions=[]; files=[]
        def load(f):
            if raw is not None:
                if f!=p:raise ValueError(f'unexpected sidecar for Higher-base member {p}')
                b=raw
            else:
                fp=stack.enter_context(f.open('rb'))
                b=stack.enter_context(mmap.mmap(fp.fileno(),0,access=mmap.ACCESS_READ))
            if b[:13]!=b'olean\x02\x014.33.1' or b[40:80]!=lean_rev.encode():
                raise ValueError((f,b[:13],b[40:80]))
            base,root=struct.unpack_from('<QQ',b,80)
            regions.append((base,b));files.append(f)
            return root
        def rd(addr,n=8):
            for base,b in regions:
                i=addr-base
                if 0<=i and i+n<=len(b):return b[i:i+n]
            raise ValueError((p,hex(addr)))
        def word(a):return int.from_bytes(rd(a),'little')
        def tag(a):return word(a)>>56
        def name(a):
            pieces=[]
            while a!=1:
                if tag(a)!=1 or len(pieces)>128:raise ValueError((p,hex(a),'name'))
                s=word(a+16)
                if tag(s)!=249:raise ValueError((p,hex(s),'string'))
                pieces.append(rd(s+32,word(s+8)-1).decode())
                a=word(a+8)
            return '.'.join(reversed(pieces))
        root=load(p)
        if word(root+48):
            load(p.with_suffix('.olean.server'))
            root=load(p.with_suffix('.olean.private'))
        if word(root)!=0x0005003800000000:raise ValueError((p,hex(root),'ModuleData'))
        ar=word(root+8)
        if tag(ar)!=246 or word(ar+8)>20000:raise ValueError((p,'imports'))
        imps=list(dict.fromkeys(name(word(word(ar+24+8*i)+8)) for i in range(word(ar+8))))
        if raw is None and p.with_suffix('.ir.sig').exists():
            files.extend((p.with_suffix('.ir.sig'),p.with_suffix('.ir')))
        return imps,files

def collect(top,basezip,sysroot,only=False):
    if sha(basezip)!=base_digest:raise ValueError(f'{basezip} hash mismatch')
    with ZipFile(basezip) as z:
        base={Path(n).stem:h for h,n in map(str.split,z.read('BASE.sha256').decode().splitlines())
              if n.startswith('objects/') and n.endswith('.olean')}
    graph={}; provided={}; extra={};used=set(); allbytes=0
    keep={n for h,n in map(str.split,(here/'extra.sha256').read_text().splitlines())} if only else None
    def visit(m):
        nonlocal allbytes
        if m in graph:return
        rel=m.replace('.','/')+'.olean'
        if m in base:
            p=Path('objects')/rel
            with ZipFile(basezip) as z:
                raw=z.read(str(p))
            if hashlib.sha256(raw).hexdigest()!=base[m]:raise ValueError(f'{m} bank hash')
            if not only:
                for r in roots:
                    original=top/r/rel
                    if original.is_file() and sha(original)!=base[m]:
                        raise ValueError(f'shadowed {original} has different contents')
            children,files=imports(p,raw)
            provided[m]=base[m]
        else:
            for r in roots:
                p=top/r/rel
                if only and r+'/'+rel not in keep:continue
                if p.is_file():break
            else:
                if (sysroot/'lib/lean'/rel).is_file():return
                raise FileNotFoundError(m)
            children,files=imports(p)
            used.add(r)
            for f in files:
                extra[str(f.relative_to(top))]=sha(f)
                allbytes+=f.stat().st_size
        graph[m]=children
        for v in children:visit(v)
    visit('CheckedJoins')
    print('transitive modules incl. CheckedJoins',len(graph),'bank matches',len(provided),
          'extra files',len(extra),'extra bytes',allbytes)
    for r in roots:
        if r in used:
            paths=[top/f for f in extra if f.startswith(r+'/')]
            print(r,len(paths),sum(f.stat().st_size for f in paths))
    text=lambda d:''.join(h+'  '+n+'\n' for n,h in sorted(d.items()))
    return {'extra.sha256':text(extra),'provided.sha256':text({'objects/'+m+'.olean':h for m,h in provided.items()}),
            'roots.txt':''.join(r+'\n' for r in roots if r in used),
            'closure.tsv':''.join(m+'\t'+' '.join(v)+'\n' for m,v in sorted(graph.items())),
            'UPSTREAM.lock':(top/'lts-counts/UPSTREAM.lock').read_text(),
            'toolchain.txt':f'lean 4.33.1 {lean_rev} linux x86_64\n'+sha(sysroot/'bin/lean')+'  bin/lean\n'+base_digest+'  higher/Higher-base.zip\n'}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--top',type=Path,default=Path('/workspace/integration-4e7'))
    ap.add_argument('--base',type=Path,default=Path('/workspace/higher/Higher-base.zip'))
    ap.add_argument('--sysroot',type=Path,default=Path('/workspace/lean-4.33.1-linux'))
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--only-listed',action='store_true',help='Ignore other local .olean files when locating modules.')
    a=ap.parse_args()
    for f,t in collect(a.top,a.base,a.sysroot,a.only_listed).items():
        if a.write:
            with (here/f).open('x') as out:out.write(t)
        elif (here/f).read_text()!=t:raise ValueError(f+' changed')
    print('Recorded' if a.write else 'Verified','CheckedJoins dependency inventory')
if __name__=='__main__':main()
