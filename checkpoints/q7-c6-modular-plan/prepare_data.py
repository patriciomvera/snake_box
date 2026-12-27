"""Repack the existing exact R7/R21 resolution DAG for an *approved modular* verifier.
No solver, new path generation, axiom, or checker modification. The archived
root/link/resolve lemmas are unmodified. Default --plan only writes hashes/metrics.
--emit writes private deterministic gzip proof-part files for review; do not
publish them without authorization. The legacy archived checker consumes a raw
part after decompression; using it in OMA requires explicit maintainer approval.
"""
from pathlib import Path
from array import array
from graph_io import G,sha
from collections import defaultdict
import json, hashlib, gzip, argparse
BLOCK=40000
MAX_INLINE_WEIGHT=128
def pack(group,out,emit=False):
    g=G(group); vis=(Path(group+'-compact')/'visible').read_bytes()
    assert len(vis)==g.n
    out.mkdir(parents=True,exist_ok=True)
    A,B,K=g.A,g.B,g.K
    last=array('I',[0])*g.n; count=array('I',[0])*g.n
    for i in range(g.base,g.goal+1):
        if vis[i]:
            for v in (A[i],B[i]):
                assert 0<v<i and vis[v]
                last[v]=i; count[v]+=1
    # Block numbers based on every *visible* derived row (not raw node index).
    blocks=array('I',[0])*g.n
    n=0
    for i in range(g.base,g.goal+1):
        if vis[i]:blocks[i]=1+n//BLOCK; n+=1
    live=g.roots.copy(); weights={}; persisted=set(g.roots); parts=[]
    current=0; output=None; digest=None; lines=rows=bytes_=persist_num=0; root_imports=set()
    greatest_live=len(live); max_part_inline=0; total_persist=0
    rootbytes=(Path(group+'-compact')/'reconstructed_root_ids.txt').read_bytes()
    rootsha=hashlib.sha256(rootbytes).hexdigest()
    if emit:(out/'root_ids').write_bytes(rootbytes)
    def line(s):
        nonlocal lines,bytes_
        b=s.encode('ascii');digest.update(b);lines+=1;bytes_+=len(b)
        if output:output.write(b)
    def finish():
        if not current:return
        if output:output.close()
        z={'part':current,'rows':rows,'lines':lines,'raw_bytes':bytes_,
           'raw_sha256':digest.hexdigest(),'persisted':persist_num,
           'prior_refs':len(root_imports),'max_inline_weight':max_part_inline}
        if emit:z['gzip_sha256']=sha(out/('part-%05d.gz'%current))
        parts.append(z)
    defined=set(); prev_idx=0
    for i in range(g.base,g.goal+1):
        if not vis[i]:continue
        block=blocks[i]
        if block!=current:
            finish();current=block;defined=set();root_imports=set()
            digest=hashlib.sha256();lines=rows=bytes_=persist_num=max_part_inline=0
            output=gzip.GzipFile(filename='',fileobj=(out/('part-%05d.gz'%block)).open('wb'),mode='wb',mtime=0,compresslevel=3) if emit else None
        a,b,p=A[i],B[i],K[i];u,v=live[a],live[b]
        pos=1<<(2*p);neg=pos<<1;assert u&pos and v&neg
        m=(u^pos)|(v^neg)
        # Ensure every earlier-parent reference points to a checked theorem.
        for x,mx in ((a,u),(b,v)):
            if x not in defined:
                assert x in persisted
                line(f'{x} {mx}\n');defined.add(x);root_imports.add(x)
        w=1+(0 if a in persisted else weights[a])+(0 if b in persisted else weights[b])
        persist=(i==g.goal or count[i]>1 or (last[i] and blocks[last[i]]!=block) or w>=MAX_INLINE_WEIGHT)
        line(f'{i} {m} {a} {b} {p} {int(persist)}\n')
        defined.add(i);rows+=1
        if persist: persisted.add(i);persist_num+=1;total_persist+=1
        else:weights[i]=w;max_part_inline=max(max_part_inline,w)
        if last[a]==i:del live[a];weights.pop(a,None)
        if last[b]==i:del live[b];weights.pop(b,None)
        live[i]=m;greatest_live=max(greatest_live,len(live))
        prev_idx=i
    finish()
    assert prev_idx==g.goal and live[g.goal]==0 and g.goal in persisted
    manifest={'group':group,'archived_goal':g.goal,'root_count':len(g.roots),'roots_sha256':rootsha,
              'rows':n,'blocks':len(parts),'persistent_theorems':total_persist,
              'raw_bytes':sum(z['raw_bytes'] for z in parts),'max_live':greatest_live,
              'block_size':BLOCK,'parts':parts}
    (out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({k:v for k,v in manifest.items() if k!='parts'}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('group',choices=['R7','R21']);p.add_argument('out',type=Path);p.add_argument('--emit',action='store_true');a=p.parse_args()
    pack(a.group,a.out,a.emit)
