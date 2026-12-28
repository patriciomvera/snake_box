#!/usr/bin/env python3
"""Deterministic exact archived RUP -> binary DAG -> genuine collective packet.
No SAT, no search, no Lean execution. Output contains proof data; keep private
until incorporated into an authorized source-only certificate. Every input and
resolution is audited. First pass selects exact dependencies; a second pass is
needed only if a frontier mask was an intermediate (not final LRAT addition).
"""
import argparse, gzip, hashlib, json, pathlib
from array import array
from collections import Counter

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()

def mask(ls):
    return sum(1<<(2*abs(x)+(x<0)) for x in set(ls))

def read_cnf(p):
    roots=[];n=m=None;pending=[]
    with p.open() as f:
        for row in f:
            row=row.strip()
            if not row or row.startswith('c'):continue
            if row.startswith('p '):
                assert n is None and not pending
                tag,kind,n,m=row.split();assert kind=='cnf';n,m=int(n),int(m);continue
            assert n is not None
            for a in map(int,row.split()):
                if a:
                    assert 0<abs(a)<=n;pending.append(a)
                else:
                    roots.append(mask(pending));pending=[]
    assert not pending and len(roots)==m and 0<n<65536
    return n,roots

def expand(n,roots,lrat,wanted=None):
    even=((1<<(2*n+2))-1)//3
    def neg(v):return ((v&even)<<1)|((v&~even)>>1)
    orig=dict(enumerate(roots,1));rep={k:(k-1,x) for k,x in orig.items()}
    aa=array('I',[0])*len(roots);bb=array('I',[0])*len(roots);pv=array('H',[0])*len(roots)
    known=dict(enumerate(roots)) if wanted is None else {i:roots[i] for i in wanted if i<len(roots)}
    final=None;learned=units=deletions=last=0
    opener=gzip.open if lrat.suffix=='.gz' else open
    with opener(lrat,'rb') as f:
        for row in f:
            a=row.split();i=int(a[0]);assert i>=last;last=i
            if a[1]==b'd':
                for x in map(int,a[2:-1]):del orig[x];del rep[x];deletions+=1
                continue
            j=a.index(b'0');goal=mask(map(int,a[1:j]));assert i not in orig and not goal&neg(goal)
            used=[];u=goal
            for rid in map(int,a[j+1:-1]):
                assert rid>0
                v=orig[rid]&~u
                if not v:break
                assert v.bit_count()==1
                used.append((rid,v));u|=neg(v);units+=1
            else:raise RuntimeError('RUP missing conflict')
            node,c=rep[rid]
            for rid,v in reversed(used):
                nv=neg(v)
                if not c&nv:continue
                na,ma=rep[rid]
                if not ma&v:node,c=na,ma;continue
                assert (ma&neg(c))|(c&neg(ma))==v|nv
                k=(v.bit_length()-1)//2
                if v&even:aa.append(na);bb.append(node)
                else:aa.append(node);bb.append(na)
                pv.append(k);node=len(aa)-1;c=(ma^v)|(c^nv)
                if wanted is not None and node in wanted:known[node]=c
            assert not c&~goal
            orig[i]=goal;rep[i]=(node,c);learned+=1
            if wanted is None:known[node]=c
            if not goal:assert c==0;final=node
    assert final is not None
    return aa,bb,pv,known,final,dict(learned=learned,units=units,deletions=deletions,binary=len(aa)-len(roots))

def graph_sha(aa,bb,pv):
    h=hashlib.sha256()
    for a in (aa,bb,pv):h.update(a.tobytes())
    return h.hexdigest()

def collect(args):
    assert sha(args.cnf)==args.cnf_sha and sha(args.lrat)==args.lrat_sha
    n,roots=read_cnf(args.cnf)
    aa,bb,pv,known,end,stats=expand(n,roots,args.lrat)
    gsha=graph_sha(aa,bb,pv)
    seen=bytearray(len(aa));seen[end]=1;stack=[end]
    while stack:
        i=stack.pop()
        if i<len(roots):continue
        for j in (aa[i],bb[i]):
            if not seen[j]:seen[j]=1;stack.append(j)
    act=[i for i in range(len(roots),len(aa)) if seen[i]]
    stats.update(live=len(act),usedRoots=sum(seen[:len(roots)]))
    if args.mode=='tail':
        rows=act[-args.rows:];tail=set(rows)
        cuts=sorted({p for i in rows for p in (aa[i],bb[i]) if p not in tail})
    else:
        mid=len(act)//2;rows=act[mid:mid+args.rows];boundary=rows[0]
        cuts=sorted({p for i in act[mid:] for p in (aa[i],bb[i]) if len(roots)<=p<boundary} |
                    {p for i in rows for p in (aa[i],bb[i]) if p<len(roots)})
    assert rows
    missing=[i for i in cuts if i not in known]
    if missing:
        # Release first arrays and rediscover exact graph, with only selected masks retained.
        wanted=set(cuts+rows);del aa,bb,pv,known
        aa,bb,pv,known,end2,stats2=expand(n,roots,args.lrat,wanted)
        assert end2==end and graph_sha(aa,bb,pv)==gsha
        assert set(cuts)<=set(known)
    even=((1<<(2*n+2))-1)//3
    def neg(v):return ((v&even)<<1)|((v&~even)>>1)
    out=[]
    for i in rows:
        a,b,k=aa[i],bb[i],pv[i]
        ma,mb=known[a],known[b];x=1<<(2*k);y=x<<1
        assert ma&x and mb&y and (ma&neg(mb))|(mb&neg(ma))==x|y
        v=(ma^x)|(mb^y);assert i not in known or known[i]==v;known[i]=v
        out.append(dict(id=i,a=a,b=b,pivot=k,mask=hex(v)))
    if args.mode=='tail':assert rows[-1]==end and known[end]==0
    packet=dict(inputCNFSHA=args.cnf_sha,inputLRATSHA=args.lrat_sha,mode=args.mode,rootCount=len(roots),graphSHA=gsha,
       cut=[dict(id=i,mask=hex(known[i]),root=i<len(roots)) for i in cuts],rows=out,final=end,stats=stats)
    assert not args.output.exists()
    args.output.write_text(json.dumps(packet,separators=(',',':'))+'\n')
    print(json.dumps(dict(exact=True,sourceOnly=True,outputSHA=sha(args.output),cutCount=len(cuts),physicalRootInputs=sum(i<len(roots) for i in cuts),packetRows=len(rows),missingMasksRecovered=len(missing),stats=stats)))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--cnf',type=pathlib.Path,required=True);p.add_argument('--lrat',type=pathlib.Path,required=True)
    p.add_argument('--cnf-sha',required=True);p.add_argument('--lrat-sha',required=True)
    p.add_argument('--mode',choices=['tail','midpoint'],required=True);p.add_argument('--rows',type=int,required=True)
    p.add_argument('--output',type=pathlib.Path,required=True)
    a=p.parse_args();assert 0<a.rows<=100000
    collect(a)
