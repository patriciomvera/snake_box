#!/usr/bin/env python3
"""Exact variable-width balanced sparse bank encoder, no SAT or new proof search.
Input JSON from extract-collective-packet.py. Output contains certificate-derived
bank data and must remain private except as an authorized Lean source proof.
This representation is the ACTUAL stock Lean-accepted C5 midpoint technique
(32dae22965ea23bfafcf96d847e27460f769e4e8), not a verified generic new theorem.
"""
import argparse, hashlib, json, pathlib

def sparse_code(mask, width=13, max_lits=32):
    bits=[]
    while mask:
        b=mask&-mask;bits.append(b.bit_length()-1);mask^=b
    assert len(bits)<=max_lits and max(bits,default=0)<(1<<width)-1
    code=sum((b+1)<<(width*j) for j,b in enumerate(bits))
    recovered=[((code>>(width*j))&((1<<width)-1))-1 for j in range(len(bits))]
    assert recovered==bits
    return code

def encode(codes,page_size=64,offset_bits=16):
    assert page_size==64 and offset_bits==16
    pages=[]
    for i in range(0,len(codes),page_size):
        cs=codes[i:i+page_size]+[0]*(page_size-len(codes[i:i+page_size]))
        n=v=off=0
        for j,c in enumerate(cs):
            off|=n<<(offset_bits*j);v|=c<<n;n+=max(1,c.bit_length())
        off|=n<<(offset_bits*page_size);assert n<(1<<offset_bits)
        for j,c in enumerate(cs):
            a=(off>>(offset_bits*j))&65535;b=(off>>(offset_bits*(j+1)))&65535
            assert (v>>a)&((1<<(b-a))-1)==c
        pages.append((v,off))
    assert pages
    def tree(a,b):
        if b-a==1:
            v,o=pages[a];return f'(0x{v:x}, 0x{o:x})'
        m=(a+b)//2
        return f'(if page < {m} then {tree(a,m)} else {tree(m,b)})'
    expr=f'''(fun j : Nat =>
      let page := j/64
      let pair : Nat × Nat := if page < {len(pages)} then {tree(0,len(pages))} else (0,0)
      let k := j%64
      let a := (pair.2 >>> (16*k)) &&& 65535
      let b := (pair.2 >>> (16*(k+1))) &&& 65535
      (pair.1 >>> a) &&& ((1 <<< (b-a))-1))'''
    return expr,len(pages)

def emit(packet):
    cut=packet['cut'];rows=packet['rows'];bank=cut+rows
    ids={x['id']:i for i,x in enumerate(bank)};assert len(ids)==len(bank)
    masks=[int(x['mask'],16) for x in bank]
    codes=[sparse_code(x) for x in masks]
    for x in rows:
        a,b,k=ids[x['a']],ids[x['b']],x['pivot'];i=ids[x['id']]
        assert a<i and b<i
        ma,mb=masks[a],masks[b];xp=1<<(2*k);xn=xp<<1
        assert ma&xp and mb&xn and ((ma^xp)|(mb^xn))==masks[i]
    needed=sorted({ids[a] for x in rows for a in (x['a'],x['b']) if ids[a]<len(cut)})
    refs=needed+list(range(len(cut),len(bank)))
    expr,np=encode(codes)
    pairs='['+',\n  '.join(f'({i}, 0x{codes[i]:x})' for i in refs)+']'
    dec='fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
    return dict(bankExpr=expr,lookupPairsExpr=pairs,decodeExpr=dec,inputCount=len(cut),bankCount=len(bank),lookupCount=len(refs),pageCount=np,refs=refs,exactRoundTrip=True,packetRows=len(rows),exprBytes=len(expr.encode()))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('packet',type=pathlib.Path);p.add_argument('output',type=pathlib.Path);p.add_argument('--packet-sha',required=True)
    args=p.parse_args();raw=args.packet.read_bytes();assert hashlib.sha256(raw).hexdigest()==args.packet_sha and not args.output.exists()
    out=emit(json.loads(raw));args.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('bankExpr','lookupPairsExpr','decodeExpr','refs')}))
