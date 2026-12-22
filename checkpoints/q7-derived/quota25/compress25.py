"""Serialize stabilizer indices. The checker validates the decoded indices directly."""
from pathlib import Path
import ast
import collections
import re
import sys

def encode(values):
    buf=bytes(reversed(values))
    byprefix=collections.defaultdict(list)
    codes=[]
    def lit(start,end):
        while start<end:
            j=min(end,start+256)
            codes.append((j-start-1+(int.from_bytes(buf[start:j],'big')<<9),9+8*(j-start)))
            start=j
    i=last=0
    while i<len(buf):
        length=offset=0
        for j in reversed(byprefix[buf[i:i+4]][-48:]):
            if i-j>65535:break
            n=min(i-j,256,len(buf)-i)
            if n<=length:continue
            m=0
            while m<n and buf[i+m]==buf[j+m]:m+=1
            if m>length:length,offset=m,i-j-m
        if length>=5:
            lit(last,i)
            codes.append((length-1+256+(offset<<9),25))
            last=i+length
        else:length=1
        for j in range(i,i+length):byprefix[buf[j:j+4]].append(j)
        i+=length
    lit(last,i)
    x=0
    for word,b in reversed(codes):x=(x<<b)|word
    check=0
    for word,b in codes:
        n=8*((word%256)+1)
        src=check>>(8*(word>>9)) if word&256 else word>>9
        check=(check<<n)|(src% (1<<n))
    assert check.to_bytes(len(buf),'big')==buf
    return f'refs25 {len(values)} {len(codes)} {hex(x)}'

def emit(d):
    src=Path(f'Map{d}.lean').read_text()
    body=re.search(r'def refs\d+ : List Nat := (.*)',src)[1]
    values=ast.literal_eval(body)
    code=encode(values)
    print(d,len(values),len(body),len(code),flush=True)
    Path(f'Packed{d}.lean').write_text('import PackedMaps\n'+src.replace(body,code).replace('theorem cover','theorem packed').replace('axioms cover','axioms packed'))
if __name__=='__main__':
    for d in sys.argv[1:]:emit(int(d))
