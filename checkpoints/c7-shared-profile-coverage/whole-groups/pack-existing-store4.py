#!/usr/bin/env python3
"""Pack existing ReplayFast.Prog.w4 literal programs only. No SAT search or proof reconstruction.
The original soundness theorem checks the same ordered 60-bit words via the original Prog type.
A converted file is a candidate: official kernel replay is still required on its exact target.
"""
import argparse, hashlib, json, pathlib, re

PACKED = """
-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))
"""
MASK=(1<<60)-1
PATTERN=re.compile(r'(private def pr : ReplayFast\.Prog := )([\s\S]*?)(?=\nset_option)')
def parse_words(expr):
    tok=re.findall(r'\(|\)|q|w|0x[0-9a-fA-F]+|\S+',expr)
    i=0; words=[]
    def node():
        nonlocal i
        assert tok[i]=='('; i+=1
        typ=tok[i];i+=1
        if typ=='q':
            node();node()
        else:
            assert typ=='w'
            for _ in range(4):
                n=int(tok[i],16); i+=1
                assert 0<=n<=MASK
                words.append(n)
        assert tok[i]==')';i+=1
    node();assert i==len(tok) and len(words)%4==0
    return words
def emit(words, max_depth):
    groups=[]; i=0; decoded=[]
    while i<len(words):
        leaves=min(1<<max_depth,1<<(((len(words)-i)//4).bit_length()-1))
        count=leaves*4; n=sum(words[i+j]<<(60*j) for j in range(count))
        d=leaves.bit_length()-1
        groups.append(f'(ReplayFast.packedGroup {d} 0x{n:x})')
        z=n
        for _ in range(count): decoded.append(z&MASK); z >>= 60
        assert z==0
        i+=count
    assert decoded==words
    def join(xs):
        if len(xs)==1:return xs[0]
        i=len(xs)//2;return f'(q {join(xs[:i])} {join(xs[i:])})'
    return join(groups),len(groups)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=pathlib.Path)
    p.add_argument('output',type=pathlib.Path)
    p.add_argument('--max-depth',type=int,default=4,choices=range(1,7))
    p.add_argument('--audit',type=pathlib.Path,required=True)
    a=p.parse_args()
    assert not a.output.exists() and not a.audit.exists()
    raw=a.source.read_bytes(); original=raw.decode()
    assert original.count('end ReplayFast')==1 and 'def packedGroup' not in original
    report=[]
    def transform(m):
        words=parse_words(m[2])
        expr,n=emit(words,a.max_depth)
        report.append({'words':len(words),'tokens':4*len(words),
                       'resolutions':sum(((w>>(15*j))&3)==2 for w in words for j in range(4)),
                       'oldProgramBytes':len(m[2].encode()),'newProgramBytes':len(expr.encode()),
                       'blocks':n,'wordSequenceSHA256':hashlib.sha256(b''.join(w.to_bytes(8,'little') for w in words)).hexdigest()})
        return m[1]+expr
    changed,n=PATTERN.subn(transform,original)
    assert n and len(report)==n
    changed=changed.replace('end ReplayFast',PACKED+'\nend ReplayFast')
    # Every original proof body, theorem target, option, import and declaration is unmodified.
    # Only literal program expressions and the new decoder definition differ.
    output=changed.encode()
    assert len(output)<=524288,'candidate exceeds official 512 KiB source limit'
    a.output.write_bytes(output)
    a.audit.write_text(json.dumps({'status':'candidate; unchanged official kernel checker required',
       'sourceSHA256':hashlib.sha256(raw).hexdigest(),'outputSHA256':hashlib.sha256(output).hexdigest(),
       'sourceBytes':len(raw),'outputBytes':len(output),'programs':report},indent=2)+'\n')
if __name__=='__main__':main()
