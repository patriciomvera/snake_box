import re,hashlib,json,argparse,pathlib
P=re.compile(rb'(\(Classical\.choose [\w.]+\.c6MidBank\) )(\d+\+j\.val)(?= =)')
INV=re.compile(rb'(\(Classical\.choose [\w.]+\.c6MidBank\) )\((\d+\+j\.val)\)(?= =)')
def sha(b): return hashlib.sha256(b).hexdigest()
def fix(b):
    assert b.startswith(b'import ') and b'namespace C6Final\n' in b and b'theorem OMA.solution :' in b
    before=b.splitlines(keepends=True)
    found=[(i,l) for i,l in enumerate(before) if P.search(l)]
    assert found and all(l.startswith(b'theorem finalPg') and len(P.findall(l))==1 for i,l in found)
    patched=P.sub(rb'\1(\2)', b)
    assert not P.search(patched)
    assert INV.sub(rb'\1\2',patched)==b
    assert len(patched)<=512*1024
    assert b.split(b'theorem OMA.solution :',1)[1]==patched.split(b'theorem OMA.solution :',1)[1]
    return patched,len(found)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('dest');p.add_argument('expected_old');p.add_argument('expected_new');a=p.parse_args()
    b=pathlib.Path(a.source).read_bytes(); assert sha(b)==a.expected_old
    out,n=fix(b);assert sha(out)==a.expected_new
    pathlib.Path(a.dest).write_bytes(out);print(json.dumps({'old':sha(b),'new':sha(out),'pages':n,'bytes':len(out)}))
