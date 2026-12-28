#!/usr/bin/env python3
"""Optional source-only identity retarget; NEVER a verdict or dispatch.
Requires a complete exact original U60 source package containing accepted
(or clearly marked candidate) source manifest. Retargets only identifiers,
not any proof data or premise text; output directory must not exist.
"""
import argparse,hashlib,json,re
from pathlib import Path
OLD='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1'
NEW='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2'
BODY_SHA='7a9d378f6a4529973da6d4805a1c18c90c2a2f40940c23238759c2fc217ed957'
def sha(b):return hashlib.sha256(b).hexdigest()
def mod(x):return 'R_'+x.replace('.','_')
def parent(t):return t.rsplit('.H',1)[0]
def retarget(old_target,kind,source):
    assert old_target==OLD+'.R1' or old_target.startswith(OLD+'.R1.H')
    old_genuine=old_target if kind=='proofs' else old_target.rsplit('.R',1)[0]
    new_target=NEW+old_target[len(OLD):]
    new_genuine=new_target if kind=='proofs' else new_target.rsplit('.R',1)[0]
    # Descendant namespace/target/import identifiers use exact common prefix.
    if old_target==OLD+'.R1':
        old_p=parent(OLD);new_p=parent(NEW)
        assert source.splitlines()[0]=='import OMAReductions.'+mod(old_p)
        # Root main conclusion is the sole changed hypothesis ID.
        src=source.replace('import OMAReductions.'+mod(old_p),
                           'import OMAReductions.'+mod(new_p),1)
        conclusion='OMA.'+mod(old_p)+'.H1 :='
        assert src.count(conclusion)==1
        src=src.replace(conclusion,'OMA.'+mod(new_p)+'.H2 :=',1)
        # H1..H4 statement bodies must stay verbatim; no other substitutions.
        src=src.replace(mod(OLD),mod(NEW)).replace(OLD,NEW)
    else:
        assert source.splitlines()[0]=='import OMAReductions.'+mod(parent(old_genuine))
        src=source.replace(mod(OLD),mod(NEW)).replace(OLD,NEW)
    assert src.splitlines()[0]=='import OMAReductions.'+mod(parent(new_genuine))
    assert len(src.encode())<=524288
    # Compare exact H bodies in reductions. No alias or statement change.
    if kind=='reductions':
        pattern=r'^def H\d+ : Prop :=\s*([\s\S]*?)(?=^def H\d+ : Prop :=|^theorem main)'
        hs1=re.findall(pattern,source,re.M);hs2=re.findall(pattern,src,re.M)
        assert hs1==hs2 and 2<=len(hs1)<=4
    return new_target,src
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('manifest',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--old-parent',type=Path,required=True)
    ap.add_argument('--new-parent',type=Path,required=True)
    a=ap.parse_args()
    x=re.search(r'def H1 : Prop :=\s*([\s\S]*?)(?=\ndef H2)',a.old_parent.read_text()).group(1).strip()
    y=re.search(r'def H2 : Prop :=\s*([\s\S]*?)(?=\ndef H3)',a.new_parent.read_text()).group(1).strip()
    assert x==y and sha(x.encode())==BODY_SHA
    m=json.loads(a.manifest.read_text());records=[]
    a.output.mkdir(parents=True,exist_ok=False)
    for c in m['candidates']:
        t=c['target'];k=c['kind'];p=a.input/c['path'];raw=p.read_bytes()
        assert sha(raw)==c['sha256']
        new,s=retarget(t,k,raw.decode('utf8'))
        q=a.output/k/(new+'.lean');q.parent.mkdir(exist_ok=True);b=s.encode();q.write_bytes(b)
        records.append(dict(old_target=t,old_sha256=c['sha256'],new_target=new,new_sha256=sha(b),bytes=len(b),kind=k,path=str(q.relative_to(a.output)),status='source-only retarget candidate; new official lint and kernel receipt required'))
    out=dict(old=OLD,new=NEW,body_sha256=BODY_SHA,records=records,status='not submitted or checked')
    (a.output/'manifest.json').write_text(json.dumps(out,indent=2)+'\n')
    print('Retargeted',len(records),'sources; no actual verification or activation')
if __name__=='__main__':main()
