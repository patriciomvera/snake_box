import re,json,hashlib,zipfile,pathlib,sys
sys.set_int_max_str_digits(0)
r=pathlib.Path('U20a13Roots.lean').read_text()
l=pathlib.Path('U20a13Link.lean').read_text()
roots=dict(re.findall(r'^def Roots([LR]*) \(f : Nat → Bool\) : Prop := (.*)$',r,re.M))
links=dict(re.findall(r'^theorem linkRoots([LR]*) .*?:=\n  (.*)$',l,re.M))
assert len(roots)==len(links)==255
rows=[]
def walk(k):
    r,p=roots[k],links[k]
    masks=list(map(int,re.findall(r'Valid f (\d+)',r)))
    if not masks:
        assert r==f'Roots{k}L f ∧ Roots{k}R f' and p==f'⟨linkRoots{k}L h ori sub fit, linkRoots{k}R h ori sub fit⟩'
        walk(k+'L');walk(k+'R');return
    terms=[]; i=0
    while i<len(p):
        if p[i] in '⟨⟩, ':i+=1;continue
        assert p[i]=='(',p[i:i+30]
        start=i;depth=0
        while True:
            depth+=(p[i]=='(')-(p[i]==')');i+=1
            if not depth:break
        terms.append(p[start:i])
    assert len(terms)==len(masks)
    for m,t in zip(masks,terms):rows.append((m,t))
walk('')
z=zipfile.ZipFile('/workspace/scratch/756ef7190fc4/u13-source-delivery/q7-U20a13-NEW-LRAT-52361236499.zip')
cnf=z.read('U20a13-NEW-certified-roots.cnf');assert hashlib.sha256(cnf).hexdigest()=='5066969264c90f45010f504b287a0fd75103ed61ea5b8387455a26acf55bd8c9'
cnfrows=[sum(1<<(2*abs(k)+(k<0)) for k in set(map(int,l.split()[:-1]))) for l in cnf.decode().splitlines()[1:]]
assert len(rows)==len(cnfrows)==3628
assert all(m==c for (m,t),c in zip(rows,cnfrows))
out=pathlib.Path('U13-all-root-terms-v1.jsonl')
out.write_text(''.join(json.dumps(dict(id=i+1,term=t),separators=(',',':'))+'\n' for i,(m,t) in enumerate(rows)))
print('3628 exact public Link/Roots terms mapped ordinal to new CNF; map sha',hashlib.sha256(out.read_bytes()).hexdigest())
