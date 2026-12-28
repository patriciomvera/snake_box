import pathlib,hashlib,json,re,zipfile
D=pathlib.Path(__file__).parent;base=D/'provider-spine-official-v3';internal=D/'balanced-internal-source';term=json.loads((D/'balanced-terminal-source-complete-manifest.json').read_text());im=json.loads((internal/'manifest.json').read_text());norm=json.loads((D/'physical-midpoint-official/cases.json').read_text());phys=json.loads((base/'cases.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();paths={}
for p in base.rglob('*'):
 if p.is_file() and p.name not in ('cases.json','SHA256SUMS','verify-triangle-offline-warm.sh'):paths[str(p.relative_to(base))]=p
for z in im['nodes']:
 if z['kind']=='packet':p=internal/z['file'];rel='reductions/'+z['file'];assert sha(p)==z['sha'];assert rel not in paths or sha(paths[rel])==sha(p);paths[rel]=p
for z in term:
 p=D/('balanced-terminal-source-'+z['format'])/z['file'];rel='proofs/'+z['file'];assert sha(p)==z['sourceSHA'];assert rel not in paths or sha(paths[rel])==sha(p);paths[rel]=p
red=[(k,v)for k,v in paths.items()if k.startswith(('reductions/','ancestry/'))];cases={k:v for k,v in phys.items()if k.startswith('physical-')}
for z in im['nodes']:
 name=z['name'];rel=('reductions/'if z['kind']=='packet'else 'proofs/')+z['file'];p=paths[rel];t=p.read_text();par=re.search(r'^import (OMAReductions\.\S+)',t)[1];i=p.stem;anc=sorted([[k,sha(v)]for k,v in red if i.startswith(v.stem+'.H')],key=lambda kv:len(pathlib.Path(kv[0]).stem));assert pathlib.Path(anc[-1][0]).stem.replace('.','_')==par.removeprefix('OMAReductions.R_');cases[name]=dict(file=rel,sha=sha(p),target=z['target'],type='reduction'if z['kind']=='packet'else 'step',hypotheses=len(re.findall(r'^def H\d+ :',t,re.M))if z['kind']=='packet'else 0,ancestors=anc,parentModule=par,rows=z['rows'])
assert len(cases)==259 and len({x['target']for x in cases.values()})==259;assert sum(v['rows']for k,v in cases.items()if k.startswith('R'))==3508279;assert len(term)==128
# Prior 100-row joint accepted is not a new checker task. Active exact scopes excluded by future selectors.
for k,v in norm.items():assert v['file']in paths and sha(paths[v['file']])==v['sha']
for k,v in cases.items():
 assert sha(paths[v['file']])==v['sha'];assert len(paths[v['file']].read_bytes())<=524288
 for rel,h in v['ancestors']:assert sha(paths[rel])==h
meta=D/'complete-donor-meta';meta.mkdir(exist_ok=True);(meta/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(meta/'accepted-root4-cases.json').write_text(json.dumps(norm,indent=2)+'\n');(meta/'terminal-manifest.json').write_text(json.dumps(term,indent=2)+'\n');(meta/'internal-manifest.json').write_text(json.dumps(im,indent=2)+'\n');(meta/'internal-static-lint.json').write_bytes((internal/'STATIC-LINT.json').read_bytes());(meta/'README.md').write_text('''# P40331 exact complete source delivery tree (no original ledger credit)\n\nFour exact prerequisites already accepted by unchanged checker26b4f6bc. New candidate set: 5 physical root-bank proofs/reduction and 126 pure internal reductions + 128 terminal proofs (259). All candidate sources within 512KiB and pinned static lint. Actual new kernel checks pending; 12 exact physical/right scopes in HF. Outputs use inherited root-bank validity with genuine ancestor imports. No raw LRAT/CNF included.\n''')
for p in meta.iterdir():paths[p.name]=p
checks=''.join(f'{sha(p)}  {k}\n'for k,p in sorted(paths.items()));(meta/'SHA256SUMS').write_text(checks);paths['SHA256SUMS']=meta/'SHA256SUMS'
# Private durable full source archive for reproducibility; no original bank or credentials.
archive=pathlib.Path('/workspace/scratch/756ef7190fc4/Q7-P40331-complete-official-source-tree.zip');assert not archive.exists()
with zipfile.ZipFile(archive,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6)as z:
 for k,p in sorted(paths.items()):z.write(p,k)
with zipfile.ZipFile(archive)as z:
 assert z.testzip()is None and all(hashlib.sha256(z.read(k)).hexdigest()==sha(p)for k,p in paths.items())
(meta/'archive-paths-private.json').write_text(json.dumps({k:str(v)for k,v in paths.items()},indent=2)+'\n');print(archive,archive.stat().st_size,sha(archive),len(paths),'cases',len(cases),'maxH',max(z['hypotheses']for z in cases.values()))
