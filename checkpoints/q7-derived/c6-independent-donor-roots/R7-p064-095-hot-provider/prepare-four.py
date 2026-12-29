"""Exact source materialization, SHA-gated terminal-only overlay, and actual parent receipt gate."""
import pathlib,json,hashlib,sys,shutil,subprocess
from pathlib import Path
idx,transport,base,wrapper,overlay,actual,oma,out=map(Path,sys.argv[1:9]); label=sys.argv[9]
here=Path(__file__).resolve().parent
G={'064':('071','064','99b27bd0d03906c6a5352b66610194693c9e51555a401dbdf411e33f6292e25f'),'072':('079','064','84c6c026e7389e4729e8ead4ba71a6a8d3025456f2e7d4feb59c1713f0ce03d3'),'080':('087','080','ae9fa521e0cd0366375b991f03158bc00dd89d458007ad6fad2015000ff1f028'),'088':('095','080','2a2072291f715f6e6eafdbf36b29b6bc1634a3c79af033b2381f06e3a4b5c238')}
end,shared,patchsha=G[label]
P={'064':(18169422406,'3d0c26067c858ec2232de6a4e495267128f4ecabc10c670f46db9e480121d5a7','60c6cfea80ceaaf8163b90b69668d96fed202fbfc3cacf018508fc0b78509bcd'),'080':(18168338780,'e2048eee92fa5e65ae73513e6027ba70c37d8868a47a092688e753bbb099cba2','bdbd455fb3d21c8af0dad77cfc1724c88d71bb7ec10ffd98be8ed881cda612ce')}
aid,lsha,zsha=P[shared]
H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest(); J=lambda f:json.loads(f.read_bytes())
assert H(idx)=='8f2d0f106408a46866bb48c394e4d3435fcc6db70d0cf6f2c971403e9faf793e'
assert H(actual/'EXACT-ACTUAL.json')==lsha and H(actual/f'raw-{aid}.zip')==zsha
assert H(overlay/'emit-exact-overlay.py')=='c04861e84eb40894afe6ecae5de6b2064b233581b83f0bcdbc453e074431ec79'
m=overlay/f'R7-p{label}-{end}'/'PATCH-MANIFEST.json';assert H(m)==patchsha
r=out.with_name(out.name+'.root'); hscript=out.with_name(out.name+'.materialize-hot.py')
subprocess.run([sys.executable,'-I',str(wrapper/'materialize-root.py'),*map(str,[idx,transport,base,r,oma]),shared],check=True)
hs=(wrapper/'materialize-hot.py').read_text();old="transport.parent/'public-source-parts.py'"
assert hs.count(old)==1;hscript.write_text(hs.replace(old,"transport/'public-source-parts.py' if (transport/'public-source-parts.py').exists() else transport.parent/'public-source-parts.py'"))
subprocess.run([sys.executable,'-I',str(hscript),*map(str,[idx,transport,r,out,oma]),label,'hot'],check=True)
c=J(out/'cases.json'); O=J(m)['cases'];assert len(c)==40 and len(O)==4
keys={v['file']:k for k,v in c.items()};patchout=out.with_name(out.name+'.overlay')
subprocess.run([sys.executable,'-I',str(overlay/'emit-exact-overlay.py'),str(m),str(out),str(patchout),*O],check=True)
for key,v in O.items():
 k=keys[v['file']];row=c[k];assert row['target']==v['target'] and row['subgoals']==0 and row['sha256']==v['oldSHA256'] and row['ordered_proposed_ancestor_sha256']==v['ordered_source_ancestor_SHA256']
 assert H(patchout/v['file'])==v['newSHA256']; shutil.copyfile(patchout/v['file'],out/v['file']);row['sha256']=v['newSHA256']
 subprocess.run([sys.executable,'-I',str(oma/'tools/lint.py'),'--code',str(out/v['file'])],check=True,stdout=subprocess.DEVNULL)
(out/'cases.json').write_text(json.dumps(c,indent=2)+'\n')
shutil.copyfile(actual/'EXACT-ACTUAL.json',out/'ACTUAL-EXTERNAL.json');shutil.copyfile(actual/f'raw-{aid}.zip',out/f'provider-{aid}.zip')
rootkey=f'r7_p{shared}_shared_depth4'; (out/'ACTUAL-GATE-PINS.json').write_text(json.dumps({rootkey:{'ledgerSHA':lsha,'artifact':aid,'zipSHA256':zsha}},indent=2)+'\n')
for src,dst in [(here/'hot-gate-exact.py','hot-gate.py'),(wrapper/'verify-hot.py','verify-new.py'),(wrapper/'run-hot.sh','run-hot.sh')]:shutil.copyfile(src,out/dst)
files=sorted((str(f.relative_to(out)),f) for f in out.rglob('*') if f.is_file() and f!=out/'SHA256SUMS')
(out/'SHA256SUMS').write_text(''.join(f'{H(f)}  {rel}\n' for rel,f in files))
print('R7_CORRECTED_SOURCE40',label,'PATCHED',len(O),'CASE_SHA',H(out/'cases.json'),'SHA256SUMS',H(out/'SHA256SUMS'),flush=True)
