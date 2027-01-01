"""Diagnostic only. No submitted Lean file or checker modifications."""
from pathlib import Path
import runpy,sys,json,os,subprocess,re,shutil
p=Path(__file__).resolve().parent
w=runpy.run_path(str(p/'warm.py'))
work=w['work']
q=w['J'](work/'queue.json')
assert w['H']((work/'queue.json').read_bytes())==os.environ['DIGEST']
t=q[0]
assert t['sha256']=='5150b3201ed1ab586b05b6afd57026305abb0e60427bc3d5e214619d5c1e9dbf'
src=(work/'archive'/t['file']).read_bytes()
assert w['H'](src)==t['sha256']
fc=work/'FC'
cache=work.parent/'lake-cache'
assert w['H']((cache/'manifest.json').read_bytes())=='92c33bd09651a351b47ca3fa57fdcec01a4060b62bd51533398d048bc2282a2e'
m=w['J'](cache/'manifest.json')
assert m['lineage']==t['inputs'] and m['lean']==os.environ['ELAN_TOOLCHAIN']
mod=m['module'].split('.')[-1]
assert m['files'][mod+'.olean']=='506eaaf4cc97451672264935f0a8a56b5b3b1ae5d57153e407832abfad9afd28'
for name,h in m['files'].items():
    f=Path(name)
    assert str(f.parent) in ('.','ir') and f.name.startswith(mod+'.')
    data=(cache/f).read_bytes()
    assert w['H'](data)==h
    w['put'](fc,'.lake/build/'+('ir' if str(f.parent)=='ir' else 'lib/lean')+'/OMAReductions/'+f.name,data)
warm=w['warm_prerequisites']
warm.__globals__['group']='g7cache112'
warm(t)
assert w['H']((fc/'.lake/build/lib/lean/OMAReductions'/(mod+'.olean')).read_bytes())==m['files'][mod+'.olean']
for lib in ['OMAReductions','OMAStatements']:shutil.move(work/('warmed-'+lib),fc/lib)
config=fc/'lakefile.toml'
with config.open('a') as f:
    for lib in ['OMAReductions','OMAStatements']:
        f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
assert w['H'](config.read_bytes())==m['config']
lines=src.decode().splitlines()
def stamp(k):return '#eval IO.monoMsNow >>= fun t => IO.println ("DIAG_MARK '+k+' " ++ toString t)'
marks={}
for i,x in enumerate(lines):
    if x.startswith(('theorem ','def ','end ')):
        j=i
        while j and lines[j-1].startswith('set_option '):j-=1
        marks[j]=x.split()[1] if not x.startswith('end ') else 'finish'
output=[]
for i,x in enumerate(lines):
    if i in marks:output.append(stamp(marks[i]))
    output.append(x)
assert [x for x in output if not x.startswith('#eval ')]==lines
(fc/'ProfileOnly.lean').write_text('\n'.join(output)+'\n')
log=w['receipts']/'profile.log'
with log.open('w') as out:
    proc=subprocess.Popen(['timeout','3200','lake','env','lean','-DElab.async=false','-Dprofiler=true','ProfileOnly.lean'],cwd=fc,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    for x in proc.stdout:
        out.write(x)
        if 'DIAG_MARK' in x or 'error:' in x or ('took' in x and len(x)<160):print(x[:220].strip(),flush=True)
    rc=proc.wait()
print('PROFILE_ONLY',rc,flush=True)
sys.exit(rc)
