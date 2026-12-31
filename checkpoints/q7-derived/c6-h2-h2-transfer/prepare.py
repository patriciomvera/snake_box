from pathlib import Path
import json,hashlib,sys,shutil
src=Path(__file__).resolve().parent
pkg=Path(sys.argv[1])
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins={"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean":"d1654f849be0a2078ef120143405c1fcb2829dd4083aaef7370b976babf2aeea","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean":"2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean":"885ba34e164f7fe02199a56efd898d9da7ac1a4237612a6ec7c076bae121a7cc"}
for f,sha in pins.items():assert H(pkg/f)==sha
parents=[f for f in pins if f.startswith('parents/')]
target='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2'
red='reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean'
step='proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean'
old=(pkg/parents[-1]).read_text().split('def H1 : Prop :=')[1].split('def H2 : Prop :=')[0].strip()
new=(src/red).read_text().split('def H1 : Prop :=')[1].split('def H2 : Prop :=')[0].strip()
assert old==new
print('EXACT_SIBLING_BODY',hashlib.sha256(old.encode()).hexdigest())
spec={}
for label,file,t,n,inputs in [('transport',red,target,2,parents),('route',step,target+'.R1.H2',0,parents+[red])]:
    dest=pkg/file
    dest.parent.mkdir(exist_ok=True)
    assert not dest.exists()
    shutil.copyfile(src/file,dest)
    spec[label]=dict(file=file,target=t,sha256=H(dest),subgoals=n,inputs=inputs)
    print('PIN',file,H(dest),dest.stat().st_size)
(pkg/'cases.json').write_text(json.dumps(spec))
lines=(pkg/'SHA256SUMS').read_text().splitlines()
files=[line.split()[-1] for line in lines]+[red,step]
(pkg/'SHA256SUMS').write_text(''.join(H(pkg/f)+'  '+f+'\n' for f in files))
