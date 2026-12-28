import json,re,sys
from pathlib import Path
dirs=[Path(d) for d in sys.argv[1:]]
s=max((f.read_text() for f in dirs[0].glob('*.lean')),key=len)
print("import Std")
for p in dirs:
 print((p/(p.name+'.lean')).read_text().split('end ReplayFast\n')[1])
for key in ['adjacent','Valid','pos','neg','slot','ports','pin','goodNs','lits']:
 print(re.search(r'(?m)^def '+key+r' .*(?:\n  .*)*',s)[0])
print('structure Input (f : Nat → Bool) : Prop where')
print('  upC : ∀ '+s.split('theorem upC ')[1].split(' := by')[0].replace('(h : ',' , (').replace(')) :\n',')) →\n'))
for p in dirs:
 meta=json.loads((p/'index.json').read_text())
 leaves=[f.read_text() for f in p.glob('*.lean') if f.stem!=p.name]
 for i,zs in meta['projections'].items():
  print('#print axioms C4Bank'+p.name+'x'+i)
  f='use'+p.name+'x'+i
  print('set_option maxHeartbeats 8000000 in\ntheorem '+f+' (f : Nat → Bool) (m : Input f) (u'+i+' : Valid f (pos '+i+'))')
  print('  (R : ∀ {f : Nat → Bool} {x y : Nat}, Valid f x → Valid f y → (i : Nat) → Valid f ((x ^^^ pos i) ||| (y ^^^ neg i))) :')
  pairs=[]
  for z,loc in zs.items():
   a=next(m[1] for l in leaves if (m:=re.search(r'  have Z'+z+r' := \(m.upC (.+?) \(by decide\)\)',l))) if any('  have Z'+z+' := (m.upC' in l for l in leaves) else None
   if not a:
    for l in leaves:
     if 'b'+i+loc in l:
      a0=(p/(p.name+'.lean')).read_text().split('theorem C4Bank'+p.name+'x'+i+' ')[1].split(' := by\n  exact ')[1].splitlines()[0]
      a=re.findall(r'up (.+?) \(by decide\)',a0)[sorted(zs,key=int).index(z)];break
   x,b,ns=a.split(' ',2)
   pairs.append(('Valid f ((pos '+i+' ^^^ pos '+i+') ||| ((neg (slot '+x+' '+b+') ||| lits (fun y => neg (slot y '+b+')) '+ns+') ^^^ neg '+i+'))','b'+i+loc))
  print(' ∧ '.join(t for t,_ in pairs)+' := by')
  print(next(m[0] for l in leaves if (m:=re.search(r'  have b'+i+' := .*',l))))
  print('  exact ⟨'+','.join(t for _,t in pairs)+'⟩')
  print('#print axioms '+f)
