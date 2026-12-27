from pathlib import Path as P
import subprocess as sp,sys
d=P(sys.argv[1]).resolve()
d.mkdir(exist_ok=True)
base=(P(sys.argv[2])/'replay.py').resolve()
sp.run([sys.executable,str(base),str(d)],check=True)
mods='Spec Minimum Five Six Seven Repeated Distinct Residual'.split()
for m in mods:
 f=d/(m+'.lean')
 lines=f.read_text().splitlines()
 n=0
 while lines[n].startswith('import '):n+=1
 stem='module\n'+'\n'.join('public '+l for l in lines[:n])+'\n\n@[expose] public section\n'
 if m=='Spec':
  stem=stem.replace('@[expose] public section','public meta section')
  lines[lines.index('namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2')]='end\n@[expose] public section\nnamespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2'
 f.write_text(stem+'\n'.join(lines[n:])+'\n')
ns='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2'
z=ns+'_H2_R1'
entries=[('Five','fiveTriangle','fiveFork',z+'_H1_R1.H1',z+'_H1_R1.H2'),('Six','sixTriangle','sixFork',z+'_H2_R1.H1',z+'_H2_R1.H2'),('Seven','sevenRepeated','sevenDistinct',z+'_H3_R1_H1_R1.H2',z+'_H3_R1_H2_R1.H2')]
audit=''
for i,(k,l,r,t,u) in enumerate(entries,1):
 text=f'''#oma_guard proof {l} {t}
#print axioms {l}
#oma_guard proof {r} {u}
#print axioms {r}
#oma_guard proof {k.lower()}Minimum {z}.H{i}
#print axioms {k.lower()}Minimum
'''
 (d/('Audit'+k+'.lean')).write_text('module\npublic import Residual\nimport Api'+k+'\n\n'+text)
 audit+=text
(d/'HighClosed.lean').write_text('module\npublic import Residual\nimport ApiFive\nimport ApiSix\nimport ApiSeven\n\n'+audit+f'''
public theorem upperMinimum : {ns}.H2 :=
  highWithForks fiveTriangle fiveFork sixTriangle sixFork sevenRepeated sevenDistinct
#oma_guard proof upperMinimum {ns}.H2
#check upperMinimum
#print axioms upperMinimum

public theorem upperViaCounts : {ns}.H2 :=
  {z}.main fiveMinimum sixMinimum sevenMinimum
#oma_guard proof upperViaCounts {ns}.H2
#print axioms upperViaCounts
''')
(d/'AuditUpper.lean').write_text(f'''module
public import HighClosed
#oma_guard proof upperMinimum {ns}.H2
#check upperMinimum
#print axioms upperMinimum
''')
# Test the downstream applications as new declarations. Lean intentionally
# hides proof terms in a public import. The producer also checks each original.
for path in [d/'HighClosed.lean',*d.glob('Audit*.lean')]:
 lines=[]
 for s in path.read_text().splitlines():
  if s.startswith('#oma_guard proof '):
   _,_,name,tp=s.split()
   if name not in ('upperMinimum','upperViaCounts') or path.stem=='AuditUpper':
    lines.append(f'public theorem recheck_{name} : {tp} := {name}')
    s=f'#oma_guard proof recheck_{name} {tp}'
  lines.append(s)
 path.write_text('\n'.join(lines)+'\n')
