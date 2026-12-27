from donors import *
import subprocess
k=sys.argv[1]
def get(h):
 return gzip.open(root/'build'/k[:9]/'out'/(h+'.lean.gz'),'rt').read().split('import Mathlib\n')[1]
s=get(k)
t=get(k[:-1]).split('def H'+k[-1]+' : Prop :=\n')[1]
t=re.split('(?m)^def H|^section',t)[0].strip()
name=s.split('theorem OMA.solution : ')[1].split(' := by')[0]
helpers=get(k[:9]).split('\nnamespace Q7.Orbit')[1]
tmp=root/(k+'-test.lean')
tmp.write_text('import Std\nnamespace Q7.Orbit'+helpers+'\ndef '+name+' : Prop :=\n'+t+'\n'+s+'\n#print axioms OMA.solution\n')
