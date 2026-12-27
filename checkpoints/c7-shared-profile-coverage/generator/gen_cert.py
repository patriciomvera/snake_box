import math
N=233
step=4
chunks=[(i,min(step,N-i)) for i in range(0,N,step)]
with open('RowCert.lean','w') as f:
 f.write('namespace SevenCover\n')
 for k,(i,n) in enumerate(chunks):
  f.write(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem checked{k} : ∀ j : Fin {n}, rowOK ({i}+j.val) = true := by decide +kernel\n')
 f.write('set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem allRows : ∀ i, i < 233 → rowOK i = true := by\n  intro i hi\n')
 def emit(a,b,ident):
  sp=' '*ident
  if b-a==1:
   i,n=chunks[a]
   f.write(f'{sp}let j : Fin {n} := ⟨i-{i}, by omega⟩\n')
   f.write(f'{sp}have eq : {i}+j.val=i := by dsimp [j]; omega\n')
   f.write(f'{sp}simpa only [eq] using checked{a} j\n')
  else:
   m=(a+b)//2
   f.write(f'{sp}by_cases h{m} : i < {chunks[m][0]}\n')
   f.write(f'{sp}·\n');emit(a,m,ident+2)
   f.write(f'{sp}·\n');emit(m,b,ident+2)
 emit(0,len(chunks),2)
 f.write('end SevenCover\n')
