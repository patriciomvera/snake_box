from pathlib import Path
import re
for p in Path().glob('G32790_K*.lean'):
 if p.with_suffix('.olean').exists(): continue
 s=p.read_text()
 i=int(p.stem.split('_K')[1])
 rs=' ++ '.join(f'subR{i}_{b}' for b in range(5))
 term=f'p{i}_0'
 for b in range(1,5):term=f'(joinRight {term} p{i}_{b} rfl)'
 s=s.split(f'clues{i} :=\n')[0]+f'''clues{i} := by
  have eq : rightK = {rs} := by decide +kernel
  rw [eq]
  exact {term}
#print axioms piece{i}
end Q6TwoAxis.Mid25.D32790
'''
 p.write_text(s.replace('import JoinGrid','import JoinRight'))
