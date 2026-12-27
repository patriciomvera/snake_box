from pathlib import Path as P
import sys,re
d=sys.argv[1]
p=P('Check'+d+'.lean')
s=p.read_text()
n=len(re.findall('^import ',s,re.M))
head,tail=s.split('theorem pass')
lemma='''private theorem joinRows'''+d+''' {l r : List Item}
    (a : l.all (routeTest '''+d+''')) (b : r.all (routeTest '''+d+''')) :
    (l ++ r).all (routeTest '''+d+''') := by
  rw [List.all_append, a, b]
  rfl

'''
t=f'ok{d}_0'
for i in range(1,n):t=f'(joinRows{d} {t} ok{d}_{i})'
p.write_text(head+lemma+'theorem pass'+tail.split(':= by')[0]+':=\n  '+t+'\n#print axioms pass'+d+'\nend Q6TwoAxis.Mid25\n')
