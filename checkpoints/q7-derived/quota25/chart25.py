"""Emit the existing layer certificates and affine chart coverage in Lean."""
import sys
from itertools import combinations, permutations, product
from pathlib import Path

def bits(m):
    return [i for i in range(32) if m >> i & 1]

def menu(d):
    k=d.bit_count()
    def side(c,n):
        for a in combinations([i for i in range(32) if not (d >> i & 1) and i.bit_count()%2==c],n):
            if all(3<=sum((x^z).bit_count()==1 for x in a)<=4 for z in bits(d) if z.bit_count()%2!=c):
                yield a
    for n in range((6+k)//2,(7+k)//2+1):
        for a,b in product(side(0,n),side(1,6+k-n)):
            yield sum(1<<x for x in a+b)

def generate(d):
    ids=[]; rows=[]
    for line in Path('layer-input.txt').read_text().splitlines():
        t,h,i,c,*bank=line.split()
        if int(t)==d:
            ids.append(int(h))
            rows.append(f'({h},{i},{c},[{",".join(bank)}])')
    assert rows
    transforms=[];hit={}
    for p in permutations(range(5)):
        a=[sum(((x>>p[j])&1)<<j for j in range(5)) for x in range(32)]
        for b in bits(d):
            y=b^a[bits(d)[0]]
            f=[x^y for x in a]
            if sum(1<<f[z] for z in bits(d))!=d:
                continue
            inv=[f.index(j) for j in range(32)]
            code=inv[0]+sum(p.index(j)<<(5+3*j) for j in range(5))+sum(x<<(20+5*j) for j,x in enumerate(inv))
            for h in ids:
                hit.setdefault(sum(1<<f[i] for i in bits(h)),len(transforms))
            transforms.append(code)
    refs=[hit[h] for h in menu(d)]
    assert len(hit)==len(refs)
    print(d,len(rows),len(transforms),len(refs),flush=True)
    def write(name,imports,s):
        Path(f'{name}{d}.lean').write_text(imports+'namespace Q6TwoAxis.Mid25\nopen Cert26.L.Pair25\nset_option maxRecDepth 30000\nset_option maxHeartbeats 120000000\n'+s+'end Q6TwoAxis.Mid25\n')
    write('Input','import Total25\n',f'def rows{d} : List Item := [\n'+',\n'.join(rows)+']\n')
    write('Check',f'import Input{d}\n',f'''theorem pass{d} : rows{d}.all (routeTest {d}) := by decide +kernel
#print axioms pass{d}
''')
    write('Map',f'import Input{d}\n',f'''def iso{d} : List Nat := {transforms}
def refs{d} : List Nat := {refs}
theorem cover{d} : certified {d} {d.bit_count()} (rows{d}.map Prod.fst) iso{d} refs{d} := by decide +kernel
#print axioms cover{d}
''')
    write('Seal',f'import Map{d}\nimport Check{d}\n',f'''theorem route{d} : RoutedChart {d} {d.bit_count()} :=
  completeChart _ _ _ _ _ (by decide) pass{d} cover{d}
#print axioms route{d}
''')
for value in sys.argv[1:]:
    generate(int(value))
