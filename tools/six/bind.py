import sys
order=[9,7,11,25,33]
n=int(sys.argv[1]); group=order[:order.index(n)+1]
print('import PairDone')
print('import Cover'+str(n))
for i in group:print(f'import G{i}Closed')
print(f'''namespace Higher
theorem rootForty{n} : Banned 6 [0,40,48,{n}] :=
  Family.cover{n} bannedSixR7 bannedSixR21 '''+' '.join(f'checkedGroup{i}' for i in group))
print(f'#print axioms rootForty{n}')
