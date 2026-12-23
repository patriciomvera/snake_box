import sys,re,ast,hashlib
from pathlib import Path
b=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(b).hexdigest()=='66720f7cc8bf872ccbc234dd32220e9105879f586688974cc25e20bba9add132'
s=b.decode()
i=s.index('def collect : Nat',s.index('namespace C3Low'))
j=s.index('section\nnamespace C3Rank09',i)
z=s.index('theorem OMA.solution',j)
mid=s[i:j]
for n in range(33):
 tag=f'{n:02}'
 roots=re.findall(r'^def r'+tag+r' : State × Nat := (.+)$',s[i:],re.M)
 assert len(roots)==4 and len(set(roots))==1
 pat='def l'+tag+' : List Nat := '
 lists=re.findall('^'+pat+'(.+)$',s[i:],re.M)
 assert len(lists)==4
 vals=sorted(set().union(*(ast.literal_eval(x) for x in lists)))
 mid=mid.replace(pat+lists[0],pat+str(vals))
mid=mid.replace('≤ 8','≤ 11').replace('p.2.all available.contains','p.2.all (available ++ bank).contains').replace(' : m ∈ available := by',' : m ∈ available ++ bank := by')
mid=mid.replace('intro m hm _ x y z mark _\n  exact covered (low_covered hr hm) mark','''intro m hm absent x y z mark _
  exact covered ((List.mem_append.mp (low_covered hr hm)).resolve_right absent) mark''')
end=s[z:]
end=end[:end.index('    by_cases low')]+'    exact C3Low.low_outside (by omega)\n'+end[end.index('  exact C3Rows.ranked_of_rows'):]
out=s[:i]+mid+end
assert out.count('≤ 11')>=5 and 'C3Rank09' not in out
sys.stdout.write(out)
