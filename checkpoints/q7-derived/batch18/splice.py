import json,zipfile,re,sys,hashlib
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
r,inventory,lower=sys.argv[1:]
assert r in ('3','4')
n=Path(__file__).resolve().parents[1]
m=json.loads(zipfile.ZipFile(inventory).read('lower.json'))
z=zipfile.ZipFile(lower)
seen=set()
def emit(k):
 if k in seen or k in ['Cross45Lengths','Q6TwoComponents'] or k not in m:return
 seen.add(k)
 for i in m[k][-1]:emit(i)
 b=z.read('lower/src/'+k+'.lean')
 assert hashlib.sha256(b).hexdigest()==m[k][1]
 s=b.decode()
 if k=='PairProgram':s=s.split('def main ')[0]+'\nend SnakePairProgram'
 if k=='Cross3Lengths':s=s.split('theorem case3_lengths')[0]+'\nend SnakeCross3'
 if k=='Cross45Runs':s=s.split('theorem pair_cap')[0]+'theorem interior_min'+s.split('theorem interior_min')[1]
 if k=='Cross3Assembly':s=s.split('theorem case3_from_classified')[0]+'\nend SnakeCross3Completion'
 if k=='Saturation':s=re.sub(r'\bsame\b','sameStar',s)
 s=s.replace('attribute [local irreducible] ends pack','')
 s=re.sub(r'^((public )?import |#|set_option ).*','',s,flags=re.M)
 s=re.sub(r'/\-.*?\-/','',s,flags=re.S)
 s=re.sub(r'--.*','',s)
 s=re.sub(r'\n\s*\n','\n',s)
 print('--',k)
 print('section')
 print(s.strip())
 print('end')

buf=StringIO()
with redirect_stdout(buf):
 for k in (['Rank12Closed'] if r=='4' else ['LowClosed','Rank09Closed','Rank10Closed','Rank11Closed']):emit(k)
body=buf.getvalue()
row=next(a for a in json.load(open(n/'obligations.json'))['rows'] if a['key']=='C3.H2.H'+r)
body=re.sub(r'^-- .*\n','',body,flags=re.M)
body=re.sub(r'^((?:private )?(?:theorem|lemma)\b)',r'set_option maxHeartbeats 600000000 in\nset_option maxRecDepth 25000 in\n\1',body,flags=re.M)
body=re.sub(r', +(?=\d)',',',body)
proof="""  intro s q inj rel _ a b c d total hb hc seq ac _ _ rank _ _
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
"""
if r=='4':proof+='  exact C3Rank12.rank12_closed p good win ac rank (by omega)\n'
else:proof+='''  have cover : C3Stem.Outside25 (min a c) := by
    by_cases low : min a c ≤ 8
    · exact C3Low.low_outside low
    have cases : min a c = 9 ∨ min a c = 10 ∨ min a c = 11 := by omega
    rcases cases with h | h | h
    · rw [h]; exact C3Rank09.rank09_outside
    · rw [h]; exact C3Rank10.rank10_outside
    · rw [h]; exact C3Rank11.rank11_outside
  exact C3Rows.ranked_of_rows (C3Rows.rows_of_remaining
    (C3Stem.remaining25_of_outside cover)) p good win ac rfl (by omega)
'''
typ=row['lean_target']
s='import OMAReductions.'+typ.split('.')[1]+'\nimport Mathlib\n'+body+'\ntheorem OMA.solution : '+typ+' := by\n'+proof
if r=='3':
 for src,dst in [('literal6','l6'),('extremalMasks','eM'),('excludeSite','xS'),('SnakeForestExtremalFast','SFE'),('SnakePairProgram','SPP'),('SnakeForestSearch','SFS'),('SnakePairLiteral','SPL')]:
  assert not re.search(r'\b'+dst+r'\b',s)
  s=re.sub(r'\b'+src+r'\b',dst,s)
 s=re.sub(r'\b(root|list|leaf|cover)(\d\d)(?=\b|_)',lambda m:dict(root='r',list='l',leaf='f',cover='c')[m[1]]+m[2],s)
 s=s.replace('set_option maxRecDepth 25000 in\ntheorem c','theorem c')
 s=re.sub(r'(?m)^set_option maxRecDepth 25000 in\n(?=theorem f\d\d_)','',s)
for fn in ['light stars','sound tree']:
 s=s.replace('  all_goals apply '+fn+'; assumption','\n'.join('  · exact '+fn+' '+arg for arg in ['cert','yxz','xzy','zxy','yzx','zyx']))
b=(s.strip()+'\n').encode()
spec=json.loads((n.parent/'q7-terminal/cases.json').read_text())['c3_rank'+r]
assert spec['sha256']==hashlib.sha256(b).hexdigest()
sys.stdout.buffer.write(b)
