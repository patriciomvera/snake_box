"""Derive compact root interfaces from the pinned local statements."""
from pathlib import Path as P
import hashlib
import argparse
def source(p,h):
    raw=p.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=h:raise ValueError(p)
    return raw.decode()
def generate(l):
    parent='OMA.R_SnakeInBox_snake_small_dimensions_R1'
    walk=parent+'_H2_R1'
    root=walk+'_H2_R2'
    defs=source(l.parent/'shared-counts/diagnostic/PinnedSlice.lean','3201ca15857f741d65202ee3e6bd471d3e6b5cb4087f5191ef938a53a608cd69')
    reductor=source(l/'verified/Root.lean','7842f2a00dff98eac6db1b26de1ff04cd9249eb1d053f653293d16b65f8045bc')
    low=reductor.split('def H1 : Prop :=\n',1)[1].split('\n\ndef H2 : Prop :=',1)[0]
    high=reductor.split('def H2 : Prop :=\n',1)[1].split('\n\ntheorem path_trace',1)[0]
    mh,ds=defs.split('\n\n',1)
    modules=mh.replace('import Mathlib', 'public import Mathlib')
    yield 'ApiLower',f'''module
public import Lean
import LowClosed

#check OMA.solution
#print axioms OMA.solution

public theorem lowerMinimum : (
{low}) :=
  OMA.solution
#oma_guard proof lowerMinimum {root}.H1
#print axioms lowerMinimum
'''
    yield 'ApiParent',f'''module
public import Lean
{modules}
import Bridge

open SimpleGraph symmDiff
#check Q7PairAdapter.pairing
#print axioms Q7PairAdapter.pairing

/- Both input propositions are copied from the pinned Root.lean. The
   conclusion unfolds only the four named definitions in PinnedSlice.
   The guard checks that all three match the imported names. -/
public theorem parentFromMinimum (lo : (
{low})) (hi : (
{high})) :
    let G : SimpleGraph (Finset (Fin 7)) := fromRel fun a b => (a ∆ b).card = 1
    sSup {{k : ℕ | ∃ S : Subgraph G, S.IsInduced ∧
      ∃ u v : Finset (Fin 7), ∃ p : G.Walk u v, p.IsPath ∧ S = p.toSubgraph ∧ p.length = k}} ≤ 50 :=
  {walk}.main Q7PairAdapter.pairing ({root}.main lo hi)
#oma_guard reduction parentFromMinimum {parent}.H2 {root}.H1 {root}.H2
#print axioms parentFromMinimum
'''
    yield 'PublicSlice',f'''module
public import Spec
{modules}

@[expose] public section
{ds.rstrip()}

namespace {root}
def H1 : Prop :=
{low}
end {root}
'''
    yield 'ParentCheck',f'''module
public import PublicSlice
import ApiParent

public theorem fromMinimumClasses
    (lo : {root}.H1)
    (hi : {root}.H2) :
    {parent}.H2 :=
  parentFromMinimum lo hi
#oma_guard reduction fromMinimumClasses {parent}.H2 {root}.H1 {root}.H2
#print axioms fromMinimumClasses
'''
    yield 'LowerCheck',f'''module
public import PublicSlice
import ApiLower

public theorem lowerChecked : {root}.H1 := lowerMinimum
#oma_guard proof lowerChecked {root}.H1
#print axioms lowerChecked
'''
    yield 'Bound',f'''module
public import ParentCheck
import HighClosed
import LowerCheck

public theorem verifiedH2 : {parent}.H2 :=
  fromMinimumClasses lowerChecked upperMinimum
#oma_guard proof verifiedH2 {parent}.H2
#print axioms verifiedH2

public theorem fullBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := verifiedH2
#check fullBound
#print axioms fullBound
'''
    yield 'AuditBound',f'''module
public import Bound
public theorem checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := fullBound
#oma_guard proof checkedBound {parent}.H2
#check checkedBound
#print axioms checkedBound
'''
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lts',type=P,default=P('/workspace/integration-4e7/lts-counts'))
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    for m,s in generate(a.lts):
        if m=="ApiLower": continue  # older combined route, replaced by JoinLower
        f=P(__file__).resolve().parent/(m+'.lean')
        if a.write:
            with f.open('x') as fh:fh.write(s)
        if f.read_text()!=s:raise ValueError(f'{f} differs')
