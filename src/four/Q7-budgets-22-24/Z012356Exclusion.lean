import Z012356Model
import Z012356Link
import Z012356Refutation

namespace Q7.Orbit012356
open SnakeAllCrossings SnakeCross45Parallel Cert012356

-- Excludes the specific ordered tuple at every feasible opposite-side budget.
theorem ordered_excluded (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : Ports p a b c d e len = [0,26,44,48]) : False := by
  have h := physical len ord sh hb hc hd he
  have cut := (bridge p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))

theorem budget22_ordered :
    ¬ ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d=22 ∧
      Ports p a b c d e len = [0,26,44,48] := by
  rintro ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,_,he⟩
  exact ordered_excluded p a b c d e len ord sh hb hc hd he

theorem case4_without_tuple (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      Ports p a b c d e len ≠ [0,26,44,48] := by
  obtain ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,_⟩ := case4_facing hw
  exact ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,ordered_excluded p a b c d e len ord sh hb hc hd⟩

#print axioms ordered_excluded
#print axioms budget22_ordered
#print axioms case4_without_tuple
end Q7.Orbit012356
