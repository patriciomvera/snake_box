import Z033455Model
import Z033455Link
import Z033455Refutation

namespace Q7.Orbit033455
open SnakeAllCrossings SnakeCross45Parallel Cert033455

-- Excludes the specific ordered tuple at every feasible opposite-side budget.
theorem ordered_excluded (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : Ports p a b c d e len = [0, 54, 6, 56]) : False := by
  have h := physical len ord sh hb hc hd he
  have cut := (bridge p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))

#print axioms ordered_excluded
end Q7.Orbit033455
