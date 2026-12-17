import Z012456Model
import Z012456Link
import Z012456Refutation

namespace Q7.Orbit012456
open SnakeAllCrossings SnakeCross45Parallel Cert012456

-- Excludes the specific ordered tuple at every feasible opposite-side budget.
theorem ordered_excluded (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : Ports p a b c d e len = [0, 18, 36, 56]) : False := by
  have h := physical len ord sh hb hc hd he
  have cut := (bridge p a b c d e len ord sh hb hc hd he).2
  exact refutes (assign p) (linkRoots (h.model cut))

#print axioms ordered_excluded
end Q7.Orbit012456
