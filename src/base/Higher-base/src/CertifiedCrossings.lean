import AllCrossings
import Final25
import Final26
import Final27

namespace CertifiedCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings

theorem q6Cap : CapSix := cap_from_no_27 noUnfoldedPair27

theorem zero (w : Fin 52 → Word 7) (axis : Fin 7)
    (h : Ordered (@wordAdj 7) w) : count axis w ≠ 0 :=
  excludes_zero q6Cap axis w h

theorem one (w : Fin 52 → Word 7) (axis : Fin 7)
    (h : Ordered (@wordAdj 7) w) : count axis w ≠ 1 :=
  excludes_one q6Cap noUnfoldedPair26 noUnfoldedPair25 axis w h

theorem remaining (assumptions : ∀ c, 2 ≤ c → c ≤ 7 → ¬ CaseWitness c) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w :=
  certificateReduction q6Cap noUnfoldedPair26 noUnfoldedPair25 assumptions

#print axioms q6Cap
#print axioms zero
#print axioms one
#print axioms remaining
end CertifiedCrossings
