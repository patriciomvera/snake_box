import TriangleCoverPicked
import TriangleCoverDat
namespace TriangleCoverG9Line24
open Wedge Higher TriangleCover TriangleCoverDat
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem line (h : ∀ i : Fin donors.size, Banned 6 donors[i]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 24<y → Banned 6 ([0, 40, 48, 9]++[24,y]) := by
  intro y hy lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact soundWitness donors h _ (Witness.iso 43645 43670 24 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 38310 38310 0 23) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44790 44790 0 25) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 30750 36150 40 23) (by decide +kernel)
end TriangleCoverG9Line24
