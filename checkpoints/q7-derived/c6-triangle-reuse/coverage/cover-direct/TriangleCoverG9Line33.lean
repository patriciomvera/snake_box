import TriangleCoverPicked
import TriangleCoverDat
namespace TriangleCoverG9Line33
open Wedge Higher TriangleCover TriangleCoverDat
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem line (h : ∀ i : Fin donors.size, Banned 6 donors[i]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 33<y → Banned 6 ([0, 40, 48, 9]++[33,y]) := by
  intro y hy lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact soundWitness donors h _ (Witness.iso 42925 42375 40 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 42850 39825 40 23) (by decide +kernel)
end TriangleCoverG9Line33
