import TriangleCoverPicked
import TriangleCoverDat
namespace TriangleCoverG9Line55
open Wedge Higher TriangleCover TriangleCoverDat
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem line (h : ∀ i : Fin donors.size, Banned 6 donors[i]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 55<y → Banned 6 ([0, 40, 48, 9]++[55,y]) := by
  intro y hy lt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact False.elim (Nat.not_lt_of_ge (by decide) lt)
  · exact soundWitness donors h _ (Witness.iso 44725 44750 48 0) (by decide +kernel)
end TriangleCoverG9Line55
