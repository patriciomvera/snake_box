import TriangleCoverPicked
import TriangleCoverDat
namespace TriangleCoverG9Singles
open Wedge Higher TriangleCover TriangleCoverDat
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem single (h : ∀ i : Fin donors.size, Banned 6 donors[i]) :
    ∀ x ∈ [3, 5, 6, 7, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63], x ∉ [17, 24, 31, 33, 55, 57] → Banned 6 ([0, 40, 48, 9]++[x]) := by
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact soundWitness donors h _ (Witness.cap 22) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 22) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 22) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44725 44750 0 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 28) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 28) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44185 44535 0 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact False.elim (hn (by decide))
  · exact soundWitness donors h _ (Witness.cap 26) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44725 44750 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 26) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44720 44720 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 24565 27040 0 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact False.elim (hn (by decide))
  · exact soundWitness donors h _ (Witness.iso 44185 44535 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 44180 44505 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact False.elim (hn (by decide))
  · exact False.elim (hn (by decide))
  · exact soundWitness donors h _ (Witness.cap 28) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 38245 38270 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 28) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 38240 38240 0 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 24385 20560 0 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 21) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 21) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 21) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 36085 30710 24 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
  · exact False.elim (hn (by decide))
  · exact False.elim (hn (by decide))
  · exact soundWitness donors h _ (Witness.cap 25) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 29605 29630 40 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 25) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 29600 29600 40 1) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.iso 39685 42160 40 0) (by decide +kernel)
  · exact soundWitness donors h _ (Witness.cap 19) (by decide +kernel)
end TriangleCoverG9Singles
