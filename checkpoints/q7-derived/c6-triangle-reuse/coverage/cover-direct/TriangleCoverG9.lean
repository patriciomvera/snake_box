import TriangleCoverG9Line17
import TriangleCoverG9Line24
import TriangleCoverG9Line31
import TriangleCoverG9Line33
import TriangleCoverG9Line55
import TriangleCoverG9Line57
import TriangleCoverG9Singles
namespace TriangleCoverG9
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 9]
def eligible : List Nat := [3, 5, 6, 7, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
def skip : List Nat := [17, 24, 31, 33, 55, 57]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) → x.val ∈ eligible := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root := by
  apply finishPicked root eligible skip rfl coverage (TriangleCoverG9Singles.single h)
  intro x hx
  simp only [skip,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact TriangleCoverG9Line17.line h
  · exact TriangleCoverG9Line24.line h
  · exact TriangleCoverG9Line31.line h
  · exact TriangleCoverG9Line33.line h
  · exact TriangleCoverG9Line55.line h
  · exact TriangleCoverG9Line57.line h
end TriangleCoverG9
#print axioms TriangleCoverG9.cover
