import AffineBank
import ExtraMasks

namespace C3Reuse24
open C3Affine C3Extra C3Rows SnakeCross3PortColor

-- The two normalizations of the long path in the existing rank-five donor.
def images24 : List Entry := [
  (15170978375893569675, mask24, 0, [(0,4),(1,2),(2,5),(3,5)]),
  (5839803624233141387, mask24, 11, [(0,5),(1,5),(2,4)])]

set_option maxHeartbeats 6000000 in
theorem maps24 : images24.all (valid [mask24]) = true := by decide +kernel

def bank24 := mask24 :: images24.map Prod.fst

theorem rank5_transfer {m x y z : Nat} (h : m ∈ bank24)
    (mark : Marked 24 5 m x y z) : LightExcluded 5 24 m x y z := by
  rcases List.mem_cons.mp h with rfl|mem
  · exact rank5_mask_closed mark
  obtain ⟨⟨a,d,b,ps⟩,hm,rfl⟩ := List.mem_map.mp mem
  refine useAny (List.all_eq_true.mp maps24 (a,d,b,ps) hm) ?_ mark
  intro n hn u v w
  rw [List.mem_singleton.mp hn]
  exact rank5_mask_closed

theorem remaining24 (rest : ∀ m ∈ masks 24 5, m ∉ bank24 →
    ∀ x y z, Marked 24 5 m x y z → FitsRoot 5 24 m x y z →
    LightExcluded 5 24 m x y z) : Remaining 24 5 := by
  intro m hm x y z mark _ fit
  by_cases known : m ∈ bank24
  · exact rank5_transfer known mark
  exact rest m hm known x y z mark fit
end C3Reuse24
