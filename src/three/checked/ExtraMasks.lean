import LocalClosed

namespace C3Extra
open C3Sat C3Rows C3Joint SnakeCross3PortColor SnakePairParity LeftToSolvePilot

set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def mask25 := 696100211161089163
def mask24 := 9683467679614196289

def live (m d : Nat) : List Key :=
  (candidates m).filter fun (_,_,y,z) => d.testBit y == d.testBit z

theorem live_mem {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    (m,x,y,z) ∈ live m d :=
  List.mem_filter.mpr ⟨ports_covered mark,beq_iff_eq.mpr (connected mark ok)⟩

theorem donor25 : (live mask25 911525003).all
    (fun (m,x,y,z) => !possible m x y z) = true := by decide +kernel

theorem mask000_closed {s x y z : Nat} (mark : Marked 25 s mask25 x y z) :
    LightExcluded 0 23 mask25 x y z := by
  have h := List.all_eq_true.mp donor25 _ (live_mem mark (by decide +kernel : cutOK mask25 911525003 = true))
  exact exclude (by simpa using h)

def splitOK (s t m x y z k : Nat) : Bool :=
  decide (2 ≤ k ∧ s ≤ min k (t-k)) &&
  (color y == (if k%2=0 then color x else !color x)) &&
  splitFits m x y z k (t-k)

theorem rejects {s t m x y z : Nat}
    (proof : (List.range (t+1)).any (splitOK s t m x y z) = false) :
    LightExcluded s t m x y z := by
  apply light_of_impossible
  rintro ⟨k,hk,mk,rank,col,cap⟩
  have ok : splitOK s t m x y z k = true := by simp [splitOK,mk,rank,col,cap]
  exact Bool.false_ne_true (proof.symm.trans (List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),ok⟩))

theorem donor24 : (candidates mask24).all
    (fun (m,x,y,z) => !(List.range 25).any (splitOK 5 24 m x y z)) = true := by decide +kernel

theorem rank5_mask_closed {x y z : Nat} (mark : Marked 24 5 mask24 x y z) :
    LightExcluded 5 24 mask24 x y z := by
  have h := List.all_eq_true.mp donor24 _ (ports_covered mark)
  exact rejects (by simpa using h)

end C3Extra
