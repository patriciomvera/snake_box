import FastRound
import Link
namespace Cert26.L.Pair25
def run25 : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    match step m l h with
    | none => c+1
    | some (a,r) =>
      if a != l then run25 fuel m a r c else
      let k := c%64
      let next := run25 fuel m (a ||| (1 <<< k)) r (c >>> 6)
      if next = 0 then 0 else run25 fuel m a (dropBits r (1 <<< k)) (next-1)
theorem rejects {m b z : Nat} {v : Nat → Bool} (p : ValidPair m v b z)
    (fuel l h c : Nat) (fit : Fits v l h) : run25 fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨a,r,e,f⟩ := step_ok p fit
    rw [run25,e]
    dsimp only
    split
    · exact ih _ _ _ f
    ·
      by_cases hit : v (c%64)
      · have inc : Fits v (a ||| (1 <<< (c%64))) r := by
          refine ⟨?_,f.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact f.1 _ h'
          · exact (of_decide_eq_true h' : c%64 = i) ▸ hit
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨f.1,?_⟩
        intro i hi
        have ne : c%64 ≠ i := fun e => hit (e.symm ▸ hi)
        rw [drops (p.bd i hi),Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,f.2 i hi]

def Refuted (host pins : Nat) := ∀ v b z, ValidPair pins v b z → Fits v pins (upperMask host pins) → False
theorem check25 (host pins c : Nat) (ok : run25 64 pins pins (upperMask host pins) c = 1) :
    Refuted host pins := by
  intro v b z p fit
  rw [rejects p _ _ _ _ fit] at ok
  contradiction
#print axioms check25
end Cert26.L.Pair25
