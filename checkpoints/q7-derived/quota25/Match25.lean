import Layer25
namespace Cert26.L.Pair25
def swap32 (x : Nat) := ((x &&& 4294967295) <<< 32) ||| ((x >>> 32) &&& 4294967295)
def mate (i : Nat) := if i < 32 then i+32 else i-32
theorem swap32_ok (x i : Nat) (hi : i < 64) :
    (swap32 x).testBit i = x.testBit (mate i) := by
  unfold swap32
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  by_cases a : i < 32
  · simp [mate,a,show ¬32 ≤ i by omega,Nat.add_comm]
  · simp [mate,a,show 32 ≤ i by omega,show i-32 < 32 by omega]
def single (s : Nat) := (s &&& 4294967295) ||| ((s &&& 4294967295) <<< 32)
theorem paired {v : Nat → Bool} {s i : Nat} (g : oriented v s) (hit : (single s).testBit i) :
    i < 64 ∧ mate i < 64 ∧ v i = !v (mate i) := by
  unfold single at hit
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one] at hit
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with ⟨a,b⟩|⟨a,b,c⟩
  · simp only [mate,if_pos b]
    exact ⟨by omega,by omega,by rcases g i b a with h|h <;> simp [h]⟩
  · have j := g (i-32) c b
    rw [Nat.sub_add_cancel a] at j
    simp only [mate,if_neg (Nat.not_lt.mpr a)]
    exact ⟨by omega,by omega,by rcases j with h|h <;> simp [h]⟩

def assign (s l h : Nat) :=
  let r := dropBits h (swap32 l &&& single s)
  (l ||| dropBits (single s) (swap32 r),r)

variable {v : Nat → Bool} {s l h b z : Nat}
theorem assign_ok (p : ValidPair 0 v b z) (fit : Fits v l h) (g : oriented v s) :
    Fits v (assign s l h).1 (assign s l h).2 := by
  let r := dropBits h (swap32 l &&& single s)
  have u (i : Nat) (a : v i) : r.testBit i := by
    have hi := p.bd _ a
    unfold r; rw [drops hi,Nat.testBit_and,swap32_ok _ _ hi,Bool.and_eq_true]
    refine ⟨fit.2 i a,fun t => ?_⟩
    have eq := (paired g t.2).2.2
    simp [a,fit.1 _ t.1] at eq
  refine ⟨?_,u⟩
  intro i hit
  change (l ||| dropBits (single s) (swap32 r)).testBit i = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with a|a
  · exact fit.1 _ a
  have hi := boundDrop a
  rw [drops hi,swap32_ok _ _ hi] at a
  rw [(paired g a.1).2.2]
  have n := mt (u (mate i)) a.2
  simpa using n
#print axioms assign_ok
end Cert26.L.Pair25
