import LitM96
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 4023331018998800750) : False := by
  by_cases a : v 48
  · apply stop25s2 g
    change Fits v (76561193665298432 ||| (1 <<< 48)) 4023331018998800750
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 48 = i) ▸ a
  · apply stop25s3 g
    change Fits v 76561193665298432 (4023331018998800750 &&& ((2^64-1) ^^^ (1 <<< 48)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 48 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
#print axioms stop25
end Cert26.L
