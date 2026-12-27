import PairProgram

namespace SnakePairCounts
open SnakePairProgram

def countBits (x n : Nat) : Nat := (List.range n).countP fun i => x.testBit i

set_option maxRecDepth 4000 in
set_option maxHeartbeats 16000000 in
theorem byteTable : ∀ x : Fin 256, popByte x.val = countBits x.val 8 := by decide +kernel

theorem popByte_exact (x : Nat) : popByte x = countBits x 8 := by
  let y : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩
  calc
    popByte x = popByte y.val := by simp [popByte,y,Nat.mod_mod]
    _ = countBits y.val 8 := byteTable y
    _ = countBits x 8 := by
      apply List.countP_congr
      intro i hi
      have small := List.mem_range.mp hi
      change (x % 2^8).testBit i = true ↔ x.testBit i = true
      rw [Nat.testBit_mod_two_pow]
      simp [small]

theorem popBytes_exact (k x : Nat) : popBytes k x = countBits x (8*k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [popBytes,popByte_exact,ih,Nat.mul_succ,Nat.add_comm (8*k)]
    simp only [countBits,List.range_add,List.countP_append,List.countP_map]
    congr 1
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply,Nat.testBit_shiftRight]

#print axioms popByte_exact
#print axioms popBytes_exact

end SnakePairCounts
