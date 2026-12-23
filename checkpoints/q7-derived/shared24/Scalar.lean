import Zero
open SFE SPL SPP C3Rank12 SFS SnakeForestCert
namespace Scalar
def run (rows : List Nat) : Nat → State → Nat → Bool
| 0,s,av => (eM l6 0 24 0 s av).all rows.contains
| k+1,s,av => av == 0 || (next l6 s).all fun t => run rows k t (xS l6 t.x av)

theorem sound (rows : List Nat) (k : Nat) (s : State) (av : Nat) (h : run rows k s av = true) :
    (eM l6 0 24 k s av).all rows.contains = true := by
  induction k generalizing s av with
  | zero => exact h
  | succ k ih =>
    apply List.all_eq_true.mpr
    intro m hm
    rw [eM] at hm
    split at hm
    · rename_i guard
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      have ne : av ≠ 0 := by
        intro he
        simp [room,he] at guard
      rw [run,beq_eq_false_iff_ne.mpr ne,Bool.false_or] at h
      exact List.all_eq_true.mp (ih t _ (List.all_eq_true.mp h t ht)) m u
    · simp at hm
end Scalar
#print axioms Scalar.sound
