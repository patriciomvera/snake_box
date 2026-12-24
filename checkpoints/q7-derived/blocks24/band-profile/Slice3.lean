import Region
namespace Slice3
open SFE SPL SPP SFS SnakeForestCert SnakeForestJointBudget SnakeInteriorFast
  SnakePairPrunedFirst SnakePairUnfoldedRight C3Rank12 C3Rows SnakePairParity
theorem relax {a b v : Nat} (h : a ≤ b)
    (hb : extraBudget l6 b v = true) (hi : enoughFast l6 b v = true) :
    extraBudget l6 a v = true ∧ enoughFast l6 a v = true := by
  constructor
  · simp only [extraBudget,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hb ⊢
    omega
  · unfold enoughFast at *
    split
    · rfl
    · rw [if_neg (by omega)] at hi
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hi ⊢
      omega
def slice (lo hi : Nat) : Nat → State → Nat → List Nat
| 0,_,_ => []
| k+1,s,av =>
  if lo ≤ k+1 && jointBudget l6 24 (s.selected ||| s.free) &&
      extraBudget l6 lo av && enoughFast l6 lo av then
    let hit := if k+1 ≤ hi then eM l6 (k+1) 24 0 s av else []
    hit ++ (next l6 s).flatMap (fun t => slice lo hi k t (xS l6 t.x av))
  else []
set_option maxHeartbeats 600000000 in
theorem collects {r n lo hi : Nat} (hr : lo ≤ r ∧ r ≤ hi) (pos : 0 < r) (s : State) (a m : Nat)
    (h : m ∈ eM l6 r 24 n s a) : m ∈ slice lo hi (r+n) s a := by
  induction n generalizing s a with
  | zero =>
    rw [Nat.add_zero]
    cases r with
    | zero => omega
    | succ r =>
      have gate : jointBudget l6 24 (s.selected ||| s.free) = true ∧ extraBudget l6 (r+1) a = true ∧ enoughFast l6 (r+1) a = true := by
        rw [eM] at h
        split at h
        · rename_i g; simp only [Bool.and_eq_true] at g; exact ⟨g.1.1,g.1.2,g.2⟩
        · simp at h
      have ok := relax hr.1 gate.2.1 gate.2.2
      rw [slice,if_pos (by simp [hr.1,gate.1,ok]),if_pos hr.2]
      exact List.mem_append_left _ h
  | succ n ih =>
    rw [eM] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true] at g
      have ok := relax hr.1 g.1.1.1 g.1.1.2
      obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
      rw [Nat.add_succ,slice,if_pos (by simp [show lo ≤ r+n+1 by omega,g.2,ok])]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,ih t _ hm⟩)
    · simp at h
end Slice3
#print axioms Slice3.collects
