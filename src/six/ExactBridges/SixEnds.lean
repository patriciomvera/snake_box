import OneLoss
import Extend
namespace Higher
open Q7.Orbit001247 SnakeCut
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne
#print axioms sixEnds
#print axioms singleByColor
#print axioms twoHoles
