import Profiles
import CertifiedCrossings

namespace Q7Axes
open Higher SnakeCut SnakeAllCrossings SnakeOneCrossing SnakeCrossingCaps
set_option maxHeartbeats 4000000

private theorem parity (i : Fin 7) (w : Snake) :
    count i w % 2 = 1 ↔ w 0 i ≠ w 51 i := by
  let p := fun j : Fin 52 => splitWord (swapWord i (w j))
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
  simpa [count, sideSequence, p, splitWord, swapWord, swapZero] using aux 51 0 rfl

def floorAt (a b c j : Fin 7) : Nat :=
  if j=a then 2 else if j=b ∨ j=c then 9 else 8

private theorem floorSum : ∀ a b c : Fin 7, b ≠ a → c ≠ a → c ≠ b →
    (List.ofFn (floorAt a b c)).sum = 52 := by decide +kernel

private theorem sumMono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h 0) (ih fun i => h i.succ)

theorem second {w : Snake} (g : Ordered (@wordAdj 7) w) (a : Fin 7)
    (lo : count a w = 2) : ∃ b : Fin 7, b ≠ a ∧ count b w ≤ 7 := by
  have diff : ∃ b, w 0 b ≠ w 51 b := by
    apply Classical.byContradiction
    intro h
    have eq : w 0 = w 51 := funext fun b => Classical.byContradiction fun e => h ⟨b,e⟩
    exact (by decide : (0 : Fin 52) ≠ 51) (g.1 eq)
  obtain ⟨b,hb⟩ := diff
  have other : ∃ c, c ≠ b ∧ w 0 c ≠ w 51 c := by
    apply Classical.byContradiction
    intro h
    have step := (g.2 0 51).mp ⟨b,hb,fun c hc => Classical.byContradiction fun e => h ⟨c,hc,e⟩⟩
    exact (by decide : ¬ ((0 : Fin 52).val+1=(51 : Fin 52).val ∨
      (51 : Fin 52).val+1=(0 : Fin 52).val)) step
  obtain ⟨c,cb,hc⟩ := other
  have ob := (parity b w).mpr hb
  have oc := (parity c w).mpr hc
  have ba : b ≠ a := by intro e; subst b; omega
  have ca : c ≠ a := by intro e; subst c; omega
  apply Classical.byContradiction
  intro neg
  have lb : ∀ j, floorAt a b c j ≤ count j w := by
    intro j
    unfold floorAt
    split
    · subst j; omega
    · rename_i ne
      have h : 7 < count j w := Nat.lt_of_not_ge fun e => neg ⟨j,ne,e⟩
      split
      · rename_i e; rcases e with rfl|rfl <;> omega
      · omega
  have bound := sumMono lb
  have sum := total g
  unfold profile at sum
  rw [List.Perm.sum_nat (List.mergeSort_perm _ _)] at sum
  rw [floorSum a b c ba ca cb, sum] at bound
  omega

theorem paired (hi : ∀ k, 3 ≤ k → k ≤ 7 → ¬ CaseWitness k)
    {w : Snake} (g : Ordered (@wordAdj 7) w) (a : Fin 7) (lo : count a w = 2) :
    ∃ b : Fin 7, b ≠ a ∧ count b w = 2 := by
  obtain ⟨b,ne,le⟩ := second g a lo
  have nz := CertifiedCrossings.zero w b g
  have no := CertifiedCrossings.one w b g
  refine ⟨b,ne,?_⟩
  by_cases h : 3 ≤ count b w
  · exact (hi _ h le ⟨b,w,g,rfl⟩).elim
  · omega
#print axioms second
#print axioms paired
end Q7Axes
