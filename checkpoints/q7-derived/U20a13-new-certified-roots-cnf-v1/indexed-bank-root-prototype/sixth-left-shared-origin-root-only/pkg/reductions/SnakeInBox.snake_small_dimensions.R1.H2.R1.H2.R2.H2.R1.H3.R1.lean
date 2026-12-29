import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/- Fix the positions of both excess flips by a coordinate permutation.
   In the repeated case every endpoint bit changes. In the distinct
   case precisely the two coordinates with eight flips return to zero. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
    (∀ a, p (Fin.last 51) a = true)

def H2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
    (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true)

theorem flipParity {n : Nat} (p : Fin (n+1) → Fin 7 → Bool) (a : Fin 7) :
    ((List.ofFn fun i : Fin n => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)) % 2 =
      if p 0 a = p (Fin.last n) a then 0 else 1 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    have step (x y z : Bool) (m : Nat) (h : m % 2 = if y = z then 0 else 1) :
        (m + if (x != y) then 1 else 0) % 2 = if x = z then 0 else 1 := by
      cases x <;> cases y <;> cases z <;> simp at h ⊢ <;> omega
    rw [List.ofFn_succ, List.countP_cons]
    exact step (p 0 a) (p (Fin.succ 0) a) (p (Fin.last (n+1)) a) _ (ih (fun i => p i.succ))

theorem transposition (a b : Fin 7) : ∃ s : Fin 7 → Fin 7,
    s a = b ∧ (∀ i, s (s i) = i) ∧ ∀ i, i ≠ a → i ≠ b → s i = i := by
  let s := fun i => if i = a then b else if i = b then a else i
  refine ⟨s, by simp [s], ?_, fun i x y => by simp [s,x,y]⟩
  intro i
  by_cases e : i = a
  · subst i
    by_cases h : b = a <;> simp [s,h]
  by_cases h : i = b
  · subst i
    simp [s,e]
  simp [s,e,h]

theorem placeExcess (a b : Fin 7) :
    ∃ s t : Fin 7 → Fin 7, (∀ i, t (s i) = i) ∧ (∀ i, s (t i) = i) ∧
      s 1 = a ∧ s (if a = b then 1 else 2) = b := by
  obtain ⟨u,h1,hu,_⟩ := transposition 1 a
  by_cases e : a = b
  · exact ⟨u,u,hu,hu,h1,by rw [if_pos e,h1,e]⟩
  obtain ⟨v,h2,hv,fixed⟩ := transposition 2 (u b)
  have h : (1 : Fin 7) ≠ u b := by
    intro h
    exact e (by rw [← h1,h,hu])
  refine ⟨fun i => u (v i),fun i => v (u i),?_,?_,?_,?_⟩
  · intro i; exact (congrArg v (hu (v i))).trans (hv i)
  · intro i; exact (congrArg u (hv (u i))).trans (hu i)
  · exact (congrArg u (fixed 1 (by decide) h)).trans h1
  · rw [if_neg e]
    exact (congrArg u h2).trans (hu b)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3 := by
  rintro repeatCase distinctCase ⟨p,⟨inj,adj⟩,start,_,_,a,b,prof⟩
  obtain ⟨s,t,ts,st,s1,s2⟩ := placeExcess a b
  let q := fun (i : Fin 52) (x : Fin 7) => p i (s x)
  have start' (x) : q 0 x = false := start _
  have good : Function.Injective q ∧
      ∀ i j, (∃ a, q i a ≠ q j a ∧ ∀ b, b ≠ a → q i b = q j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    constructor
    · intro i j h
      apply inj
      funext x
      simpa only [q,st] using congrFun h (t x)
    intro i j
    rw [← adj]
    constructor
    · rintro ⟨x,h,g⟩
      refine ⟨s x,h,fun y hy => ?_⟩
      have ne : t y ≠ x := fun e => hy ((st y).symm.trans (congrArg s e))
      simpa only [q,st] using g _ ne
    · rintro ⟨x,h,g⟩
      refine ⟨t x,?_,fun y hy => g (s y) ?_⟩
      · simpa only [q,st] using h
      exact fun e => hy ((ts y).symm.trans (congrArg t e))
  let c := fun x : Fin 7 => (List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)).countP
      (fun u => u.1 x != u.2 x)
  have counts (x) : c x = 7 + (if x = 1 then 1 else 0) +
      (if x = (if a = b then 1 else 2) then 1 else 0) := by
    let f := fun u : (Fin 7 → Bool) × (Fin 7 → Bool) =>
      ((fun y => u.1 (s y)), (fun y => u.2 (s y)))
    let r := List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)
    have hl : (List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)) = r.map f := by
      rw [show r = _ from rfl, List.map_ofFn]; rfl
    have eq (i j : Fin 7) : s i = s j ↔ i = j :=
      ⟨fun e => (ts i).symm.trans ((congrArg t e).trans (ts j)), congrArg s⟩
    have ea : s x = a ↔ x = 1 := by rw [← s1]; exact eq _ _
    have eb : s x = b ↔ x = (if a = b then 1 else 2) :=
      (show s x = b ↔ s x = s (if a = b then 1 else 2) by rw [s2]).trans (eq _ _)
    unfold c
    rw [hl,List.countP_map]
    have hc := prof (s x)
    simp only [ea,eb] at hc
    exact hc
  have parity (x : Fin 7) : c x % 2 = if false = q (Fin.last 51) x then 0 else 1 := by
    have h := flipParity (n := 51) q x
    rw [start'] at h
    exact h
  by_cases e : a = b
  · have shape (x) : c x = if x = 1 then 9 else 7 := by
      rw [counts,if_pos e]
      by_cases h : x = 1 <;> simp [h]
    refine repeatCase ⟨q,good,start',shape,?_⟩
    intro x
    have h := parity x
    rw [shape] at h
    revert h
    generalize q (Fin.last 51) x = z
    by_cases hx : x = 1 <;> cases z <;> simp [hx]
  · have shape (x) : c x = if x = 1 ∨ x = 2 then 8 else 7 := by
      rw [counts,if_neg e]
      by_cases h : x = 1
      · subst x; decide
      by_cases k : x = 2 <;> simp [h,k]
    refine distinctCase ⟨q,good,start',shape,?_⟩
    intro x
    have h := parity x
    rw [shape] at h
    revert h
    generalize q (Fin.last 51) x = z
    by_cases hx : x = 1 ∨ x = 2 <;> cases z <;> simp [hx]

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1
