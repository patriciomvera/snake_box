import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1
import Mathlib

/- Local draft. The trace lemma is adapted from @edjez's OneAxis.trace_of_path.
   The three prefix conditions follow @bigfish170's merged reduction. -/
namespace PrefixCuts
open SimpleGraph Finset SnakeInBox symmDiff
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1

theorem path_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : (∀ i ≤ p.length, ∀ j ≤ p.length, p.getVert i = p.getVert j → i = j) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, G.Adj (p.getVert i) (p.getVert j) ↔ i+1=j ∨ j+1=i) := by
  have inj (i : ℕ) (hi : i ≤ p.length) (j : ℕ) (hj : j ≤ p.length) (eqn : p.getVert i=p.getVert j) :
      i=j := hp.getVert_injOn hi hj eqn
  refine ⟨inj,?_⟩
  intro i hI j hJ
  constructor
  · intro edge
    have r := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
      (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) edge
    obtain ⟨k,eqn,bound⟩ := p.toSubgraph_adj_iff.mp r
    rcases Sym2.eq_iff.mp eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by have := inj k (by omega) i hI h₁; have := inj (k+1) (by omega) j hJ h₂; omega)
    · exact .inr (by have := inj k (by omega) j hJ h₁; have := inj (k+1) (by omega) i hI h₂; omega)
  · rintro (rfl|rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

private theorem cancel_two {x y z : Finset (Fin 7)} (h : x ∆ y = y ∆ z) :
    x = z := by
  ext i
  have e := Finset.ext_iff.mp h i
  simp only [Finset.mem_symmDiff] at e
  tauto

private theorem cancel_three {x y z w : Finset (Fin 7)} (h : x ∆ y = z ∆ w) :
    x ∆ w = y ∆ z := by
  ext i
  have e := Finset.ext_iff.mp h i
  simp only [Finset.mem_symmDiff] at e ⊢
  tauto

theorem spacing {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (len : p.length = 51)
    (t : Fin 51 → Fin 7)
    (ht : ∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val+1) = {t j})
    (i j : Fin 51) (lt : i.val < j.val) (near : j.val ≤ i.val + 2) :
    t i ≠ t j := by
  intro same
  obtain ⟨inj,edge⟩ := path_trace p hp hi
  have e := (ht i).trans ((congrArg (fun x : Fin 7 => ({x} : Finset (Fin 7))) same).trans (ht j).symm)
  rcases show j.val = i.val + 1 ∨ j.val = i.val + 2 by omega with h|h
  · rw [h] at e
    have bad := inj i.val (by omega) (i.val+1+1) (by omega) (cancel_two e)
    omega
  · rw [h] at e
    have chord : (Hypercube 7).Adj (p.getVert i.val) (p.getVert (i.val+2+1)) := by
      rw [cube_adj, cancel_three e]
      exact (cube_adj _ _).mp (p.adj_getVert_succ (show i.val+1 < p.length by omega))
    have bad := (edge i.val (by omega) (i.val+2+1) (by omega)).mp chord
    omega

private theorem collision {n : ℕ} (f : Fin n → Fin 7)
    (small : (univ.image f).card < n) :
    ∃ i j, i < j ∧ f i = f j := by
  by_contra h
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (h ⟨i,j,l,e⟩)
    · exact l
    · exact False.elim (h ⟨j,i,l,e.symm⟩)
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at small
  exact Nat.lt_irrefl _ small

theorem early {t : Fin 51 → Fin 7}
    (gap : ∀ i j : Fin 51, i.val < j.val → j.val ≤ i.val + 2 → t i ≠ t j)
    (short : (univ.image (fun j : Fin 4 => t ⟨j.val, by omega⟩)).card < 4) :
    t 0 = t 3 := by
  obtain ⟨i,j,h,e⟩ := collision _ short
  have wide : i.val + 2 < j.val := by
    by_contra! hn
    exact gap ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ h hn e
  have ei : i = 0 := Fin.ext (by omega)
  have ej : j = 3 := Fin.ext (by omega)
  subst i
  subst j
  exact e

theorem middle {t : Fin 51 → Fin 7}
    (gap : ∀ i j : Fin 51, i.val < j.val → j.val ≤ i.val + 2 → t i ≠ t j)
    (four : (univ.image (fun j : Fin 4 => t ⟨j.val, by omega⟩)).card = 4)
    (short : (univ.image (fun j : Fin 6 => t ⟨j.val, by omega⟩)).card < 6) :
    t 4 = t 0 ∨ t 4 = t 1 ∨
    (t 4 ≠ t 0 ∧ t 4 ≠ t 1 ∧ (t 5 = t 0 ∨ t 5 = t 1 ∨ t 5 = t 2)) := by
  by_cases a : t 4 = t 0
  · exact Or.inl a
  by_cases b : t 4 = t 1
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ⟨a,b,?_⟩)
  obtain ⟨i,j,h,e⟩ := collision _ short
  have wide : i.val + 2 < j.val := by
    by_contra! hn
    exact gap ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ h hn e
  have not03 : t 0 ≠ t 3 := by
    have inj : Set.InjOn (fun j : Fin 4 => t ⟨j.val, by omega⟩) (↑(univ : Finset (Fin 4))) :=
      card_image_iff.mp (by simpa using four)
    intro eq
    have bad : (0 : Fin 4) = 3 := inj (mem_univ _) (mem_univ _) eq
    exact (by decide : (0 : Fin 4) ≠ 3) bad
  have js : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases js with hj|hj|hj <;> subst j
  · have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact False.elim (not03 e)
  · have options : i = 0 ∨ i = 1 := by omega
    rcases options with hi|hi <;> subst i
    · exact False.elim (a e.symm)
    · exact False.elim (b e.symm)
  · have options : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases options with hi|hi|hi <;> subst i
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inr e.symm)

theorem late {t : Fin 51 → Fin 7}
    (large : 5 < (univ.image (fun j : Fin 6 => t ⟨j.val, by omega⟩)).card) :
    Function.Injective (fun j : Fin 6 => t ⟨j.val, by omega⟩) := by
  let f := fun j : Fin 6 => t ⟨j.val, by omega⟩
  have bound : (univ.image f).card ≤ 6 := by simpa using card_image_le (s := univ) (f := f)
  change 5 < (univ.image f).card at large
  have eq : (univ.image f).card = (univ : Finset (Fin 6)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  exact fun _ _ h => card_image_iff.mp eq (mem_univ _) (mem_univ _) h

end PrefixCuts

namespace WordPrefix
open SimpleGraph Finset SnakeInBox symmDiff
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1

def adjacent (x y : Fin 7 → Bool) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def ordered (p : Fin 52 → Fin 7 → Bool) : Prop :=
  Function.Injective p ∧ ∀ i j, adjacent (p i) (p j) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val

def flips (d : Fin 7) (q : Fin 52 → Fin 7 → Bool) : Nat :=
  (List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)).countP
    (fun t => t.1 d != t.2 d)

def Witness (k : Nat) : Prop :=
  ∃ (d : Fin 7) (q : Fin 52 → Fin 7 → Bool), ordered q ∧ flips d q = k

theorem incidence (l : List ((Fin 7 → Bool) × (Fin 7 → Bool)))
    (h : ∀ t ∈ l, ∃ a, t.1 a ≠ t.2 a ∧ ∀ b, b ≠ a → t.1 b = t.2 b) :
    l.countP (fun t => t.1 0 != t.2 0) +
    l.countP (fun t => t.1 1 != t.2 1) +
    l.countP (fun t => t.1 2 != t.2 2) +
    l.countP (fun t => t.1 3 != t.2 3) +
    l.countP (fun t => t.1 4 != t.2 4) +
    l.countP (fun t => t.1 5 != t.2 5) +
    l.countP (fun t => t.1 6 != t.2 6) = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, ne, eq⟩ := h t (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [List.countP_cons, List.length_cons]
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ne, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 5 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 6 (by decide)] <;> omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)] <;> omega



theorem few (q : Fin 52 → Fin 7 → Bool) (good : ordered q) :
    ∃ d, flips d q ≤ 7 := by
  let l := List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)
  have total := incidence l (by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact (good.2 i.castSucc i.succ).mpr (.inl rfl))
  rw [show l.length = 51 from List.length_ofFn] at total
  change flips 0 q + flips 1 q + flips 2 q + flips 3 q + flips 4 q +
    flips 5 q + flips 6 q = 51 at total
  by_contra h
  have large (d : Fin 7) : 8 ≤ flips d q := Nat.lt_of_not_ge (fun low => h ⟨d,low⟩)
  have h0 := large 0
  have h1 := large 1
  have h2 := large 2
  have h3 := large 3
  have h4 := large 4
  have h5 := large 5
  have h6 := large 6
  omega

private theorem two_hits {α : Type} (pred : α → Bool)
    {n : Nat} (f : Fin n → α) (i j : Fin n) (hne : i ≠ j)
    (hi : pred (f i)) (hj : pred (f j)) :
    2 ≤ (List.ofFn f).countP pred := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons]
    let g := fun k : Fin n => f k.succ
    have positive (k : Fin n) (h : pred (f k.succ)) :
        0 < (List.ofFn g).countP pred :=
      List.countP_pos_iff.mpr ⟨g k,List.mem_ofFn.mpr ⟨k,rfl⟩,h⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (hne rfl)
    · rename_i k
      have hk := positive k hj
      dsimp [g] at hk
      rw [if_pos hi]
      omega
    · rename_i k
      have hk := positive k hi
      dsimp [g] at hk
      rw [if_pos hj]
      omega
    · rename_i k l
      have ht := ih g k l (fun e => hne (congrArg Fin.succ e)) hi hj
      dsimp [g] at ht
      omega

private theorem cube_bits (x y : Finset (Fin 7)) :
    adjacent (fun i => decide (i ∈ x)) (fun i => decide (i ∈ y)) ↔
        (Hypercube 7).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  unfold adjacent
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  simp only [decide_eq_decide, Finset.mem_symmDiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hd,hs⟩ j
    by_cases e : j = i
    · subst j; simp only [ne_eq, decide_eq_decide] at hd; tauto
    · specialize hs j e; tauto
  · intro h
    constructor
    · specialize h i; simp only [ne_eq, decide_eq_decide]; tauto
    · intro j e
      specialize h j; tauto

theorem to_case {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (len : p.length = 51)
    (cross : ∀ i : Fin 7, ∃ j k : ℕ, j ≠ k ∧
        (j < p.length ∧ decide (i ∈ p.getVert j) ≠ decide (i ∈ p.getVert (j+1))) ∧
        (k < p.length ∧ decide (i ∈ p.getVert k) ≠ decide (i ∈ p.getVert (k+1)))) :
    ∃ k, 2 ≤ k ∧ k ≤ 7 ∧ Witness k := by
  let q := fun (i : Fin 52) (d : Fin 7) => decide (d ∈ p.getVert i.val)
  have good : ordered q := by
    obtain ⟨inj,edge⟩ := PrefixCuts.path_trace p hp hi
    constructor
    · intro i j e
      apply Fin.ext
      apply inj _ (by omega) _ (by omega)
      ext d
      simpa [q] using congrFun e d
    intro i j
    exact (cube_bits _ _).trans (edge i.val (by omega) j.val (by omega))
  obtain ⟨d,low⟩ := few q good
  refine ⟨flips d q,?_,low,d,q,good,rfl⟩
  unfold flips
  obtain ⟨j,k,ne,⟨hj,ej⟩,⟨hk,ek⟩⟩ := cross d
  apply two_hits _ _ ⟨j,by omega⟩ ⟨k,by omega⟩
  · exact fun e => ne (congrArg Fin.val e)
  · exact bne_iff_ne.mpr ej
  · exact bne_iff_ne.mpr ek

theorem all_three (exclude : ∀ k, 2 ≤ k → k ≤ 7 → ¬ Witness k) :
    H1 ∧ H2 ∧ H3 := by
  have impossible : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H2 := by
    intro a b p hp hi len cross
    obtain ⟨k,lo,up,w⟩ := to_case p hp hi len cross
    exact exclude k lo up w
  refine ⟨?_,?_,?_⟩ <;> intro a b p hp hi len cross <;>
    exact False.elim (impossible p hp hi len cross)
end WordPrefix
