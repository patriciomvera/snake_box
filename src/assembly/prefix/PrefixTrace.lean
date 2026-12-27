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
