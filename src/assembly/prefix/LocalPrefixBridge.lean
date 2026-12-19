import PrefixTrace
import CountTransport

/- Local integration only. CountTransport imports the private crossing definitions. -/
namespace LocalPrefixBridge
open SimpleGraph Finset SnakeInBox symmDiff SnakeCut SnakeOneCrossing
open SnakeAllCrossings SnakeCrossingCaps
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1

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
    wordAdj (fun i => decide (i ∈ x)) (fun i => decide (i ∈ y)) ↔
        (Hypercube 7).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  unfold wordAdj FlipAt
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
    ∃ k, 2 ≤ k ∧ k ≤ 7 ∧ CaseWitness k := by
  let q := fun (i : Fin 52) (d : Fin 7) => decide (d ∈ p.getVert i.val)
  have good : Ordered (@wordAdj 7) q := by
    obtain ⟨inj,edge⟩ := PrefixCuts.path_trace p hp hi
    constructor
    · intro i j e
      apply Fin.ext
      apply inj _ (by omega) _ (by omega)
      ext d
      simpa [q] using congrFun e d
    intro i j
    exact (cube_bits _ _).trans (edge i.val (by omega) j.val (by omega))
  obtain ⟨d,low⟩ := few_crossings q good
  refine ⟨count d q,?_,low,d,q,good,rfl⟩
  rw [portable_count]
  obtain ⟨j,k,ne,⟨hj,ej⟩,⟨hk,ek⟩⟩ := cross d
  apply two_hits _ _ ⟨j,by omega⟩ ⟨k,by omega⟩
  · exact fun e => ne (congrArg Fin.val e)
  · exact bne_iff_ne.mpr ej
  · exact bne_iff_ne.mpr ek

theorem all_three (exclude : ∀ k, 2 ≤ k → k ≤ 7 → ¬ CaseWitness k) :
    H1 ∧ H2 ∧ H3 := by
  have impossible : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H2 := by
    intro a b p hp hi len cross
    obtain ⟨k,lo,up,w⟩ := to_case p hp hi len cross
    exact exclude k lo up w
  refine ⟨?_,?_,?_⟩ <;> intro a b p hp hi len cross <;>
    exact False.elim (impossible p hp hi len cross)
end LocalPrefixBridge
#print axioms LocalPrefixBridge.to_case
#print axioms LocalPrefixBridge.all_three
