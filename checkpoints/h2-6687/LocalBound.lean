import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import CertifiedCrossings
import ThreeClosed
import Q7TwoCrossingsFinal
import Four
import FinalFive
import FinishSix
import FinalSeven

section

open SnakeCut SnakeOneCrossing SnakeAllCrossings

theorem noOrdered52_of_cases
    (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3)
    (c4 : ¬ CaseWitness 4) (c5 : ¬ CaseWitness 5)
    (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w := by
  apply CertifiedCrossings.remaining
  intro k lo hi
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

#check noOrdered52_of_cases
#print axioms noOrdered52_of_cases
end

section
open SnakeCut SnakeOneCrossing SnakeAllCrossings
namespace Integration


variable {V : Type} {g : V → V → Prop}
inductive Chain (g : V → V → Prop) : V → List V → Prop where
  | nil (a) : Chain g a []
  | cons {a b xs} (fresh : a ∉ b::xs)
      (first : ∀ x ∈ b::xs, g a x ↔ x = b)
      (rest : Chain g b xs) : Chain g a (b::xs)

private theorem symmAdj {x y : Word 7} : wordAdj x y ↔ wordAdj y x := by
  constructor <;> rintro ⟨i,ne,h⟩ <;> exact ⟨i,Ne.symm ne,fun j hj => (h j hj).symm⟩

private theorem irrel (x : Word 7) : ¬ wordAdj x x := by
  rintro ⟨_,ne,_⟩
  exact ne rfl

theorem prefixOrdered (code : V → Word 7) (inj : Function.Injective code)
    (adj : ∀ x y, wordAdj (code x) (code y) ↔ g x y)
    (k : Nat) {a : V} {xs : List V} (ch : Chain g a xs) (len : k ≤ xs.length) :
    ∃ p : Fin (k+1) → Word 7, Ordered (@wordAdj 7) p ∧ p 0 = code a ∧
      ∀ i, ∃ x ∈ a::xs, p i = code x := by
  induction k generalizing a xs with
  | zero =>
    refine ⟨fun _ => code a, ⟨fun i j _ => by omega, ?_⟩, rfl, fun _ => ⟨a, by simp, rfl⟩⟩
    intro i j
    have h : i = j := by omega
    subst j
    simp [irrel]
  | succ k ih =>
    cases ch with
    | nil => simp at len
    | @cons a b xs fresh first rest =>
      obtain ⟨p,⟨pi,pa⟩,ph,inside⟩ := ih rest (by simpa using len)
      have different (i) : code a ≠ p i := by
        obtain ⟨x,hx,e⟩ := inside i
        rw [e]
        exact fun eq => fresh ((inj eq).symm ▸ hx)
      have link (i) : wordAdj (code a) (p i) ↔ i = 0 := by
        obtain ⟨x,hx,e⟩ := inside i
        rw [e,adj,first x hx]
        exact ⟨fun h => pi (e.trans ((congrArg code h).trans ph.symm)),
          fun h => inj (e.symm.trans ((congrArg p h).trans ph))⟩
      refine ⟨Fin.cases (code a) p, ⟨?_,?_⟩, rfl, ?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [different,Ne.symm (different _),pi.eq_iff]
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp [irrel]
        · simp only [Fin.cases_zero, Fin.cases_succ, link, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
        · rw [symmAdj]
          simp only [Fin.cases_zero, Fin.cases_succ, link, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
        · simp [pa]
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨a,by simp,rfl⟩
        | succ i =>
          obtain ⟨x,hx,e⟩ := inside i
          exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem upper_of_cases
    (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3)
    (c4 : ¬ CaseWitness 4) (c5 : ¬ CaseWitness 5)
    (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7)
    (code : V → Word 7) (inj : Function.Injective code)
    (adj : ∀ x y, wordAdj (code x) (code y) ↔ g x y)
    {a : V} {xs : List V} (ch : Chain g a xs) : xs.length ≤ 50 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨p,hp,_⟩ := prefixOrdered code inj adj 51 ch h
  exact noOrdered52_of_cases c2 c3 c4 c5 c6 c7 ⟨p,hp⟩
end Integration

namespace Integration
variable {V : Type} (mem : V → Fin 7 → Prop) [∀ a i, Decidable (mem a i)]
def bits (x : V) : Word 7 := fun i => decide (mem x i)
theorem bits_inj (ext : ∀ x y, (∀ i, mem x i ↔ mem y i) → x = y) :
    Function.Injective (bits mem) := by
  intro x y h
  apply ext x y
  intro i
  have hi := congrFun h i
  simpa [bits] using hi

theorem bits_adj (x y : V) :
    wordAdj (bits mem x) (bits mem y) ↔
    ∃ i, ∀ j, (¬ (mem x j ↔ mem y j)) ↔ j = i := by
  constructor
  · rintro ⟨i,ne,same⟩
    refine ⟨i, fun j => ⟨fun h => Classical.byContradiction fun d => h ?_, ?_⟩⟩
    · simpa [bits] using same j d
    · rintro rfl h
      apply ne
      simpa [bits] using h
  · rintro ⟨i,h⟩
    refine ⟨i, fun e => (h i).mpr rfl ?_, fun j d => ?_⟩
    · simpa [bits] using e
    · have he := Classical.byContradiction fun hn => d ((h j).mp hn)
      simpa [bits] using he
end Integration
#print axioms Integration.upper_of_cases
#print axioms Integration.bits_adj
end

section

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1
open SimpleGraph Finset symmDiff SnakeInBox
variable {V : Type} {G : SimpleGraph V}

private theorem no_neighbors_of_not_mem {a b x : V} (p : G.Walk a b)
    (hx : x ∉ p.support) : p.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy))

private theorem start_neighbors {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.toSubgraph.neighborSet a = if p.Nil then ∅ else {p.snd} := by
  cases p with
  | nil => simp [neighborSet_singletonSubgraph]
  | cons h p =>
    rw [Walk.cons_isPath_iff] at hp
    simp [Subgraph.neighborSet_sup, no_neighbors_of_not_mem p hp.2]

private theorem tail_induced {a b c : V} (h : G.Adj a b) (p : G.Walk b c)
    (hp : (Walk.cons h p).IsPath) (hi : (Walk.cons h p).toSubgraph.IsInduced) :
    p.toSubgraph.IsInduced := by
  have ha := ((Walk.cons_isPath_iff h p).mp hp).2
  intro x hx y hy hxy
  have hfull : (Walk.cons h p).toSubgraph.Adj x y :=
    hi ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hx]))
      ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hy])) hxy
  rw [Walk.toSubgraph, Subgraph.sup_adj] at hfull
  refine hfull.resolve_left ?_
  have hxa : x ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hx)
  have hya : y ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hy)
  simp [subgraphOfAdj_adj, Sym2.eq, hxa.symm, hya.symm]

private theorem cube_adj {n : ℕ} (a b : Finset (Fin n)) :
    (SnakeInBox.Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  rw [SnakeInBox.Hypercube, SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

open SnakeAllCrossings Integration
private theorem chain_of_walk {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) :
    ∃ xs, p.support = a :: xs ∧ xs.length = p.length ∧ Integration.Chain G.Adj a xs := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,.nil _⟩
  | @cons a b c h p ih =>
    obtain ⟨ht,ha⟩ := (Walk.cons_isPath_iff h p).mp hp
    obtain ⟨xs,hs,hl,hc⟩ := ih ht (tail_induced h p hp hi)
    refine ⟨b::xs, by simp [hs], by simp [hl], .cons (by rwa [← hs]) ?_ hc⟩
    intro x hx
    constructor
    · intro hax
      have hf := hi (Walk.start_mem_verts_toSubgraph (Walk.cons h p))
        ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [hs,hx])) hax
      change x ∈ (Walk.cons h p).toSubgraph.neighborSet a at hf
      rw [start_neighbors _ hp] at hf
      simpa using hf
    · rintro rfl
      exact h

private def member7 (x : Finset (Fin 7)) (i : Fin 7) := i ∈ x
private instance (x : Finset (Fin 7)) (i : Fin 7) : Decidable (member7 x i) :=
  inferInstanceAs (Decidable (i ∈ x))

private theorem adjacency7 (x y : Finset (Fin 7)) :
    SnakeCut.wordAdj (bits member7 x) (bits member7 y) ↔ (Hypercube 7).Adj x y := by
  rw [bits_adj, cube_adj, Finset.card_eq_one]
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  apply forall_congr'
  intro j
  simp only [member7,Finset.mem_symmDiff,Finset.mem_singleton]
  tauto

theorem H2_of_exclusions (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3)
    (c4 : ¬ CaseWitness 4) (c5 : ¬ CaseWitness 5)
    (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7) : H2 := by
  unfold H2 LongestSnakeInTheBox LongestSnakeInGraph
  apply csSup_le'
  rintro l ⟨S, hi, a, b, p, hp, rfl, rfl⟩
  obtain ⟨xs,_,hl,hc⟩ := chain_of_walk p hp hi
  rw [← hl]
  exact upper_of_cases c2 c3 c4 c5 c6 c7 (bits member7)
    (bits_inj member7 (fun _ _ eq => Finset.ext eq)) adjacency7 hc
#print axioms H2_of_exclusions
end OMA.R_SnakeInBox_snake_small_dimensions_R1
end

section

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1
open SnakeAllCrossings

theorem H2_of_other_cases (two : ¬ CaseWitness 2) (four : ¬ CaseWitness 4)
    (five : ¬ CaseWitness 5) (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) : H2 :=
  H2_of_exclusions two Q7Extend.three_crossings_impossible four five six seven

#check H2_of_other_cases
#print axioms H2_of_other_cases
end OMA.R_SnakeInBox_snake_small_dimensions_R1
end

section

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1

theorem q7_bound : H2 :=
  H2_of_other_cases two_crossings_impossible
    Census.four_crossings_impossible Higher.five_crossings_impossible
    Higher.six_crossings_impossible Higher.seven_crossings_impossible

end OMA.R_SnakeInBox_snake_small_dimensions_R1
end

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1.q7_bound
example : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := OMA.solution
set_option pp.width 240 in
#print axioms OMA.solution
