import Children
import CountTransport
import CertifiedCrossings

/- Local integration against the checked parent and counts reduction.
   Reuse its public path_trace. The cube conversion specializes the
   adjacency argument in LocalPrefixBridge to dimension six. -/
namespace Q7PairAdapter
open SimpleGraph Finset SnakeInBox symmDiff SnakeCut SnakeOneCrossing
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2

private theorem cube_adj (x y : Finset (Fin 6)) :
    (Hypercube 6).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private def bits (x : Finset (Fin 6)) : Word 6 := fun i => decide (i ∈ x)

private theorem bits_inj {x y : Finset (Fin 6)} (h : bits x = bits y) : x = y := by
  ext i
  simpa only [bits, decide_eq_decide] using congrFun h i

private theorem cube_bits (x y : Finset (Fin 6)) :
    wordAdj (bits x) (bits y) ↔ (Hypercube 6).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  unfold bits wordAdj FlipAt
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  simp only [decide_eq_decide, Finset.mem_symmDiff, Finset.mem_singleton]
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

private def vertices {s a : Finset (Fin 6)} (p : (Hypercube 6).Walk s a) :
    Fin (p.length + 1) → Word 6 := fun i => bits (p.getVert i.val)

private theorem ordered_path {s a : Finset (Fin 6)} (p : (Hypercube 6).Walk s a)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) :
    Ordered (@wordAdj 6) (vertices p) := by
  obtain ⟨inj,edge⟩ := path_trace p hp hi
  constructor
  · intro i j e
    apply Fin.ext
    exact inj i.val (by omega) j.val (by omega) (bits_inj e)
  · intro i j
    exact (cube_bits (p.getVert i.val) (p.getVert j.val)).trans
      (edge i.val (by omega) j.val (by omega))

private theorem to_pair {s a b : Finset (Fin 6)}
    (l : (Hypercube 6).Walk s a) (r : (Hypercube 6).Walk s b)
    (hl : l.IsPath) (hli : l.toSubgraph.IsInduced)
    (hr : r.IsPath) (hri : r.toSubgraph.IsInduced)
    (disj : ∀ x ∈ l.support, x ∈ r.support → x = s) :
    RootedPair 6 l.length r.length := by
  refine ⟨vertices l, vertices r, ordered_path l hl hli, ordered_path r hr hri, ?_⟩
  intro i j
  change bits (l.getVert i.val) = bits (r.getVert j.val) ↔ _
  constructor
  · intro e
    have eq := bits_inj e
    have el := disj _ (l.getVert_mem_support i.val)
      (by rw [eq]; exact r.getVert_mem_support j.val)
    have er := eq.symm.trans el
    exact ⟨(path_trace l hl hli).1 i.val (by omega) 0 (by omega) (el.trans l.getVert_zero.symm),
      (path_trace r hr hri).1 j.val (by omega) 0 (by omega) (er.trans r.getVert_zero.symm)⟩
  · rintro ⟨hi,hj⟩
    rw [hi,hj,l.getVert_zero,r.getVert_zero]

private theorem shorten {a b m n : ℕ} (p : RootedPair 6 a b)
    (ha : m ≤ a) (hb : n ≤ b) : RootedPair 6 m n := by
  obtain ⟨l,r,hl,hr,cross⟩ := p
  let L : Fin (m+1) → Fin (a+1) := fun i => ⟨i.val,by omega⟩
  let R : Fin (n+1) → Fin (b+1) := fun i => ⟨i.val,by omega⟩
  refine ⟨l ∘ L, r ∘ R, ⟨?_,?_⟩, ⟨?_,?_⟩, fun i j => cross (L i) (R j)⟩
  · intro i j e
    have h : L i = L j := hl.1 e
    have he := congrArg Fin.val h
    exact Fin.ext he
  · exact fun i j => hl.2 (L i) (L j)
  · intro i j e
    have h : R i = R j := hr.1 e
    have he := congrArg Fin.val h
    exact Fin.ext he
  · exact fun i j => hr.2 (R i) (R j)

theorem pairing_of_exclusions (cap : SnakeCrossingCaps.CapSix)
    (no26 : ¬ RootedPair 6 26 24) (no25 : ¬ RootedPair 6 25 25) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H1 := by
  intro u v h
  obtain ⟨s,a,b,l,r,hl,hli,hr,hri,rfl,rfl,disj⟩ := h
  have pair := to_pair l r hl hli hr hri disj
  have cl := cap l.length (vertices l) (ordered_path l hl hli)
  have cr := cap r.length (vertices r) (ordered_path r hr hri)
  by_contra bad
  by_cases le : 26 ≤ l.length
  · exact no26 (shorten pair le (by omega))
  by_cases re : 26 ≤ r.length
  · exact no26 (shorten (rooted_pair_swap pair) re (by omega))
  exact no25 (shorten pair (by omega) (by omega))

#print axioms pairing_of_exclusions
end Q7PairAdapter

namespace Q7PairAdapter

theorem pairing : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H1 :=
  pairing_of_exclusions CertifiedCrossings.q6Cap noUnfoldedPair26 noUnfoldedPair25

#check pairing
#print axioms pairing
end Q7PairAdapter

/- Local adapter only. Root contains the crossing-count reduction checked on
   the definition slice. CountTransport supplies the actual CaseWitness. -/
namespace Q7Integration
open SnakeAllCrossings
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2

theorem two (h : ¬ CaseWitness 2) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact h ((portable_cases 2).mpr ⟨0,p,ordered,e⟩)

theorem three (h : ¬ CaseWitness 3) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact h ((portable_cases 3).mpr ⟨0,p,ordered,e⟩)

theorem four (h : ¬ CaseWitness 4) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact h ((portable_cases 4).mpr ⟨0,p,ordered,e⟩)

theorem five (h : ¬ CaseWitness 5) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact h ((portable_cases 5).mpr ⟨0,p,ordered,e⟩)

theorem six (h : ¬ CaseWitness 6) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact h ((portable_cases 6).mpr ⟨0,p,ordered,e⟩)

theorem seven (h : ¬ CaseWitness 7) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨p, ordered, _, _, e, _⟩
  exact h ((portable_cases 7).mpr ⟨0,p,ordered,e⟩)

theorem conditional_bound
    (pair : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H1)
    (h2 : ¬ CaseWitness 2) (h3 : ¬ CaseWitness 3) (h4 : ¬ CaseWitness 4)
    (h5 : ¬ CaseWitness 5) (h6 : ¬ CaseWitness 6) (h7 : ¬ CaseWitness 7) :
    SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.main pair
    (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.main
      (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.main
        (two h2) (three h3) (four h4))
      (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.main (five h5) (six h6) (seven h7)))

#print axioms two
#print axioms three
#print axioms four
#print axioms five
#print axioms six
#print axioms seven
#check conditional_bound
#print axioms conditional_bound
end Q7Integration

open SnakeAllCrossings
theorem h2_of_six_exclusions
    (h2 : ¬ CaseWitness 2) (h3 : ¬ CaseWitness 3) (h4 : ¬ CaseWitness 4)
    (h5 : ¬ CaseWitness 5) (h6 : ¬ CaseWitness 6) (h7 : ¬ CaseWitness 7) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 :=
  Q7Integration.conditional_bound Q7PairAdapter.pairing h2 h3 h4 h5 h6 h7
#check h2_of_six_exclusions
#print axioms h2_of_six_exclusions
