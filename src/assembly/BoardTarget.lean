import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import BoardBridge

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
