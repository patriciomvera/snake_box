module
public import Lean
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Tactic.Tauto
import Bridge

open SimpleGraph symmDiff
#check Q7PairAdapter.pairing
#print axioms Q7PairAdapter.pairing

/- Both input propositions are copied from the pinned Root.lean. The
   conclusion unfolds only the four named definitions in PinnedSlice.
   The guard checks that all three match the imported names. -/
public theorem parentFromMinimum (lo : (
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (2 ≤ c 0 ∧ c 0 ≤ 4)))) (hi : (
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (5 ≤ c 0 ∧ c 0 ≤ 7 ∧
       (c 0 = 7 → ∃ a b : Fin 7, ∀ i,
         c i = 7 + (if i = a then 1 else 0) + (if i = b then 1 else 0)))))) :
    let G : SimpleGraph (Finset (Fin 7)) := fromRel fun a b => (a ∆ b).card = 1
    sSup {k : ℕ | ∃ S : Subgraph G, S.IsInduced ∧
      ∃ u v : Finset (Fin 7), ∃ p : G.Walk u v, p.IsPath ∧ S = p.toSubgraph ∧ p.length = k} ≤ 50 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.main Q7PairAdapter.pairing (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.main lo hi)
#oma_guard reduction parentFromMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2
#print axioms parentFromMinimum
