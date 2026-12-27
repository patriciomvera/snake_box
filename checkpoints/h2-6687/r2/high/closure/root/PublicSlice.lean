module
public import Spec
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Tactic.Tauto

@[expose] public section
-- Definition-only slice for local checking. See UPSTREAM.lock for the exact sources.
universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n
end SnakeInBox

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1
open SimpleGraph Finset symmDiff SnakeInBox

def H1 : Prop := LongestSnakeInTheBox 6 ≤ 26

def H2 : Prop := LongestSnakeInTheBox 7 ≤ 50

end OMA.R_SnakeInBox_snake_small_dimensions_R1

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2
def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (2 ≤ c 0 ∧ c 0 ≤ 4))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2
