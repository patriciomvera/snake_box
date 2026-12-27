import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic.Tauto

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
