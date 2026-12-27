import ParentClosed

namespace C3Rank11
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram SnakeForestSearch
  SnakeForestCert C3Rows C3Stem

abbrev Node := State × Nat

def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next literal6 v.1).flatMap fun t => front k (t,excludeSite literal6 t.x v.2)

def below (v : Node) := extremalMasks literal6 11 25 7 v.1 v.2

theorem split_front (k : Nat) (v : Node) {m : Nat}
    (mem : m ∈ extremalMasks literal6 11 25 (7+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ below w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,extremalMasks] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,excludeSite literal6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem

def stems := front 7 (starting literal6,startAvailable literal6)

theorem from_root {m : Nat} (h : m ∈ masks 25 11) : ∃ w ∈ stems, m ∈ below w :=
  split_front 7 (starting literal6,startAvailable literal6) h

end C3Rank11
