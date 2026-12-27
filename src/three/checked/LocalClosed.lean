import Components
import JointA
import JointB
import JointC
import JointD
import JointE

namespace C3Joint
open C3Rows C3Sat SnakeCross3PortColor SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def tested : List Key := (9267043763581407371,34,0,22)::(rowsB ++ rowsC ++ rowsD ++ rowsE)

theorem matches_ledger : residual = tested := by decide +kernel

theorem tested_ok : tested.all (fun (m,x,y,z) => !possible m x y z) = true := by
  simp only [tested,List.all_cons,List.all_append,first,checkedB,checkedC,checkedD,checkedE]
  rfl

theorem local_exclusion {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases shard hm mark with done|pending
  · exact done
  rw [matches_ledger] at pending
  have h : (!possible m x y z) = true := List.all_eq_true.mp tested_ok _ pending
  exact exclude (by simpa using h)

def stem12 :=
  extremalMasks literal6 12 25 5 ⟨29,17293593269630140416,805359755,5⟩ 14987750260380794880

theorem stem12_closed {m x y z : Nat} (hm : m ∈ stem12) (mark : Marked 25 12 m x y z) :
    LightExcluded 0 23 m x y z := by
  have covered := List.all_eq_true.mp Rechecked.Near25P12MaskCoverccc8920e75a5_0 m hm
  exact local_exclusion (List.mem_append_left _ (List.contains_iff_mem.mp covered)) mark

def Outside (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, m ∉ scope → ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → LightExcluded 0 23 m x y z

theorem remaining {s : Nat} (outside : Outside s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases hm : m ∈ scope
  · exact local_exclusion hm mark
  exact outside m mem hm x y z mark fit

theorem lower (outside : ∀ s, s ≤ 12 → Outside s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining (outside s hs))

end C3Joint
