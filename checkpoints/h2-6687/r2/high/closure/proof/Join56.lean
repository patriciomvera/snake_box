import Families
import CountTransport
import Residual

open SnakeAllCrossings

/- Recover the actual path from either projected geometry, including
   all contacts between layers. Its zeroth bit is the original run word. -/
private theorem fromRuns (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ Wedge.wordAdj (q i) (q j)) ∨
         (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    {k : Nat} (cnt : Wedge.jumps (List.ofFn s) = k) : CaseWitness k := by
  let p : Fin 52 → Fin 7 → Bool := fun i => Fin.cases (motive := fun _ => Bool) (s i) (q i)
  refine (portable_cases k).mpr ⟨0, p, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    exact inj i j (congrFun h 0) (funext fun l => congrFun h l.succ)
  · intro i j
    exact (Wedge.adjAtZero (p i) (p j)).trans (adj i j)
  · rw [← Wedge.bitChangesAt]
    rw [List.ofFn_succ,Wedge.jumps] at cnt
    exact cnt

theorem ofFive (ex : ¬ CaseWitness 5) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 ∧
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  constructor <;> intro s q inj adj a b c d e f _ _ _ _ _ shape <;>
    refine (fun _ => ex (fromRuns s q inj adj ?_)) <;> rw [shape] <;>
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun] <;> decide

theorem ofSix (ex : ¬ CaseWitness 6) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 ∧
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  constructor <;> intro s q inj adj a b c d e f g _ _ _ _ _ _ shape <;>
    refine (fun _ => ex (fromRuns s q inj adj ?_)) <;> rw [shape] <;>
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun] <;> decide

#check ofFive
#print axioms ofFive
#check ofSix
#print axioms ofSix
