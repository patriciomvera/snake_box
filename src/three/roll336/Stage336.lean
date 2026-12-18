import BoardTarget
import Join336
open SnakeAllCrossings SnakeCross3Completion
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1

theorem stage_of_two_and_high
    (rest : ∀ i ∈ C24Bank.pending12, C24.PacketClosed (C24.snapshotNode i) 0)
    (two : ¬ CaseWitness 2)
    (four : ¬ CaseWitness 4) (five : ¬ CaseWitness 5) (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) : H2 :=
  H2_of_exclusions two (Q7Axes.three_of_packets rest)
    four five six seven

theorem stage_of_paired_and_high
    (rest : ∀ i ∈ C24Bank.pending12, C24.PacketClosed (C24.snapshotNode i) 0)
    (paired : ¬ Q7Axes.PairedTwo)
    (four : ¬ CaseWitness 4) (five : ¬ CaseWitness 5) (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) : H2 := by
  refine stage_of_two_and_high rest (Q7Axes.two_of_paired paired ?_) four five six seven
  intro k h l
  have e : k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact Q7Axes.three_of_packets rest
  · exact four
  · exact five
  · exact six
  · exact seven
#print axioms stage_of_two_and_high
#print axioms stage_of_paired_and_high
end OMA.R_SnakeInBox_snake_small_dimensions_R1
