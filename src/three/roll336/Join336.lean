import Total26
import Roll336
import Axes

namespace Q7Axes
open SnakeAllCrossings SnakeCut SnakeOneCrossing SnakeCrossingCaps C24 C24Bank

theorem three_of_packets
    (rest : ∀ i ∈ pending12, PacketClosed (snapshotNode i) 0) :
    ¬ CaseWitness 3 := Q7Extend.three_of_24 (of_pending12 rest)

def PairedTwo : Prop := ∃ (w : Higher.Snake) (a b : Fin 7),
  Ordered (@wordAdj 7) w ∧ a ≠ b ∧ count a w = 2 ∧ count b w = 2

theorem two_of_paired (noPair : ¬ PairedTwo)
    (hi : ∀ k, 3 ≤ k → k ≤ 7 → ¬ CaseWitness k) : ¬ CaseWitness 2 := by
  rintro ⟨a,w,g,h⟩
  obtain ⟨b,ne,e⟩ := paired hi g a h
  exact noPair ⟨w,b,a,g,ne,e,h⟩

theorem reduction (rest : ∀ i ∈ pending12, PacketClosed (snapshotNode i) 0)
    (noPair : ¬ PairedTwo) (four : ¬ CaseWitness 4) (five : ¬ CaseWitness 5)
    (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) :
    ¬ ∃ w : Higher.Snake, Ordered (@wordAdj 7) w := by
  have hi : ∀ k, 3 ≤ k → k ≤ 7 → ¬ CaseWitness k := by
    intro k lo up
    have choices : k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl
    · exact three_of_packets rest
    · exact four
    · exact five
    · exact six
    · exact seven
  apply CertifiedCrossings.remaining
  intro k lo up
  by_cases h : k=2
  · subst k; exact two_of_paired noPair hi
  · exact hi k (by omega) up

#print axioms three_of_packets
#print axioms two_of_paired
#print axioms reduction
end Q7Axes
