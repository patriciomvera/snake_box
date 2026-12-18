import Roll318
import Heavy25Closed
namespace C24Bank
open SnakeAllCrossings SnakeCross3Completion C24

theorem three_of_remaining
    (classify : Partition26) (single : SingletonBlocked) (balanced : BalancedBlocked)
    (rest : ∀ i ∈ pending30, PacketClosed (snapshotNode i) 0) :
    ¬ CaseWitness 3 :=
  SnakeQ7Assembly.crossing3_of_24_and_26 classify single balanced (of_pending30 rest)

#print axioms three_of_remaining
end C24Bank
