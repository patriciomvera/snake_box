import Cross3Heavy24Closed

namespace SnakeQ7Assembly

theorem crossing3_impossible : ¬ SnakeAllCrossings.CaseWitness 3 :=
  SnakeCross3Completion.case3_from_archived_heavy26
    crossing3_heavy24_blocked crossing3_heavy25_blocked

#print axioms crossing3_impossible
end SnakeQ7Assembly
