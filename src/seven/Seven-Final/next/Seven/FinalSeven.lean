import FinalTriples
import SevenParents
import U24a7Closed
import U24a9Closed
import U24a11Closed
import U36a7Closed
import U36a13Closed
import V36a33Closed
import U20a7Closed
import U20a13Closed
import U20a19Closed
import U20a25Closed
import U60a7Closed
import U60a21Closed

namespace Higher
theorem sevenParents : Banned 7 [0,24,40,48] ∧ Banned 7 [0,36,40,48] ∧
      Banned 7 [0,20,40,48] ∧ Banned 7 [0,60,12,48] :=
  Seven.parentBans banTightTriple banTightB
    checkedU24a7
    checkedU24a9
    checkedU24a11
    checkedU36a7
    checkedU36a13
    checkedV36a33
    checkedU20a7
    checkedU20a13
    checkedU20a19
    checkedU20a25
    checkedU60a7
    checkedU60a21
#print axioms sevenParents
theorem seven_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 7 :=
  Seven.allSeven banTightTriple banTightB
    checkedU24a7
    checkedU24a9
    checkedU24a11
    checkedU36a7
    checkedU36a13
    checkedV36a33
    checkedU20a7
    checkedU20a13
    checkedU20a19
    checkedU20a25
    checkedU60a7
    checkedU60a21
#check seven_crossings_impossible
#print axioms seven_crossings_impossible
end Higher
