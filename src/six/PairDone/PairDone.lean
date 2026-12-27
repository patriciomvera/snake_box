import R21Closed
import R7Closed
import DonorSix
namespace Higher
theorem donorSixChecked : Banned 6 [0,31,11,40,12,48] :=
  donorSixOfSeven bannedSixR7
theorem sixOpenFive (rest : Left 6 fiveSix [0,31,11,40,12,48]) : open6 :=
  open6AfterPair bannedSixR21 bannedSixR7 donorSixChecked rest
theorem sixOfFive (rest : Left 6 fiveSix [0,31,11,40,12,48]) :
    ¬ SnakeAllCrossings.CaseWitness 6 := reduce6 donorSixChecked (sixOpenFive rest)
theorem listFive : fiveSix = [[0,40,48,7],[0,40,48,9],[0,40,48,11],
    [0,40,48,25],[0,40,48,33]] := rfl
#check bannedSixR21
#check bannedSixR7
#check donorSixChecked
#check sixOfFive
#print axioms bannedSixR21
#print axioms bannedSixR7
#print axioms donorSixChecked
#print axioms sixOpenFive
#print axioms sixOfFive
#print axioms listFive
