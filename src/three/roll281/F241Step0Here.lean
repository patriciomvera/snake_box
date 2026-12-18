import F241Step0HereAt0
import F241Step0HereAt4
import F241Step0HereAt8
import F241Step0HereAt12
import F241Step0HereAt16
namespace C24Bank.F241
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v0.2 = [12, 34, 36, 37] ++ [38, 40, 41, 42] ++ [43, 44, 45, 46] ++ [48, 49, 51, 53] ++ [55, 59, 60, 62] by decide +kernel]
  simp only [List.all_append,at0_0,at0_4,at0_8,at0_12,at0_16,Bool.and_self]
end C24Bank.F241
