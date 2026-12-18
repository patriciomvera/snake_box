import F002Step3_0HereAt0
import F002Step3_0HereAt4
import F002Step3_0HereAt8
import F002Step3_0HereAt12
import F002Step3_0HereAt16
namespace C24Bank.F002
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early3_0 : (extremalMasks literal6 11 24 0 v3_0.1 v3_0.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v3_0.2 = [18, 24, 26, 27] ++ [34, 40, 41, 42] ++ [43, 47, 49, 50] ++ [51, 55, 56, 57] ++ [58, 59, 62, 63] by decide +kernel]
  simp only [List.all_append,at3_0_0,at3_0_4,at3_0_8,at3_0_12,at3_0_16,Bool.and_self]
end C24Bank.F002
