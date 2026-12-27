import F002Step3HereAt0
import F002Step3HereAt4
import F002Step3HereAt8
import F002Step3HereAt12
import F002Step3HereAt16
namespace C24Bank.F002
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v3.2 = [18, 24, 26, 27] ++ [34, 40, 41, 42] ++ [43, 47, 49, 50] ++ [51, 55, 56, 57] ++ [58, 59, 62, 63] by decide +kernel]
  simp only [List.all_append,at3_0,at3_4,at3_8,at3_12,at3_16,Bool.and_self]
end C24Bank.F002
