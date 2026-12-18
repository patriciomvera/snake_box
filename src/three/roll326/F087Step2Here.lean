import F087Step2HereAt0
import F087Step2HereAt4
import F087Step2HereAt8
import F087Step2HereAt12
import F087Step2HereAt16
namespace C24Bank.F087
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v2.2 = [34, 36, 37, 38] ++ [40, 41, 43, 44] ++ [45, 48, 49, 50] ++ [51, 54, 55, 56] ++ [60, 62, 63] by decide +kernel]
  simp only [List.all_append,at2_0,at2_4,at2_8,at2_12,at2_16,Bool.and_self]
end C24Bank.F087
