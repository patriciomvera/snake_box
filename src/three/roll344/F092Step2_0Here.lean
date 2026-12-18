import F092Step2_0HereAt0
import F092Step2_0HereAt4
import F092Step2_0HereAt8
import F092Step2_0HereAt12
import F092Step2_0HereAt16
namespace C24Bank.F092
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early2_0 : (extremalMasks literal6 11 24 0 v2_0.1 v2_0.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v2_0.2 = [34, 36, 37, 38] ++ [40, 41, 43, 44] ++ [45, 48, 49, 51] ++ [53, 55, 56, 59] ++ [62, 63] by decide +kernel]
  simp only [List.all_append,at2_0_0,at2_0_4,at2_0_8,at2_0_12,at2_0_16,Bool.and_self]
end C24Bank.F092
