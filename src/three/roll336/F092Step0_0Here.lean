import F092Step0_0HereAt0
import F092Step0_0HereAt4
import F092Step0_0HereAt8
import F092Step0_0HereAt12
import F092Step0_0HereAt16
namespace C24Bank.F092
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early0_0 : (extremalMasks literal6 11 24 0 v0_0.1 v0_0.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v0_0.2 = [34, 36, 37, 38] ++ [40, 41, 43, 44] ++ [45, 48, 49, 51] ++ [55, 56, 59, 60] ++ [62, 63] by decide +kernel]
  simp only [List.all_append,at0_0_0,at0_0_4,at0_0_8,at0_0_12,at0_0_16,Bool.and_self]
end C24Bank.F092
