import F089Step0HereAt0
import F089Step0HereAt4
import F089Step0HereAt8
import F089Step0HereAt12
import F089Step0HereAt16
namespace C24Bank.F089
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v0.2 = [34, 36, 37, 38] ++ [40, 41, 43, 44] ++ [45, 48, 49, 50] ++ [51, 54, 55, 59] ++ [60, 62, 63] by decide +kernel]
  simp only [List.all_append,at0_0,at0_4,at0_8,at0_12,at0_16,Bool.and_self]
end C24Bank.F089
