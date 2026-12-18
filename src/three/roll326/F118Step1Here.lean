import F118Step1HereAt0
import F118Step1HereAt4
import F118Step1HereAt8
import F118Step1HereAt12
import F118Step1HereAt16
namespace C24Bank.F118
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early1 : (extremalMasks literal6 12 24 0 v1.1 v1.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v1.2 = [34, 36, 37, 38] ++ [40, 41, 42, 43] ++ [44, 45, 48, 49] ++ [50, 51, 55, 56] ++ [58, 60, 63] by decide +kernel]
  simp only [List.all_append,at1_0,at1_4,at1_8,at1_12,at1_16,Bool.and_self]
end C24Bank.F118
