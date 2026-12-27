import F172Step10HereAt0
import F172Step10HereAt4
import F172Step10HereAt8
import F172Step10HereAt12
import F172Step10HereAt16
namespace C24Bank.F172
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early10 : (extremalMasks literal6 12 24 0 v10.1 v10.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v10.2 = [34, 36, 37, 38] ++ [40, 41, 43, 44] ++ [46, 48, 49, 50] ++ [51, 55, 56, 57] ++ [59, 60, 63] by decide +kernel]
  simp only [List.all_append,at10_0,at10_4,at10_8,at10_12,at10_16,Bool.and_self]
end C24Bank.F172
