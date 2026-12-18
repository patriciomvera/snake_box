import F172Step8HereAt0
import F172Step8HereAt4
import F172Step8HereAt8
import F172Step8HereAt12
import F172Step8HereAt16
namespace C24Bank.F172
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v8.2 = [34, 36, 37, 38] ++ [40, 41, 42, 43] ++ [44, 46, 48, 49] ++ [50, 51, 55, 56] ++ [57, 60, 63] by decide +kernel]
  simp only [List.all_append,at8_0,at8_4,at8_8,at8_12,at8_16,Bool.and_self]
end C24Bank.F172
