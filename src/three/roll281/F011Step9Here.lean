import F011Step9HereAt0
import F011Step9HereAt4
import F011Step9HereAt8
import F011Step9HereAt12
import F011Step9HereAt16
import F011Step9HereAt20
namespace C24Bank.F011
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v9.2 = [18, 25, 26, 27] ++ [31, 34, 40, 41] ++ [42, 43, 47, 48] ++ [50, 51, 54, 56] ++ [57, 58, 59, 62] ++ [63] by decide +kernel]
  simp only [List.all_append,at9_0,at9_4,at9_8,at9_12,at9_16,at9_20,Bool.and_self]
end C24Bank.F011
