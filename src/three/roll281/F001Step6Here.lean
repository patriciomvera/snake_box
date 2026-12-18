import F001Step6HereAt0
import F001Step6HereAt4
import F001Step6HereAt8
import F001Step6HereAt12
import F001Step6HereAt16
namespace C24Bank.F001
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v6.2 = [20, 34, 36, 37] ++ [40, 41, 42, 43] ++ [47, 48, 49, 51] ++ [52, 53, 54, 55] ++ [56, 60, 62, 63] by decide +kernel]
  simp only [List.all_append,at6_0,at6_4,at6_8,at6_12,at6_16,Bool.and_self]
end C24Bank.F001
