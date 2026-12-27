import F092Step18HereAt0
import F092Step18HereAt4
import F092Step18HereAt8
import F092Step18HereAt12
import F092Step18HereAt16
namespace C24Bank.F092
open C24 SnakeForestExtremalFast SnakePairLiteral
theorem early18 : (extremalMasks literal6 12 24 0 v18.1 v18.2).all values.contains = true := by
  apply Fast.atStarts
  rw [show Fast.starts v18.2 = [21, 25, 28, 29] ++ [37, 40, 41, 43] ++ [44, 45, 48, 49] ++ [51, 53, 56, 57] ++ [59, 60, 61, 63] by decide +kernel]
  simp only [List.all_append,at18_0,at18_4,at18_8,at18_12,at18_16,Bool.and_self]
end C24Bank.F092
