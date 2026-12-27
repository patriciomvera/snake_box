import Std
namespace Batch
def encode (v x y : Nat) := (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat
theorem digits001247 : encode 36 40 48 = [0, 0, 1, 2, 4, 7] := by decide
theorem digits003356 : encode 28 44 48 = [0, 0, 3, 3, 5, 6] := by decide
theorem digits012347 : encode 42 44 48 = [0, 1, 2, 3, 4, 7] := by decide
theorem digits333356 : encode 31 47 48 = [3, 3, 3, 3, 5, 6] := by decide
theorem digits012556 : encode 26 36 56 = [0, 1, 2, 5, 5, 6] := by decide
theorem digits033355 : encode 62 14 48 = [0, 3, 3, 3, 5, 5] := by decide
theorem digits112466 : encode 3 52 56 = [1, 1, 2, 4, 6, 6] := by decide
theorem digits123555 : encode 61 6 56 = [1, 2, 3, 5, 5, 5] := by decide
end Batch
