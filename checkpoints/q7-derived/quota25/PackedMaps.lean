import Total25
namespace Q6TwoAxis.Mid25
-- Back references and literal blocks reconstruct a packed word.
-- None of the coverage proofs depend on trusting the compressor.
def inflate25 : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, code, x =>
    let n := (code % 256)+1
    let b := 8*n
    let start := code >>> 9
    let back := code.testBit 8
    let source := if back then x >>> (8*(start%65536)) else start
    let rest := start >>> (if back then 16 else b)
    inflate25 k rest ((x <<< b) ||| (source % (1 <<< b)))

def bytes25 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x%256) :: bytes25 n (x >>> 8)

def refs25 (size blocks data : Nat) := bytes25 size (inflate25 blocks data 0)
end Q6TwoAxis.Mid25
