import Extra452
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,17221535675491549184,352374923,5⟩,16933305299205357568)
def values : List Nat := [12126829594995380363, 12131332919744843915, 14432672535487500427]
theorem ready12126829594995380363 : Closed 12126829594995380363 := by
  intro r x y z mark
  exact C24Far.donor1069 mark
theorem ready12131332919744843915 : Closed 12131332919744843915 := by
  intro r x y z mark
  have a : Bank [5263364724740096139] := add (fun t => kai376 t) empty
  have b := transport (images:=[(12131332919744843915,5263364724740096139,34,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 12131332919744843915 (by decide +kernel) mark
theorem ready14432672535487500427 : Closed 14432672535487500427 := by
  intro r x y z mark
  exact C24Far.donor1249 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready12126829594995380363 h) ?_
  refine add (fun h => ready12131332919744843915 h) ?_
  refine add (fun h => ready14432672535487500427 h) ?_
  exact empty
end C24Bank.F078
