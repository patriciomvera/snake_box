import Extra452
namespace C24Bank.F053
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,13474698840715042816,72057595195572427,6⟩,12177379573544001536)
def values : List Nat := [9339492784411795659, 9448143224933736651, 9448160679680827595, 9483046122045857995, 9483063576792948939, 9483470533534179531, 9483487988281270475, 9483606872976023755, 9483624327723114699, 11609869946559938763]
theorem ready9339492784411795659 : Closed 9339492784411795659 := by
  intro r x y z mark
  exact C24Far.donor689 mark
theorem ready9448143224933736651 : Closed 9448143224933736651 := by
  intro r x y z mark
  exact C24Far.donor735 mark
theorem ready9448160679680827595 : Closed 9448160679680827595 := by
  intro r x y z mark
  exact C24Far.donor741 mark
theorem ready9483046122045857995 : Closed 9483046122045857995 := by
  intro r x y z mark
  exact C24Far.donor771 mark
theorem ready9483063576792948939 : Closed 9483063576792948939 := by
  intro r x y z mark
  exact C24Far.donor772 mark
theorem ready9483470533534179531 : Closed 9483470533534179531 := by
  intro r x y z mark
  exact C24Far.donor775 mark
theorem ready9483487988281270475 : Closed 9483487988281270475 := by
  intro r x y z mark
  exact C24Far.donor777 mark
theorem ready9483606872976023755 : Closed 9483606872976023755 := by
  intro r x y z mark
  exact C24Far.donor787 mark
theorem ready9483624327723114699 : Closed 9483624327723114699 := by
  intro r x y z mark
  exact C24Far.donor793 mark
theorem ready11609869946559938763 : Closed 11609869946559938763 := by
  intro r x y z mark
  have a : Bank [9304026938419987659] := add (fun t => C24Far.donor631 t) empty
  have b := transport (images:=[(11609869946559938763,9304026938419987659,37,[(1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 11609869946559938763 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9339492784411795659 h) ?_
  refine add (fun h => ready9448143224933736651 h) ?_
  refine add (fun h => ready9448160679680827595 h) ?_
  refine add (fun h => ready9483046122045857995 h) ?_
  refine add (fun h => ready9483063576792948939 h) ?_
  refine add (fun h => ready9483470533534179531 h) ?_
  refine add (fun h => ready9483487988281270475 h) ?_
  refine add (fun h => ready9483606872976023755 h) ?_
  refine add (fun h => ready9483624327723114699 h) ?_
  refine add (fun h => ready11609869946559938763 h) ?_
  exact empty
end C24Bank.F053
