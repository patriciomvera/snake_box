import Extra452
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,18086380463243403264,117458123,5⟩,17942265274630676480)
def values : List Nat := [9234520211389957323, 9236490536226931915, 9252534592719570123, 9254504917556544715, 9279556188338406603, 9810840226205025483, 9828854607534638283, 9855876203153474763, 10420374217407087819, 13843672815442609355, 13855213409746830539, 13857183734583805131, 13864079873658602699, 13866050198495577291, 14431533424561898699, 15142678870352741579, 15144649195189716171, 15144930652986557643]
theorem ready9234520211389957323 : Closed 9234520211389957323 := by
  intro r x y z mark
  exact C24Far.donor581 mark
theorem ready9236490536226931915 : Closed 9236490536226931915 := by
  intro r x y z mark
  exact C24Far.donor583 mark
theorem ready9252534592719570123 : Closed 9252534592719570123 := by
  intro r x y z mark
  have a : Bank [277737757022897355] := add (fun t => kai129 t) empty
  have b := transport (images:=[(9252534592719570123,277737757022897355,43,[(0, 2), (3, 4)])]) a (by decide +kernel)
  exact b 9252534592719570123 (by decide +kernel) mark
theorem ready9254504917556544715 : Closed 9254504917556544715 := by
  intro r x y z mark
  have a : Bank [281102314142716107] := add (fun t => kai133 t) empty
  have b := transport (images:=[(9254504917556544715,281102314142716107,45,[(0, 2), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 9254504917556544715 (by decide +kernel) mark
theorem ready9279556188338406603 : Closed 9279556188338406603 := by
  intro r x y z mark
  exact C24Far.donor623 mark
theorem ready9810840226205025483 : Closed 9810840226205025483 := by
  intro r x y z mark
  exact C24Far.donor830 mark
theorem ready9828854607534638283 : Closed 9828854607534638283 := by
  intro r x y z mark
  have a : Bank [277737756756559051] := add (fun t => kai128 t) empty
  have b := transport (images:=[(9828854607534638283,277737756756559051,43,[(0, 2), (3, 4)])]) a (by decide +kernel)
  exact b 9828854607534638283 (by decide +kernel) mark
theorem ready9855876203153474763 : Closed 9855876203153474763 := by
  intro r x y z mark
  have a : Bank [9279556189412147403] := add (fun t => C24Far.donor626 t) empty
  have b := transport (images:=[(9855876203153474763,9279556189412147403,37,[(1, 3)])]) a (by decide +kernel)
  exact b 9855876203153474763 (by decide +kernel) mark
theorem ready10420374217407087819 : Closed 10420374217407087819 := by
  intro r x y z mark
  have a : Bank [9990412600785028235] := add (fun t => C24Far.donor902 t) empty
  have b := transport (images:=[(10420374217407087819,9990412600785028235,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 10420374217407087819 (by decide +kernel) mark
theorem ready13843672815442609355 : Closed 13843672815442609355 := by
  intro r x y z mark
  exact C24Far.donor1077 mark
theorem ready13855213409746830539 : Closed 13855213409746830539 := by
  intro r x y z mark
  have a : Bank [9279556188455847115] := add (fun t => C24Far.donor624 t) empty
  have b := transport (images:=[(13855213409746830539,9279556188455847115,37,[(1, 3)])]) a (by decide +kernel)
  exact b 13855213409746830539 (by decide +kernel) mark
theorem ready13857183734583805131 : Closed 13857183734583805131 := by
  intro r x y z mark
  have a : Bank [9279556188722185419] := add (fun t => C24Far.donor625 t) empty
  have b := transport (images:=[(13857183734583805131,9279556188722185419,37,[(1, 3)])]) a (by decide +kernel)
  exact b 13857183734583805131 (by decide +kernel) mark
theorem ready13864079873658602699 : Closed 13864079873658602699 := by
  intro r x y z mark
  have a : Bank [9240923834877517963] := add (fun t => C24Far.donor585 t) empty
  have b := transport (images:=[(13864079873658602699,9240923834877517963,43,[(0, 1)])]) a (by decide +kernel)
  exact b 13864079873658602699 (by decide +kernel) mark
theorem ready13866050198495577291 : Closed 13866050198495577291 := by
  intro r x y z mark
  have a : Bank [9240923834760077451] := add (fun t => C24Far.donor584 t) empty
  have b := transport (images:=[(13866050198495577291,9240923834760077451,43,[(0, 1)])]) a (by decide +kernel)
  exact b 13866050198495577291 (by decide +kernel) mark
theorem ready14431533424561898699 : Closed 14431533424561898699 := by
  intro r x y z mark
  have a : Bank [9279556189529587915] := add (fun t => C24Far.donor627 t) empty
  have b := transport (images:=[(14431533424561898699,9279556189529587915,37,[(1, 3)])]) a (by decide +kernel)
  exact b 14431533424561898699 (by decide +kernel) mark
theorem ready15142678870352741579 : Closed 15142678870352741579 := by
  intro r x y z mark
  have a : Bank [10476651691245585611] := add (fun t => C24Far.donor913 t) empty
  have b := transport (images:=[(15142678870352741579,10476651691245585611,36,[(1, 5), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15142678870352741579 (by decide +kernel) mark
theorem ready15144649195189716171 : Closed 15144649195189716171 := by
  intro r x y z mark
  have a : Bank [10478903473879401675] := add (fun t => C24Far.donor914 t) empty
  have b := transport (images:=[(15144649195189716171,10478903473879401675,36,[(1, 5), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15144649195189716171 (by decide +kernel) mark
theorem ready15144930652986557643 : Closed 15144930652986557643 := by
  intro r x y z mark
  have a : Bank [10460889092549788875] := add (fun t => C24Far.donor908 t) empty
  have b := transport (images:=[(15144930652986557643,10460889092549788875,36,[(1, 5), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15144930652986557643 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9234520211389957323 h) ?_
  refine add (fun h => ready9236490536226931915 h) ?_
  refine add (fun h => ready9252534592719570123 h) ?_
  refine add (fun h => ready9254504917556544715 h) ?_
  refine add (fun h => ready9279556188338406603 h) ?_
  refine add (fun h => ready9810840226205025483 h) ?_
  refine add (fun h => ready9828854607534638283 h) ?_
  refine add (fun h => ready9855876203153474763 h) ?_
  refine add (fun h => ready10420374217407087819 h) ?_
  refine add (fun h => ready13843672815442609355 h) ?_
  refine add (fun h => ready13855213409746830539 h) ?_
  refine add (fun h => ready13857183734583805131 h) ?_
  refine add (fun h => ready13864079873658602699 h) ?_
  refine add (fun h => ready13866050198495577291 h) ?_
  refine add (fun h => ready14431533424561898699 h) ?_
  refine add (fun h => ready15142678870352741579 h) ?_
  refine add (fun h => ready15144649195189716171 h) ?_
  refine add (fun h => ready15144930652986557643 h) ?_
  exact empty
end C24Bank.F020
