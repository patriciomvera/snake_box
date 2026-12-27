import Extra452
import Far0353
import Far0349
namespace C24Bank.F022
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,18086380463243403264,72057594121831627,6⟩,16789061196072361984)
def values : List Nat := [9304026938419987659, 9339492783338054859, 9483606871902282955, 9483624326649373899, 10461468535325484235, 10479482916655097035, 11609869945486197963, 13915598607638086859, 14079547883818869963, 14081799666452686027]
theorem ready9304026938419987659 : Closed 9304026938419987659 := by
  intro r x y z mark
  exact C24Far.donor631 mark
theorem ready9339492783338054859 : Closed 9339492783338054859 := by
  intro r x y z mark
  exact C24Far.donor686 mark
theorem ready9483606871902282955 : Closed 9483606871902282955 := by
  intro r x y z mark
  exact C24Far.donor786 mark
theorem ready9483624326649373899 : Closed 9483624326649373899 := by
  intro r x y z mark
  exact C24Far.donor792 mark
theorem ready10461468535325484235 : Closed 10461468535325484235 := by
  intro r x y z mark
  exact C24Far.donor912 mark
theorem ready10479482916655097035 : Closed 10479482916655097035 := by
  intro r x y z mark
  have a : Bank [4856759466297938123] := add (fun t => C24Far.donor353 t) empty
  have b := transport (images:=[(10479482916655097035,4856759466297938123,45,[(0, 2), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 10479482916655097035 (by decide +kernel) mark
theorem ready11609869945486197963 : Closed 11609869945486197963 := by
  intro r x y z mark
  exact C24Far.donor1030 mark
theorem ready13915598607638086859 : Closed 13915598607638086859 := by
  intro r x y z mark
  exact C24Far.donor1116 mark
theorem ready14079547883818869963 : Closed 14079547883818869963 := by
  intro r x y z mark
  exact C24Far.donor1226 mark
theorem ready14081799666452686027 : Closed 14081799666452686027 := by
  intro r x y z mark
  have a : Bank [4856196653783470283] := add (fun t => C24Far.donor349 t) empty
  have b := transport (images:=[(14081799666452686027,4856196653783470283,57,[(1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 14081799666452686027 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9304026938419987659 h) ?_
  refine add (fun h => ready9339492783338054859 h) ?_
  refine add (fun h => ready9483606871902282955 h) ?_
  refine add (fun h => ready9483624326649373899 h) ?_
  refine add (fun h => ready10461468535325484235 h) ?_
  refine add (fun h => ready10479482916655097035 h) ?_
  refine add (fun h => ready11609869945486197963 h) ?_
  refine add (fun h => ready13915598607638086859 h) ?_
  refine add (fun h => ready14079547883818869963 h) ?_
  refine add (fun h => ready14081799666452686027 h) ?_
  exact empty
end C24Bank.F022
