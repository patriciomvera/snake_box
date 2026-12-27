import Extra452
import Far0096
import Far0178
import Far0101
import Far0183
import Far0186
import Far0269
import Far0380
import Far0388
import Far0400
import Far0432
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨22,5759962584690459648,2958065803,5⟩,5741948186180715520)
def values : List Nat := [263801790608475275, 696100213275001995, 696170564839310475, 768204948873970827, 840260343888643211, 840260412608119947, 840326383305786507, 4722977969941021835, 5263409925225481355, 5263417621806875787, 5270138936387470475, 5272109261224445067, 5307575108289987723, 5379609492324648075, 5451893723196851339]
theorem ready263801790608475275 : Closed 263801790608475275 := by
  intro r x y z mark
  exact C24Far.donor96 mark
theorem ready696100213275001995 : Closed 696100213275001995 := by
  intro r x y z mark
  exact C24Far.donor178 mark
theorem ready696170564839310475 : Closed 696170564839310475 := by
  intro r x y z mark
  have a : Bank [263845614441504907] := add (fun t => C24Far.donor101 t) empty
  have b := transport (images:=[(696170564839310475,263845614441504907,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 696170564839310475 (by decide +kernel) mark
theorem ready768204948873970827 : Closed 768204948873970827 := by
  intro r x y z mark
  exact kai180 mark
theorem ready840260343888643211 : Closed 840260343888643211 := by
  intro r x y z mark
  exact C24Far.donor183 mark
theorem ready840260412608119947 : Closed 840260412608119947 := by
  intro r x y z mark
  exact kai185 mark
theorem ready840326383305786507 : Closed 840326383305786507 := by
  intro r x y z mark
  exact C24Far.donor186 mark
theorem ready4722977969941021835 : Closed 4722977969941021835 := by
  intro r x y z mark
  have a : Bank [2417137159347933323] := add (fun t => C24Far.donor269 t) empty
  have b := transport (images:=[(4722977969941021835,2417137159347933323,55,[(0, 2)])]) a (by decide +kernel)
  exact b 4722977969941021835 (by decide +kernel) mark
theorem ready5263409925225481355 : Closed 5263409925225481355 := by
  intro r x y z mark
  have a : Bank [280800085884814539] := add (fun t => kai132 t) empty
  have b := transport (images:=[(5263409925225481355,280800085884814539,47,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 5263409925225481355 (by decide +kernel) mark
theorem ready5263417621806875787 : Closed 5263417621806875787 := by
  intro r x y z mark
  exact C24Far.donor380 mark
theorem ready5270138936387470475 : Closed 5270138936387470475 := by
  intro r x y z mark
  exact C24Far.donor388 mark
theorem ready5272109261224445067 : Closed 5272109261224445067 := by
  intro r x y z mark
  exact C24Far.donor400 mark
theorem ready5307575108289987723 : Closed 5307575108289987723 := by
  intro r x y z mark
  exact C24Far.donor432 mark
theorem ready5379609492324648075 : Closed 5379609492324648075 := by
  intro r x y z mark
  exact kai439 mark
theorem ready5451893723196851339 : Closed 5451893723196851339 := by
  intro r x y z mark
  exact kai442 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready263801790608475275 h) ?_
  refine add (fun h => ready696100213275001995 h) ?_
  refine add (fun h => ready696170564839310475 h) ?_
  refine add (fun h => ready768204948873970827 h) ?_
  refine add (fun h => ready840260343888643211 h) ?_
  refine add (fun h => ready840260412608119947 h) ?_
  refine add (fun h => ready840326383305786507 h) ?_
  refine add (fun h => ready4722977969941021835 h) ?_
  refine add (fun h => ready5263409925225481355 h) ?_
  refine add (fun h => ready5263417621806875787 h) ?_
  refine add (fun h => ready5270138936387470475 h) ?_
  refine add (fun h => ready5272109261224445067 h) ?_
  refine add (fun h => ready5307575108289987723 h) ?_
  refine add (fun h => ready5379609492324648075 h) ?_
  refine add (fun h => ready5451893723196851339 h) ?_
  exact empty
end C24Bank.F234
