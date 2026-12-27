import Extra452
import Far0189
import Far0400
import Far0396
import Far0397
namespace C24Bank.F111
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,13474558378104586240,1191231627,5⟩,13330443189491859456)
def values : List Nat := [1210129388389056651, 9267043970426388619, 9267051667007783051, 9267059363589177483, 9267069121754873995, 9807475925710848139, 9807491318873637003, 9825208849243619467, 9825224242406408331, 9837861960336588939, 9837878590449959051, 9837896045197049995, 9855876204227248267, 9855878403250503819, 9855913518903115915, 10419709151385010315]
theorem ready1210129388389056651 : Closed 1210129388389056651 := by
  intro r x y z mark
  exact C24Far.donor189 mark
theorem ready9267043970426388619 : Closed 9267043970426388619 := by
  intro r x y z mark
  exact C24Far.donor598 mark
theorem ready9267051667007783051 : Closed 9267051667007783051 := by
  intro r x y z mark
  exact C24Far.donor604 mark
theorem ready9267059363589177483 : Closed 9267059363589177483 := by
  intro r x y z mark
  exact C24Far.donor606 mark
theorem ready9267069121754873995 : Closed 9267069121754873995 := by
  intro r x y z mark
  exact C24Far.donor608 mark
theorem ready9807475925710848139 : Closed 9807475925710848139 := by
  intro r x y z mark
  have a : Bank [9335168662848454795] := add (fun t => C24Far.donor667 t) empty
  have b := transport (images:=[(9807475925710848139,9335168662848454795,63,[(0, 2), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9807475925710848139 (by decide +kernel) mark
theorem ready9807491318873637003 : Closed 9807491318873637003 := by
  intro r x y z mark
  have a : Bank [9335186117595545739] := add (fun t => C24Far.donor668 t) empty
  have b := transport (images:=[(9807491318873637003,9335186117595545739,63,[(0, 2), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9807491318873637003 (by decide +kernel) mark
theorem ready9825208849243619467 : Closed 9825208849243619467 := by
  intro r x y z mark
  exact C24Far.donor840 mark
theorem ready9825224242406408331 : Closed 9825224242406408331 := by
  intro r x y z mark
  exact C24Far.donor841 mark
theorem ready9837861960336588939 : Closed 9837861960336588939 := by
  intro r x y z mark
  have a : Bank [5272109261224445067] := add (fun t => C24Far.donor400 t) empty
  have b := transport (images:=[(9837861960336588939,5272109261224445067,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837861960336588939 (by decide +kernel) mark
theorem ready9837878590449959051 : Closed 9837878590449959051 := by
  intro r x y z mark
  have a : Bank [5272109258540102795] := add (fun t => C24Far.donor396 t) empty
  have b := transport (images:=[(9837878590449959051,5272109258540102795,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837878590449959051 (by decide +kernel) mark
theorem ready9837896045197049995 : Closed 9837896045197049995 := by
  intro r x y z mark
  have a : Bank [5272109259076969611] := add (fun t => C24Far.donor397 t) empty
  have b := transport (images:=[(9837896045197049995,5272109259076969611,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837896045197049995 (by decide +kernel) mark
theorem ready9855876204227248267 : Closed 9855876204227248267 := by
  intro r x y z mark
  have a : Bank [9279556188455847115] := add (fun t => C24Far.donor624 t) empty
  have b := transport (images:=[(9855876204227248267,9279556188455847115,20,[(1, 3)])]) a (by decide +kernel)
  exact b 9855876204227248267 (by decide +kernel) mark
theorem ready9855878403250503819 : Closed 9855878403250503819 := by
  intro r x y z mark
  exact C24Far.donor869 mark
theorem ready9855913518903115915 : Closed 9855913518903115915 := by
  intro r x y z mark
  have a : Bank [9846869142413549707] := add (fun t => C24Far.donor864 t) empty
  have b := transport (images:=[(9855913518903115915,9846869142413549707,38,[(0, 3), (1, 3)])]) a (by decide +kernel)
  exact b 9855913518903115915 (by decide +kernel) mark
theorem ready10419709151385010315 : Closed 10419709151385010315 := by
  intro r x y z mark
  exact C24Far.donor904 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready1210129388389056651 h) ?_
  refine add (fun h => ready9267043970426388619 h) ?_
  refine add (fun h => ready9267051667007783051 h) ?_
  refine add (fun h => ready9267059363589177483 h) ?_
  refine add (fun h => ready9267069121754873995 h) ?_
  refine add (fun h => ready9807475925710848139 h) ?_
  refine add (fun h => ready9807491318873637003 h) ?_
  refine add (fun h => ready9825208849243619467 h) ?_
  refine add (fun h => ready9825224242406408331 h) ?_
  refine add (fun h => ready9837861960336588939 h) ?_
  refine add (fun h => ready9837878590449959051 h) ?_
  refine add (fun h => ready9837896045197049995 h) ?_
  refine add (fun h => ready9855876204227248267 h) ?_
  refine add (fun h => ready9855878403250503819 h) ?_
  refine add (fun h => ready9855913518903115915 h) ?_
  refine add (fun h => ready10419709151385010315 h) ?_
  exact empty
end C24Bank.F111
