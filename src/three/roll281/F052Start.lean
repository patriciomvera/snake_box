import Extra452
namespace C24Bank.F052
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,13474698840715042816,1191198923,5⟩,13330583652102316032)
def values : List Nat := [9279556189412147403, 9279558388435402955, 9423673575974387915, 9855876204227215563, 9855878403250471115, 9855913518903083211, 10420374218480828619]
theorem ready9279556189412147403 : Closed 9279556189412147403 := by
  intro r x y z mark
  exact C24Far.donor626 mark
theorem ready9279558388435402955 : Closed 9279558388435402955 := by
  intro r x y z mark
  have a : Bank [9279556189529587915] := add (fun t => C24Far.donor627 t) empty
  have b := transport (images:=[(9279558388435402955,9279556189529587915,49,[])]) a (by decide +kernel)
  exact b 9279558388435402955 (by decide +kernel) mark
theorem ready9423673575974387915 : Closed 9423673575974387915 := by
  intro r x y z mark
  exact C24Far.donor727 mark
theorem ready9855876204227215563 : Closed 9855876204227215563 := by
  intro r x y z mark
  have a : Bank [9279556188338406603] := add (fun t => C24Far.donor623 t) empty
  have b := transport (images:=[(9855876204227215563,9279556188338406603,49,[])]) a (by decide +kernel)
  exact b 9855876204227215563 (by decide +kernel) mark
theorem ready9855878403250471115 : Closed 9855878403250471115 := by
  intro r x y z mark
  have a : Bank [9279556188455847115] := add (fun t => C24Far.donor624 t) empty
  have b := transport (images:=[(9855878403250471115,9279556188455847115,49,[])]) a (by decide +kernel)
  exact b 9855878403250471115 (by decide +kernel) mark
theorem ready9855913518903083211 : Closed 9855913518903083211 := by
  intro r x y z mark
  have a : Bank [9279556188722185419] := add (fun t => C24Far.donor625 t) empty
  have b := transport (images:=[(9855913518903083211,9279556188722185419,49,[])]) a (by decide +kernel)
  exact b 9855913518903083211 (by decide +kernel) mark
theorem ready10420374218480828619 : Closed 10420374218480828619 := by
  intro r x y z mark
  have a : Bank [9990446685645489291] := add (fun t => C24Far.donor903 t) empty
  have b := transport (images:=[(10420374218480828619,9990446685645489291,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 10420374218480828619 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9279556189412147403 h) ?_
  refine add (fun h => ready9279558388435402955 h) ?_
  refine add (fun h => ready9423673575974387915 h) ?_
  refine add (fun h => ready9855876204227215563 h) ?_
  refine add (fun h => ready9855878403250471115 h) ?_
  refine add (fun h => ready9855913518903083211 h) ?_
  refine add (fun h => ready10420374218480828619 h) ?_
  exact empty
end C24Bank.F052
