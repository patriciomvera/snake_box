import Extra452
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨28,18086239998489657344,352371851,5⟩,16933318493344890880)
def values : List Nat := [9810840361736651915, 9810874446597112971, 9846306208802194571, 9846340293662655627, 9990412600785028235, 9990446685645489291, 14439414740789806219]
theorem ready9810840361736651915 : Closed 9810840361736651915 := by
  intro r x y z mark
  have a : Bank [9339407984728522891] := add (fun t => C24Far.donor680 t) empty
  have b := transport (images:=[(9810840361736651915,9339407984728522891,63,[(0, 2), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9810840361736651915 (by decide +kernel) mark
theorem ready9810874446597112971 : Closed 9810874446597112971 := by
  intro r x y z mark
  have a : Bank [9339407984728490187] := add (fun t => C24Far.donor679 t) empty
  have b := transport (images:=[(9810874446597112971,9339407984728490187,63,[(0, 2), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9810874446597112971 (by decide +kernel) mark
theorem ready9846306208802194571 : Closed 9846306208802194571 := by
  intro r x y z mark
  exact C24Far.donor857 mark
theorem ready9846340293662655627 : Closed 9846340293662655627 := by
  intro r x y z mark
  exact C24Far.donor859 mark
theorem ready9990412600785028235 : Closed 9990412600785028235 := by
  intro r x y z mark
  exact C24Far.donor902 mark
theorem ready9990446685645489291 : Closed 9990446685645489291 := by
  intro r x y z mark
  exact C24Far.donor903 mark
theorem ready14439414740789806219 : Closed 14439414740789806219 := by
  intro r x y z mark
  exact C24Far.donor1251 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9810840361736651915 h) ?_
  refine add (fun h => ready9810874446597112971 h) ?_
  refine add (fun h => ready9846306208802194571 h) ?_
  refine add (fun h => ready9846340293662655627 h) ?_
  refine add (fun h => ready9990412600785028235 h) ?_
  refine add (fun h => ready9990446685645489291 h) ?_
  refine add (fun h => ready14439414740789806219 h) ?_
  exact empty
end C24Bank.F090
