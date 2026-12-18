import Extra452
import Far0292
import Far0093
import Far0108
import Far0234
import Far0224
namespace C24Bank.F337
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨41,1258599364296971264,9799843786421993611,6⟩,1258563080413254656)
def values : List Nat := [9810840363113415819, 9810874447973876875, 9810910663138116747, 9810910800809854091, 9810944747998577803, 9881754602713683083, 9881824954277991563, 9882387904229315723, 9899820471861417099, 11034780492205687947, 11034957582328693899, 11052724521969947787, 11052794873534256267, 11052971963658306699]
theorem ready9810840363113415819 : Closed 9810840363113415819 := by
  intro r x y z mark
  exact C24Far.donor831 mark
theorem ready9810874447973876875 : Closed 9810874447973876875 := by
  intro r x y z mark
  exact C24Far.donor832 mark
theorem ready9810910663138116747 : Closed 9810910663138116747 := by
  intro r x y z mark
  exact C24Far.donor836 mark
theorem ready9810910800809854091 : Closed 9810910800809854091 := by
  intro r x y z mark
  exact C24Far.donor837 mark
theorem ready9810944747998577803 : Closed 9810944747998577803 := by
  intro r x y z mark
  exact C24Far.donor838 mark
theorem ready9881754602713683083 : Closed 9881754602713683083 := by
  intro r x y z mark
  have a : Bank [2965914423322264715] := add (fun t => C24Far.donor292 t) empty
  have b := transport (images:=[(9881754602713683083,2965914423322264715,34,[(0, 2), (3, 4)])]) a (by decide +kernel)
  exact b 9881754602713683083 (by decide +kernel) mark
theorem ready9881824954277991563 : Closed 9881824954277991563 := by
  intro r x y z mark
  have a : Bank [263775264487805067] := add (fun t => C24Far.donor93 t) empty
  have b := transport (images:=[(9881824954277991563,263775264487805067,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9881824954277991563 (by decide +kernel) mark
theorem ready9882387904229315723 : Closed 9882387904229315723 := by
  intro r x y z mark
  exact C24Far.donor873 mark
theorem ready9899820471861417099 : Closed 9899820471861417099 := by
  intro r x y z mark
  have a : Bank [264980449488573579] := add (fun t => C24Far.donor108 t) empty
  have b := transport (images:=[(9899820471861417099,264980449488573579,12,[(0, 2), (1, 4), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9899820471861417099 (by decide +kernel) mark
theorem ready11034780492205687947 : Closed 11034780492205687947 := by
  intro r x y z mark
  exact C24Far.donor990 mark
theorem ready11034957582328693899 : Closed 11034957582328693899 := by
  intro r x y z mark
  exact C24Far.donor991 mark
theorem ready11052724521969947787 : Closed 11052724521969947787 := by
  intro r x y z mark
  have a : Bank [1282239673976262795] := add (fun t => C24Far.donor234 t) empty
  have b := transport (images:=[(11052724521969947787,1282239673976262795,12,[(0, 4), (1, 5)])]) a (by decide +kernel)
  exact b 11052724521969947787 (by decide +kernel) mark
theorem ready11052794873534256267 : Closed 11052794873534256267 := by
  intro r x y z mark
  have a : Bank [1282169322411954315] := add (fun t => C24Far.donor224 t) empty
  have b := transport (images:=[(11052794873534256267,1282169322411954315,12,[(0, 4), (1, 5)])]) a (by decide +kernel)
  exact b 11052794873534256267 (by decide +kernel) mark
theorem ready11052971963658306699 : Closed 11052971963658306699 := by
  intro r x y z mark
  exact C24Far.donor998 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9810840363113415819 h) ?_
  refine add (fun h => ready9810874447973876875 h) ?_
  refine add (fun h => ready9810910663138116747 h) ?_
  refine add (fun h => ready9810910800809854091 h) ?_
  refine add (fun h => ready9810944747998577803 h) ?_
  refine add (fun h => ready9881754602713683083 h) ?_
  refine add (fun h => ready9881824954277991563 h) ?_
  refine add (fun h => ready9882387904229315723 h) ?_
  refine add (fun h => ready9899820471861417099 h) ?_
  refine add (fun h => ready11034780492205687947 h) ?_
  refine add (fun h => ready11034957582328693899 h) ?_
  refine add (fun h => ready11052724521969947787 h) ?_
  refine add (fun h => ready11052794873534256267 h) ?_
  refine add (fun h => ready11052971963658306699 h) ?_
  exact empty
end C24Bank.F337
