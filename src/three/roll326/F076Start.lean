import Extra452
import Far0282
import Far0254
import Far0294
import Far0296
import Far0297
import Far0298
import Far0306
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,14987750260380794880,2305843010019053707,6⟩,5611220651823333376)
def values : List Nat := [2349514873345724555, 2349522569927118987, 2399061186575650955, 2417066806171979915, 2435080929803554955, 2435089708716707979, 2435089983590420619, 2925412675695726731, 2975512885088014475, 2979735009738674315, 2992964608521982091, 2997465871687143563, 2997467933271445643, 3009298661206446219, 3009298936080158859, 7501632847053377675, 7569184779879633035, 7584955882614870155, 7584956157488582795, 7587198886335533195, 7587199161209245835, 11572851725828411531, 11572859422409805963, 11640403658654666891]
theorem ready2349514873345724555 : Closed 2349514873345724555 := by
  intro r x y z mark
  exact kai260 mark
theorem ready2349522569927118987 : Closed 2349522569927118987 := by
  intro r x y z mark
  exact kai261 mark
theorem ready2399061186575650955 : Closed 2399061186575650955 := by
  intro r x y z mark
  exact kai265 mark
theorem ready2417066806171979915 : Closed 2417066806171979915 := by
  intro r x y z mark
  exact kai267 mark
theorem ready2435080929803554955 : Closed 2435080929803554955 := by
  intro r x y z mark
  exact kai270 mark
theorem ready2435089708716707979 : Closed 2435089708716707979 := by
  intro r x y z mark
  exact kai272 mark
theorem ready2435089983590420619 : Closed 2435089983590420619 := by
  intro r x y z mark
  have a : Bank [129246699536568459] := add (fun t => kai41 t) empty
  have b := transport (images:=[(2435089983590420619,129246699536568459,43,[(2, 4)])]) a (by decide +kernel)
  exact b 2435089983590420619 (by decide +kernel) mark
theorem ready2925412675695726731 : Closed 2925412675695726731 := by
  intro r x y z mark
  exact C24Far.donor282 mark
theorem ready2975512885088014475 : Closed 2975512885088014475 := by
  intro r x y z mark
  have a : Bank [1831041333366932619] := add (fun t => C24Far.donor254 t) empty
  have b := transport (images:=[(2975512885088014475,1831041333366932619,51,[(0, 5), (1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 2975512885088014475 (by decide +kernel) mark
theorem ready2979735009738674315 : Closed 2979735009738674315 := by
  intro r x y z mark
  exact C24Far.donor294 mark
theorem ready2992964608521982091 : Closed 2992964608521982091 := by
  intro r x y z mark
  exact C24Far.donor296 mark
theorem ready2997465871687143563 : Closed 2997465871687143563 := by
  intro r x y z mark
  exact C24Far.donor297 mark
theorem ready2997467933271445643 : Closed 2997467933271445643 := by
  intro r x y z mark
  exact C24Far.donor298 mark
theorem ready3009298661206446219 : Closed 3009298661206446219 := by
  intro r x y z mark
  exact C24Far.donor306 mark
theorem ready3009298936080158859 : Closed 3009298936080158859 := by
  intro r x y z mark
  have a : Bank [272095252326928587] := add (fun t => kai114 t) empty
  have b := transport (images:=[(3009298936080158859,272095252326928587,55,[(1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 3009298936080158859 (by decide +kernel) mark
theorem ready7501632847053377675 : Closed 7501632847053377675 := by
  intro r x y z mark
  exact C24Far.donor563 mark
theorem ready7569184779879633035 : Closed 7569184779879633035 := by
  intro r x y z mark
  exact C24Far.donor569 mark
theorem ready7584955882614870155 : Closed 7584955882614870155 := by
  intro r x y z mark
  exact C24Far.donor577 mark
theorem ready7584956157488582795 : Closed 7584956157488582795 := by
  intro r x y z mark
  exact C24Far.donor578 mark
theorem ready7587198886335533195 : Closed 7587198886335533195 := by
  intro r x y z mark
  have a : Bank [1822597084065612939] := add (fun t => kai249 t) empty
  have b := transport (images:=[(7587198886335533195,1822597084065612939,21,[(0, 1), (1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 7587198886335533195 (by decide +kernel) mark
theorem ready7587199161209245835 : Closed 7587199161209245835 := by
  intro r x y z mark
  exact C24Far.donor579 mark
theorem ready11572851725828411531 : Closed 11572851725828411531 := by
  intro r x y z mark
  have a : Bank [9479037560353235083] := add (fun t => C24Far.donor756 t) empty
  have b := transport (images:=[(11572851725828411531,9479037560353235083,37,[(2, 3)])]) a (by decide +kernel)
  exact b 11572851725828411531 (by decide +kernel) mark
theorem ready11572859422409805963 : Closed 11572859422409805963 := by
  intro r x y z mark
  have a : Bank [9622554614070034571] := add (fun t => C24Far.donor812 t) empty
  have b := transport (images:=[(11572859422409805963,9622554614070034571,38,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 11572859422409805963 (by decide +kernel) mark
theorem ready11640403658654666891 : Closed 11640403658654666891 := by
  intro r x y z mark
  exact C24Far.donor1038 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready2349514873345724555 h) ?_
  refine add (fun h => ready2349522569927118987 h) ?_
  refine add (fun h => ready2399061186575650955 h) ?_
  refine add (fun h => ready2417066806171979915 h) ?_
  refine add (fun h => ready2435080929803554955 h) ?_
  refine add (fun h => ready2435089708716707979 h) ?_
  refine add (fun h => ready2435089983590420619 h) ?_
  refine add (fun h => ready2925412675695726731 h) ?_
  refine add (fun h => ready2975512885088014475 h) ?_
  refine add (fun h => ready2979735009738674315 h) ?_
  refine add (fun h => ready2992964608521982091 h) ?_
  refine add (fun h => ready2997465871687143563 h) ?_
  refine add (fun h => ready2997467933271445643 h) ?_
  refine add (fun h => ready3009298661206446219 h) ?_
  refine add (fun h => ready3009298936080158859 h) ?_
  refine add (fun h => ready7501632847053377675 h) ?_
  refine add (fun h => ready7569184779879633035 h) ?_
  refine add (fun h => ready7584955882614870155 h) ?_
  refine add (fun h => ready7584956157488582795 h) ?_
  refine add (fun h => ready7587198886335533195 h) ?_
  refine add (fun h => ready7587199161209245835 h) ?_
  refine add (fun h => ready11572851725828411531 h) ?_
  refine add (fun h => ready11572859422409805963 h) ?_
  refine add (fun h => ready11640403658654666891 h) ?_
  exact empty
end C24Bank.F076
