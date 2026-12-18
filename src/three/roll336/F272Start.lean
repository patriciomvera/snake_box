import Extra452
import Far0077
import Far0078
import Far0104
import Far0105
import Far0106
import Far0108
import Far0271
import Far0275
import Far0276
import Far0277
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨42,8358535171845132288,4400395355275,6⟩,8358454890316435456)
def values : List Nat := [129248075501835403, 255973387672786059, 255973387674883211, 264883829906379915, 264901284387132555, 264901284653470859, 264945402557535371, 264980449488573579, 1282169580107633803, 2435081189110879371, 2498686699829236875, 2561814197863224459, 2561814197865321611, 4876587028200854667, 4876587165637710987]
theorem ready129248075501835403 : Closed 129248075501835403 := by
  intro r x y z mark
  exact kai51 mark
theorem ready255973387672786059 : Closed 255973387672786059 := by
  intro r x y z mark
  exact C24Far.donor77 mark
theorem ready255973387674883211 : Closed 255973387674883211 := by
  intro r x y z mark
  exact C24Far.donor78 mark
theorem ready264883829906379915 : Closed 264883829906379915 := by
  intro r x y z mark
  exact C24Far.donor104 mark
theorem ready264901284387132555 : Closed 264901284387132555 := by
  intro r x y z mark
  exact C24Far.donor105 mark
theorem ready264901284653470859 : Closed 264901284653470859 := by
  intro r x y z mark
  exact C24Far.donor106 mark
theorem ready264945402557535371 : Closed 264945402557535371 := by
  intro r x y z mark
  exact kai107 mark
theorem ready264980449488573579 : Closed 264980449488573579 := by
  intro r x y z mark
  exact C24Far.donor108 mark
theorem ready1282169580107633803 : Closed 1282169580107633803 := by
  intro r x y z mark
  exact kai227 mark
theorem ready2435081189110879371 : Closed 2435081189110879371 := by
  intro r x y z mark
  exact C24Far.donor271 mark
theorem ready2498686699829236875 : Closed 2498686699829236875 := by
  intro r x y z mark
  exact C24Far.donor275 mark
theorem ready2561814197863224459 : Closed 2561814197863224459 := by
  intro r x y z mark
  exact C24Far.donor276 mark
theorem ready2561814197865321611 : Closed 2561814197865321611 := by
  intro r x y z mark
  exact C24Far.donor277 mark
theorem ready4876587028200854667 : Closed 4876587028200854667 := by
  intro r x y z mark
  exact kai360 mark
theorem ready4876587165637710987 : Closed 4876587165637710987 := by
  intro r x y z mark
  exact kai361 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready129248075501835403 h) ?_
  refine add (fun h => ready255973387672786059 h) ?_
  refine add (fun h => ready255973387674883211 h) ?_
  refine add (fun h => ready264883829906379915 h) ?_
  refine add (fun h => ready264901284387132555 h) ?_
  refine add (fun h => ready264901284653470859 h) ?_
  refine add (fun h => ready264945402557535371 h) ?_
  refine add (fun h => ready264980449488573579 h) ?_
  refine add (fun h => ready1282169580107633803 h) ?_
  refine add (fun h => ready2435081189110879371 h) ?_
  refine add (fun h => ready2498686699829236875 h) ?_
  refine add (fun h => ready2561814197863224459 h) ?_
  refine add (fun h => ready2561814197865321611 h) ?_
  refine add (fun h => ready4876587028200854667 h) ?_
  refine add (fun h => ready4876587165637710987 h) ?_
  exact empty
end C24Bank.F272
