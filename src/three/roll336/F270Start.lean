import Extra452
import Far0092
import Far0093
import Far0095
import Far0100
import Far0224
import Far0234
import Far0268
import Far0269
import Far0279
import Far0326
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨22,8357413669980606464,2353299595,5⟩,8339399271470075904)
def values : List Nat := [263757947179667595, 263775264487805067, 263775401660420235, 263775401926758539, 263828298743976075, 1282169322411954315, 1282239673976262795, 2417066807783624843, 2417137159347933323, 2497560817102524555, 2569616212117196939, 4722977969538371723, 7108965360553201803]
theorem ready263757947179667595 : Closed 263757947179667595 := by
  intro r x y z mark
  exact C24Far.donor92 mark
theorem ready263775264487805067 : Closed 263775264487805067 := by
  intro r x y z mark
  exact C24Far.donor93 mark
theorem ready263775401660420235 : Closed 263775401660420235 := by
  intro r x y z mark
  exact kai94 mark
theorem ready263775401926758539 : Closed 263775401926758539 := by
  intro r x y z mark
  exact C24Far.donor95 mark
theorem ready263828298743976075 : Closed 263828298743976075 := by
  intro r x y z mark
  exact C24Far.donor100 mark
theorem ready1282169322411954315 : Closed 1282169322411954315 := by
  intro r x y z mark
  exact C24Far.donor224 mark
theorem ready1282239673976262795 : Closed 1282239673976262795 := by
  intro r x y z mark
  exact C24Far.donor234 mark
theorem ready2417066807783624843 : Closed 2417066807783624843 := by
  intro r x y z mark
  exact C24Far.donor268 mark
theorem ready2417137159347933323 : Closed 2417137159347933323 := by
  intro r x y z mark
  exact C24Far.donor269 mark
theorem ready2497560817102524555 : Closed 2497560817102524555 := by
  intro r x y z mark
  exact kai274 mark
theorem ready2569616212117196939 : Closed 2569616212117196939 := by
  intro r x y z mark
  exact C24Far.donor279 mark
theorem ready4722977969538371723 : Closed 4722977969538371723 := by
  intro r x y z mark
  exact C24Far.donor326 mark
theorem ready7108965360553201803 : Closed 7108965360553201803 := by
  intro r x y z mark
  exact C24Far.donor562 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready263757947179667595 h) ?_
  refine add (fun h => ready263775264487805067 h) ?_
  refine add (fun h => ready263775401660420235 h) ?_
  refine add (fun h => ready263775401926758539 h) ?_
  refine add (fun h => ready263828298743976075 h) ?_
  refine add (fun h => ready1282169322411954315 h) ?_
  refine add (fun h => ready1282239673976262795 h) ?_
  refine add (fun h => ready2417066807783624843 h) ?_
  refine add (fun h => ready2417137159347933323 h) ?_
  refine add (fun h => ready2497560817102524555 h) ?_
  refine add (fun h => ready2569616212117196939 h) ?_
  refine add (fun h => ready4722977969538371723 h) ?_
  refine add (fun h => ready7108965360553201803 h) ?_
  exact empty
end C24Bank.F270
