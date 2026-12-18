import Extra452
import Far0167
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,14987750260380794880,807456907,5⟩,14978743061126053888)
def values : List Nat := [606058936321495179, 676434191669579915, 678112132312912011, 678114331336167563, 9827179173362585739, 9827741985877053579, 9899232369354002571, 9899234568377258123, 9899795181868470411, 9899795233408077963, 9899797380891725963, 14425072849211674763, 14438865191785779339, 14439428004300247179, 14492871072642551947, 14493433885157019787, 14498251945105739915, 14510918387777196171, 14510920586800451723, 14511481200291664011, 14511481251831271563, 14511483399314919563]
theorem ready606058936321495179 : Closed 606058936321495179 := by
  intro r x y z mark
  exact kai145 mark
theorem ready676434191669579915 : Closed 676434191669579915 := by
  intro r x y z mark
  exact kai166 mark
theorem ready678112132312912011 : Closed 678112132312912011 := by
  intro r x y z mark
  exact C24Far.donor167 mark
theorem ready678114331336167563 : Closed 678114331336167563 := by
  intro r x y z mark
  exact kai168 mark
theorem ready9827179173362585739 : Closed 9827179173362585739 := by
  intro r x y z mark
  exact C24Far.donor842 mark
theorem ready9827741985877053579 : Closed 9827741985877053579 := by
  intro r x y z mark
  exact C24Far.donor843 mark
theorem ready9899232369354002571 : Closed 9899232369354002571 := by
  intro r x y z mark
  exact C24Far.donor875 mark
theorem ready9899234568377258123 : Closed 9899234568377258123 := by
  intro r x y z mark
  exact C24Far.donor876 mark
theorem ready9899795181868470411 : Closed 9899795181868470411 := by
  intro r x y z mark
  exact C24Far.donor877 mark
theorem ready9899795233408077963 : Closed 9899795233408077963 := by
  intro r x y z mark
  exact C24Far.donor878 mark
theorem ready9899797380891725963 : Closed 9899797380891725963 := by
  intro r x y z mark
  have a : Bank [9827179173362585739] := add (fun t => C24Far.donor842 t) empty
  have b := transport (images:=[(9899797380891725963,9827179173362585739,63,[(0, 2), (1, 5)])]) a (by decide +kernel)
  exact b 9899797380891725963 (by decide +kernel) mark
theorem ready14425072849211674763 : Closed 14425072849211674763 := by
  intro r x y z mark
  have a : Bank [13953623153020290187] := add (fun t => C24Far.donor1180 t) empty
  have b := transport (images:=[(14425072849211674763,13953623153020290187,43,[(0, 2), (1, 2)])]) a (by decide +kernel)
  exact b 14425072849211674763 (by decide +kernel) mark
theorem ready14438865191785779339 : Closed 14438865191785779339 := by
  intro r x y z mark
  have a : Bank [14025702445648490635] := add (fun t => C24Far.donor1204 t) empty
  have b := transport (images:=[(14438865191785779339,14025702445648490635,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14438865191785779339 (by decide +kernel) mark
theorem ready14439428004300247179 : Closed 14439428004300247179 := by
  intro r x y z mark
  have a : Bank [9341937135767306379] := add (fun t => C24Far.donor698 t) empty
  have b := transport (images:=[(14439428004300247179,9341937135767306379,43,[(0, 2), (1, 2)])]) a (by decide +kernel)
  exact b 14439428004300247179 (by decide +kernel) mark
theorem ready14492871072642551947 : Closed 14492871072642551947 := by
  intro r x y z mark
  have a : Bank [14079547883818869963] := add (fun t => C24Far.donor1226 t) empty
  have b := transport (images:=[(14492871072642551947,14079547883818869963,34,[(0, 3), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14492871072642551947 (by decide +kernel) mark
theorem ready14493433885157019787 : Closed 14493433885157019787 := by
  intro r x y z mark
  have a : Bank [10461468535325484235] := add (fun t => C24Far.donor912 t) empty
  have b := transport (images:=[(14493433885157019787,10461468535325484235,34,[(0, 1), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 14493433885157019787 (by decide +kernel) mark
theorem ready14498251945105739915 : Closed 14498251945105739915 := by
  intro r x y z mark
  have a : Bank [13915598607638086859] := add (fun t => C24Far.donor1116 t) empty
  have b := transport (images:=[(14498251945105739915,13915598607638086859,62,[(1, 2), (2, 5)])]) a (by decide +kernel)
  exact b 14498251945105739915 (by decide +kernel) mark
theorem ready14510918387777196171 : Closed 14510918387777196171 := by
  intro r x y z mark
  have a : Bank [14439427866829836427] := add (fun t => C24Far.donor1253 t) empty
  have b := transport (images:=[(14510918387777196171,14439427866829836427,18,[(0, 3), (1, 4), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 14510918387777196171 (by decide +kernel) mark
theorem ready14510920586800451723 : Closed 14510920586800451723 := by
  intro r x y z mark
  have a : Bank [13989673786068480139] := add (fun t => C24Far.donor1187 t) empty
  have b := transport (images:=[(14510920586800451723,13989673786068480139,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14510920586800451723 (by decide +kernel) mark
theorem ready14511481200291664011 : Closed 14511481200291664011 := by
  intro r x y z mark
  have a : Bank [9486072234487623819] := add (fun t => C24Far.donor806 t) empty
  have b := transport (images:=[(14511481200291664011,9486072234487623819,27,[(0, 2), (1, 2), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14511481200291664011 (by decide +kernel) mark
theorem ready14511481251831271563 : Closed 14511481251831271563 := by
  intro r x y z mark
  have a : Bank [9486063438394602635] := add (fun t => C24Far.donor804 t) empty
  have b := transport (images:=[(14511481251831271563,9486063438394602635,27,[(0, 2), (1, 2), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14511481251831271563 (by decide +kernel) mark
theorem ready14511483399314919563 : Closed 14511483399314919563 := by
  intro r x y z mark
  have a : Bank [9377988042518999179] := add (fun t => C24Direct.donor705 t) empty
  have b := transport (images:=[(14511483399314919563,9377988042518999179,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14511483399314919563 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready606058936321495179 h) ?_
  refine add (fun h => ready676434191669579915 h) ?_
  refine add (fun h => ready678112132312912011 h) ?_
  refine add (fun h => ready678114331336167563 h) ?_
  refine add (fun h => ready9827179173362585739 h) ?_
  refine add (fun h => ready9827741985877053579 h) ?_
  refine add (fun h => ready9899232369354002571 h) ?_
  refine add (fun h => ready9899234568377258123 h) ?_
  refine add (fun h => ready9899795181868470411 h) ?_
  refine add (fun h => ready9899795233408077963 h) ?_
  refine add (fun h => ready9899797380891725963 h) ?_
  refine add (fun h => ready14425072849211674763 h) ?_
  refine add (fun h => ready14438865191785779339 h) ?_
  refine add (fun h => ready14439428004300247179 h) ?_
  refine add (fun h => ready14492871072642551947 h) ?_
  refine add (fun h => ready14493433885157019787 h) ?_
  refine add (fun h => ready14498251945105739915 h) ?_
  refine add (fun h => ready14510918387777196171 h) ?_
  refine add (fun h => ready14510920586800451723 h) ?_
  refine add (fun h => ready14511481200291664011 h) ?_
  refine add (fun h => ready14511481251831271563 h) ?_
  refine add (fun h => ready14511483399314919563 h) ?_
  exact empty
end C24Bank.F075
