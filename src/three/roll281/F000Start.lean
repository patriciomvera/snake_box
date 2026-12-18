import Extra452
import Far0082
import Far0350
import Far0351
import Far0357
import Far0104
import Far0028
import Far0354
import Far0105
import Far0416
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨31,16140777043239632896,2684383435,5⟩,6917405006250639360)
def values : List Nat := [224771189284827339, 224772271600070859, 260098497885270219, 264602097512640715, 277688484905382091, 277689567220625611, 280364696208437451, 4714858901080666315, 4714861100103921867, 4856723406034333899, 4856724488349577419, 4876288115938980043, 4880791509408968907, 4880791578127397067, 5849628585404428491, 5849766007161516235, 5849767123869528267, 5849768206184771787, 5865391184100225227, 5865528605857312971, 5865529722565325003, 5865530804880568523, 5867642966734041291, 5867779306175885515, 5867781505199141067, 5885094432469971147, 5885231854227058891, 5885232970935070923, 5885234053250314443, 5937441081556758731, 5937448778138153163, 5991630512115183819, 6009644893444796619, 6026957820715626699, 6029209603349442763, 6029345942791286987, 6043846319318266059, 9304026921238294731, 9304029120261550283, 9308530520865665227, 9308532719888920779, 9445891426191962315, 9448143226005385419, 9448144308320628939, 9450395025819332811, 9483470517426221259, 9483470534605828299, 15070748822311563467, 15073000604945379531, 15073000622124986571, 15138295120140726475, 15138302816722120907, 15140546902774542539, 15140554599355936971, 15142798719768096971, 15142806416349491403]
theorem ready224771189284827339 : Closed 224771189284827339 := by
  intro r x y z mark
  exact kai69 mark
theorem ready224772271600070859 : Closed 224772271600070859 := by
  intro r x y z mark
  exact kai71 mark
theorem ready260098497885270219 : Closed 260098497885270219 := by
  intro r x y z mark
  exact C24Far.donor82 mark
theorem ready264602097512640715 : Closed 264602097512640715 := by
  intro r x y z mark
  exact kai102 mark
theorem ready277688484905382091 : Closed 277688484905382091 := by
  intro r x y z mark
  exact kai120 mark
theorem ready277689567220625611 : Closed 277689567220625611 := by
  intro r x y z mark
  exact kai121 mark
theorem ready280364696208437451 : Closed 280364696208437451 := by
  intro r x y z mark
  exact kai130 mark
theorem ready4714858901080666315 : Closed 4714858901080666315 := by
  intro r x y z mark
  have a : Bank [43697085976187019] := add (fun t => kai4 t) empty
  have b := transport (images:=[(4714858901080666315,43697085976187019,55,[(0, 2), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 4714858901080666315 (by decide +kernel) mark
theorem ready4714861100103921867 : Closed 4714861100103921867 := by
  intro r x y z mark
  have a : Bank [47074837034992779] := add (fun t => kai7 t) empty
  have b := transport (images:=[(4714861100103921867,47074837034992779,55,[(0, 2), (1, 2), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 4714861100103921867 (by decide +kernel) mark
theorem ready4856723406034333899 : Closed 4856723406034333899 := by
  intro r x y z mark
  exact C24Far.donor350 mark
theorem ready4856724488349577419 : Closed 4856724488349577419 := by
  intro r x y z mark
  exact C24Far.donor351 mark
theorem ready4876288115938980043 : Closed 4876288115938980043 := by
  intro r x y z mark
  exact C24Far.donor357 mark
theorem ready4880791509408968907 : Closed 4880791509408968907 := by
  intro r x y z mark
  exact kai362 mark
theorem ready4880791578127397067 : Closed 4880791578127397067 := by
  intro r x y z mark
  exact kai363 mark
theorem ready5849628585404428491 : Closed 5849628585404428491 := by
  intro r x y z mark
  exact C24Far.donor452 mark
theorem ready5849766007161516235 : Closed 5849766007161516235 := by
  intro r x y z mark
  exact C24Far.donor458 mark
theorem ready5849767123869528267 : Closed 5849767123869528267 := by
  intro r x y z mark
  exact C24Far.donor459 mark
theorem ready5849768206184771787 : Closed 5849768206184771787 := by
  intro r x y z mark
  exact C24Far.donor461 mark
theorem ready5865391184100225227 : Closed 5865391184100225227 := by
  intro r x y z mark
  have a : Bank [264883829906379915] := add (fun t => C24Far.donor104 t) empty
  have b := transport (images:=[(5865391184100225227,264883829906379915,38,[(0, 1), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 5865391184100225227 (by decide +kernel) mark
theorem ready5865528605857312971 : Closed 5865528605857312971 := by
  intro r x y z mark
  have a : Bank [2349514873345724555] := add (fun t => kai260 t) empty
  have b := transport (images:=[(5865528605857312971,2349514873345724555,55,[(0, 2), (3, 4)])]) a (by decide +kernel)
  exact b 5865528605857312971 (by decide +kernel) mark
theorem ready5865529722565325003 : Closed 5865529722565325003 := by
  intro r x y z mark
  have a : Bank [694974311354647691] := add (fun t => kai170 t) empty
  have b := transport (images:=[(5865529722565325003,694974311354647691,55,[(0, 2), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 5865529722565325003 (by decide +kernel) mark
theorem ready5865530804880568523 : Closed 5865530804880568523 := by
  intro r x y z mark
  have a : Bank [623497122017232011] := add (fun t => kai146 t) empty
  have b := transport (images:=[(5865530804880568523,623497122017232011,55,[(0, 2), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 5865530804880568523 (by decide +kernel) mark
theorem ready5867642966734041291 : Closed 5867642966734041291 := by
  intro r x y z mark
  exact C24Far.donor464 mark
theorem ready5867779306175885515 : Closed 5867779306175885515 := by
  intro r x y z mark
  exact C24Far.donor465 mark
theorem ready5867781505199141067 : Closed 5867781505199141067 := by
  intro r x y z mark
  exact C24Far.donor466 mark
theorem ready5885094432469971147 : Closed 5885094432469971147 := by
  intro r x y z mark
  exact C24Far.donor473 mark
theorem ready5885231854227058891 : Closed 5885231854227058891 := by
  intro r x y z mark
  exact C24Far.donor479 mark
theorem ready5885232970935070923 : Closed 5885232970935070923 := by
  intro r x y z mark
  exact C24Far.donor480 mark
theorem ready5885234053250314443 : Closed 5885234053250314443 := by
  intro r x y z mark
  exact C24Far.donor482 mark
theorem ready5937441081556758731 : Closed 5937441081556758731 := by
  intro r x y z mark
  exact C24Far.donor483 mark
theorem ready5937448778138153163 : Closed 5937448778138153163 := by
  intro r x y z mark
  exact C24Far.donor484 mark
theorem ready5991630512115183819 : Closed 5991630512115183819 := by
  intro r x y z mark
  have a : Bank [118569480853161099] := add (fun t => C24Far.donor28 t) empty
  have b := transport (images:=[(5991630512115183819,118569480853161099,55,[(0, 2), (1, 2), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 5991630512115183819 (by decide +kernel) mark
theorem ready6009644893444796619 : Closed 6009644893444796619 := by
  intro r x y z mark
  exact C24Far.donor495 mark
theorem ready6026957820715626699 : Closed 6026957820715626699 := by
  intro r x y z mark
  exact C24Far.donor498 mark
theorem ready6029209603349442763 : Closed 6029209603349442763 := by
  intro r x y z mark
  exact C24Far.donor499 mark
theorem ready6029345942791286987 : Closed 6029345942791286987 := by
  intro r x y z mark
  exact C24Far.donor500 mark
theorem ready6043846319318266059 : Closed 6043846319318266059 := by
  intro r x y z mark
  exact C24Far.donor501 mark
theorem ready9304026921238294731 : Closed 9304026921238294731 := by
  intro r x y z mark
  exact C24Far.donor630 mark
theorem ready9304029120261550283 : Closed 9304029120261550283 := by
  intro r x y z mark
  exact C24Far.donor633 mark
theorem ready9308530520865665227 : Closed 9308530520865665227 := by
  intro r x y z mark
  have a : Bank [5281361650211143819] := add (fun t => kai409 t) empty
  have b := transport (images:=[(9308530520865665227,5281361650211143819,20,[(1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9308530520865665227 (by decide +kernel) mark
theorem ready9308532719888920779 : Closed 9308532719888920779 := by
  intro r x y z mark
  have a : Bank [5281379104958234763] := add (fun t => kai410 t) empty
  have b := transport (images:=[(9308532719888920779,5281379104958234763,20,[(1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9308532719888920779 (by decide +kernel) mark
theorem ready9445891426191962315 : Closed 9445891426191962315 := by
  intro r x y z mark
  exact C24Far.donor730 mark
theorem ready9448143226005385419 : Closed 9448143226005385419 := by
  intro r x y z mark
  exact C24Far.donor736 mark
theorem ready9448144308320628939 : Closed 9448144308320628939 := by
  intro r x y z mark
  exact C24Far.donor740 mark
theorem ready9450395025819332811 : Closed 9450395025819332811 := by
  intro r x y z mark
  have a : Bank [5288134503996637323] := add (fun t => kai415 t) empty
  have b := transport (images:=[(9450395025819332811,5288134503996637323,20,[(1, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9450395025819332811 (by decide +kernel) mark
theorem ready9483470517426221259 : Closed 9483470517426221259 := by
  intro r x y z mark
  have a : Bank [4858448451482964171] := add (fun t => C24Far.donor354 t) empty
  have b := transport (images:=[(9483470517426221259,4858448451482964171,26,[(2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9483470517426221259 (by decide +kernel) mark
theorem ready9483470534605828299 : Closed 9483470534605828299 := by
  intro r x y z mark
  exact C24Far.donor776 mark
theorem ready15070748822311563467 : Closed 15070748822311563467 := by
  intro r x y z mark
  have a : Bank [264901284387132555] := add (fun t => C24Far.donor105 t) empty
  have b := transport (images:=[(15070748822311563467,264901284387132555,22,[(0, 1), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15070748822311563467 (by decide +kernel) mark
theorem ready15073000604945379531 : Closed 15073000604945379531 := by
  intro r x y z mark
  have a : Bank [5281381389880574091] := add (fun t => kai411 t) empty
  have b := transport (images:=[(15073000604945379531,5281381389880574091,20,[(1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15073000604945379531 (by decide +kernel) mark
theorem ready15073000622124986571 : Closed 15073000622124986571 := by
  intro r x y z mark
  have a : Bank [10634841519631397067] := add (fun t => C24Far.donor978 t) empty
  have b := transport (images:=[(15073000622124986571,10634841519631397067,49,[(0, 1), (1, 5), (3, 5)])]) a (by decide +kernel)
  exact b 15073000622124986571 (by decide +kernel) mark
theorem ready15138295120140726475 : Closed 15138295120140726475 := by
  intro r x y z mark
  have a : Bank [9908810284518129803] := add (fun t => C24Far.donor879 t) empty
  have b := transport (images:=[(15138295120140726475,9908810284518129803,49,[(1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15138295120140726475 (by decide +kernel) mark
theorem ready15138302816722120907 : Closed 15138302816722120907 := by
  intro r x y z mark
  have a : Bank [9908827739265220747] := add (fun t => C24Far.donor881 t) empty
  have b := transport (images:=[(15138302816722120907,9908827739265220747,49,[(1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15138302816722120907 (by decide +kernel) mark
theorem ready15140546902774542539 : Closed 15140546902774542539 := by
  intro r x y z mark
  have a : Bank [9908812483541385355] := add (fun t => C24Far.donor880 t) empty
  have b := transport (images:=[(15140546902774542539,9908812483541385355,49,[(1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15140546902774542539 (by decide +kernel) mark
theorem ready15140554599355936971 : Closed 15140554599355936971 := by
  intro r x y z mark
  have a : Bank [9908829938288476299] := add (fun t => C24Far.donor882 t) empty
  have b := transport (images:=[(15140554599355936971,9908829938288476299,49,[(1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15140554599355936971 (by decide +kernel) mark
theorem ready15142798719768096971 : Closed 15142798719768096971 := by
  intro r x y z mark
  have a : Bank [5288153057468658827] := add (fun t => C24Far.donor416 t) empty
  have b := transport (images:=[(15142798719768096971,5288153057468658827,10,[(0, 1), (1, 3), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 15142798719768096971 (by decide +kernel) mark
theorem ready15142806416349491403 : Closed 15142806416349491403 := by
  intro r x y z mark
  have a : Bank [5288153058005525643] := add (fun t => kai417 t) empty
  have b := transport (images:=[(15142806416349491403,5288153058005525643,10,[(0, 1), (1, 3), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 15142806416349491403 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready224771189284827339 h) ?_
  refine add (fun h => ready224772271600070859 h) ?_
  refine add (fun h => ready260098497885270219 h) ?_
  refine add (fun h => ready264602097512640715 h) ?_
  refine add (fun h => ready277688484905382091 h) ?_
  refine add (fun h => ready277689567220625611 h) ?_
  refine add (fun h => ready280364696208437451 h) ?_
  refine add (fun h => ready4714858901080666315 h) ?_
  refine add (fun h => ready4714861100103921867 h) ?_
  refine add (fun h => ready4856723406034333899 h) ?_
  refine add (fun h => ready4856724488349577419 h) ?_
  refine add (fun h => ready4876288115938980043 h) ?_
  refine add (fun h => ready4880791509408968907 h) ?_
  refine add (fun h => ready4880791578127397067 h) ?_
  refine add (fun h => ready5849628585404428491 h) ?_
  refine add (fun h => ready5849766007161516235 h) ?_
  refine add (fun h => ready5849767123869528267 h) ?_
  refine add (fun h => ready5849768206184771787 h) ?_
  refine add (fun h => ready5865391184100225227 h) ?_
  refine add (fun h => ready5865528605857312971 h) ?_
  refine add (fun h => ready5865529722565325003 h) ?_
  refine add (fun h => ready5865530804880568523 h) ?_
  refine add (fun h => ready5867642966734041291 h) ?_
  refine add (fun h => ready5867779306175885515 h) ?_
  refine add (fun h => ready5867781505199141067 h) ?_
  refine add (fun h => ready5885094432469971147 h) ?_
  refine add (fun h => ready5885231854227058891 h) ?_
  refine add (fun h => ready5885232970935070923 h) ?_
  refine add (fun h => ready5885234053250314443 h) ?_
  refine add (fun h => ready5937441081556758731 h) ?_
  refine add (fun h => ready5937448778138153163 h) ?_
  refine add (fun h => ready5991630512115183819 h) ?_
  refine add (fun h => ready6009644893444796619 h) ?_
  refine add (fun h => ready6026957820715626699 h) ?_
  refine add (fun h => ready6029209603349442763 h) ?_
  refine add (fun h => ready6029345942791286987 h) ?_
  refine add (fun h => ready6043846319318266059 h) ?_
  refine add (fun h => ready9304026921238294731 h) ?_
  refine add (fun h => ready9304029120261550283 h) ?_
  refine add (fun h => ready9308530520865665227 h) ?_
  refine add (fun h => ready9308532719888920779 h) ?_
  refine add (fun h => ready9445891426191962315 h) ?_
  refine add (fun h => ready9448143226005385419 h) ?_
  refine add (fun h => ready9448144308320628939 h) ?_
  refine add (fun h => ready9450395025819332811 h) ?_
  refine add (fun h => ready9483470517426221259 h) ?_
  refine add (fun h => ready9483470534605828299 h) ?_
  refine add (fun h => ready15070748822311563467 h) ?_
  refine add (fun h => ready15073000604945379531 h) ?_
  refine add (fun h => ready15073000622124986571 h) ?_
  refine add (fun h => ready15138295120140726475 h) ?_
  refine add (fun h => ready15138302816722120907 h) ?_
  refine add (fun h => ready15140546902774542539 h) ?_
  refine add (fun h => ready15140554599355936971 h) ?_
  refine add (fun h => ready15142798719768096971 h) ?_
  refine add (fun h => ready15142806416349491403 h) ?_
  exact empty
end C24Bank.F000
