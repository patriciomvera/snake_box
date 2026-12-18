import Extra452
import Far0156
import Far0162
import Far0163
import Far0164
import Far0165
import Far0203
import Far0268
import Far0109
import Far0378
import Far0379
import Far0413
import Far0083
import Far0414
import Far0420
import Far0281
import Far0218
import Far0079
import Far0280
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨22,6903876890059346944,2691727499,5⟩,6885862491549602816)
def values : List Nat := [93219278638060683, 111215964702675083, 111251080355287179, 129230208593073291, 129247800779117707, 651661251565621387, 651663450588876939, 651680974055444619, 651731603129929867, 651733802153185419, 669675632894973067, 669686576471643275, 669688638055945355, 669693036102456459, 669695372564664459, 1264146402824717451, 1264155181737870475, 1264216754389025931, 1804578358109176971, 1804582756155688075, 1804648709673485451, 1804653107719996555, 4722977969674683531, 4722985666272854155, 4722989789441458315, 5263331739391266955, 5263347269993005195, 5263349469016260747, 5263364724740096139, 5263366923763351691, 5263409924959143051, 5263417570017706123, 5263417621540537483, 5281414153002583179, 5281427347142116491, 5281431745188627595, 5281449148396110987, 5298883468622856331, 5839803624233141387, 5839812403146294411, 5839878373843960971, 5875625695902990475, 5875629819071594635, 5875830222228849803, 5875840925287351435, 5875898374769902731, 5875902497938506891, 5947599606798123147, 5947608540313322635, 6019103184397829259, 6019663935327995019, 6344281532109456523, 6344281532126232715, 6414087326333699211, 6415494701234032779, 6415776176193963147, 6415987299623141515, 6415989498646397067, 6416023566310212747, 6416057599647842443, 6416057651170673803, 6416262177513309323, 6416268757403206795, 6416270956426462347, 6416303941775295627, 6416330330054362251, 6416334453222966411, 6416336927124128907, 6416338851269477515, 6416338937168823435, 6416338988708430987, 6416339057427907723, 6416620601073763467, 6416620601073766539, 6451453146688684171, 6451455345711939723, 6451489413375755403, 6451523446713385099, 6451523498236216459, 6523506342663324811, 6595561737677997195]
theorem ready93219278638060683 : Closed 93219278638060683 := by
  intro r x y z mark
  exact kai14 mark
theorem ready111215964702675083 : Closed 111215964702675083 := by
  intro r x y z mark
  exact kai16 mark
theorem ready111251080355287179 : Closed 111251080355287179 := by
  intro r x y z mark
  exact kai25 mark
theorem ready129230208593073291 : Closed 129230208593073291 := by
  intro r x y z mark
  exact kai36 mark
theorem ready129247800779117707 : Closed 129247800779117707 := by
  intro r x y z mark
  exact kai46 mark
theorem ready651661251565621387 : Closed 651661251565621387 := by
  intro r x y z mark
  exact kai152 mark
theorem ready651663450588876939 : Closed 651663450588876939 := by
  intro r x y z mark
  exact kai153 mark
theorem ready651680974055444619 : Closed 651680974055444619 := by
  intro r x y z mark
  exact C24Far.donor156 mark
theorem ready651731603129929867 : Closed 651731603129929867 := by
  intro r x y z mark
  have a : Bank [565949647634321611] := add (fun t => kai139 t) empty
  have b := transport (images:=[(651731603129929867,565949647634321611,43,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 651731603129929867 (by decide +kernel) mark
theorem ready651733802153185419 : Closed 651733802153185419 := by
  intro r x y z mark
  exact kai157 mark
theorem ready669675632894973067 : Closed 669675632894973067 := by
  intro r x y z mark
  exact kai161 mark
theorem ready669686576471643275 : Closed 669686576471643275 := by
  intro r x y z mark
  exact C24Far.donor162 mark
theorem ready669688638055945355 : Closed 669688638055945355 := by
  intro r x y z mark
  exact C24Far.donor163 mark
theorem ready669693036102456459 : Closed 669693036102456459 := by
  intro r x y z mark
  exact C24Far.donor164 mark
theorem ready669695372564664459 : Closed 669695372564664459 := by
  intro r x y z mark
  exact C24Far.donor165 mark
theorem ready1264146402824717451 : Closed 1264146402824717451 := by
  intro r x y z mark
  exact kai202 mark
theorem ready1264155181737870475 : Closed 1264155181737870475 := by
  intro r x y z mark
  exact C24Far.donor203 mark
theorem ready1264216754389025931 : Closed 1264216754389025931 := by
  intro r x y z mark
  exact kai205 mark
theorem ready1804578358109176971 : Closed 1804578358109176971 := by
  intro r x y z mark
  exact kai242 mark
theorem ready1804582756155688075 : Closed 1804582756155688075 := by
  intro r x y z mark
  exact kai246 mark
theorem ready1804648709673485451 : Closed 1804648709673485451 := by
  intro r x y z mark
  exact kai247 mark
theorem ready1804653107719996555 : Closed 1804653107719996555 := by
  intro r x y z mark
  have a : Bank [277720353814630603] := add (fun t => kai124 t) empty
  have b := transport (images:=[(1804653107719996555,277720353814630603,43,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 1804653107719996555 (by decide +kernel) mark
theorem ready4722977969674683531 : Closed 4722977969674683531 := by
  intro r x y z mark
  have a : Bank [2417066807783624843] := add (fun t => C24Far.donor268 t) empty
  have b := transport (images:=[(4722977969674683531,2417066807783624843,55,[(0, 2)])]) a (by decide +kernel)
  exact b 4722977969674683531 (by decide +kernel) mark
theorem ready4722985666272854155 : Closed 4722985666272854155 := by
  intro r x y z mark
  have a : Bank [111215964702675083] := add (fun t => kai16 t) empty
  have b := transport (images:=[(4722985666272854155,111215964702675083,55,[(0, 2), (4, 5)])]) a (by decide +kernel)
  exact b 4722985666272854155 (by decide +kernel) mark
theorem ready4722989789441458315 : Closed 4722989789441458315 := by
  intro r x y z mark
  have a : Bank [111251080355287179] := add (fun t => kai25 t) empty
  have b := transport (images:=[(4722989789441458315,111251080355287179,55,[(0, 2), (4, 5)])]) a (by decide +kernel)
  exact b 4722989789441458315 (by decide +kernel) mark
theorem ready5263331739391266955 : Closed 5263331739391266955 := by
  intro r x y z mark
  exact kai372 mark
theorem ready5263347269993005195 : Closed 5263347269993005195 := by
  intro r x y z mark
  exact kai374 mark
theorem ready5263349469016260747 : Closed 5263349469016260747 := by
  intro r x y z mark
  exact kai375 mark
theorem ready5263364724740096139 : Closed 5263364724740096139 := by
  intro r x y z mark
  exact kai376 mark
theorem ready5263366923763351691 : Closed 5263366923763351691 := by
  intro r x y z mark
  exact kai377 mark
theorem ready5263409924959143051 : Closed 5263409924959143051 := by
  intro r x y z mark
  have a : Bank [265037487189017803] := add (fun t => C24Far.donor109 t) empty
  have b := transport (images:=[(5263409924959143051,265037487189017803,47,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 5263409924959143051 (by decide +kernel) mark
theorem ready5263417570017706123 : Closed 5263417570017706123 := by
  intro r x y z mark
  exact C24Far.donor378 mark
theorem ready5263417621540537483 : Closed 5263417621540537483 := by
  intro r x y z mark
  exact C24Far.donor379 mark
theorem ready5281414153002583179 : Closed 5281414153002583179 := by
  intro r x y z mark
  exact C24Far.donor413 mark
theorem ready5281427347142116491 : Closed 5281427347142116491 := by
  intro r x y z mark
  have a : Bank [260273302735704267] := add (fun t => C24Far.donor83 t) empty
  have b := transport (images:=[(5281427347142116491,260273302735704267,31,[(0, 3), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 5281427347142116491 (by decide +kernel) mark
theorem ready5281431745188627595 : Closed 5281431745188627595 := by
  intro r x y z mark
  exact C24Far.donor414 mark
theorem ready5281449148396110987 : Closed 5281449148396110987 := by
  intro r x y z mark
  have a : Bank [669675632894973067] := add (fun t => kai161 t) empty
  have b := transport (images:=[(5281449148396110987,669675632894973067,10,[(0, 4), (2, 5)])]) a (by decide +kernel)
  exact b 5281449148396110987 (by decide +kernel) mark
theorem ready5298883468622856331 : Closed 5298883468622856331 := by
  intro r x y z mark
  exact C24Far.donor420 mark
theorem ready5839803624233141387 : Closed 5839803624233141387 := by
  intro r x y z mark
  exact kai444 mark
theorem ready5839812403146294411 : Closed 5839812403146294411 := by
  intro r x y z mark
  have a : Bank [1282169303118172299] := add (fun t => kai222 t) empty
  have b := transport (images:=[(5839812403146294411,1282169303118172299,25,[(0, 1), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 5839812403146294411 (by decide +kernel) mark
theorem ready5839878373843960971 : Closed 5839878373843960971 := by
  intro r x y z mark
  have a : Bank [1246158185525461131] := add (fun t => kai197 t) empty
  have b := transport (images:=[(5839878373843960971,1246158185525461131,51,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 5839878373843960971 (by decide +kernel) mark
theorem ready5875625695902990475 : Closed 5875625695902990475 := by
  intro r x y z mark
  exact C24Far.donor467 mark
theorem ready5875629819071594635 : Closed 5875629819071594635 := by
  intro r x y z mark
  exact C24Far.donor468 mark
theorem ready5875830222228849803 : Closed 5875830222228849803 := by
  intro r x y z mark
  exact C24Far.donor469 mark
theorem ready5875840925287351435 : Closed 5875840925287351435 := by
  intro r x y z mark
  exact kai470 mark
theorem ready5875898374769902731 : Closed 5875898374769902731 := by
  intro r x y z mark
  have a : Bank [2417066805636157579] := add (fun t => kai266 t) empty
  have b := transport (images:=[(5875898374769902731,2417066805636157579,55,[(0, 2)])]) a (by decide +kernel)
  exact b 5875898374769902731 (by decide +kernel) mark
theorem ready5875902497938506891 : Closed 5875902497938506891 := by
  intro r x y z mark
  have a : Bank [2417066806171979915] := add (fun t => kai267 t) empty
  have b := transport (images:=[(5875902497938506891,2417066806171979915,55,[(0, 2)])]) a (by decide +kernel)
  exact b 5875902497938506891 (by decide +kernel) mark
theorem ready5947599606798123147 : Closed 5947599606798123147 := by
  intro r x y z mark
  have a : Bank [277689567220625611] := add (fun t => kai121 t) empty
  have b := transport (images:=[(5947599606798123147,277689567220625611,18,[(0, 1), (1, 3)])]) a (by decide +kernel)
  exact b 5947599606798123147 (by decide +kernel) mark
theorem ready5947608540313322635 : Closed 5947608540313322635 := by
  intro r x y z mark
  have a : Bank [2893311333859640459] := add (fun t => C24Far.donor281 t) empty
  have b := transport (images:=[(5947608540313322635,2893311333859640459,59,[(0, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 5947608540313322635 (by decide +kernel) mark
theorem ready6019103184397829259 : Closed 6019103184397829259 := by
  intro r x y z mark
  exact C24Far.donor496 mark
theorem ready6019663935327995019 : Closed 6019663935327995019 := by
  intro r x y z mark
  exact C24Far.donor497 mark
theorem ready6344281532109456523 : Closed 6344281532109456523 := by
  intro r x y z mark
  exact C24Far.donor502 mark
theorem ready6344281532126232715 : Closed 6344281532126232715 := by
  intro r x y z mark
  have a : Bank [6043846319318266059] := add (fun t => C24Far.donor501 t) empty
  have b := transport (images:=[(6344281532126232715,6043846319318266059,18,[(0, 1), (1, 3)])]) a (by decide +kernel)
  exact b 6344281532126232715 (by decide +kernel) mark
theorem ready6414087326333699211 : Closed 6414087326333699211 := by
  intro r x y z mark
  exact C24Far.donor524 mark
theorem ready6415494701234032779 : Closed 6415494701234032779 := by
  intro r x y z mark
  exact C24Far.donor526 mark
theorem ready6415776176193963147 : Closed 6415776176193963147 := by
  intro r x y z mark
  have a : Bank [1246158185525461131] := add (fun t => kai197 t) empty
  have b := transport (images:=[(6415776176193963147,1246158185525461131,54,[(0, 3), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 6415776176193963147 (by decide +kernel) mark
theorem ready6415987299623141515 : Closed 6415987299623141515 := by
  intro r x y z mark
  exact C24Far.donor527 mark
theorem ready6415989498646397067 : Closed 6415989498646397067 := by
  intro r x y z mark
  exact C24Far.donor528 mark
theorem ready6416023566310212747 : Closed 6416023566310212747 := by
  intro r x y z mark
  have a : Bank [265037487189017803] := add (fun t => C24Far.donor109 t) empty
  have b := transport (images:=[(6416023566310212747,265037487189017803,44,[(0, 1), (1, 3), (2, 4)])]) a (by decide +kernel)
  exact b 6416023566310212747 (by decide +kernel) mark
theorem ready6416057599647842443 : Closed 6416057599647842443 := by
  intro r x y z mark
  exact C24Far.donor529 mark
theorem ready6416057651170673803 : Closed 6416057651170673803 := by
  intro r x y z mark
  have a : Bank [259710353351659723] := add (fun t => kai80 t) empty
  have b := transport (images:=[(6416057651170673803,259710353351659723,52,[(0, 1), (1, 3), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 6416057651170673803 (by decide +kernel) mark
theorem ready6416262177513309323 : Closed 6416262177513309323 := by
  intro r x y z mark
  exact C24Far.donor530 mark
theorem ready6416268757403206795 : Closed 6416268757403206795 := by
  intro r x y z mark
  have a : Bank [1282151798172336267] := add (fun t => C24Far.donor218 t) empty
  have b := transport (images:=[(6416268757403206795,1282151798172336267,41,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 6416268757403206795 (by decide +kernel) mark
theorem ready6416270956426462347 : Closed 6416270956426462347 := by
  intro r x y z mark
  exact C24Far.donor531 mark
theorem ready6416303941775295627 : Closed 6416303941775295627 := by
  intro r x y z mark
  have a : Bank [5263417621540537483] := add (fun t => C24Far.donor379 t) empty
  have b := transport (images:=[(6416303941775295627,5263417621540537483,10,[(0, 4), (1, 3)])]) a (by decide +kernel)
  exact b 6416303941775295627 (by decide +kernel) mark
theorem ready6416330330054362251 : Closed 6416330330054362251 := by
  intro r x y z mark
  have a : Bank [259710353351659723] := add (fun t => kai80 t) empty
  have b := transport (images:=[(6416330330054362251,259710353351659723,55,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 6416330330054362251 (by decide +kernel) mark
theorem ready6416334453222966411 : Closed 6416334453222966411 := by
  intro r x y z mark
  have a : Bank [259710352815837387] := add (fun t => C24Far.donor79 t) empty
  have b := transport (images:=[(6416334453222966411,259710352815837387,55,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 6416334453222966411 (by decide +kernel) mark
theorem ready6416336927124128907 : Closed 6416336927124128907 := by
  intro r x y z mark
  have a : Bank [6344281532109456523] := add (fun t => C24Far.donor502 t) empty
  have b := transport (images:=[(6416336927124128907,6344281532109456523,10,[(0, 4), (1, 3)])]) a (by decide +kernel)
  exact b 6416336927124128907 (by decide +kernel) mark
theorem ready6416338851269477515 : Closed 6416338851269477515 := by
  intro r x y z mark
  exact C24Far.donor532 mark
theorem ready6416338937168823435 : Closed 6416338937168823435 := by
  intro r x y z mark
  have a : Bank [1804582756155688075] := add (fun t => kai246 t) empty
  have b := transport (images:=[(6416338937168823435,1804582756155688075,10,[(0, 4), (1, 3)])]) a (by decide +kernel)
  exact b 6416338937168823435 (by decide +kernel) mark
theorem ready6416338988708430987 : Closed 6416338988708430987 := by
  intro r x y z mark
  have a : Bank [277720353814630603] := add (fun t => kai124 t) empty
  have b := transport (images:=[(6416338988708430987,277720353814630603,40,[(0, 1), (1, 3), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 6416338988708430987 (by decide +kernel) mark
theorem ready6416339057427907723 : Closed 6416339057427907723 := by
  intro r x y z mark
  have a : Bank [1282151798172336267] := add (fun t => C24Far.donor218 t) empty
  have b := transport (images:=[(6416339057427907723,1282151798172336267,44,[(0, 3), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 6416339057427907723 (by decide +kernel) mark
theorem ready6416620601073763467 : Closed 6416620601073763467 := by
  intro r x y z mark
  exact C24Far.donor534 mark
theorem ready6416620601073766539 : Closed 6416620601073766539 := by
  intro r x y z mark
  exact C24Far.donor535 mark
theorem ready6451453146688684171 : Closed 6451453146688684171 := by
  intro r x y z mark
  exact C24Far.donor548 mark
theorem ready6451455345711939723 : Closed 6451455345711939723 := by
  intro r x y z mark
  exact C24Far.donor549 mark
theorem ready6451489413375755403 : Closed 6451489413375755403 := by
  intro r x y z mark
  have a : Bank [2417066807783624843] := add (fun t => C24Far.donor268 t) empty
  have b := transport (images:=[(6451489413375755403,2417066807783624843,61,[(0, 2), (1, 3), (2, 4)])]) a (by decide +kernel)
  exact b 6451489413375755403 (by decide +kernel) mark
theorem ready6451523446713385099 : Closed 6451523446713385099 := by
  intro r x y z mark
  exact C24Far.donor550 mark
theorem ready6451523498236216459 : Closed 6451523498236216459 := by
  intro r x y z mark
  have a : Bank [2417066805636157579] := add (fun t => kai266 t) empty
  have b := transport (images:=[(6451523498236216459,2417066805636157579,61,[(0, 2), (1, 3), (2, 4)])]) a (by decide +kernel)
  exact b 6451523498236216459 (by decide +kernel) mark
theorem ready6523506342663324811 : Closed 6523506342663324811 := by
  intro r x y z mark
  have a : Bank [2889946828076535947] := add (fun t => C24Far.donor280 t) empty
  have b := transport (images:=[(6523506342663324811,2889946828076535947,61,[(0, 2), (1, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 6523506342663324811 (by decide +kernel) mark
theorem ready6595561737677997195 : Closed 6595561737677997195 := by
  intro r x y z mark
  exact C24Far.donor561 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready93219278638060683 h) ?_
  refine add (fun h => ready111215964702675083 h) ?_
  refine add (fun h => ready111251080355287179 h) ?_
  refine add (fun h => ready129230208593073291 h) ?_
  refine add (fun h => ready129247800779117707 h) ?_
  refine add (fun h => ready651661251565621387 h) ?_
  refine add (fun h => ready651663450588876939 h) ?_
  refine add (fun h => ready651680974055444619 h) ?_
  refine add (fun h => ready651731603129929867 h) ?_
  refine add (fun h => ready651733802153185419 h) ?_
  refine add (fun h => ready669675632894973067 h) ?_
  refine add (fun h => ready669686576471643275 h) ?_
  refine add (fun h => ready669688638055945355 h) ?_
  refine add (fun h => ready669693036102456459 h) ?_
  refine add (fun h => ready669695372564664459 h) ?_
  refine add (fun h => ready1264146402824717451 h) ?_
  refine add (fun h => ready1264155181737870475 h) ?_
  refine add (fun h => ready1264216754389025931 h) ?_
  refine add (fun h => ready1804578358109176971 h) ?_
  refine add (fun h => ready1804582756155688075 h) ?_
  refine add (fun h => ready1804648709673485451 h) ?_
  refine add (fun h => ready1804653107719996555 h) ?_
  refine add (fun h => ready4722977969674683531 h) ?_
  refine add (fun h => ready4722985666272854155 h) ?_
  refine add (fun h => ready4722989789441458315 h) ?_
  refine add (fun h => ready5263331739391266955 h) ?_
  refine add (fun h => ready5263347269993005195 h) ?_
  refine add (fun h => ready5263349469016260747 h) ?_
  refine add (fun h => ready5263364724740096139 h) ?_
  refine add (fun h => ready5263366923763351691 h) ?_
  refine add (fun h => ready5263409924959143051 h) ?_
  refine add (fun h => ready5263417570017706123 h) ?_
  refine add (fun h => ready5263417621540537483 h) ?_
  refine add (fun h => ready5281414153002583179 h) ?_
  refine add (fun h => ready5281427347142116491 h) ?_
  refine add (fun h => ready5281431745188627595 h) ?_
  refine add (fun h => ready5281449148396110987 h) ?_
  refine add (fun h => ready5298883468622856331 h) ?_
  refine add (fun h => ready5839803624233141387 h) ?_
  refine add (fun h => ready5839812403146294411 h) ?_
  refine add (fun h => ready5839878373843960971 h) ?_
  refine add (fun h => ready5875625695902990475 h) ?_
  refine add (fun h => ready5875629819071594635 h) ?_
  refine add (fun h => ready5875830222228849803 h) ?_
  refine add (fun h => ready5875840925287351435 h) ?_
  refine add (fun h => ready5875898374769902731 h) ?_
  refine add (fun h => ready5875902497938506891 h) ?_
  refine add (fun h => ready5947599606798123147 h) ?_
  refine add (fun h => ready5947608540313322635 h) ?_
  refine add (fun h => ready6019103184397829259 h) ?_
  refine add (fun h => ready6019663935327995019 h) ?_
  refine add (fun h => ready6344281532109456523 h) ?_
  refine add (fun h => ready6344281532126232715 h) ?_
  refine add (fun h => ready6414087326333699211 h) ?_
  refine add (fun h => ready6415494701234032779 h) ?_
  refine add (fun h => ready6415776176193963147 h) ?_
  refine add (fun h => ready6415987299623141515 h) ?_
  refine add (fun h => ready6415989498646397067 h) ?_
  refine add (fun h => ready6416023566310212747 h) ?_
  refine add (fun h => ready6416057599647842443 h) ?_
  refine add (fun h => ready6416057651170673803 h) ?_
  refine add (fun h => ready6416262177513309323 h) ?_
  refine add (fun h => ready6416268757403206795 h) ?_
  refine add (fun h => ready6416270956426462347 h) ?_
  refine add (fun h => ready6416303941775295627 h) ?_
  refine add (fun h => ready6416330330054362251 h) ?_
  refine add (fun h => ready6416334453222966411 h) ?_
  refine add (fun h => ready6416336927124128907 h) ?_
  refine add (fun h => ready6416338851269477515 h) ?_
  refine add (fun h => ready6416338937168823435 h) ?_
  refine add (fun h => ready6416338988708430987 h) ?_
  refine add (fun h => ready6416339057427907723 h) ?_
  refine add (fun h => ready6416620601073763467 h) ?_
  refine add (fun h => ready6416620601073766539 h) ?_
  refine add (fun h => ready6451453146688684171 h) ?_
  refine add (fun h => ready6451455345711939723 h) ?_
  refine add (fun h => ready6451489413375755403 h) ?_
  refine add (fun h => ready6451523446713385099 h) ?_
  refine add (fun h => ready6451523498236216459 h) ?_
  refine add (fun h => ready6523506342663324811 h) ?_
  refine add (fun h => ready6595561737677997195 h) ?_
  exact empty
end C24Bank.F247
