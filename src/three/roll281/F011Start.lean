import Extra452
import Far0348
import Far0163
import Far0349
import Far0353
import Far0354
import Far0162
import Far0169
import Far0257
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,17289230134754410496,271601867,5⟩,17280222935499669504)
def values : List Nat := [264776762845843659, 280539361541640395, 4840434052973744331, 4856161536016928971, 4856196653749915851, 4856196653783470283, 4856759466297938123, 4858448451482964171, 4858448453563338955, 4876462712553754827, 9450422376022167755, 9452084955748520139, 9452084957862449355, 9467847554444316875, 9467847556558246091, 9468410369072713931, 13917683262239822027, 13917685461263077579, 13935416185772593355, 13935418384795848907, 14007469381764010187, 14007469398943617227, 14007475978833776843, 14008038791348244683, 14061379555679293643, 14061518092030464203, 14061519174362222795, 14061661013476135115, 14061799567006912715, 14063797293735497931, 14063797310915104971, 14078407672964862155, 14078434009704321227, 14079392835383349451, 14079392837463724235, 14079393954188513483, 14079427951035961547, 14079427953116336331, 14079524776778682571, 14079524793958289611, 14079529174825193675, 14079532473360077003, 14079533572737487051, 14079533572804595915, 14079533572838150347, 14079533572871442635, 14079675411985354955, 14079813948336525515, 14080096385352618187, 14081644637277147339, 14081679752929759435, 14081785372618019019, 14081811692244717771]
theorem ready264776762845843659 : Closed 264776762845843659 := by
  intro r x y z mark
  exact kai103 mark
theorem ready280539361541640395 : Closed 280539361541640395 := by
  intro r x y z mark
  exact kai131 mark
theorem ready4840434052973744331 : Closed 4840434052973744331 := by
  intro r x y z mark
  exact kai344 mark
theorem ready4856161536016928971 : Closed 4856161536016928971 := by
  intro r x y z mark
  exact C24Far.donor348 mark
theorem ready4856196653749915851 : Closed 4856196653749915851 := by
  intro r x y z mark
  have a : Bank [669688638055945355] := add (fun t => C24Far.donor163 t) empty
  have b := transport (images:=[(4856196653749915851,669688638055945355,59,[(0, 2), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 4856196653749915851 (by decide +kernel) mark
theorem ready4856196653783470283 : Closed 4856196653783470283 := by
  intro r x y z mark
  exact C24Far.donor349 mark
theorem ready4856759466297938123 : Closed 4856759466297938123 := by
  intro r x y z mark
  exact C24Far.donor353 mark
theorem ready4858448451482964171 : Closed 4858448451482964171 := by
  intro r x y z mark
  exact C24Far.donor354 mark
theorem ready4858448453563338955 : Closed 4858448453563338955 := by
  intro r x y z mark
  have a : Bank [669686576471643275] := add (fun t => C24Far.donor162 t) empty
  have b := transport (images:=[(4858448453563338955,669686576471643275,59,[(0, 2), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 4858448453563338955 (by decide +kernel) mark
theorem ready4876462712553754827 : Closed 4876462712553754827 := by
  intro r x y z mark
  exact kai358 mark
theorem ready9450422376022167755 : Closed 9450422376022167755 := by
  intro r x y z mark
  exact C24Far.donor743 mark
theorem ready9452084955748520139 : Closed 9452084955748520139 := by
  intro r x y z mark
  exact C24Far.donor745 mark
theorem ready9452084957862449355 : Closed 9452084957862449355 := by
  intro r x y z mark
  exact C24Far.donor746 mark
theorem ready9467847554444316875 : Closed 9467847554444316875 := by
  intro r x y z mark
  have a : Bank [678139621865197707] := add (fun t => C24Far.donor169 t) empty
  have b := transport (images:=[(9467847554444316875,678139621865197707,51,[(0, 2), (1, 5), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9467847554444316875 (by decide +kernel) mark
theorem ready9467847556558246091 : Closed 9467847556558246091 := by
  intro r x y z mark
  have a : Bank [678114331336167563] := add (fun t => kai168 t) empty
  have b := transport (images:=[(9467847556558246091,678114331336167563,51,[(0, 2), (1, 5), (2, 3)])]) a (by decide +kernel)
  exact b 9467847556558246091 (by decide +kernel) mark
theorem ready9468410369072713931 : Closed 9468410369072713931 := by
  intro r x y z mark
  have a : Bank [606058936321495179] := add (fun t => kai145 t) empty
  have b := transport (images:=[(9468410369072713931,606058936321495179,51,[(0, 2), (1, 5), (2, 3)])]) a (by decide +kernel)
  exact b 9468410369072713931 (by decide +kernel) mark
theorem ready13917683262239822027 : Closed 13917683262239822027 := by
  intro r x y z mark
  have a : Bank [5957165355308729483] := add (fun t => C24Far.donor487 t) empty
  have b := transport (images:=[(13917683262239822027,5957165355308729483,22,[(0, 1), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 13917683262239822027 (by decide +kernel) mark
theorem ready13917685461263077579 : Closed 13917685461263077579 := by
  intro r x y z mark
  have a : Bank [5957165355426169995] := add (fun t => C24Far.donor488 t) empty
  have b := transport (images:=[(13917685461263077579,5957165355426169995,22,[(0, 1), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 13917685461263077579 (by decide +kernel) mark
theorem ready13935416185772593355 : Closed 13935416185772593355 := by
  intro r x y z mark
  have a : Bank [5957144587311285387] := add (fun t => kai485 t) empty
  have b := transport (images:=[(13935416185772593355,5957144587311285387,38,[(0, 1), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13935416185772593355 (by decide +kernel) mark
theorem ready13935418384795848907 : Closed 13935418384795848907 := by
  intro r x y z mark
  have a : Bank [5957152283892679819] := add (fun t => kai486 t) empty
  have b := transport (images:=[(13935418384795848907,5957152283892679819,38,[(0, 1), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13935418384795848907 (by decide +kernel) mark
theorem ready14007469381764010187 : Closed 14007469381764010187 := by
  intro r x y z mark
  have a : Bank [5957144587311285387] := add (fun t => kai485 t) empty
  have b := transport (images:=[(14007469381764010187,5957144587311285387,62,[(0, 4), (1, 4), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 14007469381764010187 (by decide +kernel) mark
theorem ready14007469398943617227 : Closed 14007469398943617227 := by
  intro r x y z mark
  have a : Bank [5957165355308729483] := add (fun t => C24Far.donor487 t) empty
  have b := transport (images:=[(14007469398943617227,5957165355308729483,62,[(0, 4), (1, 4), (2, 3)])]) a (by decide +kernel)
  exact b 14007469398943617227 (by decide +kernel) mark
theorem ready14007475978833776843 : Closed 14007475978833776843 := by
  intro r x y z mark
  have a : Bank [5957451075237749899] := add (fun t => kai489 t) empty
  have b := transport (images:=[(14007475978833776843,5957451075237749899,48,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14007475978833776843 (by decide +kernel) mark
theorem ready14008038791348244683 : Closed 14008038791348244683 := by
  intro r x y z mark
  have a : Bank [5957451075300664459] := add (fun t => kai490 t) empty
  have b := transport (images:=[(14008038791348244683,5957451075300664459,48,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14008038791348244683 (by decide +kernel) mark
theorem ready14061379555679293643 : Closed 14061379555679293643 := by
  intro r x y z mark
  exact C24Far.donor1210 mark
theorem ready14061518092030464203 : Closed 14061518092030464203 := by
  intro r x y z mark
  exact C24Far.donor1211 mark
theorem ready14061519174362222795 : Closed 14061519174362222795 := by
  intro r x y z mark
  have a : Bank [1831340262855853195] := add (fun t => C24Far.donor257 t) empty
  have b := transport (images:=[(14061519174362222795,1831340262855853195,25,[(0, 5), (1, 3), (2, 5)])]) a (by decide +kernel)
  exact b 14061519174362222795 (by decide +kernel) mark
theorem ready14061661013476135115 : Closed 14061661013476135115 := by
  intro r x y z mark
  have a : Bank [14061518092030464203] := add (fun t => C24Far.donor1211 t) empty
  have b := transport (images:=[(14061661013476135115,14061518092030464203,62,[(1, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14061661013476135115 (by decide +kernel) mark
theorem ready14061799567006912715 : Closed 14061799567006912715 := by
  intro r x y z mark
  exact C24Far.donor1213 mark
theorem ready14063797293735497931 : Closed 14063797293735497931 := by
  intro r x y z mark
  exact C24Far.donor1214 mark
theorem ready14063797310915104971 : Closed 14063797310915104971 := by
  intro r x y z mark
  exact C24Far.donor1215 mark
theorem ready14078407672964862155 : Closed 14078407672964862155 := by
  intro r x y z mark
  have a : Bank [6352128744547983499] := add (fun t => C24Far.donor507 t) empty
  have b := transport (images:=[(14078407672964862155,6352128744547983499,60,[(0, 3), (1, 3), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14078407672964862155 (by decide +kernel) mark
theorem ready14078434009704321227 : Closed 14078434009704321227 := by
  intro r x y z mark
  have a : Bank [6362225284899456139] := add (fun t => C24Far.donor516 t) empty
  have b := transport (images:=[(14078434009704321227,6362225284899456139,60,[(0, 3), (1, 3), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14078434009704321227 (by decide +kernel) mark
theorem ready14079392835383349451 : Closed 14079392835383349451 := by
  intro r x y z mark
  have a : Bank [13991644110905454731] := add (fun t => C24Far.donor1188 t) empty
  have b := transport (images:=[(14079392835383349451,13991644110905454731,63,[(1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079392835383349451 (by decide +kernel) mark
theorem ready14079392837463724235 : Closed 14079392837463724235 := by
  intro r x y z mark
  have a : Bank [678114331336167563] := add (fun t => kai168 t) empty
  have b := transport (images:=[(14079392837463724235,678114331336167563,48,[(0, 5), (1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079392837463724235 (by decide +kernel) mark
theorem ready14079393954188513483 : Closed 14079393954188513483 := by
  intro r x y z mark
  have a : Bank [14061518092030464203] := add (fun t => C24Far.donor1211 t) empty
  have b := transport (images:=[(14079393954188513483,14061518092030464203,56,[(1, 2), (2, 5)])]) a (by decide +kernel)
  exact b 14079393954188513483 (by decide +kernel) mark
theorem ready14079427951035961547 : Closed 14079427951035961547 := by
  intro r x y z mark
  have a : Bank [13989673786068480139] := add (fun t => C24Far.donor1187 t) empty
  have b := transport (images:=[(14079427951035961547,13989673786068480139,63,[(1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079427951035961547 (by decide +kernel) mark
theorem ready14079427953116336331 : Closed 14079427953116336331 := by
  intro r x y z mark
  have a : Bank [9899234568377258123] := add (fun t => C24Far.donor876 t) empty
  have b := transport (images:=[(14079427953116336331,9899234568377258123,48,[(0, 5), (1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079427953116336331 (by decide +kernel) mark
theorem ready14079524776778682571 : Closed 14079524776778682571 := by
  intro r x y z mark
  have a : Bank [5957152283892679819] := add (fun t => kai486 t) empty
  have b := transport (images:=[(14079524776778682571,5957152283892679819,62,[(0, 4), (1, 4), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 14079524776778682571 (by decide +kernel) mark
theorem ready14079524793958289611 : Closed 14079524793958289611 := by
  intro r x y z mark
  have a : Bank [5957165355426169995] := add (fun t => C24Far.donor488 t) empty
  have b := transport (images:=[(14079524793958289611,5957165355426169995,62,[(0, 4), (1, 4), (2, 3)])]) a (by decide +kernel)
  exact b 14079524793958289611 (by decide +kernel) mark
theorem ready14079529174825193675 : Closed 14079529174825193675 := by
  intro r x y z mark
  have a : Bank [5957451075237749899] := add (fun t => kai489 t) empty
  have b := transport (images:=[(14079529174825193675,5957451075237749899,20,[(0, 4), (1, 4), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 14079529174825193675 (by decide +kernel) mark
theorem ready14079532473360077003 : Closed 14079532473360077003 := by
  intro r x y z mark
  exact C24Far.donor1225 mark
theorem ready14079533572737487051 : Closed 14079533572737487051 := by
  intro r x y z mark
  have a : Bank [4856161536016928971] := add (fun t => C24Far.donor348 t) empty
  have b := transport (images:=[(14079533572737487051,4856161536016928971,36,[(1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 14079533572737487051 (by decide +kernel) mark
theorem ready14079533572804595915 : Closed 14079533572804595915 := by
  intro r x y z mark
  have a : Bank [678139621865197707] := add (fun t => C24Far.donor169 t) empty
  have b := transport (images:=[(14079533572804595915,678139621865197707,48,[(0, 5), (1, 2), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 14079533572804595915 (by decide +kernel) mark
theorem ready14079533572838150347 : Closed 14079533572838150347 := by
  intro r x y z mark
  have a : Bank [13991644110905454731] := add (fun t => C24Far.donor1188 t) empty
  have b := transport (images:=[(14079533572838150347,13991644110905454731,51,[(1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14079533572838150347 (by decide +kernel) mark
theorem ready14079533572871442635 : Closed 14079533572871442635 := by
  intro r x y z mark
  have a : Bank [1831340262855853195] := add (fun t => C24Far.donor257 t) empty
  have b := transport (images:=[(14079533572871442635,1831340262855853195,56,[(0, 2), (1, 3), (3, 4)])]) a (by decide +kernel)
  exact b 14079533572871442635 (by decide +kernel) mark
theorem ready14079675411985354955 : Closed 14079675411985354955 := by
  intro r x y z mark
  have a : Bank [14061379555679293643] := add (fun t => C24Far.donor1210 t) empty
  have b := transport (images:=[(14079675411985354955,14061379555679293643,56,[(1, 2), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079675411985354955 (by decide +kernel) mark
theorem ready14079813948336525515 : Closed 14079813948336525515 := by
  intro r x y z mark
  have a : Bank [14061518092030464203] := add (fun t => C24Far.donor1211 t) empty
  have b := transport (images:=[(14079813948336525515,14061518092030464203,36,[(1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 14079813948336525515 (by decide +kernel) mark
theorem ready14080096385352618187 : Closed 14080096385352618187 := by
  intro r x y z mark
  have a : Bank [9379958367355973771] := add (fun t => C24Direct.donor707 t) empty
  have b := transport (images:=[(14080096385352618187,9379958367355973771,51,[(1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14080096385352618187 (by decide +kernel) mark
theorem ready14081644637277147339 : Closed 14081644637277147339 := by
  intro r x y z mark
  have a : Bank [9452084957862449355] := add (fun t => C24Far.donor746 t) empty
  have b := transport (images:=[(14081644637277147339,9452084957862449355,57,[(1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14081644637277147339 (by decide +kernel) mark
theorem ready14081679752929759435 : Closed 14081679752929759435 := by
  intro r x y z mark
  have a : Bank [678114331336167563] := add (fun t => kai168 t) empty
  have b := transport (images:=[(14081679752929759435,678114331336167563,45,[(0, 3), (1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 14081679752929759435 (by decide +kernel) mark
theorem ready14081785372618019019 : Closed 14081785372618019019 := by
  intro r x y z mark
  have a : Bank [9452084955748520139] := add (fun t => C24Far.donor745 t) empty
  have b := transport (images:=[(14081785372618019019,9452084955748520139,36,[(1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 14081785372618019019 (by decide +kernel) mark
theorem ready14081811692244717771 : Closed 14081811692244717771 := by
  intro r x y z mark
  have a : Bank [9483610154314522827] := add (fun t => C24Far.donor790 t) empty
  have b := transport (images:=[(14081811692244717771,9483610154314522827,57,[(1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 14081811692244717771 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready264776762845843659 h) ?_
  refine add (fun h => ready280539361541640395 h) ?_
  refine add (fun h => ready4840434052973744331 h) ?_
  refine add (fun h => ready4856161536016928971 h) ?_
  refine add (fun h => ready4856196653749915851 h) ?_
  refine add (fun h => ready4856196653783470283 h) ?_
  refine add (fun h => ready4856759466297938123 h) ?_
  refine add (fun h => ready4858448451482964171 h) ?_
  refine add (fun h => ready4858448453563338955 h) ?_
  refine add (fun h => ready4876462712553754827 h) ?_
  refine add (fun h => ready9450422376022167755 h) ?_
  refine add (fun h => ready9452084955748520139 h) ?_
  refine add (fun h => ready9452084957862449355 h) ?_
  refine add (fun h => ready9467847554444316875 h) ?_
  refine add (fun h => ready9467847556558246091 h) ?_
  refine add (fun h => ready9468410369072713931 h) ?_
  refine add (fun h => ready13917683262239822027 h) ?_
  refine add (fun h => ready13917685461263077579 h) ?_
  refine add (fun h => ready13935416185772593355 h) ?_
  refine add (fun h => ready13935418384795848907 h) ?_
  refine add (fun h => ready14007469381764010187 h) ?_
  refine add (fun h => ready14007469398943617227 h) ?_
  refine add (fun h => ready14007475978833776843 h) ?_
  refine add (fun h => ready14008038791348244683 h) ?_
  refine add (fun h => ready14061379555679293643 h) ?_
  refine add (fun h => ready14061518092030464203 h) ?_
  refine add (fun h => ready14061519174362222795 h) ?_
  refine add (fun h => ready14061661013476135115 h) ?_
  refine add (fun h => ready14061799567006912715 h) ?_
  refine add (fun h => ready14063797293735497931 h) ?_
  refine add (fun h => ready14063797310915104971 h) ?_
  refine add (fun h => ready14078407672964862155 h) ?_
  refine add (fun h => ready14078434009704321227 h) ?_
  refine add (fun h => ready14079392835383349451 h) ?_
  refine add (fun h => ready14079392837463724235 h) ?_
  refine add (fun h => ready14079393954188513483 h) ?_
  refine add (fun h => ready14079427951035961547 h) ?_
  refine add (fun h => ready14079427953116336331 h) ?_
  refine add (fun h => ready14079524776778682571 h) ?_
  refine add (fun h => ready14079524793958289611 h) ?_
  refine add (fun h => ready14079529174825193675 h) ?_
  refine add (fun h => ready14079532473360077003 h) ?_
  refine add (fun h => ready14079533572737487051 h) ?_
  refine add (fun h => ready14079533572804595915 h) ?_
  refine add (fun h => ready14079533572838150347 h) ?_
  refine add (fun h => ready14079533572871442635 h) ?_
  refine add (fun h => ready14079675411985354955 h) ?_
  refine add (fun h => ready14079813948336525515 h) ?_
  refine add (fun h => ready14080096385352618187 h) ?_
  refine add (fun h => ready14081644637277147339 h) ?_
  refine add (fun h => ready14081679752929759435 h) ?_
  refine add (fun h => ready14081785372618019019 h) ?_
  refine add (fun h => ready14081811692244717771 h) ?_
  exact empty
end C24Bank.F011
