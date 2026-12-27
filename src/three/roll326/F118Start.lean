import Extra452
import Far0179
import Far0241
import Far0388
import Far0390
import Far0401
import Far0384
import Far0385
import Far0393
import Far0404
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,13812328350338777088,1081131147,5⟩,13803321150547165184)
def values : List Nat := [120821279592857739, 399455273396256907, 399464052309409931, 399472728143347851, 399481507056500875, 696147353076285579, 1264137468319416459, 1264172583972028555, 1804578357135851659, 1838922702341062795, 9334570545702813835, 9334588000449904779, 9334593635564437643, 9334595834587693195, 9334596933981880459, 9334601332028391563, 9334603531051647115, 9334605455196995723, 9334605592635949195, 9334605661355425931, 9334605712895033483, 9334614388728971403, 9334618786775482507, 9334620985798738059, 9334622909944086667, 9334623116102516875, 9334623167642124427, 9335168662848454795, 9335186117595545739, 9341937135767306379, 9341941258935910539, 9622545835156881547, 9622554614070034571, 9622563289903972491, 9622572068817125515, 9622825111227777163, 9622835814286278795, 9622842565974868107, 9622853269033369739, 9629886036942307467, 9837861960273674379, 9837870893923090571, 9837875017091694731, 9837878590387044491, 9837896045134135435, 9875028889266339979, 9875046344013430923, 9881801743051833483, 9908802588054175883, 9908804787077431435, 9908810284518129803, 9908812483541385355, 9908827739265220747, 9908829938288476299, 9917267590117376139, 9918393215146311819, 10461367172594712715, 10487228030080041099, 10487263145732653195, 10487507306150936715, 10487544345948897419, 10487790842594508939, 10487796615147995275, 10487804311611949195, 10487808434780553355, 11062005567637733515, 11062013264101687435, 11062285943102816395, 11640413554882953355, 11640431009630044299]
theorem ready120821279592857739 : Closed 120821279592857739 := by
  intro r x y z mark
  exact kai30 mark
theorem ready399455273396256907 : Closed 399455273396256907 := by
  intro r x y z mark
  exact kai135 mark
theorem ready399464052309409931 : Closed 399464052309409931 := by
  intro r x y z mark
  exact kai136 mark
theorem ready399472728143347851 : Closed 399472728143347851 := by
  intro r x y z mark
  exact kai137 mark
theorem ready399481507056500875 : Closed 399481507056500875 := by
  intro r x y z mark
  exact kai138 mark
theorem ready696147353076285579 : Closed 696147353076285579 := by
  intro r x y z mark
  exact C24Far.donor179 mark
theorem ready1264137468319416459 : Closed 1264137468319416459 := by
  intro r x y z mark
  exact kai200 mark
theorem ready1264172583972028555 : Closed 1264172583972028555 := by
  intro r x y z mark
  have a : Bank [1264137468382331019] := add (fun t => kai201 t) empty
  have b := transport (images:=[(1264172583972028555,1264137468382331019,55,[(0, 2)])]) a (by decide +kernel)
  exact b 1264172583972028555 (by decide +kernel) mark
theorem ready1804578357135851659 : Closed 1804578357135851659 := by
  intro r x y z mark
  exact C24Far.donor241 mark
theorem ready1838922702341062795 : Closed 1838922702341062795 := by
  intro r x y z mark
  exact kai258 mark
theorem ready9334570545702813835 : Closed 9334570545702813835 := by
  intro r x y z mark
  exact C24Far.donor640 mark
theorem ready9334588000449904779 : Closed 9334588000449904779 := by
  intro r x y z mark
  exact C24Far.donor641 mark
theorem ready9334593635564437643 : Closed 9334593635564437643 := by
  intro r x y z mark
  exact C24Far.donor650 mark
theorem ready9334595834587693195 : Closed 9334595834587693195 := by
  intro r x y z mark
  have a : Bank [1282165180216689803] := add (fun t => kai220 t) empty
  have b := transport (images:=[(9334595834587693195,1282165180216689803,43,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9334595834587693195 (by decide +kernel) mark
theorem ready9334596933981880459 : Closed 9334596933981880459 := by
  intro r x y z mark
  exact C24Far.donor653 mark
theorem ready9334601332028391563 : Closed 9334601332028391563 := by
  intro r x y z mark
  exact C24Far.donor654 mark
theorem ready9334603531051647115 : Closed 9334603531051647115 := by
  intro r x y z mark
  exact C24Far.donor655 mark
theorem ready9334605455196995723 : Closed 9334605455196995723 := by
  intro r x y z mark
  have a : Bank [9334603531051647115] := add (fun t => C24Far.donor655 t) empty
  have b := transport (images:=[(9334605455196995723,9334603531051647115,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334605455196995723 (by decide +kernel) mark
theorem ready9334605592635949195 : Closed 9334605592635949195 := by
  intro r x y z mark
  exact C24Far.donor656 mark
theorem ready9334605661355425931 : Closed 9334605661355425931 := by
  intro r x y z mark
  have a : Bank [9334570545702813835] := add (fun t => C24Far.donor640 t) empty
  have b := transport (images:=[(9334605661355425931,9334570545702813835,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334605661355425931 (by decide +kernel) mark
theorem ready9334605712895033483 : Closed 9334605712895033483 := by
  intro r x y z mark
  have a : Bank [9334596933981880459] := add (fun t => C24Far.donor653 t) empty
  have b := transport (images:=[(9334605712895033483,9334596933981880459,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334605712895033483 (by decide +kernel) mark
theorem ready9334614388728971403 : Closed 9334614388728971403 := by
  intro r x y z mark
  exact C24Far.donor657 mark
theorem ready9334618786775482507 : Closed 9334618786775482507 := by
  intro r x y z mark
  exact C24Far.donor658 mark
theorem ready9334620985798738059 : Closed 9334620985798738059 := by
  intro r x y z mark
  exact C24Far.donor659 mark
theorem ready9334622909944086667 : Closed 9334622909944086667 := by
  intro r x y z mark
  have a : Bank [9334620985798738059] := add (fun t => C24Far.donor659 t) empty
  have b := transport (images:=[(9334622909944086667,9334620985798738059,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334622909944086667 (by decide +kernel) mark
theorem ready9334623116102516875 : Closed 9334623116102516875 := by
  intro r x y z mark
  have a : Bank [9334588000449904779] := add (fun t => C24Far.donor641 t) empty
  have b := transport (images:=[(9334623116102516875,9334588000449904779,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334623116102516875 (by decide +kernel) mark
theorem ready9334623167642124427 : Closed 9334623167642124427 := by
  intro r x y z mark
  have a : Bank [9334614388728971403] := add (fun t => C24Far.donor657 t) empty
  have b := transport (images:=[(9334623167642124427,9334614388728971403,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9334623167642124427 (by decide +kernel) mark
theorem ready9335168662848454795 : Closed 9335168662848454795 := by
  intro r x y z mark
  exact C24Far.donor667 mark
theorem ready9335186117595545739 : Closed 9335186117595545739 := by
  intro r x y z mark
  exact C24Far.donor668 mark
theorem ready9341937135767306379 : Closed 9341937135767306379 := by
  intro r x y z mark
  exact C24Far.donor698 mark
theorem ready9341941258935910539 : Closed 9341941258935910539 := by
  intro r x y z mark
  exact C24Far.donor699 mark
theorem ready9622545835156881547 : Closed 9622545835156881547 := by
  intro r x y z mark
  exact C24Far.donor811 mark
theorem ready9622554614070034571 : Closed 9622554614070034571 := by
  intro r x y z mark
  exact C24Far.donor812 mark
theorem ready9622563289903972491 : Closed 9622563289903972491 := by
  intro r x y z mark
  exact C24Far.donor813 mark
theorem ready9622572068817125515 : Closed 9622572068817125515 := by
  intro r x y z mark
  exact C24Far.donor814 mark
theorem ready9622825111227777163 : Closed 9622825111227777163 := by
  intro r x y z mark
  have a : Bank [1282165181290430603] := add (fun t => kai221 t) empty
  have b := transport (images:=[(9622825111227777163,1282165181290430603,43,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9622825111227777163 (by decide +kernel) mark
theorem ready9622835814286278795 : Closed 9622835814286278795 := by
  intro r x y z mark
  have a : Bank [9334593634390295691] := add (fun t => C24Far.donor647 t) empty
  have b := transport (images:=[(9622835814286278795,9334593634390295691,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 9622835814286278795 (by decide +kernel) mark
theorem ready9622842565974868107 : Closed 9622842565974868107 := by
  intro r x y z mark
  have a : Bank [1273758315386544267] := add (fun t => kai209 t) empty
  have b := transport (images:=[(9622842565974868107,1273758315386544267,43,[(1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9622842565974868107 (by decide +kernel) mark
theorem ready9622853269033369739 : Closed 9622853269033369739 := by
  intro r x y z mark
  have a : Bank [9334593634656633995] := add (fun t => C24Far.donor648 t) empty
  have b := transport (images:=[(9622853269033369739,9334593634656633995,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 9622853269033369739 (by decide +kernel) mark
theorem ready9629886036942307467 : Closed 9629886036942307467 := by
  intro r x y z mark
  have a : Bank [9414009005517615243] := add (fun t => C24Far.donor722 t) empty
  have b := transport (images:=[(9629886036942307467,9414009005517615243,63,[(0, 3), (2, 5)])]) a (by decide +kernel)
  exact b 9629886036942307467 (by decide +kernel) mark
theorem ready9837861960273674379 : Closed 9837861960273674379 := by
  intro r x y z mark
  have a : Bank [5270138936387470475] := add (fun t => C24Far.donor388 t) empty
  have b := transport (images:=[(9837861960273674379,5270138936387470475,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837861960273674379 (by decide +kernel) mark
theorem ready9837870893923090571 : Closed 9837870893923090571 := by
  intro r x y z mark
  have a : Bank [5270701883654452363] := add (fun t => C24Far.donor390 t) empty
  have b := transport (images:=[(9837870893923090571,5270701883654452363,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9837870893923090571 (by decide +kernel) mark
theorem ready9837875017091694731 : Closed 9837875017091694731 := by
  intro r x y z mark
  have a : Bank [5272672208491426955] := add (fun t => C24Far.donor401 t) empty
  have b := transport (images:=[(9837875017091694731,5272672208491426955,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9837875017091694731 (by decide +kernel) mark
theorem ready9837878590387044491 : Closed 9837878590387044491 := by
  intro r x y z mark
  have a : Bank [5270138933703128203] := add (fun t => C24Far.donor384 t) empty
  have b := transport (images:=[(9837878590387044491,5270138933703128203,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837878590387044491 (by decide +kernel) mark
theorem ready9837896045134135435 : Closed 9837896045134135435 := by
  intro r x y z mark
  have a : Bank [5270138934239995019] := add (fun t => C24Far.donor385 t) empty
  have b := transport (images:=[(9837896045134135435,5270138934239995019,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9837896045134135435 (by decide +kernel) mark
theorem ready9875028889266339979 : Closed 9875028889266339979 := by
  intro r x y z mark
  have a : Bank [9335203847254089867] := add (fun t => C24Far.donor669 t) empty
  have b := transport (images:=[(9875028889266339979,9335203847254089867,63,[(0, 2), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9875028889266339979 (by decide +kernel) mark
theorem ready9875046344013430923 : Closed 9875046344013430923 := by
  intro r x y z mark
  have a : Bank [9335221164562227339] := add (fun t => C24Far.donor670 t) empty
  have b := transport (images:=[(9875046344013430923,9335221164562227339,63,[(0, 2), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9875046344013430923 (by decide +kernel) mark
theorem ready9881801743051833483 : Closed 9881801743051833483 := by
  intro r x y z mark
  exact C24Far.donor872 mark
theorem ready9908802588054175883 : Closed 9908802588054175883 := by
  intro r x y z mark
  have a : Bank [5270701883788407947] := add (fun t => C24Far.donor393 t) empty
  have b := transport (images:=[(9908802588054175883,5270701883788407947,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9908802588054175883 (by decide +kernel) mark
theorem ready9908804787077431435 : Closed 9908804787077431435 := by
  intro r x y z mark
  have a : Bank [5272944887509070987] := add (fun t => C24Far.donor404 t) empty
  have b := transport (images:=[(9908804787077431435,5272944887509070987,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9908804787077431435 (by decide +kernel) mark
theorem ready9908810284518129803 : Closed 9908810284518129803 := by
  intro r x y z mark
  exact C24Far.donor879 mark
theorem ready9908812483541385355 : Closed 9908812483541385355 := by
  intro r x y z mark
  exact C24Far.donor880 mark
theorem ready9908827739265220747 : Closed 9908827739265220747 := by
  intro r x y z mark
  exact C24Far.donor881 mark
theorem ready9908829938288476299 : Closed 9908829938288476299 := by
  intro r x y z mark
  exact C24Far.donor882 mark
theorem ready9917267590117376139 : Closed 9917267590117376139 := by
  intro r x y z mark
  exact C24Far.donor885 mark
theorem ready9918393215146311819 : Closed 9918393215146311819 := by
  intro r x y z mark
  have a : Bank [9483610154345980107] := add (fun t => C24Far.donor791 t) empty
  have b := transport (images:=[(9918393215146311819,9483610154345980107,13,[(0, 3), (1, 4), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9918393215146311819 (by decide +kernel) mark
theorem ready10461367172594712715 : Closed 10461367172594712715 := by
  intro r x y z mark
  have a : Bank [93219278638060683] := add (fun t => kai14 t) empty
  have b := transport (images:=[(10461367172594712715,93219278638060683,51,[(0, 1), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 10461367172594712715 (by decide +kernel) mark
theorem ready10487228030080041099 : Closed 10487228030080041099 := by
  intro r x y z mark
  exact C24Far.donor917 mark
theorem ready10487263145732653195 : Closed 10487263145732653195 := by
  intro r x y z mark
  exact C24Far.donor919 mark
theorem ready10487507306150936715 : Closed 10487507306150936715 := by
  intro r x y z mark
  have a : Bank [9334593634819166347] := add (fun t => C24Far.donor649 t) empty
  have b := transport (images:=[(10487507306150936715,9334593634819166347,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487507306150936715 (by decide +kernel) mark
theorem ready10487544345948897419 : Closed 10487544345948897419 := by
  intro r x y z mark
  have a : Bank [1804582754008220811] := add (fun t => kai245 t) empty
  have b := transport (images:=[(10487544345948897419,1804582754008220811,29,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 10487544345948897419 (by decide +kernel) mark
theorem ready10487790842594508939 : Closed 10487790842594508939 := by
  intro r x y z mark
  have a : Bank [120821281606108299] := add (fun t => kai32 t) empty
  have b := transport (images:=[(10487790842594508939,120821281606108299,25,[(1, 3), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10487790842594508939 (by decide +kernel) mark
theorem ready10487796615147995275 : Closed 10487796615147995275 := by
  intro r x y z mark
  have a : Bank [9810840225135501451] := add (fun t => C24Far.donor829 t) empty
  have b := transport (images:=[(10487796615147995275,9810840225135501451,63,[(0, 3), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 10487796615147995275 (by decide +kernel) mark
theorem ready10487804311611949195 : Closed 10487804311611949195 := by
  intro r x y z mark
  exact C24Far.donor936 mark
theorem ready10487808434780553355 : Closed 10487808434780553355 := by
  intro r x y z mark
  exact C24Far.donor937 mark
theorem ready11062005567637733515 : Closed 11062005567637733515 := by
  intro r x y z mark
  have a : Bank [5270701883755114635] := add (fun t => kai391 t) empty
  have b := transport (images:=[(11062005567637733515,5270701883755114635,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11062005567637733515 (by decide +kernel) mark
theorem ready11062013264101687435 : Closed 11062013264101687435 := by
  intro r x y z mark
  exact C24Far.donor1003 mark
theorem ready11062285943102816395 : Closed 11062285943102816395 := by
  intro r x y z mark
  have a : Bank [4694241131518800011] := add (fun t => kai323 t) empty
  have b := transport (images:=[(11062285943102816395,4694241131518800011,62,[(0, 3), (1, 2), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11062285943102816395 (by decide +kernel) mark
theorem ready11640413554882953355 : Closed 11640413554882953355 := by
  intro r x y z mark
  have a : Bank [6451523446713385099] := add (fun t => C24Far.donor550 t) empty
  have b := transport (images:=[(11640413554882953355,6451523446713385099,34,[(0, 5), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11640413554882953355 (by decide +kernel) mark
theorem ready11640431009630044299 : Closed 11640431009630044299 := by
  intro r x y z mark
  have a : Bank [6416057599647842443] := add (fun t => C24Far.donor529 t) empty
  have b := transport (images:=[(11640431009630044299,6416057599647842443,34,[(0, 5), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11640431009630044299 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready120821279592857739 h) ?_
  refine add (fun h => ready399455273396256907 h) ?_
  refine add (fun h => ready399464052309409931 h) ?_
  refine add (fun h => ready399472728143347851 h) ?_
  refine add (fun h => ready399481507056500875 h) ?_
  refine add (fun h => ready696147353076285579 h) ?_
  refine add (fun h => ready1264137468319416459 h) ?_
  refine add (fun h => ready1264172583972028555 h) ?_
  refine add (fun h => ready1804578357135851659 h) ?_
  refine add (fun h => ready1838922702341062795 h) ?_
  refine add (fun h => ready9334570545702813835 h) ?_
  refine add (fun h => ready9334588000449904779 h) ?_
  refine add (fun h => ready9334593635564437643 h) ?_
  refine add (fun h => ready9334595834587693195 h) ?_
  refine add (fun h => ready9334596933981880459 h) ?_
  refine add (fun h => ready9334601332028391563 h) ?_
  refine add (fun h => ready9334603531051647115 h) ?_
  refine add (fun h => ready9334605455196995723 h) ?_
  refine add (fun h => ready9334605592635949195 h) ?_
  refine add (fun h => ready9334605661355425931 h) ?_
  refine add (fun h => ready9334605712895033483 h) ?_
  refine add (fun h => ready9334614388728971403 h) ?_
  refine add (fun h => ready9334618786775482507 h) ?_
  refine add (fun h => ready9334620985798738059 h) ?_
  refine add (fun h => ready9334622909944086667 h) ?_
  refine add (fun h => ready9334623116102516875 h) ?_
  refine add (fun h => ready9334623167642124427 h) ?_
  refine add (fun h => ready9335168662848454795 h) ?_
  refine add (fun h => ready9335186117595545739 h) ?_
  refine add (fun h => ready9341937135767306379 h) ?_
  refine add (fun h => ready9341941258935910539 h) ?_
  refine add (fun h => ready9622545835156881547 h) ?_
  refine add (fun h => ready9622554614070034571 h) ?_
  refine add (fun h => ready9622563289903972491 h) ?_
  refine add (fun h => ready9622572068817125515 h) ?_
  refine add (fun h => ready9622825111227777163 h) ?_
  refine add (fun h => ready9622835814286278795 h) ?_
  refine add (fun h => ready9622842565974868107 h) ?_
  refine add (fun h => ready9622853269033369739 h) ?_
  refine add (fun h => ready9629886036942307467 h) ?_
  refine add (fun h => ready9837861960273674379 h) ?_
  refine add (fun h => ready9837870893923090571 h) ?_
  refine add (fun h => ready9837875017091694731 h) ?_
  refine add (fun h => ready9837878590387044491 h) ?_
  refine add (fun h => ready9837896045134135435 h) ?_
  refine add (fun h => ready9875028889266339979 h) ?_
  refine add (fun h => ready9875046344013430923 h) ?_
  refine add (fun h => ready9881801743051833483 h) ?_
  refine add (fun h => ready9908802588054175883 h) ?_
  refine add (fun h => ready9908804787077431435 h) ?_
  refine add (fun h => ready9908810284518129803 h) ?_
  refine add (fun h => ready9908812483541385355 h) ?_
  refine add (fun h => ready9908827739265220747 h) ?_
  refine add (fun h => ready9908829938288476299 h) ?_
  refine add (fun h => ready9917267590117376139 h) ?_
  refine add (fun h => ready9918393215146311819 h) ?_
  refine add (fun h => ready10461367172594712715 h) ?_
  refine add (fun h => ready10487228030080041099 h) ?_
  refine add (fun h => ready10487263145732653195 h) ?_
  refine add (fun h => ready10487507306150936715 h) ?_
  refine add (fun h => ready10487544345948897419 h) ?_
  refine add (fun h => ready10487790842594508939 h) ?_
  refine add (fun h => ready10487796615147995275 h) ?_
  refine add (fun h => ready10487804311611949195 h) ?_
  refine add (fun h => ready10487808434780553355 h) ?_
  refine add (fun h => ready11062005567637733515 h) ?_
  refine add (fun h => ready11062013264101687435 h) ?_
  refine add (fun h => ready11062285943102816395 h) ?_
  refine add (fun h => ready11640413554882953355 h) ?_
  refine add (fun h => ready11640431009630044299 h) ?_
  exact empty
end C24Bank.F118
