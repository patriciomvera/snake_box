import Check129
import G129_K0
import G129_K1
import G129_K2
import G129_K3
import G129_K4
import G129_K5
import G129_K6
import G129_K7
import G129_K8
import G129_K9
import G129_K10
import G129_K11
import G129_K12
import G129_K13
import G129_K14
import G129_K15
import G129_K16
import G129_K17
import G129_K18
import G129_K19
import G129_K20
import G129_K21
import G129_K22
import G129_K23
import G129_K24
import G129_K25
import G129_K26
import G129_K27
import G129_K28
import G129_K29
import G129_K30
import G129_K31
import G129_K32
import G129_K33
import G129_K34
import G129_K35
import G129_K36
import G129_K37
import G129_K38
import G129_K39
import G129_K40
import G129_K41
import G129_K42
import G129_K43
import G129_K44
import G129_K45
import G129_K46
import G129_K47
import G129_K48
import G129_K49
import G129_K50
import G129_K51
import G129_K52
namespace Q6TwoAxis.Mid25.D129
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
theorem gridOK : certified 129 2 leftIds iso129 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47 ++ clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 129 2 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52) rightK := by
    rw [menu,if_neg (by decide),if_pos (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) piece48) piece49) piece50) piece51) piece52)

theorem route129 : RoutedChart 129 2 :=
  completeChart _ _ _ _ _ (by decide) pass129 gridOK
#print axioms route129
end Q6TwoAxis.Mid25.D129
