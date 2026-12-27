import Check268435465
import G268435465_K0
import G268435465_K1
import G268435465_K2
import G268435465_K3
import G268435465_K4
import G268435465_K5
import G268435465_K6
import G268435465_K7
import G268435465_K8
import G268435465_K9
import G268435465_K10
import G268435465_K11
import G268435465_K12
import G268435465_K13
import G268435465_K14
import G268435465_K15
import G268435465_K16
import G268435465_K17
import G268435465_K18
import G268435465_K19
import G268435465_K20
import G268435465_K21
import G268435465_K22
import G268435465_K23
import G268435465_K24
import G268435465_K25
import G268435465_K26
import G268435465_K27
import G268435465_K28
import G268435465_K29
import G268435465_K30
import G268435465_K31
import G268435465_K32
import G268435465_K33
import G268435465_K34
import G268435465_K35
import G268435465_K36
import G268435465_K37
import G268435465_K38
import G268435465_K39
import G268435465_K40
import G268435465_K41
import G268435465_K42
import G268435465_K43
import G268435465_K44
import G268435465_K45
import G268435465_K46
import G268435465_K47
import G268435465_K48
import G268435465_K49
import G268435465_K50
import G268435465_K51
import G268435465_K52
import G268435465_K53
import G268435465_K54
import G268435465_K55
import G268435465_K56
import G268435465_K57
import G268435465_K58
import G268435465_K59
import G268435465_K60
import G268435465_K61
import G268435465_K62
import G268435465_K63
namespace Q6TwoAxis.Mid25.D268435465
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
theorem gridOK : certified 268435465 3 leftIds iso268435465 ((clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47) ++ (clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52 ++ clues53 ++ clues54 ++ clues55 ++ clues56 ++ clues57 ++ clues58 ++ clues59 ++ clues60 ++ clues61 ++ clues62 ++ clues63)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece48 piece49) piece50) piece51) piece52) piece53) piece54) piece55) piece56) piece57) piece58) piece59) piece60) piece61) piece62) piece63)

theorem route268435465 : RoutedChart 268435465 3 :=
  completeChart _ _ _ _ _ (by decide) pass268435465 gridOK
#print axioms route268435465
end Q6TwoAxis.Mid25.D268435465
