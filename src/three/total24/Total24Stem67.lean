import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root268 : State × Nat := (⟨28,8286481975585280000,2634055819,5⟩,7133560470977380352)
def list268 : List Nat := []
theorem cover268 : (collect 15 root268.1 root268.2).all list268.contains = true := by
  decide +kernel
#print axioms cover268
def root269 : State × Nat := (⟨56,8286481975585280000,72057596403548299,6⟩,6989162708414238720)
def list269 : List Nat := []
theorem cover269 : (collect 15 root269.1 root269.2).all list269.contains = true := by
  decide +kernel
#print axioms cover269
def root270 : State × Nat := (⟨22,8357413669980606464,2353299595,5⟩,8339399271470075904)
def list270 : List Nat := [263757947179667595, 263775264487805067, 263775401660420235, 263775401926758539, 263828298743976075, 1282169322411954315, 1282239673976262795, 2417066807783624843, 2417137159347933323, 2497560817102524555, 2569616212117196939, 4722977969538371723, 7108965360553201803]
theorem cover270 : (collect 15 root270.1 root270.2).all list270.contains = true := by
  decide +kernel
#print axioms cover270
def root271 : State × Nat := (⟨50,8357413669980606464,1125902255947915,6⟩,8336865979500859392)
def list271 : List Nat := []
theorem cover271 : (collect 15 root271.1 root271.2).all list271.contains = true := by
  decide +kernel
#print axioms cover271
end C24
