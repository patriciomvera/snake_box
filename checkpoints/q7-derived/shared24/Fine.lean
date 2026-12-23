import Region
open SFE SPL SPP
def localRows : List Nat := [277689567220625611, 5937441081556758731, 5937448778138153163, 6043846319318266059, 15142798719768096971, 15142806416349491403]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem fine00 :
    (eM l6 12 24 3 ⟨31,16140777043239632896,2684383435,5⟩ 6917405006250639360).all localRows.contains = true := by
  decide +kernel
#print axioms fine00
