import F308Start
namespace C24Bank.F308
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨43,89790535144047616,13835192197848268939,6⟩,89790535144047616)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,89790535144047616,13979298589831102603,6⟩,17169991119143936)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,224907320058184704,13844188539425685643,6⟩,219840770475295744)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,17733078545073152,13835158112987807883,6⟩,17733078545073152)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,17733078545073152,13979264504970641547,6⟩,17170128558097408)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,17460399644607488,14051319899985313931,6⟩,16897449657631744)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨48,17460399644607488,13907486186886168715,6⟩,11267950156973056)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨24,17460399644607488,13907204711926235275,6⟩,17460399275508736)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,220405919454069760,13844153423773073547,6⟩,219842969498551296)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨53,220124444476310528,13848656885961490571,6⟩,219561494520792064)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F308
