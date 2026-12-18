import F295Start
namespace C24Bank.F295
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨46,6987053776678159360,576560810143285387,6⟩,2375367483372864512)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,6987053776678159360,576490510118584459,6⟩,6982549764733928448)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨60,6987053776678159360,1729411946005954699,6⟩,65021149141271552)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨12,6987053776678159360,576490441399111819,6⟩,6987053776409723904)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,6986842739148329984,1801451947857838219,6⟩,64810111611442176)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨48,6986842739148329984,648811918227701899,6⟩,6980650289660695552)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨24,6986842739148329984,648530443267768459,6⟩,6986842738879894528)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,4753268224063439872,576594895003746443,6⟩,141581930758145024)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨36,4753268224063439872,576524594979045515,6⟩,4748764349558162432)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,4753268224063439872,1729446030866415755,6⟩,65021011702318080)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F295
