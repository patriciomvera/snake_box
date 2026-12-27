import F010Start
namespace C24Bank.F010
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨54,16755833885558046720,94857067436724427,6⟩,12108119070111694848)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨36,16755833885558046720,76842737646719179,6⟩,16755833748119093248)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,16788997423994503168,72069688951066827,6⟩,16212395934202724352)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,16788997423994503168,72096077230133451,6⟩,14483013539853500416)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨43,16789032591186722816,72071887974322379,6⟩,16212431101394944000)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨34,16789032591186722816,72063109061169355,6⟩,16787906691279880192)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F010
