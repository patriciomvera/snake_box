import F233Start
namespace C24Bank.F233
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,5233321786510148608,75716771704766603,6⟩,4620832237187761152)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨54,5233321786510148608,91479370400563339,6⟩,585606696181695488)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,5233321786510148608,73464989070950539,6⟩,5233317113585730560)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨18,5233321786510148608,73464971891343499,6⟩,5233321786505954304)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,5226566335529747456,85849870866350219,6⟩,5190537401071830016)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨54,5226566335529747456,94857070121091211,6⟩,578851245201294336)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨36,5226566335529747456,76842740331085963,6⟩,5226548331026842624)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,5259712281780159488,72069691635433611,6⟩,4683251529476736000)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,5259712281780159488,72096079914500235,6⟩,5259712144341206016)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨43,5259677080228200448,72071890658689163,6⟩,4683216327924776960)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F233
