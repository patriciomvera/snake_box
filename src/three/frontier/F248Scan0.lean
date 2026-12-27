import F248Start
namespace C24Bank.F248
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,1081566653202043904,60798597657034891,6⟩,504542950945199104)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,793336259870200832,25895700544913547,6⟩,216312557613356032)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨58,793336259870200832,311874276882940043,6⟩,144813515415229440)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨34,793336259870200832,23643917911097483,6⟩,793331861823689728)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨18,793336259870200832,23643900731490443,6⟩,793336259803091968)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨58,795517708119839744,4922434395403485323,6⟩,146994963664868352)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨46,795517708119839744,4634274387995951243,6⟩,795495717887284224)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨34,1083748067091682304,22518292882161803,6⟩,1083743669045171200)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨46,1083748067091682304,22588644446470283,6⟩,1083726076859126784)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,5512546011459097600,7599827058720907,6⟩,4900056462136710144)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F248
