import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨10,192260001977335808,6052837899521537163,6⟩,192260001977335808)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨53,721437081559368704,5827657918085902475,6⟩,720873994164896768)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨51,721437081559368704,5820902518644846731,6⟩,144413379302523904)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,730162788657267712,5785999621532725387,6⟩,153139086400422912)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨48,730162788657267712,5784029296695750795,6⟩,729599838703846400)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,730162788657267712,5783747838898909323,6⟩,730158390610756608)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨18,730162788657267712,5783747821719302283,6⟩,730162788590158848)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨36,732695994728449024,5782622265409581195,6⟩,732695857289495552)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨34,732695994728449024,5782622213869973643,6⟩,732691596681937920)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨18,732696080627532800,5782621921816653963,6⟩,732696080560423936)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F150
