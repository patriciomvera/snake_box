import F274Start
namespace C24Bank.F274
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨12,192258833713725440,6052855493720838283,6⟩,192258833713725440)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,192295186315870208,6052837901804273803,6⟩,192295186309578752)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨12,192295186315870208,6052837901803229323,6⟩,192295186315870208)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,2450867717015605248,4962966791711129739,6⟩,144461620407439360)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,2450867717015605248,4956211392270073995,6⟩,2450304767062183936)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,2452837973132054528,4931441594319536267,6⟩,146431876523888640)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨48,2452837973132054528,4922715870041505931,6⟩,2452275023178633216)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,2452837973132054528,4922434463784272011,6⟩,2452820243507056640)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨20,2452837973132054528,4922434395065843851,6⟩,2452837972861521920)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,2462126630184685568,4917931139034808459,6⟩,2462108900559687680)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F274
