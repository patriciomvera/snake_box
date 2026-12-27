import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨48,6989059337409794048,72344568921621643,6⟩,6982866887922159616)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,2593794247126679552,127545697666187,6⟩,287948901450776576)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨36,2593794247126679552,92430045054091,6⟩,2589290510060355584)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨60,2593794247126679552,1153013865932424331,6⟩,211390043979251712)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨12,2593794247126679552,92361325581451,6⟩,2593794246858244096)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,3728736537596137472,75112736916619,6⟩,3724232800529813504)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,3728736537596137472,18089442526921867,6⟩,3687078241038766080)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨60,2575815101708767232,5764682292173767819,6⟩,193410898561339392)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,2575815101708767232,4629775186076402827,6⟩,2534156805151395840)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,8339314248302727168,4761172608139,6⟩,8334792919050358784)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F272
