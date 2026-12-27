import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨54,8339314248302727168,18019090962613387,6⟩,3687095833224810496)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,8336781042231808000,3382117295752331,6⟩,8300189295259422720)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨48,8336781042231808000,1411792458777739,6⟩,8259656898613088256)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨54,8336781042231808000,19144715991549067,6⟩,3684562627153891328)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F272
