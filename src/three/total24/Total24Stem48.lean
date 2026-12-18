import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root192 : State × Nat := (⟨37,5570213129806414848,2314850346444300427,6⟩,5570213061086938112)
def list192 : List Nat := [7576544894278476939, 7578515218998011019]
theorem cover192 : (collect 15 root192.1 root192.2).all list192.contains = true := by
  decide +kernel
#print axioms cover192
def root193 : State × Nat := (⟨25,3386565581001196544,3540025483,5⟩,3242450392925340672)
def list193 : List Nat := []
theorem cover193 : (collect 15 root193.1 root193.2).all list193.contains = true := by
  decide +kernel
#print axioms cover193
def root194 : State × Nat := (⟨56,3386565581001196544,72057597544398987,6⟩,2953937442285290496)
def list194 : List Nat := []
theorem cover194 : (collect 15 root194.1 root194.2).all list194.contains = true := by
  decide +kernel
#print axioms cover194
def root195 : State × Nat := (⟨21,3454119575443211264,3492839563,5⟩,3445112376188470272)
def list195 : List Nat := []
theorem cover195 : (collect 15 root195.1 root195.2).all list195.contains = true := by
  decide +kernel
#print axioms cover195
end C24
