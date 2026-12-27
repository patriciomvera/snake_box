import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root232 : State × Nat := (⟨26,5692408590216987648,3036709003,5⟩,5404178214065012736)
def list232 : List Nat := []
theorem cover232 : (collect 15 root232.1 root232.2).all list232.contains = true := by
  decide +kernel
#print axioms cover232
def root233 : State × Nat := (⟨56,5692408590216987648,72057597007528075,6⟩,5259780451501081600)
def list233 : List Nat := []
theorem cover233 : (collect 15 root233.1 root233.2).all list233.contains = true := by
  decide +kernel
#print axioms cover233
def root234 : State × Nat := (⟨22,5759962584690459648,2958065803,5⟩,5741948186180715520)
def list234 : List Nat := [263801790608475275, 696100213275001995, 696170564839310475, 768204948873970827, 840260343888643211, 840260412608119947, 840326383305786507, 4722977969941021835, 5263409925225481355, 5263417621806875787, 5270138936387470475, 5272109261224445067, 5307575108289987723, 5379609492324648075, 5451893723196851339]
theorem cover234 : (collect 15 root234.1 root234.2).all list234.contains = true := by
  decide +kernel
#print axioms cover234
def root235 : State × Nat := (⟨52,5759962584690459648,4503602581241995,6⟩,5732659443230049280)
def list235 : List Nat := []
theorem cover235 : (collect 15 root235.1 root235.2).all list235.contains = true := by
  decide +kernel
#print axioms cover235
end C24
