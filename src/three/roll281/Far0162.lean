import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p162_0 : List Key := [(669686576471643275, 0, 12, 37), (669686576471643275, 0, 37, 12)]
theorem checked162_0 : p162_0.all (fun (_,x,y,z) => !possible 669686576471643275 x y z) = true := by decide +kernel
def p162_1 : List Key := [(669686576471643275, 12, 0, 59), (669686576471643275, 12, 59, 0)]
theorem checked162_1 : p162_1.all (fun (_,x,y,z) => !possible 669686576471643275 x y z) = true := by decide +kernel
def p162_2 : List Key := [(669686576471643275, 37, 0, 59), (669686576471643275, 37, 59, 0), (669686576471643275, 59, 12, 37), (669686576471643275, 59, 37, 12)]
theorem checked162_2 : p162_2.all (fun (_,x,y,z) => !possible 669686576471643275 x y z) = true := by decide +kernel
theorem pass162 : accepted 669686576471643275 669633662474552459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 669686576471643275 669633662474552459 = p162_0 ++ p162_1 ++ p162_2 from by decide +kernel]
  simp only [List.all_append,checked162_0,checked162_1,checked162_2,Bool.and_self]
theorem donor162 {s x y z : Nat} (mark : Marked 24 s 669686576471643275 x y z) :
    LightExcluded s 24 669686576471643275 x y z := applyCheck pass162 mark
#print axioms donor162
end C24Far
