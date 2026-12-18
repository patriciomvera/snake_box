import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p306_0 : List Key := [(3009298661206446219, 0, 49, 55), (3009298661206446219, 0, 55, 49)]
theorem checked306_0 : p306_0.all (fun (_,x,y,z) => !possible 3009298661206446219 x y z) = true := by decide +kernel
def p306_1 : List Key := [(3009298661206446219, 36, 49, 55), (3009298661206446219, 36, 55, 49)]
theorem checked306_1 : p306_1.all (fun (_,x,y,z) => !possible 3009298661206446219 x y z) = true := by decide +kernel
def p306_2 : List Key := [(3009298661206446219, 49, 0, 36), (3009298661206446219, 49, 36, 0)]
theorem checked306_2 : p306_2.all (fun (_,x,y,z) => !possible 3009298661206446219 x y z) = true := by decide +kernel
def p306_3 : List Key := [(3009298661206446219, 55, 0, 36), (3009298661206446219, 55, 36, 0)]
theorem checked306_3 : p306_3.all (fun (_,x,y,z) => !possible 3009298661206446219 x y z) = true := by decide +kernel
theorem pass306 : accepted 3009298661206446219 2305878400549572747 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3009298661206446219 2305878400549572747 = p306_0 ++ p306_1 ++ p306_2 ++ p306_3 from by decide +kernel]
  simp only [List.all_append,checked306_0,checked306_1,checked306_2,checked306_3,Bool.and_self]
theorem donor306 {s x y z : Nat} (mark : Marked 24 s 3009298661206446219 x y z) :
    LightExcluded s 24 3009298661206446219 x y z := applyCheck pass306 mark
#print axioms donor306
end C24Far
