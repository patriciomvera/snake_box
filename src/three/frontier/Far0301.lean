import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p301_0 : List Key := [(3001958476065064075, 0, 34, 48)]
theorem checked301_0 : p301_0.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
def p301_1 : List Key := [(3001958476065064075, 0, 48, 34)]
theorem checked301_1 : p301_1.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
def p301_2 : List Key := [(3001958476065064075, 34, 0, 43), (3001958476065064075, 34, 43, 0)]
theorem checked301_2 : p301_2.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
def p301_3 : List Key := [(3001958476065064075, 43, 34, 48)]
theorem checked301_3 : p301_3.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
def p301_4 : List Key := [(3001958476065064075, 43, 48, 34), (3001958476065064075, 48, 0, 43)]
theorem checked301_4 : p301_4.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
def p301_5 : List Key := [(3001958476065064075, 48, 43, 0)]
theorem checked301_5 : p301_5.all (fun (_,x,y,z) => !possible 3001958476065064075 x y z) = true := by decide +kernel
theorem pass301 : accepted 3001958476065064075 2929600354575500427 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3001958476065064075 2929600354575500427 = p301_0 ++ p301_1 ++ p301_2 ++ p301_3 ++ p301_4 ++ p301_5 from by decide +kernel]
  simp only [List.all_append,checked301_0,checked301_1,checked301_2,checked301_3,checked301_4,checked301_5,Bool.and_self]
theorem donor301 {s x y z : Nat} (mark : Marked 24 s 3001958476065064075 x y z) :
    LightExcluded s 24 3001958476065064075 x y z := applyCheck pass301 mark
#print axioms donor301
end C24Far
