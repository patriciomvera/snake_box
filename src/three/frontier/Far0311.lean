import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p311_0 : List Key := [(3534884049748525195, 0, 21, 49), (3534884049748525195, 0, 49, 21)]
theorem checked311_0 : p311_0.all (fun (_,x,y,z) => !possible 3534884049748525195 x y z) = true := by decide +kernel
def p311_1 : List Key := [(3534884049748525195, 21, 0, 36), (3534884049748525195, 21, 36, 0)]
theorem checked311_1 : p311_1.all (fun (_,x,y,z) => !possible 3534884049748525195 x y z) = true := by decide +kernel
def p311_2 : List Key := [(3534884049748525195, 36, 21, 49)]
theorem checked311_2 : p311_2.all (fun (_,x,y,z) => !possible 3534884049748525195 x y z) = true := by decide +kernel
def p311_3 : List Key := [(3534884049748525195, 36, 49, 21)]
theorem checked311_3 : p311_3.all (fun (_,x,y,z) => !possible 3534884049748525195 x y z) = true := by decide +kernel
def p311_4 : List Key := [(3534884049748525195, 49, 0, 36), (3534884049748525195, 49, 36, 0)]
theorem checked311_4 : p311_4.all (fun (_,x,y,z) => !possible 3534884049748525195 x y z) = true := by decide +kernel
theorem pass311 : accepted 3534884049748525195 3530943400066973835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3534884049748525195 3530943400066973835 = p311_0 ++ p311_1 ++ p311_2 ++ p311_3 ++ p311_4 from by decide +kernel]
  simp only [List.all_append,checked311_0,checked311_1,checked311_2,checked311_3,checked311_4,Bool.and_self]
theorem donor311 {s x y z : Nat} (mark : Marked 24 s 3534884049748525195 x y z) :
    LightExcluded s 24 3534884049748525195 x y z := applyCheck pass311 mark
#print axioms donor311
end C24Far
