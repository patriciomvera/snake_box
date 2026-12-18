import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p92_0 : List Key := [(263757947179667595, 0, 48, 51)]
theorem checked92_0 : p92_0.all (fun (_,x,y,z) => !possible 263757947179667595 x y z) = true := by decide +kernel
def p92_1 : List Key := [(263757947179667595, 0, 51, 48), (263757947179667595, 12, 48, 51)]
theorem checked92_1 : p92_1.all (fun (_,x,y,z) => !possible 263757947179667595 x y z) = true := by decide +kernel
def p92_2 : List Key := [(263757947179667595, 12, 51, 48), (263757947179667595, 48, 0, 12)]
theorem checked92_2 : p92_2.all (fun (_,x,y,z) => !possible 263757947179667595 x y z) = true := by decide +kernel
def p92_3 : List Key := [(263757947179667595, 48, 12, 0), (263757947179667595, 51, 0, 12)]
theorem checked92_3 : p92_3.all (fun (_,x,y,z) => !possible 263757947179667595 x y z) = true := by decide +kernel
def p92_4 : List Key := [(263757947179667595, 51, 12, 0)]
theorem checked92_4 : p92_4.all (fun (_,x,y,z) => !possible 263757947179667595 x y z) = true := by decide +kernel
theorem pass92 : accepted 263757947179667595 2622787723 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263757947179667595 2622787723 = p92_0 ++ p92_1 ++ p92_2 ++ p92_3 ++ p92_4 from by decide +kernel]
  simp only [List.all_append,checked92_0,checked92_1,checked92_2,checked92_3,checked92_4,Bool.and_self]
theorem donor92 {s x y z : Nat} (mark : Marked 24 s 263757947179667595 x y z) :
    LightExcluded s 24 263757947179667595 x y z := applyCheck pass92 mark
#print axioms donor92
end C24Far
