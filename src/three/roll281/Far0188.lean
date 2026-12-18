import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p188_0 : List Key := [(856978263565944011, 0, 20, 31), (856978263565944011, 0, 31, 20)]
theorem checked188_0 : p188_0.all (fun (_,x,y,z) => !possible 856978263565944011 x y z) = true := by decide +kernel
def p188_1 : List Key := [(856978263565944011, 20, 0, 47), (856978263565944011, 20, 47, 0)]
theorem checked188_1 : p188_1.all (fun (_,x,y,z) => !possible 856978263565944011 x y z) = true := by decide +kernel
def p188_2 : List Key := [(856978263565944011, 31, 0, 47), (856978263565944011, 31, 47, 0), (856978263565944011, 47, 20, 31)]
theorem checked188_2 : p188_2.all (fun (_,x,y,z) => !possible 856978263565944011 x y z) = true := by decide +kernel
def p188_3 : List Key := [(856978263565944011, 47, 31, 20)]
theorem checked188_3 : p188_3.all (fun (_,x,y,z) => !possible 856978263565944011 x y z) = true := by decide +kernel
theorem pass188 : accepted 856978263565944011 856978260612105419 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 856978263565944011 856978260612105419 = p188_0 ++ p188_1 ++ p188_2 ++ p188_3 from by decide +kernel]
  simp only [List.all_append,checked188_0,checked188_1,checked188_2,checked188_3,Bool.and_self]
theorem donor188 {s x y z : Nat} (mark : Marked 24 s 856978263565944011 x y z) :
    LightExcluded s 24 856978263565944011 x y z := applyCheck pass188 mark
#print axioms donor188
end C24Far
