import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p390_0 : List Key := [(5270701883654452363, 0, 10, 59), (5270701883654452363, 0, 59, 10)]
theorem checked390_0 : p390_0.all (fun (_,x,y,z) => !possible 5270701883654452363 x y z) = true := by decide +kernel
def p390_1 : List Key := [(5270701883654452363, 10, 0, 62), (5270701883654452363, 10, 62, 0), (5270701883654452363, 59, 0, 62)]
theorem checked390_1 : p390_1.all (fun (_,x,y,z) => !possible 5270701883654452363 x y z) = true := by decide +kernel
def p390_2 : List Key := [(5270701883654452363, 59, 62, 0), (5270701883654452363, 62, 10, 59)]
theorem checked390_2 : p390_2.all (fun (_,x,y,z) => !possible 5270701883654452363 x y z) = true := by decide +kernel
def p390_3 : List Key := [(5270701883654452363, 62, 59, 10)]
theorem checked390_3 : p390_3.all (fun (_,x,y,z) => !possible 5270701883654452363 x y z) = true := by decide +kernel
theorem pass390 : accepted 5270701883654452363 4620764067734270091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270701883654452363 4620764067734270091 = p390_0 ++ p390_1 ++ p390_2 ++ p390_3 from by decide +kernel]
  simp only [List.all_append,checked390_0,checked390_1,checked390_2,checked390_3,Bool.and_self]
theorem donor390 {s x y z : Nat} (mark : Marked 24 s 5270701883654452363 x y z) :
    LightExcluded s 24 5270701883654452363 x y z := applyCheck pass390 mark
#print axioms donor390
end C24Far
