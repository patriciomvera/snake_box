import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p419_0 : List Key := [(5288716007419982987, 0, 10, 46)]
theorem checked419_0 : p419_0.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_1 : List Key := [(5288716007419982987, 0, 46, 10)]
theorem checked419_1 : p419_1.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_2 : List Key := [(5288716007419982987, 10, 0, 36)]
theorem checked419_2 : p419_2.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_3 : List Key := [(5288716007419982987, 10, 36, 0)]
theorem checked419_3 : p419_3.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_4 : List Key := [(5288716007419982987, 36, 10, 46)]
theorem checked419_4 : p419_4.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_5 : List Key := [(5288716007419982987, 36, 46, 10)]
theorem checked419_5 : p419_5.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_6 : List Key := [(5288716007419982987, 46, 0, 36)]
theorem checked419_6 : p419_6.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
def p419_7 : List Key := [(5288716007419982987, 46, 36, 0)]
theorem checked419_7 : p419_7.all (fun (_,x,y,z) => !possible 5288716007419982987 x y z) = true := by decide +kernel
theorem pass419 : accepted 5288716007419982987 9007405684797579 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5288716007419982987 9007405684797579 = p419_0 ++ p419_1 ++ p419_2 ++ p419_3 ++ p419_4 ++ p419_5 ++ p419_6 ++ p419_7 from by decide +kernel]
  simp only [List.all_append,checked419_0,checked419_1,checked419_2,checked419_3,checked419_4,checked419_5,checked419_6,checked419_7,Bool.and_self]
theorem donor419 {s x y z : Nat} (mark : Marked 24 s 5288716007419982987 x y z) :
    LightExcluded s 24 5288716007419982987 x y z := applyCheck pass419 mark
#print axioms donor419
end C24Far
