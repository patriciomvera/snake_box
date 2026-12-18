import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p181_0 : List Key := [(772708479780820107, 0, 22, 38)]
theorem checked181_0 : p181_0.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
def p181_1 : List Key := [(772708479780820107, 0, 38, 22)]
theorem checked181_1 : p181_1.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
def p181_2 : List Key := [(772708479780820107, 22, 0, 48), (772708479780820107, 22, 48, 0)]
theorem checked181_2 : p181_2.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
def p181_3 : List Key := [(772708479780820107, 38, 0, 48), (772708479780820107, 38, 48, 0)]
theorem checked181_3 : p181_3.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
def p181_4 : List Key := [(772708479780820107, 48, 22, 38)]
theorem checked181_4 : p181_4.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
def p181_5 : List Key := [(772708479780820107, 48, 38, 22)]
theorem checked181_5 : p181_5.all (fun (_,x,y,z) => !possible 772708479780820107 x y z) = true := by decide +kernel
theorem pass181 : accepted 772708479780820107 772703789604966539 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 772708479780820107 772703789604966539 = p181_0 ++ p181_1 ++ p181_2 ++ p181_3 ++ p181_4 ++ p181_5 from by decide +kernel]
  simp only [List.all_append,checked181_0,checked181_1,checked181_2,checked181_3,checked181_4,checked181_5,Bool.and_self]
theorem donor181 {s x y z : Nat} (mark : Marked 24 s 772708479780820107 x y z) :
    LightExcluded s 24 772708479780820107 x y z := applyCheck pass181 mark
#print axioms donor181
end C24Far
