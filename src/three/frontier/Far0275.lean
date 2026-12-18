import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p275_0 : List Key := [(2498686699829236875, 0, 22, 38), (2498686699829236875, 0, 38, 22)]
theorem checked275_0 : p275_0.all (fun (_,x,y,z) => !possible 2498686699829236875 x y z) = true := by decide +kernel
def p275_1 : List Key := [(2498686699829236875, 22, 0, 48), (2498686699829236875, 22, 48, 0)]
theorem checked275_1 : p275_1.all (fun (_,x,y,z) => !possible 2498686699829236875 x y z) = true := by decide +kernel
def p275_2 : List Key := [(2498686699829236875, 38, 0, 48), (2498686699829236875, 38, 48, 0)]
theorem checked275_2 : p275_2.all (fun (_,x,y,z) => !possible 2498686699829236875 x y z) = true := by decide +kernel
def p275_3 : List Key := [(2498686699829236875, 48, 22, 38), (2498686699829236875, 48, 38, 22)]
theorem checked275_3 : p275_3.all (fun (_,x,y,z) => !possible 2498686699829236875 x y z) = true := by decide +kernel
theorem pass275 : accepted 2498686699829236875 2498668763772126347 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2498686699829236875 2498668763772126347 = p275_0 ++ p275_1 ++ p275_2 ++ p275_3 from by decide +kernel]
  simp only [List.all_append,checked275_0,checked275_1,checked275_2,checked275_3,Bool.and_self]
theorem donor275 {s x y z : Nat} (mark : Marked 24 s 2498686699829236875 x y z) :
    LightExcluded s 24 2498686699829236875 x y z := applyCheck pass275 mark
#print axioms donor275
end C24Far
