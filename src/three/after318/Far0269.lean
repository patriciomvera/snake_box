import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p269_0 : List Key := [(2417137159347933323, 0, 55, 61)]
theorem checked269_0 : p269_0.all (fun (_,x,y,z) => !possible 2417137159347933323 x y z) = true := by decide +kernel
def p269_1 : List Key := [(2417137159347933323, 0, 61, 55), (2417137159347933323, 12, 55, 61)]
theorem checked269_1 : p269_1.all (fun (_,x,y,z) => !possible 2417137159347933323 x y z) = true := by decide +kernel
def p269_2 : List Key := [(2417137159347933323, 12, 61, 55), (2417137159347933323, 55, 0, 12)]
theorem checked269_2 : p269_2.all (fun (_,x,y,z) => !possible 2417137159347933323 x y z) = true := by decide +kernel
def p269_3 : List Key := [(2417137159347933323, 55, 12, 0), (2417137159347933323, 61, 0, 12)]
theorem checked269_3 : p269_3.all (fun (_,x,y,z) => !possible 2417137159347933323 x y z) = true := by decide +kernel
def p269_4 : List Key := [(2417137159347933323, 61, 12, 0)]
theorem checked269_4 : p269_4.all (fun (_,x,y,z) => !possible 2417137159347933323 x y z) = true := by decide +kernel
theorem pass269 : accepted 2417137159347933323 2622787723 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2417137159347933323 2622787723 = p269_0 ++ p269_1 ++ p269_2 ++ p269_3 ++ p269_4 from by decide +kernel]
  simp only [List.all_append,checked269_0,checked269_1,checked269_2,checked269_3,checked269_4,Bool.and_self]
theorem donor269 {s x y z : Nat} (mark : Marked 24 s 2417137159347933323 x y z) :
    LightExcluded s 24 2417137159347933323 x y z := applyCheck pass269 mark
#print axioms donor269
end C24Far
