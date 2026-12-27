import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p87_0 : List Key := [(263755746042491019, 0, 43, 51), (263755746042491019, 0, 51, 43), (263755746042491019, 43, 0, 48)]
theorem checked87_0 : p87_0.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
def p87_1 : List Key := [(263755746042491019, 43, 48, 0)]
theorem checked87_1 : p87_1.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
def p87_2 : List Key := [(263755746042491019, 48, 43, 51)]
theorem checked87_2 : p87_2.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
def p87_3 : List Key := [(263755746042491019, 48, 51, 43)]
theorem checked87_3 : p87_3.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
def p87_4 : List Key := [(263755746042491019, 51, 0, 48)]
theorem checked87_4 : p87_4.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
def p87_5 : List Key := [(263755746042491019, 51, 48, 0)]
theorem checked87_5 : p87_5.all (fun (_,x,y,z) => !possible 263755746042491019 x y z) = true := by decide +kernel
theorem pass87 : accepted 263755746042491019 216454257599361163 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263755746042491019 216454257599361163 = p87_0 ++ p87_1 ++ p87_2 ++ p87_3 ++ p87_4 ++ p87_5 from by decide +kernel]
  simp only [List.all_append,checked87_0,checked87_1,checked87_2,checked87_3,checked87_4,checked87_5,Bool.and_self]
theorem donor87 {s x y z : Nat} (mark : Marked 24 s 263755746042491019 x y z) :
    LightExcluded s 24 263755746042491019 x y z := applyCheck pass87 mark
#print axioms donor87
end C24Far
