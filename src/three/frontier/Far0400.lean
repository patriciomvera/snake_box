import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p400_0 : List Key := [(5272109261224445067, 0, 56, 62)]
theorem checked400_0 : p400_0.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_1 : List Key := [(5272109261224445067, 0, 62, 56)]
theorem checked400_1 : p400_1.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_2 : List Key := [(5272109261224445067, 10, 56, 62)]
theorem checked400_2 : p400_2.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_3 : List Key := [(5272109261224445067, 10, 62, 56)]
theorem checked400_3 : p400_3.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_4 : List Key := [(5272109261224445067, 56, 0, 10)]
theorem checked400_4 : p400_4.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_5 : List Key := [(5272109261224445067, 56, 10, 0), (5272109261224445067, 62, 0, 10)]
theorem checked400_5 : p400_5.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
def p400_6 : List Key := [(5272109261224445067, 62, 10, 0)]
theorem checked400_6 : p400_6.all (fun (_,x,y,z) => !possible 5272109261224445067 x y z) = true := by decide +kernel
theorem pass400 : accepted 5272109261224445067 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5272109261224445067 3025437835 = p400_0 ++ p400_1 ++ p400_2 ++ p400_3 ++ p400_4 ++ p400_5 ++ p400_6 from by decide +kernel]
  simp only [List.all_append,checked400_0,checked400_1,checked400_2,checked400_3,checked400_4,checked400_5,checked400_6,Bool.and_self]
theorem donor400 {s x y z : Nat} (mark : Marked 24 s 5272109261224445067 x y z) :
    LightExcluded s 24 5272109261224445067 x y z := applyCheck pass400 mark
#print axioms donor400
end C24Far
