import Pool
namespace Segment368
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def batch : List (Nat × Nat) := [(9407006355412522123, 9407006355140936843), (9411016014605603019, 9411010499867594955), (9413963927554135179, 9268425971331010699), (9423392101518033099, 9278713962915184843), (9423673575974387915, 9423673575971242187), (9423673576091828427, 9423673576088682699), (9445891424046575819, 4503806325846219), (9445891426191962315, 9441387620405113035)]
theorem d0 : Pool.accepted 1 9407006355412522123 9407006355140936843 = true := by decide +kernel
theorem d1 : Pool.accepted 1 9411016014605603019 9411010499867594955 = true := by decide +kernel
theorem d2 : Pool.accepted 1 9413963927554135179 9268425971331010699 = true := by decide +kernel
theorem d3 : Pool.accepted 1 9423392101518033099 9278713962915184843 = true := by decide +kernel
theorem d4 : Pool.accepted 1 9423673575974387915 9423673575971242187 = true := by decide +kernel
theorem d5 : Pool.accepted 1 9423673576091828427 9423673576088682699 = true := by decide +kernel
theorem d6 : Pool.accepted 1 9445891424046575819 4503806325846219 = true := by decide +kernel
theorem d7 : Pool.accepted 1 9445891426191962315 9441387620405113035 = true := by decide +kernel
theorem ok : batch.all (fun (m,d) => Pool.accepted 1 m d) = true := by
  simp only [batch,List.all_cons,List.all_nil,d0,d1,d2,d3,d4,d5,d6,d7,Bool.and_self]
theorem exclude {m d x y z s : Nat} (h : (m,d) ∈ batch) (lo : 1 ≤ s)
    (mark : C3Rows.Marked 24 s m x y z) : SnakeCross3PortColor.LightExcluded s 24 m x y z :=
  Pool.applyCheck (d:=d) (List.all_eq_true.mp ok (m,d) h) lo mark
end Segment368
#print axioms Segment368.ok
#print axioms Segment368.exclude
