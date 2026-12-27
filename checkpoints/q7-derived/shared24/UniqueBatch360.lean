import Unique360
namespace UniqueBatch360
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def batch : List (Nat × Nat) := [(9339494965315662027, 4503806325846219), (9339494965330604235, 9334991159543754955), (9341876799846532235, 1045480587), (9341911915499144331, 1045480587), (9341941517573719179, 9341873004255412363), (9405659177985261771, 146085514627530955), (9406371952372011147, 9406330772225577099), (9406379648953405579, 9406330772225577099)]
theorem d0 : Pool.accepted 1 9339494965315662027 4503806325846219 = true := by exact Donor360.first
theorem d1 : Pool.accepted 1 9339494965330604235 9334991159543754955 = true := by decide +kernel
theorem d2 : Pool.accepted 1 9341876799846532235 1045480587 = true := by decide +kernel
theorem d3 : Pool.accepted 1 9341911915499144331 1045480587 = true := by decide +kernel
theorem d4 : Pool.accepted 1 9341941517573719179 9341873004255412363 = true := by decide +kernel
theorem d5 : Pool.accepted 1 9405659177985261771 146085514627530955 = true := by decide +kernel
theorem d6 : Pool.accepted 1 9406371952372011147 9406330772225577099 = true := by decide +kernel
theorem d7 : Pool.accepted 1 9406379648953405579 9406330772225577099 = true := by decide +kernel
theorem ok : batch.all (fun (m,d) => Pool.accepted 1 m d) = true := by
  simp only [batch,List.all_cons,List.all_nil,d0,d1,d2,d3,d4,d5,d6,d7,Bool.and_self]
theorem exclude {m d x y z s : Nat} (h : (m,d) ∈ batch) (lo : 1 ≤ s)
    (mark : C3Rows.Marked 24 s m x y z) : SnakeCross3PortColor.LightExcluded s 24 m x y z :=
  Pool.applyCheck (d:=d) (List.all_eq_true.mp ok (m,d) h) lo mark
end UniqueBatch360
#print axioms UniqueBatch360.ok
#print axioms UniqueBatch360.exclude
