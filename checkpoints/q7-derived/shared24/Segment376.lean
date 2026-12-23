import Pool
namespace Segment376
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def batch : List (Nat × Nat) := [(9447044813738496203, 9228051767119597771), (9448143223859998923, 4503806325846219), (9448143224933736651, 9443639418607911115), (9448143226005385419, 9443639420218536139), (9448144306175242443, 4503806325846219), (9448144307248980171, 9443640500923154635), (9448144308320628939, 9443640502533779659), (9448160679680827595, 9443639418607911115)]
theorem d0 : Pool.accepted 1 9447044813738496203 9228051767119597771 = true := by decide +kernel
theorem d1 : Pool.accepted 1 9448143223859998923 4503806325846219 = true := by decide +kernel
theorem d2 : Pool.accepted 1 9448143224933736651 9443639418607911115 = true := by decide +kernel
theorem d3 : Pool.accepted 1 9448143226005385419 9443639420218536139 = true := by decide +kernel
theorem d4 : Pool.accepted 1 9448144306175242443 4503806325846219 = true := by decide +kernel
theorem d5 : Pool.accepted 1 9448144307248980171 9443640500923154635 = true := by decide +kernel
theorem d6 : Pool.accepted 1 9448144308320628939 9443640502533779659 = true := by decide +kernel
theorem d7 : Pool.accepted 1 9448160679680827595 9443639418607911115 = true := by decide +kernel
theorem ok : batch.all (fun (m,d) => Pool.accepted 1 m d) = true := by
  simp only [batch,List.all_cons,List.all_nil,d0,d1,d2,d3,d4,d5,d6,d7,Bool.and_self]
theorem exclude {m d x y z s : Nat} (h : (m,d) ∈ batch) (lo : 1 ≤ s)
    (mark : C3Rows.Marked 24 s m x y z) : SnakeCross3PortColor.LightExcluded s 24 m x y z :=
  Pool.applyCheck (d:=d) (List.all_eq_true.mp ok (m,d) h) lo mark
end Segment376
#print axioms Segment376.ok
#print axioms Segment376.exclude
