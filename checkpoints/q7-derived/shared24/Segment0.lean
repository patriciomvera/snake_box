import Pool0
namespace Segment0
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def batch : List (Nat × Nat) := [(43671726726631563, 1044697227), (43671864165585035, 1044697227), (43679423308025995, 1044697227), (43679560746979467, 1044697227), (43697085976187019, 43628624197484683), (47036369747362955, 1045480587), (47070454607824011, 1045480587), (47074837034992779, 47006323716685963)]
theorem d0 : Pool.accepted 1 43671726726631563 1044697227 = true := by exact C3Low.first
theorem d1 : Pool.accepted 1 43671864165585035 1044697227 = true := by decide +kernel
theorem d2 : Pool.accepted 1 43679423308025995 1044697227 = true := by decide +kernel
theorem d3 : Pool.accepted 1 43679560746979467 1044697227 = true := by decide +kernel
theorem d4 : Pool.accepted 1 43697085976187019 43628624197484683 = true := by decide +kernel
theorem d5 : Pool.accepted 1 47036369747362955 1045480587 = true := by decide +kernel
theorem d6 : Pool.accepted 1 47070454607824011 1045480587 = true := by decide +kernel
theorem d7 : Pool.accepted 1 47074837034992779 47006323716685963 = true := by decide +kernel
theorem ok : batch.all (fun (m,d) => Pool.accepted 1 m d) = true := by
  simp only [batch,List.all_cons,List.all_nil,d0,d1,d2,d3,d4,d5,d6,d7,Bool.and_self]
theorem exclude {m d x y z s : Nat} (h : (m,d) ∈ batch) (lo : 1 ≤ s)
    (mark : C3Rows.Marked 24 s m x y z) : SnakeCross3PortColor.LightExcluded s 24 m x y z :=
  Pool.applyCheck (d:=d) (List.all_eq_true.mp ok (m,d) h) lo mark
end Segment0
#print axioms Segment0.ok
#print axioms Segment0.exclude
