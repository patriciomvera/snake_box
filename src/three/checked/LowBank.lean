import LowImages
import LowDonor10
import LowDonor0
import LowDonor1
import LowDonor2
import LowDonor3
import LowDonor4
import LowDonor5
import LowDonor6
import LowDonor7
import LowDonor8
import LowDonor9

namespace C3Low
open C3Affine (valid useValid)
open C3Stem C3Rows SnakeCross3PortColor SnakePairPacking
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def extra := donor0 ++ donor1 ++ donor2 ++ donor3 ++ donor4 ++ donor5 ++
  donor6 ++ donor7 ++ donor8 ++ donor9 ++ donor10

theorem extra_checked : extra.all (fun (m,d) => accepted m d) = true := by
  simp only [extra,List.all_append,checked0,checked1,checked2,checked3,checked4,
    checked5,checked6,checked7,checked8,checked9,checked10,Bool.and_self]

theorem additional {m x y z s : Nat} (hm : m ∈ extra.map Prod.fst) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact applyCheck (d:=d) (List.all_eq_true.mp extra_checked (a,d) h) mark

def donors := extra.map Prod.fst
def available := donors ++ sources

theorem manifest : available.length = 66 ∧ available.Nodup ∧ sources.length = 33 := by
  decide +kernel

theorem donor_excluded {s : Nat} : ∀ m ∈ donors, ∀ x y z, Marked 25 s m x y z →
    LightExcluded 0 23 m x y z := by
  intro m hm x y z mark
  exact additional hm mark

theorem references : images.all (fun e => donors.contains e.2.1) = true := by decide +kernel

theorem transferred {m x y z s : Nat} (hm : m ∈ sources) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨⟨a,d,b,ps⟩,h,rfl⟩ := List.mem_map.mp hm
  have good : valid donors (a,d,b,ps) = true :=
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp references _ h,List.all_eq_true.mp certified _ h⟩
  exact useValid good donor_excluded mark

theorem covered {m x y z s : Nat} (hm : m ∈ available) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases List.mem_append.mp hm with h|h
  · exact donor_excluded _ h _ _ _ mark
  · exact transferred h mark

end C3Low
