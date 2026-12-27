import Images
import Donor12_0
import Donor12_1
import Donor12_2
import Donor12_3
import Donor12_4
import Donor12_5
import Donor12_6
import Donor12_7
import Donor12_8
import Donor12_9

namespace C3Affine
open C3Stem C3Rows SnakeCross3PortColor SnakePairPacking
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def extra := donor0 ++ donor1 ++ donor2 ++ donor3 ++ donor4 ++ donor5 ++
  donor6 ++ donor7 ++ donor8 ++ donor9

theorem extra_checked : extra.all (fun (m,d) => accepted m d) = true := by
  simp only [extra,List.all_append,checked0,checked1,checked2,checked3,checked4,
    checked5,checked6,checked7,checked8,checked9,Bool.and_self]

theorem additional {m x y z s : Nat} (hm : m ∈ extra.map Prod.fst) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact applyCheck (d:=d) (List.all_eq_true.mp extra_checked (a,d) h) mark

def donors := bank ++ extra.map Prod.fst
def available := donors ++ sources

theorem manifest : available.length = 138 ∧ available.Nodup ∧ sources.length = 66 := by
  decide +kernel

theorem donor_excluded {s : Nat} : ∀ m ∈ donors, ∀ x y z, Marked 25 s m x y z →
    LightExcluded 0 23 m x y z := by
  intro m hm x y z mark
  rcases List.mem_append.mp hm with h|h
  · exact bank_closed h mark
  · exact additional h mark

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

def Gap (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, m ∉ available → ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → LightExcluded 0 23 m x y z

theorem outside {s : Nat} (h : Gap s) : Outside25 s := by
  intro m mem _ x y z mark fit
  by_cases known : m ∈ available
  · exact covered known mark
  exact h m mem known x y z mark fit

end C3Affine
