import ExtraMasks
namespace C3Stem
open C3Extra C3Rows C3Sat C3Joint SnakeCross3PortColor

def accepted (m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !room m x y z || !possible m x y z)

theorem applyCheck {m d x y z s : Nat} (cert : accepted m d = true)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z := by
  unfold accepted at cert
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!room m x y z || !possible m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  rcases Bool.or_eq_true_iff.mp h with h|h
  · apply light_of_impossible
    rintro ⟨k,hk,_,_,_,fit⟩
    rw [fits_room (by omega : k+(23-k)=23) fit] at h
    contradiction
  exact exclude (by simpa using h)

end C3Stem
