import Over
import Compact
namespace Replay.Compact
structure Packet where
  count : Nat
  start : Nat
  code : Nat
  boundary : List Nat
def Packet.after (p : Packet) (s : Store) := carry s p.boundary
def Packet.check (p : Packet) (s : Store) :=
  fits (run p.count s p.start (unpack p.count p.start p.code)) p.boundary
inductive Verified : Store → List Packet → Store → Prop
 | nil (s : Store) : Verified s [] s
 | step {s t : Store} {p : Packet} {ps : List Packet} :
    p.check s = true → Verified (p.after s) ps t → Verified s (p::ps) t
theorem join {s m t : Store} {a b : List Packet} (l : Verified s a m) (r : Verified m b t) :
    Verified s (a ++ b) t := by
  induction l with
  | nil => exact r
  | step h _ ih => exact .step h (ih r)
theorem runChecked {s t : Store} {a : List Packet} (v : Verified s a t)
    {f : Nat → Bool} (h : Good f s) : Good f t := by
  induction v with
  | nil => exact h
  | @step s t p ps ok _ ih =>
    unfold Packet.check at ok
    exact ih (splice h ok)
theorem refutation {s t : Store} {a : List Packet} (v : Verified s a t)
    {i : Nat} (empty : get t i = 0) {f : Nat → Bool} (h : Claims f s) : False :=
  finish (runChecked v (init h)) empty
#print axioms join
#print axioms refutation
end Replay.Compact
