import KExtend
import KLower
namespace Q7.KReach
open CertK Q7.Orbit001247
set_option maxHeartbeats 3000000
variable {p : Path} {d t : List Nat} (h : Physical d t p)
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
theorem reg (x s : Nat) (e : eligible x s) (r : Higher.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

open Higher.Slack hiding mult side
omit h in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega

def cost (x : Nat) := if CertK.mult x = 0 then 1 else CertK.mult x - 1
theorem pay (x a : Nat) (b : eligible x a)
    (fail : ¬ Valid (total t p d) (regularClause x a)) :
    cost x ≤ penalty ports t x := by
  have no : penalty ports t x ≠ 0 := fun m => fail (reg h x a b m)
  unfold penalty at no ⊢
  unfold cost CertK.mult
  by_cases u : t.contains x = true
  · rw [if_pos u] at no ⊢
    split <;> omega
  · rw [if_neg u] at no ⊢
    split at no <;> split <;> omega
theorem lim : ((Higher.Slack.side true).map (penalty ports t)).sum ≤ 2 := by
  have z := charge5_0 h.sh h.sub
  unfold losses at z
  rw [sumLoss] at z
  unfold ports
  omega
theorem two (x a y b : Nat)
    (ok : eligible x a ∧ eligible y b ∧ x≠y ∧ 2 < cost x + cost y) :
    Valid (total t p d) (regularClause x a ||| regularClause y b) := by
  rcases ok with ⟨X,Y,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay h x a X (fun v => n (left v))
  have j := pay h y b Y (fun v => n (right v))
  have := pair ports t (Higher.Slack.side true) x y X.1 Y.1 N
  have := lim h
  omega
theorem three (x a y b z c : Nat)
    (ok : eligible x a ∧ eligible y b ∧ eligible z c ∧ x≠y ∧ x≠z ∧ y≠z ∧ 2 < cost x + cost y + cost z) :
    Valid (total t p d) (regularClause x a ||| (regularClause y b ||| regularClause z c)) := by
  rcases ok with ⟨X,Y,Z,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay h x a X (fun v => n (left v))
  have j := pay h y b Y (fun v => n (right (left v)))
  have k := pay h z c Z (fun v => n (right (right v)))
  have := tripleLoss ports t x y z (Higher.Slack.side true) X.1 Y.1 Z.1 N M L
  have := lim h
  omega
#print axioms two
#print axioms three
