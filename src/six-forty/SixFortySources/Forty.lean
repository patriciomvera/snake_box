import SixPair
namespace Higher.Forty
open Q7.Orbit001247 Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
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
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega
#print axioms budget
#print axioms three
#print axioms one
#print axioms two
