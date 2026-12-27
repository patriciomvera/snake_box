import MustExit
import KFits
namespace Q7.KReach
open Q7.Orbit001247 CertK Higher
set_option maxHeartbeats 5000000
def back (i : Fin 52) : Fin 52 := ⟨51-i.val,by omega⟩
theorem bb (i : Fin 52) : back (back i) = i := by unfold back;apply Fin.ext;simp;omega
def rev5 (p : Path) : Path := fun i => p (back i)
theorem revGood {p} (h : Good p) : Good (rev5 p) := by
  constructor
  · intro i j eq
    have a : back i = back j := h.1 eq
    simpa [bb] using congrArg back a
  intro i j
  unfold rev5
  rw [h.2]
  unfold back
  simp only
  omega
theorem revD {p x} (h : Double p x) : Double (rev5 p) x := by
  obtain ⟨i,j,u,a,b,c⟩ := h
  exact ⟨back j,back i,by unfold back;simp only;omega,
    by unfold col SnakeCross45Parallel.packedVertex rev5;rw [bb];exact b,by unfold col SnakeCross45Parallel.packedVertex rev5;rw [bb];exact a,
    by unfold rev5;rw [bb,bb];exact Ne.symm c⟩
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem revPhys : Physical d t (rev5 p) := by
  have e : rev5 (rev5 p) = p := by funext i;simp [rev5,bb]
  have a (x) : x ∈ d ↔ Double (rev5 p) x := by
    rw [h.sh.ports]
    exact ⟨revD,fun m => e ▸ revD m⟩
  have g := revGood h.ord
  have b : Sheet (rev5 p) 5 t d := by
    refine ⟨g,h.sh.nd,h.sh.distinct,?_,a,h.sh.size,h.sh.area,?_⟩
    · intro x
      rw [h.sh.seen]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨back j,by unfold col SnakeCross45Parallel.packedVertex rev5;rw [bb]⟩
      rintro ⟨j,rfl⟩
      exact ⟨back j,rfl⟩
    · change _ = t.length + bit (col p 51) + bit (col p 0)
      have := h.sh.balance
      omega
  obtain ⟨_,s,w⟩ := sheetOf g
  have eq : s.Perm d := List.perm_ext_iff_of_nodup w.distinct b.distinct |>.mpr
    (fun x => (w.ports x).trans (a x).symm)
  exact ⟨g,b,w.size.symm.trans (eq.length_eq.trans h.sh.size),fun x hx => revD (h.dbl x hx)⟩
def N0 : List Nat := [1,2,4,8,16,32]
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
include h in
theorem swapLayer (i : Fin 52) : layer (rev5 p) (back i) + layer p i = 1 := by
  unfold layer rev5
  rw [bb,show back 0=51 by rfl]
  have a := lastSide p (by rw [h.num])
  cases l : (p 0).1 <;> cases r : (p 51).1 <;> cases (p i).1 <;> simp_all
include h in
theorem opposite {x a b} (u : Seen p x a) (v : Seen p x b) (ne : a ≠ b) (nx : x ∈ N0) : False := by
  obtain ⟨i,r,l⟩ := u
  obtain ⟨j,s,k⟩ := v
  have m : (p i).1 ≠ (p j).1 := fun e => ne (l.symm.trans (((layer_eq p i j).mpr e).trans k))
  have z : Double p x := by
    rcases Higher.close h.ord (r.trans s.symm) with w|w|w
    · subst j;exact False.elim (m rfl)
    · exact ⟨i,j,w,r,s,m⟩
    exact ⟨j,i,w,s,r,Ne.symm m⟩
  have c := Higher.independent h.ord (h.dbl 0 (by decide)) z
  have test : ∀ x ∈ N0, adjacent 0 x = true := by decide
  exact Bool.false_ne_true (c.symm.trans (test _ nx))
include h in
theorem orient : ∃ q, Physical d t q ∧ oriented q := by
  by_cases o : oriented p
  · exact ⟨p,h,o⟩
  unfold oriented at o
  obtain ⟨x,t0⟩ := Classical.not_forall.mp o
  obtain ⟨u,m⟩ := Classical.not_imp.mp t0
  obtain ⟨a,no⟩ := Classical.not_imp.mp m
  refine ⟨rev5 p,revPhys h,?_⟩
  intro y v w
  have z : Seen p y 0 := by
    obtain ⟨i,r,l⟩ := w
    have := swapLayer h (back i)
    rw [bb] at this
    exact ⟨back i,r,by omega⟩
  have lt : x < y := by
    rcases Nat.lt_trichotomy x y with b|b|b
    · exact b
    · subst y;exact False.elim (opposite h a z (by decide) u)
    exact False.elim (no ⟨y,v,b,z⟩)
  obtain ⟨i,r,l⟩ := a
  have := swapLayer h i
  exact ⟨x,u,lt,back i,by unfold col SnakeCross45Parallel.packedVertex rev5;rw [bb];exact r,by omega⟩
#print axioms orient
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)
#print axioms orientC
