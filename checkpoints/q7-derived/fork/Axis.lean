import ForkEvidence
namespace Wedge
def swapA (a i : Fin 7) := if i = 0 then a else if i = a then 0 else i
theorem twice : ∀ a i, swapA a (swapA a i) = i := by decide
def slice7 (p : Fin 52 → Word 7) (a : Fin 7) : Path :=
  fun i => (p i a, fun j => p i (swapA a j.succ))

theorem apart (a : Fin 7) (i : Fin 6) : swapA a i.succ ≠ a := by
  have h : ∀ a : Fin 7, ∀ i : Fin 6, swapA a i.succ ≠ a := by decide
  exact h a i

theorem allCoordinates (a : Fin 7) (x y : Word 7) (e : x a = y a)
    (r : ∀ i : Fin 6, x (swapA a i.succ) = y (swapA a i.succ)) : x = y := by
  funext i
  rw [←twice a i]
  exact Fin.cases (by simpa [swapA] using e) r (swapA a i)

theorem sliceEdge (x y : Word 7) (a : Fin 7) :
    ((x a = y a ∧ wordAdj (fun i : Fin 6 => x (swapA a i.succ)) (fun i => y (swapA a i.succ))) ∨
      (x a ≠ y a ∧ (fun i : Fin 6 => x (swapA a i.succ)) = (fun i => y (swapA a i.succ)))) ↔ wordAdj x y := by
  have inj : Function.Injective (swapA a) := fun i j e =>
    (twice a i).symm.trans ((congrArg (swapA a) e).trans (twice a j))
  constructor
  · rintro (⟨e,i,n,r⟩|⟨n,r⟩)
    · refine ⟨swapA a i.succ,n,?_⟩
      intro j
      rw [←twice a j]
      generalize swapA a j = k
      cases k using Fin.cases with
      | zero => intro _; simpa [swapA] using e
      | succ u => exact fun ne => r u (fun eq => ne (by rw [eq]))
    · refine ⟨a,n,?_⟩
      intro j
      rw [←twice a j]
      generalize swapA a j = k
      cases k using Fin.cases with
      | zero => simp [swapA]
      | succ u => exact fun _ => congrFun r u
  · rintro ⟨j,n,r⟩
    by_cases e : j = a
    · subst j; exact .inr ⟨n,funext fun i => r _ (apart a i)⟩
    refine .inl ⟨r a (Ne.symm e),?_⟩
    have q : ∃ i : Fin 6, swapA a i.succ = j := by
      have h := twice a j
      generalize swapA a j = k at h
      cases k using Fin.cases with
      | zero => exact False.elim (e (by simpa [swapA] using h.symm))
      | succ u => exact ⟨u,h⟩
    obtain ⟨i,rfl⟩ := q
    exact ⟨i,n,fun u h => r _ (fun eq => h (by simpa using inj eq))⟩

theorem walk7 (p : Fin 52 → Word 7) (inj : Function.Injective p)
    (rel : ∀ i j, wordAdj (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (a : Fin 7) : Good (slice7 p a) := by
  constructor
  · intro i j e
    exact inj (allCoordinates a _ _ (congrArg Prod.fst e) (fun u => congrFun (congrArg Prod.snd e) u))
  exact fun i j => (sliceEdge (p i) (p j) a).trans (rel i j)

theorem steps7 (n : Nat) (p : Fin (n+1) → Word 7) (a : Fin 7) :
    (List.ofFn fun i : Fin n => (p i.castSucc,p i.succ)).countP (fun t => t.1 a != t.2 a) =
      changes (p 0 a) (List.ofFn fun i : Fin n => p i.succ a) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.countP_cons,changes]
    have h := ih (fun i => p i.succ)
    simp only [Fin.succ_castSucc,Fin.castSucc_zero] at h ⊢
    rw [h]
    have ar (x y : Bool) (r : Nat) : r + (if (x != y) then 1 else 0) = (if x = y then 0 else 1) + r := by cases x <;> cases y <;> simp [Nat.add_comm]
    exact ar _ _ _
#print axioms walk7
#print axioms steps7
set_option maxRecDepth 4096
theorem project7 (p : Fin 52 → Word 7) (inj : Function.Injective p)
    (rel : ∀ i j, wordAdj (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (a : Fin 7) (k : Nat)
    (ct : (List.ofFn fun i : Fin 51 => (p i.castSucc,p i.succ)).countP
      (fun t => t.1 a != t.2 a) = k) : ∃ w d, Sheet (slice7 p a) k w d := by
  rw [steps7] at ct
  have eq : tailSides (slice7 p a) 0 51 rfl = List.ofFn fun i : Fin 51 => p i.succ a := by
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun j => p j a) (Fin.ext (by simp))
  rw [←ct,←eq]
  exact projection _ (walk7 p inj rel a)

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.tightCut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + (emptyCols w).countP (shade (!b)) := by
  have a := h.split (near s)
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega
theorem Sheet.seven (h : Sheet p 7 w d) (z : bit (col p 0) = 0) (e : bit (col p 51) = 0) :
    (emptyCols w).countP (shade false) = 9 ∧ (emptyCols w).countP odd6 = 10 := by
  have a := h.area
  have b := h.balance
  have l := h.split odd6
  have n := h.split (shade false)
  rw [show cube.countP odd6 = 32 by decide] at l
  rw [show cube.countP (shade false) = 32 by decide] at n
  have comp (m : List Nat) : m.countP (shade false) + m.countP odd6 = m.length := by
    induction m with
    | nil => rfl
    | cons x m ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  specialize comp w
  omega
#print axioms project7
#print axioms Sheet.seven
def goal7 (two : Bool) (i : Fin 7) := !(two && (i == 1 || i == 2))
def flips7 (two : Bool) (a : Fin 7) : Nat :=
  if two then (if a = 1 ∨ a = 2 then 8 else 7) else (if a = 1 then 9 else 7)

set_option maxHeartbeats 2000000 in
theorem profile7 (x : Fin 52 → Word 7) (inj : Function.Injective x)
    (rel : ∀ i j, wordAdj (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (zero : ∀ i, x 0 i = false) (two : Bool)
    (counts : ∀ a, (List.ofFn fun i : Fin 51 => (x i.castSucc,x i.succ)).countP
      (fun t => t.1 a != t.2 a) = flips7 two a)
    (finish : ∀ i, x (Fin.last 51) i = goal7 two i) (a : Fin 7) (ha : flips7 two a = 7) :
    ∃ u v, Sheet (slice7 x a) 7 u v ∧
      (emptyCols u).countP (shade false) = 9 ∧ (emptyCols u).countP odd6 = 10 ∧
      ∀ t : List Nat, t ⊆ v → (∀ y ∈ t, odd6 y = true) →
        cube.countP (near t) ≤ 2*t.length + 9 := by
  obtain ⟨u,v,s⟩ := project7 x inj rel a 7 ((counts a).trans ha)
  have z : (slice7 x a 0).2 = fun _ => false := funext fun i => zero _
  have e : (slice7 x a 51).2 = fun j => goal7 two (swapA a j.succ) := funext fun i => finish _
  have g : ∀ t i, flips7 t i = 7 →
      bit (pack (fun j : Fin 6 => goal7 t (swapA i j.succ))) = 0 := by decide
  have h := s.seven (by unfold col; rw [z]; decide) (by unfold col; rw [e]; exact g two a ha)
  refine ⟨u,v,s,h.1,h.2,?_⟩
  intro t sub mono
  have b := s.tightCut t sub true mono
  rw [show (!true) = false by rfl,h.1] at b
  exact b
#print axioms profile7
end Wedge
