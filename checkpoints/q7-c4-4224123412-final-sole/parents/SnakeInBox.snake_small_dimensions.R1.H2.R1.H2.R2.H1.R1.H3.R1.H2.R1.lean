import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib

/- Use reversal to order the two inner runs on the second side.
   Translate all columns at once to put the first port at zero. Sorting
   the six coordinate triples uses the second port as the high bit.
   The two remaining obligations use the same parity or opposite
   parities for the lengths of the inner runs on that side. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 0 → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, (len : a+b+c+d+e = 47) → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    let p := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let code := fun i => 4 * (v i).toNat + 2 * (x i).toNat + (y i).toNat
    b ≤ d → (∀ i, p i = false) → (∀ i j, i < j → code i ≤ code j) →
    (b+d) % 2 = 1 → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  intro even odd
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  have oriented (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool)
      (uniq : ∀ i j, s i = s j → q i = q j → i = j)
      (rel : ∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val)
      (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
      (shape : List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false)
      (bd : b ≤ d) : False := by
    let u := q ⟨a,by omega⟩
    let v := q ⟨a+1+b+1,by omega⟩
    let x := q ⟨a+1+b+1+c,by omega⟩
    let y := q ⟨a+1+b+1+c+1+d+1,by omega⟩
    let key := fun i => 4 * (v i ^^ u i).toNat + 2 * (x i ^^ u i).toNat + (y i ^^ u i).toNat
    let le := fun i j => decide (key i ≤ key j)
    let l := (List.finRange 6).mergeSort le
    have perm : l.Perm (List.finRange 6) := List.mergeSort_perm _ _
    have L : l.length = 6 := by rw [perm.length_eq,List.length_finRange]
    have nd := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp
      (perm.symm.nodup (List.nodup_finRange 6)))
    let t : Fin 6 → Fin 6 := fun i => l[i.val]'(by omega)
    have inj : Function.Injective t := by
      intro i j h
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
      · exact (nd _ _ (by omega) (by omega) lt h).elim
      · exact eq
      · exact (nd _ _ (by omega) (by omega) gt h.symm).elim
    have sur : Function.Surjective t := by
      intro i
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange i))
      exact ⟨⟨j,by omega⟩,eq⟩
    have sorted : l.Pairwise (fun i j => le i j = true) :=
      List.pairwise_mergeSort (le:=le) (by simp [le]; intros; omega) (by simp [le]; intros; omega) _
    have sort (i j : Fin 6) (h : i < j) : key (t i) ≤ key (t j) :=
      of_decide_eq_true (List.pairwise_iff_getElem.mp sorted i.val j.val (by omega) (by omega) h)

    let f := fun (w : Fin 6 → Bool) i => w (t i) ^^ u (t i)
    have same (w z : Fin 6 → Bool) (i) : f w i = f z i ↔ w (t i) = z (t i) := by
      have bit : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) ↔ a = b := by decide
      exact bit _ _ _
    have cancel : Function.Injective f := by
      intro w z eq
      funext k
      obtain ⟨i,rfl⟩ := sur k
      exact (same w z i).mp (congrFun eq i)
    have iso (w z) : edge (f w) (f z) ↔ edge w z := by
      constructor
      · rintro ⟨i,diff,rest⟩
        refine ⟨t i,mt (same w z i).mpr diff,?_⟩
        intro k h
        obtain ⟨j,rfl⟩ := sur k
        exact (same w z j).mp (rest j (mt (congrArg t) h))
      · rintro ⟨k,diff,rest⟩
        obtain ⟨i,rfl⟩ := sur k
        exact ⟨i,mt (same w z i).mp diff,fun j h => (same w z j).mpr
          (rest (t j) (mt (@inj j i) h))⟩
    let r := fun i => f (q i)
    have unique (i j) (h : s i = s j) (e : r i = r j) : i=j := uniq i j h (cancel e)
    have link (i j) : ((s i = s j ∧ edge (r i) (r j)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
        i.val+1=j.val ∨ j.val+1=i.val := by
      have eq : r i = r j ↔ q i = q j := ⟨fun h => cancel h,congrArg f⟩
      rw [eq,show edge (r i) (r j) ↔ edge (q i) (q j) from iso _ _]
      exact rel i j
    have zero (i) : f u i = false := by simp [f]
    by_cases par : (b+d)%2=0
    · exact even s r unique link a b c d e len hb hc hd shape bd zero sort par
    · exact odd s r unique link a b c d e len hb hc hd shape bd zero sort (by omega)
  intro s q uniq rel a b c d e len hb hc hd shape _ _
  by_cases h : b ≤ d
  · exact oriented s q uniq rel a b c d e len hb hc hd shape h
  let w := fun i : Fin 52 => s i.rev
  let r := fun i : Fin 52 => q i.rev
  have unique (i j) (hs : w i = w j) (hq : r i = r j) : i=j :=
    Fin.rev_inj.mp (uniq i.rev j.rev hs hq)
  have link (i j) : ((w i = w j ∧ edge (r i) (r j)) ∨ (w i ≠ w j ∧ r i = r j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val :=
    (rel i.rev j.rev).trans (by simp only [Fin.val_rev]; omega)
  have rev : List.ofFn w = (List.ofFn s).reverse := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_reverse,List.getElem_ofFn,List.length_ofFn,w]
    apply congrArg s
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  refine oriented w r unique link e d c b a (by omega) hd hc hb ?_ (by omega)
  rw [rev,shape]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
