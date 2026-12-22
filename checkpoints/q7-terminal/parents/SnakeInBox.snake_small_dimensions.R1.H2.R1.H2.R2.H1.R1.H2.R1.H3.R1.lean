import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/- Reverse the full path and swap layers when the second side is heavier.
   Translate all six-bit columns together. On the heavy side a short
   nontrivial component of length 1 to 12 would violate the first
   obligation. The interior run cannot be a singleton. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a = 0 → c = 26 → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a = 13 → c = 13 → False

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro mid singleton balanced
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  let shift := fun (x w : Fin 6 → Bool) (k : Fin 6) => w k != x k
  have eq (x w z : Fin 6 → Bool) (k : Fin 6) : shift x w k = shift x z k ↔ w k = z k := by
    dsimp [shift]
    cases w k <;> cases z k <;> cases x k <;> decide
  have cancel (x) : Function.Injective (shift x) := by
    intro w z h
    funext k
    exact (eq x w z k).mp (congrFun h k)
  have iso (x w z) : edge (shift x w) (shift x z) ↔ edge w z := by
    simp only [edge, ne_eq, eq]
  have translate (n : Nat) (p : Fin (n+1) → Fin 6 → Bool)
      (ok : ord n p) (x) : ord n (fun i => shift x (p i)) :=
    ⟨fun _ _ h => ok.1 (cancel x h),fun i j => (iso _ _ _).trans (ok.2 i j)⟩
  have forbid (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) (hx : ord u x) (hy : ord v y)
      (sep : ∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
      (sum : u+v=26) (h : 1 ≤ v ∧ v ≤ 12) : False := by
    apply mid u v sum h
    refine ⟨_,_,?_,translate _ _ hx (x 0),translate _ _ hy (x 0),?_⟩
    · intro k
      simp [shift]
    · intro i j
      exact ⟨fun e => (sep i j).1 (cancel _ e),fun e => (sep i j).2 ((iso _ _ _).mp e)⟩
  have classify (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) (hx : ord u x) (hy : ord v y)
      (sep : ∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
      (sum : u+v=26) (interior : 2 ≤ v) :
      (u = 0 ∧ v = 26) ∨ (u = 13 ∧ v = 13) := by
    by_cases lt : v ≤ 12
    · exact (forbid u v x y hx hy sep sum (by omega)).elim
    by_cases h : 1 ≤ u ∧ u ≤ 12
    · apply False.elim
      refine forbid v u y x hy hx ?_ (by omega) h
      intro j i
      refine ⟨fun e => (sep i j).1 e.symm, ?_⟩
      rintro ⟨k,ne,same⟩
      exact (sep i j).2 ⟨k,Ne.symm ne,fun t ht => (same t ht).symm⟩
    omega
  have oriented (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool)
      (inj : ∀ i j, s i = s j → q i = q j → i = j)
      (rel : ∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val)
      (a b c d : Nat) (sum : a+b+c+d=48) (bmin : 2 ≤ b) (cmin : 2 ≤ c)
      (shape : List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true)
      (heavy : a+c=26) : False := by
    have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
        (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
        (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
      have t : (List.ofFn s)[i.val]? = some (s i) := by
        rw [List.getElem?_ofFn,dif_pos i.isLt]
      rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
          List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
      exact (Option.some.inj t).symm
    have side0 := block false (0) a
      ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (by simp)
      (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
    have side2 := block false ((a+1)+(b+1)) c
      (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true) (by simp [Nat.add_assoc])
      (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
    let atRun := fun (off n : Nat) (h : off+n ≤ 51) (i : Fin (n+1)) =>
      (⟨off+i.val,by omega⟩ : Fin 52)
    have inside (off n : Nat) (h : off+n ≤ 51) (u : Bool)
        (on : ∀ i : Fin 52, off ≤ i.val ∧ i.val ≤ off+n → s i = u) :
        ord n (fun i => q (atRun off n h i)) := by
      have same (i : Fin (n+1)) : s (atRun off n h i) = u :=
        on _ (by dsimp [atRun]; omega)
      constructor
      · intro i j e
        have eq := congrArg Fin.val (inj _ _ ((same i).trans (same j).symm) e)
        dsimp [atRun] at eq
        exact Fin.ext (by omega)
      · intro i j
        have v := rel (atRun off n h i) (atRun off n h j)
        rw [same i,same j] at v
        simp at v
        exact v.trans (by dsimp [atRun]; omega)
    let x := fun i => q (atRun 0 a (by omega) i)
    let y := fun j => q (atRun ((a+1)+(b+1)) c (by omega) j)
    have sep (i j) : x i ≠ y j ∧ ¬ edge (x i) (y j) := by
      let I := atRun 0 a (by omega) i
      let J := atRun ((a+1)+(b+1)) c (by omega) j
      have same : s I = s J :=
        (side0 I (by dsimp [I,atRun]; omega)).trans
          (side2 J (by dsimp [J,atRun]; omega)).symm
      constructor
      · intro e
        have r := congrArg Fin.val (inj I J same e)
        dsimp [I,J,atRun] at r
        omega
      · intro adj
        have r := (rel I J).mp (Or.inl ⟨same,adj⟩)
        dsimp [I,J,atRun] at r
        omega
    have cases' := classify a c x y (inside 0 a (by omega) false side0) (inside ((a+1)+(b+1)) c (by omega) false side2)
      sep heavy cmin
    let r := fun i => shift (q 0) (q i)
    have unique (i j) (h : s i = s j) (e : r i = r j) : i=j :=
      inj i j h (cancel _ e)
    have link (i j) : ((s i = s j ∧ edge (r i) (r j)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
        i.val+1=j.val ∨ j.val+1=i.val := by
      have same : r i = r j ↔ q i = q j := ⟨fun e => cancel _ e,congrArg (shift _)⟩
      rw [same,show edge (r i) (r j) ↔ edge (q i) (q j) from iso _ _ _]
      exact rel i j
    have start (k) : r 0 k = false := by simp [r,shift]
    rcases cases' with ⟨h,t⟩|⟨h,t⟩
    · exact singleton s r unique link start a b c d sum bmin cmin shape h t
    · exact balanced s r unique link start a b c d sum bmin cmin shape h t
  intro s q inj rel a b c d sum bmin cmin shape heavy
  by_cases h : a+c = 26
  · exact oriented s q inj rel a b c d sum bmin cmin shape h
  let t := fun i : Fin 52 => !(s i.rev)
  let r := fun i : Fin 52 => q i.rev
  have unique (i j) (hs : t i = t j) (hq : r i = r j) : i=j := by
    exact Fin.rev_inj.mp (inj i.rev j.rev (by simpa [t] using hs) hq)
  have link (i j) : ((t i = t j ∧ edge (r i) (r j)) ∨ (t i ≠ t j ∧ r i = r j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val := by
    have same : t i = t j ↔ s i.rev = s j.rev := by simp [t]
    simp only [ne_eq,same]
    exact (rel i.rev j.rev).trans (by simp only [Fin.val_rev]; omega)
  have rev : List.ofFn t = (List.ofFn s).reverse.map Bool.not := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,List.length_ofFn,t]
    apply congrArg Bool.not
    apply congrArg s
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  refine oriented t r unique link d c b a (by omega) cmin bmin ?_ (by omega)
  rw [rev,shape]
  simp only [List.reverse_append,List.reverse_replicate,List.map_append,List.map_replicate,
    List.append_assoc]
  rfl

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
