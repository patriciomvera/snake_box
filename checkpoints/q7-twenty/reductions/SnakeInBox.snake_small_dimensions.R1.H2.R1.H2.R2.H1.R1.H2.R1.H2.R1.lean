import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/- Reverse and swap layers so the 25-edge pair is on the first side.
   Any extension of one of the heavy runs would give a separated
   26-edge pair. The intermediate-pair exclusion then rules out every
   such step unless the other run is a singleton or the two
   lengths become equal. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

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
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 25 →
    let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
    let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
    a = 0 → blocked a c l f → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 25 →
    let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
    let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
    1 ≤ min a c ∧ min a c ≤ 11 → blocked a c l f → blocked c a f l → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 25 →
    let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
    let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
    min a c = 12 → (a = 13 → blocked a c l f) → (c = 13 → blocked c a f l) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro mid singleton trapped near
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
  have sym {x y} (h : edge x y) : edge y x := by
    rcases h with ⟨j,diff,others⟩
    exact ⟨j,Ne.symm diff,fun t ne => (others t ne).symm⟩
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  have noStep (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) (hx : ord u x) (hy : ord v y)
      (sep : ∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))
      (sum : u+v=25) (ok : u ≠ 12) (pos : v ≠ 0) :
      blocked u v x y := by
    intro e endpt w fresh other
    let orient := fun i : Fin (u+1) => if e.val = 0 then i else i.rev
    have hit (i) : orient i = e ↔ i.val = 0 := by
      dsimp [orient]
      split <;> simp only [Fin.ext_iff, Fin.val_rev] <;> omega
    have inj : Function.Injective orient := by
      intro i j
      by_cases h : e.val = 0
      · simp [orient,h]
      simp [orient,h]
    have step (i j) : edge (x (orient i)) (x (orient j)) ↔
        i.val+1=j.val ∨ j.val+1=i.val := by
      rw [hx.2]
      by_cases h : e.val = 0
      · simp [orient,h]
      simp only [orient,if_neg h,Fin.val_rev]
      omega
    let z : Fin (u+1+1) → Fin 6 → Bool := Fin.cases w (fun i => x (orient i))
    have zero : z 0 = w := rfl
    have succ (i : Fin (u+1)) : z i.succ = x (orient i) := by simp [z]
    have hz : ord (u+1) z := by
      constructor
      · intro i
        refine Fin.cases ?_ (fun s => ?_) i
        · intro j
          refine Fin.cases (fun _ => rfl) (fun t eq => ?_) j
          rw [zero,succ] at eq
          exact ((fresh _).1 eq).elim
        · intro j
          refine Fin.cases (fun eq => ?_) (fun t eq => ?_) j
          · rw [zero,succ] at eq
            exact ((fresh _).1 eq.symm).elim
          · rw [succ,succ] at eq
            exact congrArg Fin.succ (inj (hx.1 eq))
      · intro i j
        refine Fin.cases ?_ (fun s => ?_) i
        · refine Fin.cases ?_ (fun t => ?_) j
          · simp only [Fin.val_zero,zero]
            constructor
            · rintro ⟨k,bad,_⟩
              exact (bad rfl).elim
            · omega
          · rw [zero,succ,(fresh _).2,hit]
            simp only [Fin.val_zero,Fin.val_succ]
            omega
        · refine Fin.cases ?_ (fun t => ?_) j
          · rw [zero,succ,show edge (x (orient s)) w ↔ edge w (x (orient s)) from ⟨sym,sym⟩,
              (fresh _).2,hit]
            simp only [Fin.val_zero,Fin.val_succ]
            omega
          · rw [succ,succ,step]
            simp only [Fin.val_succ]
            omega
    have splitZ (i j) : z i ≠ y j ∧ ¬ edge (z i) (y j) := by
      refine Fin.cases ?_ (fun s => ?_) i
      · rw [zero]
        exact other j
      · rw [succ]
        exact sep _ j
    by_cases le : v ≤ 12
    · exact forbid (u+1) v z y hz hy splitZ (by omega) (by omega)
    refine forbid v (u+1) y z hy hz ?_ (by omega) (by omega)
    intro j i
    exact ⟨fun eq => (splitZ i j).1 eq.symm,fun h => (splitZ i j).2 (sym h)⟩
  have oriented (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool)
      (inj : ∀ i j, s i = s j → q i = q j → i = j)
      (rel : ∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val)
      (a b c d : Nat) (sum : a+b+c+d=48) (bmin : 2 ≤ b) (cmin : 2 ≤ c)
      (shape : List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++
        List.replicate (c+1) false ++ List.replicate (d+1) true)
      (heavy : a+c=25) : False := by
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
    let r := fun i => shift (q 0) (q i)
    have unique (i j) (h : s i = s j) (e : r i = r j) : i=j :=
      inj i j h (cancel _ e)
    have link (i j) : ((s i = s j ∧ edge (r i) (r j)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
        i.val+1=j.val ∨ j.val+1=i.val := by
      have same : r i = r j ↔ q i = q j := ⟨fun e => cancel _ e,congrArg (shift _)⟩
      rw [same,show edge (r i) (r j) ↔ edge (q i) (q j) from iso _ _ _]
      exact rel i j
    have start (k) : r 0 k = false := by simp [r,shift]
    let l := fun i => shift (q 0) (x i)
    let f := fun i => shift (q 0) (y i)
    have ol : ord a l := translate _ _ (inside 0 a (by omega) false side0) (q 0)
    have of' : ord c f :=
      translate _ _ (inside ((a+1)+(b+1)) c (by omega) false side2) (q 0)
    have apart (i j) : l i ≠ f j ∧ ¬ edge (l i) (f j) :=
      ⟨fun e => (sep i j).1 (cancel _ e),fun h => (sep i j).2 ((iso _ _ _).mp h)⟩
    have left (ne : a ≠ 12) : blocked a c l f := noStep a c l f ol of' apart heavy ne (by omega)
    have right (ne : c ≠ 12) (pos : a ≠ 0) : blocked c a f l :=
      noStep c a f l of' ol (fun j i =>
        ⟨fun e => (apart i j).1 e.symm,fun h => (apart i j).2 (sym h)⟩) (by omega) ne pos
    by_cases sing : a = 0
    · exact singleton s r unique link start a b c d sum bmin cmin shape heavy sing
        (left (by omega))
    by_cases small : min a c ≤ 11
    · exact trapped s r unique link start a b c d sum bmin cmin shape heavy (by omega)
        (left (by omega)) (right (by omega) sing)
    exact near s r unique link start a b c d sum bmin cmin shape heavy (by omega)
      (fun _ => left (by omega)) (fun _ => right (by omega) sing)
  intro s q inj rel a b c d sum bmin cmin shape heavy
  by_cases h : a+c = 25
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

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
