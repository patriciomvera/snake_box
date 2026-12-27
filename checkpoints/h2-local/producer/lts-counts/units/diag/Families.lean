import Children

/- Cut the path across its two flips of coordinate zero. The two outside
   runs produce a separated pair in one six-cube. The middle run is an
   induced path in the other. Their projected overlaps consist of exactly
   the two joining columns. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (n : Nat) (x : Fin (n+1) → Fin 6 → Bool), ord n x → n ≤ 26

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a c : Nat) (l : Fin (a+1) → Fin 6 → Bool) (r : Fin (c+1) → Fin 6 → Bool),
    ord a l → ord c r → (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) → a+c ≤ 26

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → 23 ≤ b ∧ b ≤ 24 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → 25 ≤ b ∧ b ≤ 26 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem twoBlocks
    (ch : Bool → List Bool → Nat)
    (z : ∀ s, ch s [] = 0)
    (step : ∀ s t xs, ch s (t :: xs) = (if s = t then 0 else 1) + ch t xs)
    {n : Nat} (p : Fin (n+1) → Fin 7 → Bool)
    (two : (List.ofFn (fun i : Fin n => (p i.castSucc, p i.succ))).countP
      (fun t => t.1 0 != t.2 0) = 2) :
    ∃ a b c, List.ofFn (fun i : Fin n => p i.succ 0) =
      List.replicate a (p 0 0) ++ List.replicate (b+1) (!(p 0 0)) ++
        List.replicate (c+1) (p 0 0) := by
  have cnt (k : Nat) (w : Fin (k+1) → Fin 7 → Bool) :
      ch (w 0 0) (List.ofFn fun i : Fin k => w i.succ 0) =
        (List.ofFn (fun i : Fin k => (w i.castSucc, w i.succ))).countP
          (fun t => t.1 0 != t.2 0) := by
    induction k with
    | zero => simpa using z (w 0 0)
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, step, List.countP_cons]
      change (if w 0 0 = w (Fin.succ 0) 0 then 0 else 1) +
          ch (w (Fin.succ 0) 0) (List.ofFn fun i : Fin k => w i.succ.succ 0) = _
      rw [ih (fun i => w i.succ)]
      simp [Nat.add_comm] <;> rfl
  have constant (s : Bool) (xs : List Bool) (h : ch s xs = 0) :
      xs = List.replicate xs.length s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        rw [List.length_cons, List.replicate_succ, ← ih s (by simpa using h)]
      · rw [if_neg he] at h
        omega
  have one (s : Bool) (xs : List Bool) (h : ch s xs = 1) :
      ∃ a b, xs = List.replicate a s ++ List.replicate (b+1) (!s) := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        obtain ⟨a,b,eq⟩ := ih s (by simpa using h)
        exact ⟨a+1,b,by simp [eq, List.replicate_succ]⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        have eq := constant (!s) xs (by omega)
        exact ⟨0,xs.length,by simp only [List.replicate_zero,List.nil_append,
          List.replicate_succ,←eq]⟩
  have twice (s : Bool) (xs : List Bool) (h : ch s xs = 2) :
      ∃ a b c, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        obtain ⟨a,b,c,eq⟩ := ih s (by simpa using h)
        exact ⟨a+1,b,c,by simp [eq, List.replicate_succ]⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        obtain ⟨b,c,eq⟩ := one (!s) xs (by omega)
        exact ⟨0,b,c,by simp [eq,List.replicate_succ]⟩
  exact twice _ _ ((cnt n p).trans two)

theorem splitAdj (x y : Fin 7 → Bool) :
    (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ↔
    (x 0 = y 0 ∧ ∃ i : Fin 6, x i.succ ≠ y i.succ ∧
      ∀ j : Fin 6, j ≠ i → x j.succ = y j.succ) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H1 := by
  rintro cap forest low high ⟨p,good,_,_,two⟩
  let ch := fun (s : Bool) (xs : List Bool) =>
    xs.foldr (fun (t : Bool) (recf : Bool → Nat) (b : Bool) =>
      (if b = t then 0 else 1) + recf t) (fun _ => 0) s
  obtain ⟨a,b,c,shape⟩ := twoBlocks ch (fun _ => rfl) (fun _ _ _ => rfl) p two
  have total := congrArg List.length shape
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at total
  have sum : a+b+c=49 := by omega
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  let q := fun (i : Fin 52) (j : Fin 6) => p i j.succ
  have rel (u v : Fin 52) : ((p u 0 = p v 0 ∧ edge (q u) (q v)) ∨
      (p u 0 ≠ p v 0 ∧ q u = q v)) ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
    (splitAdj _ _).symm.trans (good.2 u v)
  have inj (u v : Fin 52) (same : p u 0 = p v 0) (eq : q u = q v) : u=v := by
    apply good.1
    funext j
    refine Fin.cases same (fun k => ?_) j
    exact congrFun eq k
  let atRun := fun (off n : Nat) (h : off+n ≤ 51) (i : Fin (n+1)) =>
    (⟨off+i.val,by omega⟩ : Fin 52)
  have onSide (off n : Nat) (h : off+n ≤ 51) (s : Bool)
      (same : ∀ i : Fin (n+1), p (atRun off n h i) 0 = s) :
      ord n (fun i => q (atRun off n h i)) := by
    constructor
    · intro i j eq
      have ix := congrArg Fin.val (inj _ _ ((same i).trans (same j).symm) eq)
      change off+i.val = off+j.val at ix
      exact Fin.ext (by omega)
    · intro i j
      have r := rel (atRun off n h i) (atRun off n h j)
      rw [same i,same j] at r
      simp at r
      exact r.trans (by dsimp [atRun]; omega)
  have lookup (u : Fin 52) (j : Nat) (hj : j+1=u.val) {s : Bool}
      (e : (List.ofFn fun i : Fin 51 => p i.succ 0)[j]? = some s) : p u 0=s := by
    have h : j<51 := by omega
    rw [List.getElem?_ofFn,dif_pos h] at e
    have eq : (⟨j,h⟩ : Fin 51).succ = u := Fin.ext hj
    rw [eq] at e
    exact Option.some.inj e
  have lb : 0+a ≤ 51 := by omega
  have mb : 0+a+1+b ≤ 51 := by omega
  have rb : 0+a+1+b+1+c ≤ 51 := by omega
  let s := p 0 0
  have leftSide (i : Fin (a+1)) : p (atRun 0 a lb i) 0=s := by
    cases h : i.val with
    | zero =>
      have eq : atRun 0 a lb i = 0 := Fin.ext (by simp [atRun,h])
      simp [eq,s]
    | succ j =>
      have small : j<a := by omega
      apply lookup _ j (by simp [atRun,h])
      rw [shape,List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos small]
  have middleSide (j : Fin (b+1)) : p (atRun (0+a+1) b mb j) 0= !s := by
    apply lookup _ (a+j.val) (by simp [atRun]; omega)
    have small : a+j.val < a+(b+1) := by omega
    rw [shape,List.getElem?_append_left (by simpa using small),
      List.getElem?_append_right (by simp),List.length_replicate]
    have eq : a+j.val-a=j.val := by omega
    rw [eq,List.getElem?_replicate,if_pos j.isLt]
  have rightSide (k : Fin (c+1)) : p (atRun (0+a+1+b+1) c rb k) 0=s := by
    apply lookup _ (a+(b+1)+k.val) (by simp [atRun]; omega)
    rw [shape,List.getElem?_append_right (by simp),List.length_append,
      List.length_replicate,List.length_replicate]
    have eq : a+(b+1)+k.val-(a+(b+1))=k.val := by omega
    rw [eq,List.getElem?_replicate,if_pos k.isLt]
  let l := fun i => q (atRun 0 a lb i)
  let m := fun j => q (atRun (0+a+1) b mb j)
  let r := fun k => q (atRun (0+a+1+b+1) c rb k)
  have lo : ord a l := onSide 0 a lb s leftSide
  have mo : ord b m := onSide (0+a+1) b mb (!s) middleSide
  have ro : ord c r := onSide (0+a+1+b+1) c rb s rightSide
  have different : s ≠ !s := by cases s <;> decide
  have lm (i j) : l i = m j ↔ i.val=a ∧ j.val=0 := by
    have h := rel (atRun 0 a lb i) (atRun (0+a+1) b mb j)
    rw [leftSide i,middleSide j] at h
    simp only [ne_eq, different, false_and, false_or, not_false_eq_true, true_and] at h
    have key : l i = m j ↔
        0+i.val+1 = 0+a+1+j.val ∨ 0+a+1+j.val+1 = 0+i.val := h
    exact key.trans (by have := i.isLt; omega)
  have mr (j k) : m j = r k ↔ j.val=b ∧ k.val=0 := by
    have h := rel (atRun (0+a+1) b mb j) (atRun (0+a+1+b+1) c rb k)
    rw [middleSide j,rightSide k] at h
    simp only [ne_eq, Ne.symm different, false_and, false_or, not_false_eq_true, true_and] at h
    have key : m j = r k ↔
        0+a+1+j.val+1 = 0+a+1+b+1+k.val ∨ 0+a+1+b+1+k.val+1 = 0+a+1+j.val := h
    exact key.trans (by have := j.isLt; omega)
  have sep (i k) : l i ≠ r k ∧ ¬ edge (l i) (r k) := by
    have e := (leftSide i).trans (rightSide k).symm
    constructor
    · intro eq
      have ix := congrArg Fin.val (inj _ _ e eq)
      dsimp [atRun] at ix
      omega
    · intro adj
      have ix := (rel _ _).mp (Or.inl ⟨e,adj⟩)
      dsimp [atRun] at ix
      omega
  have mid : b ≤ 26 := cap b m mo
  have outer : a+c ≤ 26 := forest a c l r lo ro sep
  by_cases short : b ≤ 24
  · exact low a b c sum (by omega) ⟨l,m,r,lo,mo,ro,lm,mr,sep⟩
  · exact high a b c sum (by omega) ⟨l,m,r,lo,mo,ro,lm,mr,sep⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H4
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.main

/- Project the normalized path onto the two six-cubes. The induced
   adjacency equivalence includes all cross-layer contacts. Crossing
   edges are separated by at least two interior edges because the
   shorter alternatives force a repeated vertex or a chord. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 24 → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 25 → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    max (a+c) (b+d) = 26 → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    27 ≤ max (a+c) (b+d) → False

theorem splitAdj (x y : Fin 7 → Bool) :
    (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ↔
    (x 0 = y 0 ∧ ∃ i : Fin 6, x i.succ ≠ y i.succ ∧
      ∀ j : Fin 6, j ≠ i → x j.succ = y j.succ) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem runs
    (ch : Bool → List Bool → Nat)
    (z : ∀ s, ch s [] = 0)
    (step : ∀ s t xs, ch s (t :: xs) = (if s = t then 0 else 1) + ch t xs)
    (p : Fin 52 → Fin 7 → Bool) (h0 : p 0 0 = false)
    (count : (List.ofFn (fun i : Fin 51 => (p i.castSucc, p i.succ))).countP
      (fun t => t.1 0 != t.2 0) = 3) :
    ∃ a b c d : Nat, List.ofFn (fun i => p i 0) = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true := by
  have cnt (k : Nat) (w : Fin (k+1) → Fin 7 → Bool) :
      ch (w 0 0) (List.ofFn fun i : Fin k => w i.succ 0) =
        (List.ofFn (fun i : Fin k => (w i.castSucc, w i.succ))).countP
          (fun t => t.1 0 != t.2 0) := by
    induction k with
    | zero => simpa using z (w 0 0)
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, step, List.countP_cons]
      change (if w 0 0 = w (Fin.succ 0) 0 then 0 else 1) +
          ch (w (Fin.succ 0) 0) (List.ofFn fun i : Fin k => w i.succ.succ 0) = _
      rw [ih (fun i => w i.succ)]
      simp [Nat.add_comm] <;> rfl
  have constant (s : Bool) (xs : List Bool) (h : ch s xs = 0) :
      xs = List.replicate xs.length s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        rw [List.length_cons, List.replicate_succ, ← ih s (by simpa using h)]
      · rw [if_neg he] at h
        omega
  have peel (s : Bool) (xs : List Bool) (d : Nat) (h : ch s xs = d+1) :
      ∃ a ys, xs = List.replicate a s ++ (!s)::ys ∧ ch (!s) ys = d := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s=x
      · subst x
        obtain ⟨a,ys,eq,rest⟩ := ih s (by simpa using h)
        exact ⟨a+1,ys,by simp [List.replicate_succ,eq],rest⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        exact ⟨0,xs,rfl,by omega⟩
  have h := (cnt 51 p).trans count
  rw [h0] at h
  obtain ⟨a,l1,e1,h1⟩ := peel false _ 2 h
  obtain ⟨b,l2,e2,h2⟩ := peel true _ 1 h1
  obtain ⟨c,l3,e3,h3⟩ := peel false _ 0 h2
  have last := constant true _ h3
  refine ⟨a,b,c,l3.length,?_⟩
  rw [List.ofFn_succ,h0,e1,e2,e3]
  simp only [List.replicate_succ,List.cons_append,List.append_assoc,Bool.not_true,Bool.not_false]
  rw [← last]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ban1 ban2 ban3 ban4 ⟨p,good,start,_,count⟩
  let ch := fun (s : Bool) (xs : List Bool) =>
    xs.foldr (fun (t : Bool) (recf : Bool → Nat) (b : Bool) =>
      (if b = t then 0 else 1) + recf t) (fun _ => 0) s
  obtain ⟨a,b,c,d,shape⟩ := runs ch (fun _ => rfl) (fun _ _ _ => rfl) p (start 0) count
  have total := congrArg List.length shape
  simp only [List.length_ofFn,List.length_replicate,List.length_append] at total
  have sum : a+b+c+d = 48 := by omega
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let s := fun i => p i 0
  let q := fun (i : Fin 52) (j : Fin 6) => p i j.succ
  have rel (i j : Fin 52) : ((s i = s j ∧ edge (q i) (q j)) ∨
      (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (splitAdj _ _).symm.trans (good.2 i j)
  have inj (i j : Fin 52) (same : s i = s j) (e : q i = q j) : i=j := by
    apply good.1
    funext a
    refine Fin.cases same (fun k => ?_) a
    exact congrFun e k
  have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
      (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
      (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
    have t : (List.ofFn s)[i.val]? = some (s i) := by
      rw [List.getElem?_ofFn,dif_pos i.isLt]
    rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
        List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
    exact (Option.some.inj t).symm
  have gap (i j : Fin 51) (lt : i.val < j.val)
      (l : s i.castSucc ≠ s i.succ) (r : s j.castSucc ≠ s j.succ)
      (same : s i.succ = s j.castSucc) (outside : s i.castSucc = s j.succ) :
      i.val+3 ≤ j.val := by
    have le : q i.castSucc = q i.succ :=
      (((rel _ _).mpr (.inl (show i.castSucc.val+1=i.succ.val from rfl))).resolve_left
        (fun h => l h.1)).2
    have re : q j.castSucc = q j.succ :=
      (((rel _ _).mpr (.inl (show j.castSucc.val+1=j.succ.val from rfl))).resolve_left
        (fun h => r h.1)).2
    by_cases first : i.val+1=j.val
    · have mid : i.succ = j.castSucc := Fin.ext first
      have e := inj _ _ outside (le.trans ((congrArg q mid).trans re))
      have h : i.val=j.val+1 := congrArg Fin.val e
      omega
    by_cases second : i.val+2=j.val
    · have inside := (rel i.succ j.castSucc).mpr (.inl second)
      have adj := (inside.resolve_right (fun h => h.1 same)).2
      rw [←le,re] at adj
      have h := (rel _ _).mp (.inl ⟨outside,adj⟩)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    omega
  have side0 := block false (0) a
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) ([]) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  have bef0 := side0 t0.castSucc (by simp only [Fin.val_castSucc,t0]; omega)
  have aft0 := side1 t0.succ (by simp only [Fin.val_succ,t0]; omega)
  have bef1 := side1 t1.castSucc (by simp only [Fin.val_castSucc,t1]; omega)
  have aft1 := side2 t1.succ (by simp only [Fin.val_succ,t1]; omega)
  have bef2 := side2 t2.castSucc (by simp only [Fin.val_castSucc,t2]; omega)
  have aft2 := side3 t2.succ (by simp only [Fin.val_succ,t2]; omega)
  have min1 : 2 ≤ b := by
    have h := gap t0 t1 (by simp only [t0,t1]; omega)
      (by rw [bef0,aft0]; decide) (by rw [bef1,aft1]; decide)
      (aft0.trans bef1.symm) (bef0.trans aft1.symm)
    simp only [t0,t1] at h
    omega
  have min2 : 2 ≤ c := by
    have h := gap t1 t2 (by simp only [t1,t2]; omega)
      (by rw [bef1,aft1]; decide) (by rw [bef2,aft2]; decide)
      (aft1.trans bef2.symm) (bef1.trans aft2.symm)
    simp only [t1,t2] at h
    omega
  rcases (show (max (a+c) (b+d) = 24) ∨ (max (a+c) (b+d) = 25) ∨ (max (a+c) (b+d) = 26) ∨ (27 ≤ max (a+c) (b+d)) by omega) with h|h|h|h
  · exact ban1 s q inj rel a b c d sum min1 min2 shape h
  · exact ban2 s q inj rel a b c d sum min1 min2 shape h
  · exact ban3 s q inj rel a b c d sum min1 min2 shape h
  · exact ban4 s q inj rel a b c d sum min1 min2 shape h

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.H4
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1.main

/- Project the normalized path onto the two six-cubes. The induced
   adjacency equivalence includes all cross-layer contacts. Crossing
   edges are separated by at least two interior edges because the
   shorter alternatives force a repeated vertex or a chord. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, a+b+c+d+e = 47 → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    b+d = 22 → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, a+b+c+d+e = 47 → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    b+d = 24 → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, a+b+c+d+e = 47 → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    b+d ≤ 26 ∧ b+d ≠ 22 ∧ b+d ≠ 24 → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e : Nat, a+b+c+d+e = 47 → 2 ≤ b → 2 ≤ c → 2 ≤ d →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false →
    27 ≤ b+d → False

theorem splitAdj (x y : Fin 7 → Bool) :
    (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ↔
    (x 0 = y 0 ∧ ∃ i : Fin 6, x i.succ ≠ y i.succ ∧
      ∀ j : Fin 6, j ≠ i → x j.succ = y j.succ) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem runs
    (ch : Bool → List Bool → Nat)
    (z : ∀ s, ch s [] = 0)
    (step : ∀ s t xs, ch s (t :: xs) = (if s = t then 0 else 1) + ch t xs)
    (p : Fin 52 → Fin 7 → Bool) (h0 : p 0 0 = false)
    (count : (List.ofFn (fun i : Fin 51 => (p i.castSucc, p i.succ))).countP
      (fun t => t.1 0 != t.2 0) = 4) :
    ∃ a b c d e : Nat, List.ofFn (fun i => p i 0) = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false := by
  have cnt (k : Nat) (w : Fin (k+1) → Fin 7 → Bool) :
      ch (w 0 0) (List.ofFn fun i : Fin k => w i.succ 0) =
        (List.ofFn (fun i : Fin k => (w i.castSucc, w i.succ))).countP
          (fun t => t.1 0 != t.2 0) := by
    induction k with
    | zero => simpa using z (w 0 0)
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, step, List.countP_cons]
      change (if w 0 0 = w (Fin.succ 0) 0 then 0 else 1) +
          ch (w (Fin.succ 0) 0) (List.ofFn fun i : Fin k => w i.succ.succ 0) = _
      rw [ih (fun i => w i.succ)]
      simp [Nat.add_comm] <;> rfl
  have constant (s : Bool) (xs : List Bool) (h : ch s xs = 0) :
      xs = List.replicate xs.length s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        rw [List.length_cons, List.replicate_succ, ← ih s (by simpa using h)]
      · rw [if_neg he] at h
        omega
  have peel (s : Bool) (xs : List Bool) (d : Nat) (h : ch s xs = d+1) :
      ∃ a ys, xs = List.replicate a s ++ (!s)::ys ∧ ch (!s) ys = d := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s=x
      · subst x
        obtain ⟨a,ys,eq,rest⟩ := ih s (by simpa using h)
        exact ⟨a+1,ys,by simp [List.replicate_succ,eq],rest⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        exact ⟨0,xs,rfl,by omega⟩
  have h := (cnt 51 p).trans count
  rw [h0] at h
  obtain ⟨a,l1,e1,h1⟩ := peel false _ 3 h
  obtain ⟨b,l2,e2,h2⟩ := peel true _ 2 h1
  obtain ⟨c,l3,e3,h3⟩ := peel false _ 1 h2
  obtain ⟨d,l4,e4,h4⟩ := peel true _ 0 h3
  have last := constant false _ h4
  refine ⟨a,b,c,d,l4.length,?_⟩
  rw [List.ofFn_succ,h0,e1,e2,e3,e4]
  simp only [List.replicate_succ,List.cons_append,List.append_assoc,Bool.not_true,Bool.not_false]
  rw [← last]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro ban1 ban2 ban3 ban4 ⟨p,good,start,_,count⟩
  let ch := fun (s : Bool) (xs : List Bool) =>
    xs.foldr (fun (t : Bool) (recf : Bool → Nat) (b : Bool) =>
      (if b = t then 0 else 1) + recf t) (fun _ => 0) s
  obtain ⟨a,b,c,d,e,shape⟩ := runs ch (fun _ => rfl) (fun _ _ _ => rfl) p (start 0) count
  have total := congrArg List.length shape
  simp only [List.length_ofFn,List.length_replicate,List.length_append] at total
  have sum : a+b+c+d+e = 47 := by omega
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let s := fun i => p i 0
  let q := fun (i : Fin 52) (j : Fin 6) => p i j.succ
  have rel (i j : Fin 52) : ((s i = s j ∧ edge (q i) (q j)) ∨
      (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (splitAdj _ _).symm.trans (good.2 i j)
  have inj (i j : Fin 52) (same : s i = s j) (e : q i = q j) : i=j := by
    apply good.1
    funext a
    refine Fin.cases same (fun k => ?_) a
    exact congrFun e k
  have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
      (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
      (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
    have t : (List.ofFn s)[i.val]? = some (s i) := by
      rw [List.getElem?_ofFn,dif_pos i.isLt]
    rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
        List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
    exact (Option.some.inj t).symm
  have gap (i j : Fin 51) (lt : i.val < j.val)
      (l : s i.castSucc ≠ s i.succ) (r : s j.castSucc ≠ s j.succ)
      (same : s i.succ = s j.castSucc) (outside : s i.castSucc = s j.succ) :
      i.val+3 ≤ j.val := by
    have le : q i.castSucc = q i.succ :=
      (((rel _ _).mpr (.inl (show i.castSucc.val+1=i.succ.val from rfl))).resolve_left
        (fun h => l h.1)).2
    have re : q j.castSucc = q j.succ :=
      (((rel _ _).mpr (.inl (show j.castSucc.val+1=j.succ.val from rfl))).resolve_left
        (fun h => r h.1)).2
    by_cases first : i.val+1=j.val
    · have mid : i.succ = j.castSucc := Fin.ext first
      have e := inj _ _ outside (le.trans ((congrArg q mid).trans re))
      have h : i.val=j.val+1 := congrArg Fin.val e
      omega
    by_cases second : i.val+2=j.val
    · have inside := (rel i.succ j.castSucc).mpr (.inl second)
      have adj := (inside.resolve_right (fun h => h.1 same)).2
      rw [←le,re] at adj
      have h := (rel _ _).mp (.inl ⟨outside,adj⟩)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    omega
  have side0 := block false (0) a
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true ++ List.replicate (e+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) (List.replicate (e+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t3 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+d,by omega⟩
  have side4 := block false ((a+1)+(b+1)+(c+1)+(d+1)) e
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) ([]) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  have bef0 := side0 t0.castSucc (by simp only [Fin.val_castSucc,t0]; omega)
  have aft0 := side1 t0.succ (by simp only [Fin.val_succ,t0]; omega)
  have bef1 := side1 t1.castSucc (by simp only [Fin.val_castSucc,t1]; omega)
  have aft1 := side2 t1.succ (by simp only [Fin.val_succ,t1]; omega)
  have bef2 := side2 t2.castSucc (by simp only [Fin.val_castSucc,t2]; omega)
  have aft2 := side3 t2.succ (by simp only [Fin.val_succ,t2]; omega)
  have bef3 := side3 t3.castSucc (by simp only [Fin.val_castSucc,t3]; omega)
  have aft3 := side4 t3.succ (by simp only [Fin.val_succ,t3]; omega)
  have min1 : 2 ≤ b := by
    have h := gap t0 t1 (by simp only [t0,t1]; omega)
      (by rw [bef0,aft0]; decide) (by rw [bef1,aft1]; decide)
      (aft0.trans bef1.symm) (bef0.trans aft1.symm)
    simp only [t0,t1] at h
    omega
  have min2 : 2 ≤ c := by
    have h := gap t1 t2 (by simp only [t1,t2]; omega)
      (by rw [bef1,aft1]; decide) (by rw [bef2,aft2]; decide)
      (aft1.trans bef2.symm) (bef1.trans aft2.symm)
    simp only [t1,t2] at h
    omega
  have min3 : 2 ≤ d := by
    have h := gap t2 t3 (by simp only [t2,t3]; omega)
      (by rw [bef2,aft2]; decide) (by rw [bef3,aft3]; decide)
      (aft2.trans bef3.symm) (bef2.trans aft3.symm)
    simp only [t2,t3] at h
    omega
  rcases (show (b+d = 22) ∨ (b+d = 24) ∨ (b+d ≤ 26 ∧ b+d ≠ 22 ∧ b+d ≠ 24) ∨ (27 ≤ b+d) by omega) with h|h|h|h
  · exact ban1 s q inj rel a b c d e sum min1 min2 min3 shape h
  · exact ban2 s q inj rel a b c d e sum min1 min2 min3 shape h
  · exact ban3 s q inj rel a b c d e sum min1 min2 min3 shape h
  · exact ban4 s q inj rel a b c d e sum min1 min2 min3 shape h

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H3 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H3 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H4
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.main

/- Project the normalized path onto the two six-cubes. The induced
   adjacency equivalence includes all cross-layer contacts. Crossing
   edges are separated by at least two interior edges because the
   shorter alternatives force a repeated vertex or a chord. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  triangle → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ fork → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ ¬fork → False

theorem splitAdj (x y : Fin 7 → Bool) :
    (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ↔
    (x 0 = y 0 ∧ ∃ i : Fin 6, x i.succ ≠ y i.succ ∧
      ∀ j : Fin 6, j ≠ i → x j.succ = y j.succ) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem runs
    (ch : Bool → List Bool → Nat)
    (z : ∀ s, ch s [] = 0)
    (step : ∀ s t xs, ch s (t :: xs) = (if s = t then 0 else 1) + ch t xs)
    (p : Fin 52 → Fin 7 → Bool) (h0 : p 0 0 = false)
    (count : (List.ofFn (fun i : Fin 51 => (p i.castSucc, p i.succ))).countP
      (fun t => t.1 0 != t.2 0) = 5) :
    ∃ a b c d e f : Nat, List.ofFn (fun i => p i 0) = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true := by
  have cnt (k : Nat) (w : Fin (k+1) → Fin 7 → Bool) :
      ch (w 0 0) (List.ofFn fun i : Fin k => w i.succ 0) =
        (List.ofFn (fun i : Fin k => (w i.castSucc, w i.succ))).countP
          (fun t => t.1 0 != t.2 0) := by
    induction k with
    | zero => simpa using z (w 0 0)
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, step, List.countP_cons]
      change (if w 0 0 = w (Fin.succ 0) 0 then 0 else 1) +
          ch (w (Fin.succ 0) 0) (List.ofFn fun i : Fin k => w i.succ.succ 0) = _
      rw [ih (fun i => w i.succ)]
      simp [Nat.add_comm] <;> rfl
  have constant (s : Bool) (xs : List Bool) (h : ch s xs = 0) :
      xs = List.replicate xs.length s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        rw [List.length_cons, List.replicate_succ, ← ih s (by simpa using h)]
      · rw [if_neg he] at h
        omega
  have peel (s : Bool) (xs : List Bool) (d : Nat) (h : ch s xs = d+1) :
      ∃ a ys, xs = List.replicate a s ++ (!s)::ys ∧ ch (!s) ys = d := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s=x
      · subst x
        obtain ⟨a,ys,eq,rest⟩ := ih s (by simpa using h)
        exact ⟨a+1,ys,by simp [List.replicate_succ,eq],rest⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        exact ⟨0,xs,rfl,by omega⟩
  have h := (cnt 51 p).trans count
  rw [h0] at h
  obtain ⟨a,l1,e1,h1⟩ := peel false _ 4 h
  obtain ⟨b,l2,e2,h2⟩ := peel true _ 3 h1
  obtain ⟨c,l3,e3,h3⟩ := peel false _ 2 h2
  obtain ⟨d,l4,e4,h4⟩ := peel true _ 1 h3
  obtain ⟨e,l5,e5,h5⟩ := peel false _ 0 h4
  have last := constant true _ h5
  refine ⟨a,b,c,d,e,l5.length,?_⟩
  rw [List.ofFn_succ,h0,e1,e2,e3,e4,e5]
  simp only [List.replicate_succ,List.cons_append,List.append_assoc,Bool.not_true,Bool.not_false]
  rw [← last]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1 := by
  rintro ban1 ban2 ban3 ⟨p,good,start,_,count⟩
  let ch := fun (s : Bool) (xs : List Bool) =>
    xs.foldr (fun (t : Bool) (recf : Bool → Nat) (b : Bool) =>
      (if b = t then 0 else 1) + recf t) (fun _ => 0) s
  obtain ⟨a,b,c,d,e,f,shape⟩ := runs ch (fun _ => rfl) (fun _ _ _ => rfl) p (start 0) count
  have total := congrArg List.length shape
  simp only [List.length_ofFn,List.length_replicate,List.length_append] at total
  have sum : a+b+c+d+e+f = 46 := by omega
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let s := fun i => p i 0
  let q := fun (i : Fin 52) (j : Fin 6) => p i j.succ
  have rel (i j : Fin 52) : ((s i = s j ∧ edge (q i) (q j)) ∨
      (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (splitAdj _ _).symm.trans (good.2 i j)
  have inj (i j : Fin 52) (same : s i = s j) (e : q i = q j) : i=j := by
    apply good.1
    funext a
    refine Fin.cases same (fun k => ?_) a
    exact congrFun e k
  have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
      (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
      (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
    have t : (List.ofFn s)[i.val]? = some (s i) := by
      rw [List.getElem?_ofFn,dif_pos i.isLt]
    rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
        List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
    exact (Option.some.inj t).symm
  have gap (i j : Fin 51) (lt : i.val < j.val)
      (l : s i.castSucc ≠ s i.succ) (r : s j.castSucc ≠ s j.succ)
      (same : s i.succ = s j.castSucc) (outside : s i.castSucc = s j.succ) :
      i.val+3 ≤ j.val := by
    have le : q i.castSucc = q i.succ :=
      (((rel _ _).mpr (.inl (show i.castSucc.val+1=i.succ.val from rfl))).resolve_left
        (fun h => l h.1)).2
    have re : q j.castSucc = q j.succ :=
      (((rel _ _).mpr (.inl (show j.castSucc.val+1=j.succ.val from rfl))).resolve_left
        (fun h => r h.1)).2
    by_cases first : i.val+1=j.val
    · have mid : i.succ = j.castSucc := Fin.ext first
      have e := inj _ _ outside (le.trans ((congrArg q mid).trans re))
      have h : i.val=j.val+1 := congrArg Fin.val e
      omega
    by_cases second : i.val+2=j.val
    · have inside := (rel i.succ j.castSucc).mpr (.inl second)
      have adj := (inside.resolve_right (fun h => h.1 same)).2
      rw [←le,re] at adj
      have h := (rel _ _).mp (.inl ⟨outside,adj⟩)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    omega
  have side0 := block false (0) a
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) (List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t3 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+d,by omega⟩
  have side4 := block false ((a+1)+(b+1)+(c+1)+(d+1)) e
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t4 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+(d+1)+e,by omega⟩
  have side5 := block true ((a+1)+(b+1)+(c+1)+(d+1)+(e+1)) f
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false) ([]) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  have bef0 := side0 t0.castSucc (by simp only [Fin.val_castSucc,t0]; omega)
  have aft0 := side1 t0.succ (by simp only [Fin.val_succ,t0]; omega)
  have bef1 := side1 t1.castSucc (by simp only [Fin.val_castSucc,t1]; omega)
  have aft1 := side2 t1.succ (by simp only [Fin.val_succ,t1]; omega)
  have bef2 := side2 t2.castSucc (by simp only [Fin.val_castSucc,t2]; omega)
  have aft2 := side3 t2.succ (by simp only [Fin.val_succ,t2]; omega)
  have bef3 := side3 t3.castSucc (by simp only [Fin.val_castSucc,t3]; omega)
  have aft3 := side4 t3.succ (by simp only [Fin.val_succ,t3]; omega)
  have bef4 := side4 t4.castSucc (by simp only [Fin.val_castSucc,t4]; omega)
  have aft4 := side5 t4.succ (by simp only [Fin.val_succ,t4]; omega)
  have min1 : 2 ≤ b := by
    have h := gap t0 t1 (by simp only [t0,t1]; omega)
      (by rw [bef0,aft0]; decide) (by rw [bef1,aft1]; decide)
      (aft0.trans bef1.symm) (bef0.trans aft1.symm)
    simp only [t0,t1] at h
    omega
  have min2 : 2 ≤ c := by
    have h := gap t1 t2 (by simp only [t1,t2]; omega)
      (by rw [bef1,aft1]; decide) (by rw [bef2,aft2]; decide)
      (aft1.trans bef2.symm) (bef1.trans aft2.symm)
    simp only [t1,t2] at h
    omega
  have min3 : 2 ≤ d := by
    have h := gap t2 t3 (by simp only [t2,t3]; omega)
      (by rw [bef2,aft2]; decide) (by rw [bef3,aft3]; decide)
      (aft2.trans bef3.symm) (bef2.trans aft3.symm)
    simp only [t2,t3] at h
    omega
  have min4 : 2 ≤ e := by
    have h := gap t3 t4 (by simp only [t3,t4]; omega)
      (by rw [bef3,aft3]; decide) (by rw [bef4,aft4]; decide)
      (aft3.trans bef4.symm) (bef3.trans aft4.symm)
    simp only [t3,t4] at h
    omega
  classical
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  by_cases t : triangle
  · exact ban1 s q inj rel a b c d e f sum min1 min2 min3 min4 shape t
  by_cases w : fork
  · exact ban2 s q inj rel a b c d e f sum min1 min2 min3 min4 shape ⟨t,w⟩
  · exact ban3 s q inj rel a b c d e f sum min1 min2 min3 min4 shape ⟨t,w⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.main

/- Project the normalized path onto the two six-cubes. The induced
   adjacency equivalence includes all cross-layer contacts. Crossing
   edges are separated by at least two interior edges because the
   shorter alternatives force a repeated vertex or a chord. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  triangle → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ fork → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  ¬triangle ∧ ¬fork → False

theorem splitAdj (x y : Fin 7 → Bool) :
    (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ↔
    (x 0 = y 0 ∧ ∃ i : Fin 6, x i.succ ≠ y i.succ ∧
      ∀ j : Fin 6, j ≠ i → x j.succ = y j.succ) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem runs
    (ch : Bool → List Bool → Nat)
    (z : ∀ s, ch s [] = 0)
    (step : ∀ s t xs, ch s (t :: xs) = (if s = t then 0 else 1) + ch t xs)
    (p : Fin 52 → Fin 7 → Bool) (h0 : p 0 0 = false)
    (count : (List.ofFn (fun i : Fin 51 => (p i.castSucc, p i.succ))).countP
      (fun t => t.1 0 != t.2 0) = 6) :
    ∃ a b c d e f g : Nat, List.ofFn (fun i => p i 0) = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false := by
  have cnt (k : Nat) (w : Fin (k+1) → Fin 7 → Bool) :
      ch (w 0 0) (List.ofFn fun i : Fin k => w i.succ 0) =
        (List.ofFn (fun i : Fin k => (w i.castSucc, w i.succ))).countP
          (fun t => t.1 0 != t.2 0) := by
    induction k with
    | zero => simpa using z (w 0 0)
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, step, List.countP_cons]
      change (if w 0 0 = w (Fin.succ 0) 0 then 0 else 1) +
          ch (w (Fin.succ 0) 0) (List.ofFn fun i : Fin k => w i.succ.succ 0) = _
      rw [ih (fun i => w i.succ)]
      simp [Nat.add_comm] <;> rfl
  have constant (s : Bool) (xs : List Bool) (h : ch s xs = 0) :
      xs = List.replicate xs.length s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s = x
      · subst x
        rw [List.length_cons, List.replicate_succ, ← ih s (by simpa using h)]
      · rw [if_neg he] at h
        omega
  have peel (s : Bool) (xs : List Bool) (d : Nat) (h : ch s xs = d+1) :
      ∃ a ys, xs = List.replicate a s ++ (!s)::ys ∧ ch (!s) ys = d := by
    induction xs generalizing s with
    | nil => simp [z] at h
    | cons x xs ih =>
      rw [step] at h
      by_cases he : s=x
      · subst x
        obtain ⟨a,ys,eq,rest⟩ := ih s (by simpa using h)
        exact ⟨a+1,ys,by simp [List.replicate_succ,eq],rest⟩
      · rw [if_neg he] at h
        have e : x = !s := by cases s <;> cases x <;> simp_all
        subst x
        exact ⟨0,xs,rfl,by omega⟩
  have h := (cnt 51 p).trans count
  rw [h0] at h
  obtain ⟨a,l1,e1,h1⟩ := peel false _ 5 h
  obtain ⟨b,l2,e2,h2⟩ := peel true _ 4 h1
  obtain ⟨c,l3,e3,h3⟩ := peel false _ 3 h2
  obtain ⟨d,l4,e4,h4⟩ := peel true _ 2 h3
  obtain ⟨e,l5,e5,h5⟩ := peel false _ 1 h4
  obtain ⟨f,l6,e6,h6⟩ := peel true _ 0 h5
  have last := constant false _ h6
  refine ⟨a,b,c,d,e,f,l6.length,?_⟩
  rw [List.ofFn_succ,h0,e1,e2,e3,e4,e5,e6]
  simp only [List.replicate_succ,List.cons_append,List.append_assoc,Bool.not_true,Bool.not_false]
  rw [← last]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ban1 ban2 ban3 ⟨p,good,start,_,count⟩
  let ch := fun (s : Bool) (xs : List Bool) =>
    xs.foldr (fun (t : Bool) (recf : Bool → Nat) (b : Bool) =>
      (if b = t then 0 else 1) + recf t) (fun _ => 0) s
  obtain ⟨a,b,c,d,e,f,g,shape⟩ := runs ch (fun _ => rfl) (fun _ _ _ => rfl) p (start 0) count
  have total := congrArg List.length shape
  simp only [List.length_ofFn,List.length_replicate,List.length_append] at total
  have sum : a+b+c+d+e+f+g = 45 := by omega
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let s := fun i => p i 0
  let q := fun (i : Fin 52) (j : Fin 6) => p i j.succ
  have rel (i j : Fin 52) : ((s i = s j ∧ edge (q i) (q j)) ∨
      (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (splitAdj _ _).symm.trans (good.2 i j)
  have inj (i j : Fin 52) (same : s i = s j) (e : q i = q j) : i=j := by
    apply good.1
    funext a
    refine Fin.cases same (fun k => ?_) a
    exact congrFun e k
  have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
      (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
      (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
    have t : (List.ofFn s)[i.val]? = some (s i) := by
      rw [List.getElem?_ofFn,dif_pos i.isLt]
    rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
        List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
    exact (Option.some.inj t).symm
  have gap (i j : Fin 51) (lt : i.val < j.val)
      (l : s i.castSucc ≠ s i.succ) (r : s j.castSucc ≠ s j.succ)
      (same : s i.succ = s j.castSucc) (outside : s i.castSucc = s j.succ) :
      i.val+3 ≤ j.val := by
    have le : q i.castSucc = q i.succ :=
      (((rel _ _).mpr (.inl (show i.castSucc.val+1=i.succ.val from rfl))).resolve_left
        (fun h => l h.1)).2
    have re : q j.castSucc = q j.succ :=
      (((rel _ _).mpr (.inl (show j.castSucc.val+1=j.succ.val from rfl))).resolve_left
        (fun h => r h.1)).2
    by_cases first : i.val+1=j.val
    · have mid : i.succ = j.castSucc := Fin.ext first
      have e := inj _ _ outside (le.trans ((congrArg q mid).trans re))
      have h : i.val=j.val+1 := congrArg Fin.val e
      omega
    by_cases second : i.val+2=j.val
    · have inside := (rel i.succ j.castSucc).mpr (.inl second)
      have adj := (inside.resolve_right (fun h => h.1 same)).2
      rw [←le,re] at adj
      have h := (rel _ _).mp (.inl ⟨outside,adj⟩)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    omega
  have side0 := block false (0) a
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) (List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t3 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+d,by omega⟩
  have side4 := block false ((a+1)+(b+1)+(c+1)+(d+1)) e
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t4 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+(d+1)+e,by omega⟩
  have side5 := block true ((a+1)+(b+1)+(c+1)+(d+1)+(e+1)) f
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false) (List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t5 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+(d+1)+(e+1)+f,by omega⟩
  have side6 := block false ((a+1)+(b+1)+(c+1)+(d+1)+(e+1)+(f+1)) g
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) ([]) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  have bef0 := side0 t0.castSucc (by simp only [Fin.val_castSucc,t0]; omega)
  have aft0 := side1 t0.succ (by simp only [Fin.val_succ,t0]; omega)
  have bef1 := side1 t1.castSucc (by simp only [Fin.val_castSucc,t1]; omega)
  have aft1 := side2 t1.succ (by simp only [Fin.val_succ,t1]; omega)
  have bef2 := side2 t2.castSucc (by simp only [Fin.val_castSucc,t2]; omega)
  have aft2 := side3 t2.succ (by simp only [Fin.val_succ,t2]; omega)
  have bef3 := side3 t3.castSucc (by simp only [Fin.val_castSucc,t3]; omega)
  have aft3 := side4 t3.succ (by simp only [Fin.val_succ,t3]; omega)
  have bef4 := side4 t4.castSucc (by simp only [Fin.val_castSucc,t4]; omega)
  have aft4 := side5 t4.succ (by simp only [Fin.val_succ,t4]; omega)
  have bef5 := side5 t5.castSucc (by simp only [Fin.val_castSucc,t5]; omega)
  have aft5 := side6 t5.succ (by simp only [Fin.val_succ,t5]; omega)
  have min1 : 2 ≤ b := by
    have h := gap t0 t1 (by simp only [t0,t1]; omega)
      (by rw [bef0,aft0]; decide) (by rw [bef1,aft1]; decide)
      (aft0.trans bef1.symm) (bef0.trans aft1.symm)
    simp only [t0,t1] at h
    omega
  have min2 : 2 ≤ c := by
    have h := gap t1 t2 (by simp only [t1,t2]; omega)
      (by rw [bef1,aft1]; decide) (by rw [bef2,aft2]; decide)
      (aft1.trans bef2.symm) (bef1.trans aft2.symm)
    simp only [t1,t2] at h
    omega
  have min3 : 2 ≤ d := by
    have h := gap t2 t3 (by simp only [t2,t3]; omega)
      (by rw [bef2,aft2]; decide) (by rw [bef3,aft3]; decide)
      (aft2.trans bef3.symm) (bef2.trans aft3.symm)
    simp only [t2,t3] at h
    omega
  have min4 : 2 ≤ e := by
    have h := gap t3 t4 (by simp only [t3,t4]; omega)
      (by rw [bef3,aft3]; decide) (by rw [bef4,aft4]; decide)
      (aft3.trans bef4.symm) (bef3.trans aft4.symm)
    simp only [t3,t4] at h
    omega
  have min5 : 2 ≤ f := by
    have h := gap t4 t5 (by simp only [t4,t5]; omega)
      (by rw [bef4,aft4]; decide) (by rw [bef5,aft5]; decide)
      (aft4.trans bef5.symm) (bef4.trans aft5.symm)
    simp only [t4,t5] at h
    omega
  classical
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  let fork := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ v ≠ w
  by_cases t : triangle
  · exact ban1 s q inj rel a b c d e f g sum min1 min2 min3 min4 min5 shape t
  by_cases w : fork
  · exact ban2 s q inj rel a b c d e f g sum min1 min2 min3 min4 min5 shape ⟨t,w⟩
  · exact ban3 s q inj rel a b c d e f g sum min1 min2 min3 min4 min5 shape ⟨t,w⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.main

/- Fix the positions of both excess flips by a coordinate permutation.
   In the repeated case every endpoint bit changes. In the distinct
   case precisely the two coordinates with eight flips return to zero. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
    (∀ a, p (Fin.last 51) a = true)

def H2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
    (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true)

theorem flipParity {n : Nat} (p : Fin (n+1) → Fin 7 → Bool) (a : Fin 7) :
    ((List.ofFn fun i : Fin n => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)) % 2 =
      if p 0 a = p (Fin.last n) a then 0 else 1 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    have step (x y z : Bool) (m : Nat) (h : m % 2 = if y = z then 0 else 1) :
        (m + if (x != y) then 1 else 0) % 2 = if x = z then 0 else 1 := by
      cases x <;> cases y <;> cases z <;> simp at h ⊢ <;> omega
    rw [List.ofFn_succ, List.countP_cons]
    exact step (p 0 a) (p (Fin.succ 0) a) (p (Fin.last (n+1)) a) _ (ih (fun i => p i.succ))

theorem transposition (a b : Fin 7) : ∃ s : Fin 7 → Fin 7,
    s a = b ∧ (∀ i, s (s i) = i) ∧ ∀ i, i ≠ a → i ≠ b → s i = i := by
  let s := fun i => if i = a then b else if i = b then a else i
  refine ⟨s, by simp [s], ?_, fun i x y => by simp [s,x,y]⟩
  intro i
  by_cases e : i = a
  · subst i
    by_cases h : b = a <;> simp [s,h]
  by_cases h : i = b
  · subst i
    simp [s,e]
  simp [s,e,h]

theorem placeExcess (a b : Fin 7) :
    ∃ s t : Fin 7 → Fin 7, (∀ i, t (s i) = i) ∧ (∀ i, s (t i) = i) ∧
      s 1 = a ∧ s (if a = b then 1 else 2) = b := by
  obtain ⟨u,h1,hu,_⟩ := transposition 1 a
  by_cases e : a = b
  · exact ⟨u,u,hu,hu,h1,by rw [if_pos e,h1,e]⟩
  obtain ⟨v,h2,hv,fixed⟩ := transposition 2 (u b)
  have h : (1 : Fin 7) ≠ u b := by
    intro h
    exact e (by rw [← h1,h,hu])
  refine ⟨fun i => u (v i),fun i => v (u i),?_,?_,?_,?_⟩
  · intro i; exact (congrArg v (hu (v i))).trans (hv i)
  · intro i; exact (congrArg u (hv (u i))).trans (hu i)
  · exact (congrArg u (fixed 1 (by decide) h)).trans h1
  · rw [if_neg e]
    exact (congrArg u h2).trans (hu b)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3 := by
  rintro repeatCase distinctCase ⟨p,⟨inj,adj⟩,start,_,_,a,b,prof⟩
  obtain ⟨s,t,ts,st,s1,s2⟩ := placeExcess a b
  let q := fun (i : Fin 52) (x : Fin 7) => p i (s x)
  have start' (x) : q 0 x = false := start _
  have good : Function.Injective q ∧
      ∀ i j, (∃ a, q i a ≠ q j a ∧ ∀ b, b ≠ a → q i b = q j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    constructor
    · intro i j h
      apply inj
      funext x
      simpa only [q,st] using congrFun h (t x)
    intro i j
    rw [← adj]
    constructor
    · rintro ⟨x,h,g⟩
      refine ⟨s x,h,fun y hy => ?_⟩
      have ne : t y ≠ x := fun e => hy ((st y).symm.trans (congrArg s e))
      simpa only [q,st] using g _ ne
    · rintro ⟨x,h,g⟩
      refine ⟨t x,?_,fun y hy => g (s y) ?_⟩
      · simpa only [q,st] using h
      exact fun e => hy ((ts y).symm.trans (congrArg t e))
  let c := fun x : Fin 7 => (List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)).countP
      (fun u => u.1 x != u.2 x)
  have counts (x) : c x = 7 + (if x = 1 then 1 else 0) +
      (if x = (if a = b then 1 else 2) then 1 else 0) := by
    let f := fun u : (Fin 7 → Bool) × (Fin 7 → Bool) =>
      ((fun y => u.1 (s y)), (fun y => u.2 (s y)))
    let r := List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)
    have hl : (List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)) = r.map f := by
      rw [show r = _ from rfl, List.map_ofFn]; rfl
    have eq (i j : Fin 7) : s i = s j ↔ i = j :=
      ⟨fun e => (ts i).symm.trans ((congrArg t e).trans (ts j)), congrArg s⟩
    have ea : s x = a ↔ x = 1 := by rw [← s1]; exact eq _ _
    have eb : s x = b ↔ x = (if a = b then 1 else 2) :=
      (show s x = b ↔ s x = s (if a = b then 1 else 2) by rw [s2]).trans (eq _ _)
    unfold c
    rw [hl,List.countP_map]
    have hc := prof (s x)
    simp only [ea,eb] at hc
    exact hc
  have parity (x : Fin 7) : c x % 2 = if false = q (Fin.last 51) x then 0 else 1 := by
    have h := flipParity (n := 51) q x
    rw [start'] at h
    exact h
  by_cases e : a = b
  · have shape (x) : c x = if x = 1 then 9 else 7 := by
      rw [counts,if_pos e]
      by_cases h : x = 1 <;> simp [h]
    refine repeatCase ⟨q,good,start',shape,?_⟩
    intro x
    have h := parity x
    rw [shape] at h
    revert h
    generalize q (Fin.last 51) x = z
    by_cases hx : x = 1 <;> cases z <;> simp [hx]
  · have shape (x) : c x = if x = 1 ∨ x = 2 then 8 else 7 := by
      rw [counts,if_neg e]
      by_cases h : x = 1
      · subst x; decide
      by_cases k : x = 2 <;> simp [h,k]
    refine distinctCase ⟨q,good,start',shape,?_⟩
    intro x
    have h := parity x
    rw [shape] at h
    revert h
    generalize q (Fin.last 51) x = z
    by_cases hx : x = 1 ∨ x = 2 <;> cases z <;> simp [hx]

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1
#oma_guard reduction OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.main OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1.main
/- The induced walk realization is from @edjez's public reduction.
   The endpoint bound follows the merged Q6 pairing proof. -/
namespace SixWordBridge
open SimpleGraph Finset symmDiff SnakeInBox

private theorem cube_adj {d : ℕ} (x y : Finset (Fin d)) :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private theorem realize_walk {V : Type*} {G : SimpleGraph V} (n : ℕ) (v : ℕ → V)
    (steps : ∀ i < n, G.Adj (v i) (v (i+1))) :
    ∃ p : G.Walk (v 0) (v n), p.length = n ∧ ∀ i ≤ n, p.getVert i = v i := by
  induction n generalizing v with
  | zero => exact ⟨.nil,rfl,by intro i hi; simp_all⟩
  | succ n ih =>
    obtain ⟨p,len,verts⟩ := ih (fun i => v (i+1)) (fun i hi => steps (i+1) (by omega))
    refine ⟨.cons (steps 0 (by omega)) p,by simp [len],?_⟩
    rintro (_|i) hi
    · rfl
    · exact verts i (by omega)

private theorem realize_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {v : ℕ → V}
    (t : (∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) ∧
      (∀ i ≤ n, ∀ j ≤ n, G.Adj (v i) (v j) ↔ i+1=j ∨ j+1=i)) : ∃ p : G.Walk (v 0) (v n), p.IsPath ∧ p.toSubgraph.IsInduced ∧
      p.length = n ∧ ∀ x ∈ p.support, ∃ i ≤ n, v i = x := by
  obtain ⟨p,len,verts⟩ := realize_walk n v (fun i hi => (t.2 i (by omega) (i+1) (by omega)).mpr (.inl rfl))
  have cover (x : V) (mem : x ∈ p.support) : ∃ i ≤ n, v i = x := by
    obtain ⟨i,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp mem
    rw [len] at bound
    exact ⟨i,bound,(verts i bound).symm.trans e⟩
  refine ⟨p,(Walk.IsPath.getVert_injOn_iff p).mp ?_,?_,len,cover⟩
  · intro i hi j hj eqn
    change i ≤ p.length at hi
    change j ≤ p.length at hj
    rw [len] at hi hj
    exact t.1 i hi j hj (by simpa only [verts i hi,verts j hj] using eqn)
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := cover x (p.mem_verts_toSubgraph.mp hx)
    obtain ⟨j,hj,rfl⟩ := cover y (p.mem_verts_toSubgraph.mp hy)
    rcases (t.2 i hi j hj).mp edge with rfl|rfl
    · simpa only [verts i hi,verts (i+1) hj] using p.toSubgraph_adj_getVert (show i < p.length by omega)
    · simpa only [verts j hj,verts (j+1) hi] using (p.toSubgraph_adj_getVert (show j < p.length by omega)).symm


private theorem arm_bound {s t : Finset (Fin 6)} (p : (Hypercube 6).Walk s t)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) :
    p.length ≤ LongestSnakeInTheBox 6 := by
  apply le_csSup (s := {k | ∃ S, IsSnakeInGraphOfLength (Hypercube 6) S k})
  · refine ⟨Fintype.card (Finset (Fin 6)),?_⟩
    rintro k ⟨S,_,a,b,q,hq,_,rfl⟩
    exact hq.length_lt.le
  · exact ⟨p.toSubgraph,hi,s,t,p,hp,rfl,rfl⟩

private theorem cube_bits (x y : Finset (Fin 6)) :
    (∃ i, decide (i ∈ x) ≠ decide (i ∈ y) ∧ ∀ j, j ≠ i → decide (j ∈ x) = decide (j ∈ y)) ↔
        (Hypercube 6).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  simp only [decide_eq_decide, Finset.mem_symmDiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hd,hs⟩ j
    by_cases e : j = i
    · subst j; simp only [ne_eq, decide_eq_decide] at hd; tauto
    · specialize hs j e; tauto
  · intro h
    constructor
    · specialize h i; simp only [ne_eq, decide_eq_decide]; tauto
    · intro j e
      specialize h j; tauto

theorem from_graph (cap : OMA.R_SnakeInBox_snake_small_dimensions_R1.H1) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1
  intro edge ord n w h
  let pack := fun x : Fin 6 → Bool => Finset.univ.filter (fun i => x i = true)
  have bits (x : Fin 6 → Bool) (i : Fin 6) : decide (i ∈ pack x) = x i := by
    cases hx : x i <;> simp [pack,hx]
  have inj : Function.Injective pack := by
    intro x y e
    funext i
    exact (bits x i).symm.trans ((congrArg (fun v : Finset (Fin 6) => decide (i ∈ v)) e).trans (bits y i))
  have adj (x y : Fin 6 → Bool) : (Hypercube 6).Adj (pack x) (pack y) ↔ edge x y := by
    rw [← cube_bits]
    simp only [bits,edge]
  let v := fun i : Nat => if hi : i < n+1 then pack (w ⟨i,hi⟩) else ∅
  have hit (i : Nat) (hi : i ≤ n) : v i = pack (w ⟨i,by omega⟩) := by
    simp only [v,dif_pos (show i < n+1 by omega)]
  have distinct (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j ≤ n) (e : v i = v j) : i = j := by
    rw [hit i hi,hit j hj] at e
    exact congrArg Fin.val (h.1 (inj e))
  have steps (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j ≤ n) :
      (Hypercube 6).Adj (v i) (v j) ↔ i+1=j ∨ j+1=i := by
    rw [hit i hi,hit j hj,adj]
    exact h.2 ⟨i,by omega⟩ ⟨j,by omega⟩
  obtain ⟨p,hp,hi,len,_⟩ := realize_trace (G := Hypercube 6) (n := n) (v := v) ⟨distinct,steps⟩
  calc
    n = p.length := len.symm
    _ ≤ LongestSnakeInTheBox 6 := arm_bound p hp hi
    _ ≤ 26 := cap

end SixWordBridge
#print axioms SixWordBridge.from_graph
