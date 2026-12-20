import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1
import Mathlib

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
