import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1
import Mathlib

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
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ban1 ban2 ban3 forest ⟨p,good,start,_,count⟩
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
  -- Restrict to two disjoint runs in one layer. The gap in indices
  -- makes every cross-run pair of vertices nonadjacent.
  let atRun := fun (off n : Nat) (h : off+n ≤ 51) (i : Fin (n+1)) =>
    (⟨off+i.val,by omega⟩ : Fin 52)
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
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
  have bound (off n off' m : Nat) (h : off+n ≤ 51) (h' : off'+m ≤ 51)
      (sep : off+n+1 < off') (u : Bool)
      (left : ∀ i : Fin 52, off ≤ i.val ∧ i.val ≤ off+n → s i = u)
      (right : ∀ i : Fin 52, off' ≤ i.val ∧ i.val ≤ off'+m → s i = u) :
      n + m ≤ 26 := by
    refine forest n m _ _ (inside off n h u left) (inside off' m h' u right) ?_
    intro i j
    have same : s (atRun off n h i) = s (atRun off' m h' j) :=
      (left _ (by dsimp [atRun]; omega)).trans (right _ (by dsimp [atRun]; omega)).symm
    constructor
    · intro eq
      have e := congrArg Fin.val (inj _ _ same eq)
      dsimp [atRun] at e
      omega
    · intro adj
      have e := (rel _ _).mp (Or.inl ⟨same,adj⟩)
      dsimp [atRun] at e
      omega
  have ac := bound 0 a ((a+1)+(b+1)) c (by omega) (by omega) (by omega)
    false side0 side2
  have bd := bound (a+1) b ((a+1)+(b+1)+(c+1)) d (by omega) (by omega) (by omega)
    true side1 side3
  rcases (show max (a+c) (b+d) = 24 ∨ max (a+c) (b+d) = 25 ∨
      max (a+c) (b+d) = 26 by omega) with h|h|h
  · exact ban1 s q inj rel a b c d sum min1 min2 shape h
  · exact ban2 s q inj rel a b c d sum min1 min2 shape h
  · exact ban3 s q inj rel a b c d sum min1 min2 shape h

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1
