import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1
import Mathlib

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
