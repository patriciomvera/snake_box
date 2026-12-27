import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/- Reverse the three runs together so the shorter outside run comes
   first. Translate and permute the six-cube to fix the first four
   vertices of the middle run. Three consecutive flips are distinct
   because a repetition makes a repeated vertex or a chord. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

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
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 0 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 13 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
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
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro mid singleton balanced evenCase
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
  let sw := fun (x y t : Fin 6) => if t = x then y else if t = y then x else t
  have invol (x y t) : sw x y (sw x y t) = t := by
    by_cases h : t = x
    · subst t
      by_cases e : y = x <;> simp [sw,e]
    by_cases e : t = y
    · subst t
      simp [sw,h]
    simp [sw,h,e]
  have swInj (x y) : Function.Injective (sw x y) := by
    intro t u h
    exact (invol x y t).symm.trans ((congrArg (sw x y) h).trans (invol x y u))
  have orient (a b c : Nat) (total : a+b+c = 49) (range : 23 ≤ b ∧ b ≤ 24) (short : a ≤ c)
      (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
      (r : Fin (c+1) → Fin 6 → Bool)
      (hl : ord a l) (hm : ord b m) (hr : ord c r)
      (lm : ∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0)
      (mr : ∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0)
      (sep : ∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) : False := by
    let n₀ : Fin (b+1) := ⟨0, by omega⟩
    let n₁ : Fin (b+1) := ⟨1, by omega⟩
    let n₂ : Fin (b+1) := ⟨2, by omega⟩
    let n₃ : Fin (b+1) := ⟨3, by omega⟩
    obtain ⟨i,di,ei⟩ := (hm.2 n₀ n₁).mpr (.inl rfl)
    obtain ⟨j,dj,ej⟩ := (hm.2 n₁ n₂).mpr (.inl rfl)
    obtain ⟨k,dk,ek⟩ := (hm.2 n₂ n₃).mpr (.inl rfl)
    have back (x y z : Bool) (u : x ≠ y) (v : y ≠ z) : x = z := by
      cases x <;> cases y <;> cases z <;> first | rfl | contradiction
    have ij : i ≠ j := by
      intro e
      subst j
      have clash : m n₀ = m n₂ := by
        funext t
        by_cases h : t = i
        · subst t; exact back _ _ _ di dj
        exact (ei t h).trans (ej t h)
      have v : (0 : Nat) = 2 := congrArg Fin.val (hm.1 clash)
      omega
    have jk : j ≠ k := by
      intro e
      subst k
      have clash : m n₁ = m n₃ := by
        funext t
        by_cases h : t = j
        · subst t; exact back _ _ _ dj dk
        exact (ej t h).trans (ek t h)
      have v : (1 : Nat) = 3 := congrArg Fin.val (hm.1 clash)
      omega
    have ik : i ≠ k := by
      intro e
      subst k
      have chord : edge (m n₀) (m n₃) := by
        refine ⟨j, ?_, ?_⟩
        · rw [ei j ij.symm, ← ek j ij.symm]
          exact dj
        intro t h
        by_cases ti : t = i
        · subst t
          rw [← ej i ij] at dk
          exact back _ _ _ di dk
        exact (ei t ti).trans ((ej t h).trans (ek t ti))
      have impossible : (0 : Nat)+1 = 3 ∨ 3+1 = 0 := (hm.2 n₀ n₃).mp chord
      omega
    let f := sw 0 i
    let g := sw 1 (f j)
    let h := sw 2 (g (f k))
    have f0 : f 0 = i := by simp [f,sw]
    have j0 : f j ≠ 0 := by
      intro e
      exact ij ((f0.symm.trans (congrArg f e.symm)).trans (invol _ _ _))
    have g0 : g 0 = 0 := by simp [g,sw,Ne.symm j0]
    have g1 : g 1 = f j := by simp [g,sw]
    have k0 : g (f k) ≠ 0 := by
      intro e
      have t : f k = 0 := swInj _ _ (e.trans g0.symm)
      exact ik ((f0.symm.trans (congrArg f t.symm)).trans (invol _ _ _))
    have k1 : g (f k) ≠ 1 := by
      intro e
      exact jk (swInj _ _ ((g1.symm.trans (congrArg g e.symm)).trans (invol _ _ _)))
    let p := fun t => f (g (h t))
    let inv := fun t => h (g (f t))
    have pi (t) : p (inv t) = t := by simp only [p,inv,f,g,h,invol]
    have ip (t) : inv (p t) = t := by simp only [p,inv,f,g,h,invol]
    have pinj : Function.Injective p :=
      fun x y e => (ip x).symm.trans ((congrArg inv e).trans (ip y))
    have p0 : p 0 = i := by
      have h0 : h 0 = 0 := by simp [h,sw,k0.symm]
      dsimp [p]
      rw [h0,g0,f0]
    have p1 : p 1 = j := by
      have h1 : h 1 = 1 := by simp [h,sw,k1.symm]
      dsimp [p]
      rw [h1,g1]
      exact invol _ _ _
    have p2 : p 2 = k := by
      have h2 : h 2 = g (f k) := by simp [h,sw]
      dsimp [p]
      rw [h2]
      simp only [f,g,invol]
    let move := fun (x : Fin 6 → Bool) (t : Fin 6) => x (p t) != m 0 (p t)
    have same (x y : Fin 6 → Bool) (t) : move x t = move y t ↔ x (p t) = y (p t) := by
      dsimp [move]
      cases x (p t) <;> cases y (p t) <;> cases m 0 (p t) <;> decide
    have point (x y) : move x = move y ↔ x = y := by
      refine ⟨fun e => ?_,congrArg move⟩
      funext t
      have w := (same x y (inv t)).mp (congrFun e (inv t))
      rw [pi] at w
      exact w
    have edgeIff (x y) : edge (move x) (move y) ↔ edge x y := by
      simp only [edge,ne_eq,same]
      constructor
      · rintro ⟨u,diff,rest⟩
        refine ⟨p u,diff, fun t neq => ?_⟩
        have e := rest (inv t) (fun et => neq ((pi t).symm.trans (congrArg p et)))
        rwa [pi] at e
      · rintro ⟨u,diff,rest⟩
        refine ⟨inv u,?_,fun t neq => rest (p t) (fun e => neq (pinj (e.trans (pi u).symm)))⟩
        rwa [pi]
    have order (n : Nat) (v : Fin (n+1) → Fin 6 → Bool) (hv : ord n v) :
        ord n (fun t => move (v t)) :=
      ⟨fun _ _ e => hv.1 ((point _ _).mp e),fun t u => (edgeIff _ _).trans (hv.2 t u)⟩
    have norm : ∃ (L : Fin (a+1) → Fin 6 → Bool) (M : Fin (b+1) → Fin 6 → Bool)
        (R : Fin (c+1) → Fin 6 → Bool),
        (∀ k, M 0 k = false) ∧
        (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
          ∀ k : Fin 6, (M i k ≠ M j k ↔ k.val = i.val)) ∧
        ord a L ∧ ord b M ∧ ord c R ∧
        (∀ i j, L i = M j ↔ i.val = a ∧ j.val = 0) ∧
        (∀ j k, M j = R k ↔ j.val = b ∧ k.val = 0) ∧
        (∀ i k, L i ≠ R k ∧ ¬ edge (L i) (R k)) := by
      refine ⟨_,_,_,?_,?_,order _ _ hl,order _ _ hm,order _ _ hr,?_,?_,?_⟩
      · intro t
        simp [move]
      · intro u v step small t
        have hit (w z) (pos : Fin 6) (diff : m u pos ≠ m v pos)
            (rest : ∀ d, d ≠ pos → m u d = m v d) (e : p w = pos)
            (ew : w.val = z) (ez : u.val = z) :
            move (m u) t ≠ move (m v) t ↔ t.val = u.val := by
          rw [ne_eq,same]
          constructor
          · intro ne
            have h : p t = pos := by
              apply Classical.byContradiction
              intro hn
              exact ne (rest _ hn)
            exact (congrArg Fin.val (pinj (h.trans e.symm))).trans (ew.trans ez.symm)
          · intro eq
            have h : t = w := Fin.ext (eq.trans (ez.trans ew.symm))
            rwa [h,e]
        rcases (show u = n₀ ∧ v = n₁ ∨ u = n₁ ∧ v = n₂ ∨ u = n₂ ∧ v = n₃ by
          simp only [Fin.ext_iff,n₀,n₁,n₂,n₃]; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hit 0 0 i di ei p0 rfl rfl
        · exact hit 1 1 j dj ej p1 rfl rfl
        · exact hit 2 2 k dk ek p2 rfl rfl
      · intro i j
        exact (point _ _).trans (lm i j)
      · intro j k
        exact (point _ _).trans (mr j k)
      · intro i k
        exact ⟨fun e => (sep i k).1 ((point _ _).mp e),
          fun e => (sep i k).2 ((edgeIff _ _).mp e)⟩
    by_cases h : b = 24
    · exact evenCase a b c total h short norm
    have odd : b = 23 := by omega
    by_cases e : a = 0
    · exact singleton a b c total odd e norm
    by_cases e' : a = 13
    · exact balanced a b c total odd e' norm
    refine forbid c a r l hr hl ?_ (by omega) (by omega)
    intro k i
    refine ⟨fun e => (sep i k).1 e.symm, ?_⟩
    rintro ⟨j,ne,same⟩
    exact (sep i k).2 ⟨j,Ne.symm ne,fun t ht => (same t ht).symm⟩
  have backwards (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) (hx : ord n x) :
      ord n (fun i => x i.rev) := by
    refine ⟨fun _ _ h => Fin.rev_inj.mp (hx.1 h), ?_⟩
    intro i j
    exact (hx.2 i.rev j.rev).trans (by simp only [Fin.val_rev]; omega)
  intro a b c total range
  rintro ⟨l,m,r,hl,hm,hr,lm,mr,sep⟩
  by_cases h : a ≤ c
  · exact orient a b c total range h l m r hl hm hr lm mr sep
  refine orient c b a (by omega) range (by omega)
    (fun i => r i.rev) (fun i => m i.rev) (fun i => l i.rev)
    (backwards _ _ hr) (backwards _ _ hm) (backwards _ _ hl) ?_ ?_ ?_
  · intro i j
    exact eq_comm.trans ((mr j.rev i.rev).trans (by simp only [Fin.val_rev]; omega))
  · intro j k
    exact eq_comm.trans ((lm k.rev j.rev).trans (by simp only [Fin.val_rev]; omega))
  · intro i k
    refine ⟨fun e => (sep k.rev i.rev).1 e.symm, ?_⟩
    rintro ⟨j,ne,same⟩
    exact (sep k.rev i.rev).2 ⟨j,Ne.symm ne,fun t ht => (same t ht).symm⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
