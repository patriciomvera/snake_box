import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/- Normalize the long component and carry the second component through
   the same isometry. The first three axes are distinct by injectivity
   and inducedness. At the fourth step only the first axis can repeat.
   With bit zero least significant the two prefixes end at 6 and 15. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧
      (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
        ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 0 else i.val))) ∧
      ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 27 → 25 ≤ u ∧ u ≤ 27 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧
      (∀ i j : Fin (u+1), i.val + 1 = j.val → i.val ≤ 3 →
        ∀ k : Fin 6, (x i k ≠ x j k ↔ k.val = (if i.val = 3 then 3 else i.val))) ∧
      ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1.H4 := by
  intro reuse fresh
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  rintro b c total range ⟨m,r,_,hm,hr,sep⟩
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
  let n₄ : Fin (b+1) := ⟨4, by omega⟩
  obtain ⟨l,dl,el⟩ := (hm.2 n₃ n₄).mpr (.inl rfl)
  have kl : k ≠ l := by
    intro e
    subst l
    have clash : m n₂ = m n₄ := by
      funext t
      by_cases h : t = k
      · subst t; exact back _ _ _ dk dl
      exact (ek t h).trans (el t h)
    have v : (2 : Nat) = 4 := congrArg Fin.val (hm.1 clash)
    omega
  have jl : j ≠ l := by
    intro e
    subst l
    have chord : edge (m n₁) (m n₄) := by
      refine ⟨k, ?_, ?_⟩
      · rw [ej k jk.symm, ← el k jk.symm]
        exact dk
      intro t h
      by_cases tj : t = j
      · subst t
        rw [← ek j jk] at dl
        exact back _ _ _ dj dl
      exact (ej t tj).trans ((ek t h).trans (el t tj))
    have impossible : (1 : Nat)+1 = 4 ∨ 4+1 = 1 := (hm.2 n₁ n₄).mp chord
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
  let rawp := fun t => f (g (h t))
  let rawinv := fun t => h (g (f t))
  have rawpi (t) : rawp (rawinv t) = t := by simp only [rawp,rawinv,f,g,h,invol]
  have rawip (t) : rawinv (rawp t) = t := by simp only [rawp,rawinv,f,g,h,invol]
  have rawpinj : Function.Injective rawp :=
    fun x y e => (rawip x).symm.trans ((congrArg rawinv e).trans (rawip y))
  have rawp0 : rawp 0 = i := by
    have h0 : h 0 = 0 := by simp [h,sw,k0.symm]
    dsimp [rawp]
    rw [h0,g0,f0]
  have rawp1 : rawp 1 = j := by
    have h1 : h 1 = 1 := by simp [h,sw,k1.symm]
    dsimp [rawp]
    rw [h1,g1]
    exact invol _ _ _
  have rawp2 : rawp 2 = k := by
    have h2 : h 2 = g (f k) := by simp [h,sw]
    dsimp [rawp]
    rw [h2]
    simp only [f,g,invol]
  let w := rawinv l
  have pw : rawp w = l := rawpi _
  have w1 : w ≠ 1 := fun e => jl (rawp1.symm.trans ((congrArg rawp e.symm).trans pw))
  have w2 : w ≠ 2 := fun e => kl (rawp2.symm.trans ((congrArg rawp e.symm).trans pw))
  let rot : Fin 6 → Fin 6 := if w = 0 then id else sw 3 w
  have twice (t) : rot (rot t) = t := by
    by_cases e : w = 0
    · simp [rot,e]
    · simp only [rot, if_neg e, invol]
  let p := fun t => rawp (rot t)
  let inv := fun t => rot (rawinv t)
  have pi (t) : p (inv t) = t := by simp only [p,inv,twice,rawpi]
  have ip (t) : inv (p t) = t := by simp only [p,inv,rawip,twice]
  have pinj : Function.Injective p :=
    fun x y e => (ip x).symm.trans ((congrArg inv e).trans (ip y))
  have p0 : p 0 = i := by
    have r0 : rot 0 = 0 := by
      by_cases e : w = 0
      · simp [rot,e]
      · simp [rot,e,sw,Ne.symm e]
    exact (congrArg rawp r0).trans rawp0
  have p1 : p 1 = j := by
    have r1 : rot 1 = 1 := by
      by_cases e : w = 0 <;> simp [rot,e,sw,Ne.symm w1]
    exact (congrArg rawp r1).trans rawp1
  have p2 : p 2 = k := by
    have r2 : rot 2 = 2 := by
      by_cases e : w = 0 <;> simp [rot,e,sw,Ne.symm w2]
    exact (congrArg rawp r2).trans rawp2
  let fourth : Fin 6 := if w = 0 then 0 else 3
  have p4 : p fourth = l := by
    have r4 : rot fourth = w := by
      by_cases e : w = 0 <;> simp [rot,fourth,e,sw]
    exact (congrArg rawp r4).trans pw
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
  have norm : ∀ u v : Fin (b+1), u.val + 1 = v.val → u.val ≤ 3 →
      ∀ t : Fin 6, (move (m u) t ≠ move (m v) t ↔
        t.val = (if u.val = 3 then fourth.val else u.val)) := by
      intro u v step small t
      have hit (w z) (pos : Fin 6) (diff : m u pos ≠ m v pos)
          (rest : ∀ d, d ≠ pos → m u d = m v d) (e : p w = pos)
          (ew : w.val = z) :
          move (m u) t ≠ move (m v) t ↔ t.val = z := by
        rw [ne_eq,same]
        constructor
        · intro ne
          have h : p t = pos := by
            apply Classical.byContradiction
            intro hn
            exact ne (rest _ hn)
          exact (congrArg Fin.val (pinj (h.trans e.symm))).trans ew
        · intro eq
          have h : t = w := Fin.ext (eq.trans ew.symm)
          rwa [h,e]
      rcases (show u = n₀ ∧ v = n₁ ∨ u = n₁ ∧ v = n₂ ∨ u = n₂ ∧ v = n₃ ∨ u = n₃ ∧ v = n₄ by
        simp only [Fin.ext_iff,n₀,n₁,n₂,n₃,n₄]; omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hit 0 0 i di ei p0 rfl
      · exact hit 1 1 j dj ej p1 rfl
      · exact hit 2 2 k dk ek p2 rfl
      · exact hit fourth fourth.val l dl el p4 rfl
  have init (t : Fin 6) : move (m 0) t = false := by simp [move]
  have apart (u v) : move (m u) ≠ move (r v) ∧ ¬ edge (move (m u)) (move (r v)) :=
    ⟨fun e => (sep u v).1 ((point _ _).mp e),
      fun e => (sep u v).2 ((edgeIff _ _).mp e)⟩
  by_cases sameAxis : w = 0
  · have e : fourth = 0 := by simp [fourth,sameAxis]
    rw [e] at norm
    exact reuse b c total range ⟨_,_,init,norm,order _ _ hm,order _ _ hr,apart⟩
  · have e : fourth = 3 := by simp [fourth,sameAxis]
    rw [e] at norm
    exact fresh b c total range ⟨_,_,init,norm,order _ _ hm,order _ _ hr,apart⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H4_R1_H4_R1
