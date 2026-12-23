import LocalClosed
import Finish
import Side
import LitM108
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
def host : Nat := 14499974248376049297


def embed (p : Fin 6 ≃ Fin 6) (G : N ≃ W) (r : Bool) (x : Word) :=
  site (G.symm (fun i => x (p i.succ))) (x (p 0) ^^ r)

theorem fullIso (p : Fin 6 ≃ Fin 6) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Iso (embed p G r) := by
  constructor
  · intro i; unfold embed site; split <;> omega
  · intro x y e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x (p 0) = y (p 0) := by cases r <;> simpa using b
    funext k
    obtain ⟨l,rfl⟩ := p.surjective k
    exact Fin.cases t (fun j => congrFun h j) l
  · intro i j
    unfold embed
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,G.symm.injective.eq_iff]
    have eq : (i (p 0) ^^ r) = (j (p 0) ^^ r) ↔ i (p 0) = j (p 0) := by cases r <;> simp
    simp only [Ne,eq]
    constructor
    · rintro (⟨h,a,ne,t⟩|⟨ne,e⟩)
      · refine ⟨p a.succ,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun _ => h
        | succ b => exact fun hb => t b (fun e => hb (congrArg p (congrArg Fin.succ e)))
      · refine ⟨p 0,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun h => False.elim (h rfl)
        | succ b => exact fun _ => congrFun e b
    · rintro ⟨a,ne,t⟩
      obtain ⟨l,rfl⟩ := p.surjective a
      cases l using Fin.cases with
      | zero => exact .inr ⟨ne,funext fun b => t _ (p.injective.ne (Fin.succ_ne_zero b))⟩
      | succ a => exact .inl ⟨t _ (p.injective.ne (Ne.symm (Fin.succ_ne_zero a))),a,ne,
          fun b hb => t _ (fun e => hb (Fin.succ_inj.mp (p.injective e)))⟩

def Cap := ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L
theorem pinTable : ∀ i : Fin 64, host.testBit i.val →
    (deg host i.val = 1 → i.val = 52 ∨ i.val = 56) := by decide +kernel

theorem pinsHeavy (z : X) (hz : ordered 27 z) (f : Word → Nat) (hf : Iso f)
    (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a) :
    ((f (z 0) = 52 ∧ f (z 26) = 56) ∨ (f (z 0) = 56 ∧ f (z 26) = 52)) := by
  let w := f ∘ z
  have hit (i) : host.testBit (w i) := (hm _).mpr ⟨i,rfl⟩
  have cover (a) (ha : host.testBit a) : ∃ i, w i = a := by
    have nd := (List.nodup_finRange 27).map (hf.inj.comp hz.1)
    have sub : (List.finRange 27).map w ⊆ Cert26.bits host := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩
    have eq : ((List.finRange 27).map w).length = (Cert26.bits host).length := by rw [List.length_map]; decide +kernel
    have bd : a < 64 := by
      by_contra! l
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : host < 2^64) (Nat.pow_le_pow_right (by decide) l))
      simp [this] at ha
    have h : a ∈ Cert26.bits host := List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
    by_contra no
    have no' : a ∉ (List.finRange 27).map w := fun e => no (by simpa using e)
    have n : (a :: (List.finRange 27).map w).Nodup := List.nodup_cons.mpr ⟨no',nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 27).map w ⊆ Cert26.bits host by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact h
      · exact sub hh)
    simp only [List.length_cons] at big; omega
  have iff (i : Fin 27) (a : Nat) :
      a ∈ (Cert26.adj (w i)).filter host.testBit ↔ ∃ j, seq 27 i j ∧ w j = a := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨e,t⟩
      obtain ⟨j,rfl⟩ := cover _ t
      exact ⟨j,(hz.2 _ _).mp ((hf.link _ _).mp e),rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr e),hit j⟩
  have n : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
  have one (i j : Fin 27) (e : ∀ k, seq 27 i k ↔ k = j) : w i = 52 ∨ w i = 56 := by
    apply (pinTable ⟨_,hf.bd _⟩ (hit i))
    exact lengths ((n ⟨_,hf.bd _⟩).filter host.testBit) (List.nodup_singleton (w j)) (by
      intro x; exact (iff i x).trans (by simp [e,eq_comm]))
  have a := one 0 1 (by intro k; unfold seq; omega)
  have b := one 26 25 (by intro k; unfold seq; omega)
  have ne : w 0 ≠ w 26 := (hf.inj.comp hz.1).ne (by decide)
  exact show (w 0 = 52 ∧ w 26 = 56) ∨ (w 0 = 56 ∧ w 26 = 52) by omega
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L

def touch (b : Nat) (i : Fin 27) (j : Fin 25) :=
  (i.val = 0 ∧ j.val = b) ∨ (i.val = 26 ∧ j.val = b+1)

def hiMask (m : Nat) := ((2^64-1) ^^^ host) ||| m

theorem sceneFit (b : Nat) (bb : b ≤ 23)
    (z : X)  (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=f (z 0) ∨ i=f (z 26)) :
    Fits (light (f ∘ y)) m (hiMask m) := by
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq]
    unfold touch mark
    omega
  constructor
  · intro i h
    apply decide_eq_true
    rw [pin] at h
    rcases h with h|h
    · exact ⟨⟨b,by omega⟩,((eq 0 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 26 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

end Q6TwoAxis.Pair26
end
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
def H3 : Prop :=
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
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 26 → a ≤ c →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro oddCase evenCase
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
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
  have orient (a b c : Nat) (total : a+b+c = 49) (range : 25 ≤ b ∧ b ≤ 26) (short : a ≤ c)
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
    by_cases h : b = 26
    · exact evenCase a b c total h short norm
    exact oddCase a b c total (by omega) short norm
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

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem positivePrefix (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 26) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 26, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 26 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 25) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 26 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))

  let y : Mid25.X := fun i => x i.castSucc
  have hy : Mid25.ordered 26 y := by
    constructor
    · intro i j h
      exact Fin.ext (congrArg (@Fin.val 27) (hx.1 h))
    · intro i j
      change edge6 (x i.castSucc) (x j.castSucc) ↔ _
      rw [hx.2]
      simp only [seq,Mid25.seq,Fin.val_castSucc]
      omega
  have lo := Mid25.countPositive 26 y rfl hy
  have step (i : Fin 25) : y i.castSucc 0 = y i.succ 0 :=
    (fixed i.val (by omega)).trans (fixed (i.val+1) (by omega)).symm
  simp only [Mid25.count, Mid25.flips,step,ne_eq,not_true_eq_false,and_false,
    if_false,Finset.sum_const_zero] at lo
  omega
theorem rotatePrefix (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ (flips u x) Finset.univ_nonempty
  have b := monotoneZ (fun _ => flips u x a) (flips u x) (fun i => h i (Finset.mem_univ i))
  rw [allFlips u x hu hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  let p := Equiv.swap (0:Fin 6) a
  let y : X := fun i j => x i (p j)
  have hy : ordered u y := by
    constructor
    · intro i j eq
      apply hx.1
      funext k
      obtain ⟨l,rfl⟩ := p.surjective k
      exact congrFun eq l
    · intro i j
      rw [← hx.2]
      constructor
      · rintro ⟨k,d,g⟩
        refine ⟨p k,d,fun b ne => ?_⟩
        obtain ⟨l,rfl⟩ := p.surjective b
        exact g l (fun e => ne (congrArg p e))
      · rintro ⟨k,d,g⟩
        obtain ⟨l,rfl⟩ := p.surjective k
        exact ⟨l,d,fun b ne => g _ (fun h => ne (p.injective h))⟩
  refine ⟨p,hy,positivePrefix u y hu hy,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

open Cert26
theorem classifyPrefix (z : X) (hz : ordered 27 z) :
    ∃ f, Iso f ∧ ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a := by
  obtain ⟨p,hx,lo,hi,_⟩ := rotatePrefix 27 z (by decide) hz
  let x : X := fun i j => z i (p j)
  obtain ⟨D,H,lab,G,hG,hm⟩ := cover 27 x (by decide) hx lo hi
  obtain ⟨r,m,s,e⟩ := reject 27 x rfl hx D H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  refine ⟨t,ht,fun a => ?_⟩
  change m = host at s
  subst m
  have u : host.testBit (t a) = true ↔ present (physical x G r) (t a) := ⟨e.1 _,e.2 _⟩
  rw [u,present,decide_eq_true_eq]
  change (∃ i, t (z i) = t a) ↔ _
  simp only [ht.inj.eq_iff]
open Cert26.L
theorem scenePrefix (b : Nat) (bb : b ≤ 23)
    (z : X) (hz : ordered 27 z) (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (cut : ∀ {v : Nat → Bool} {a c : Nat}, Valid 76561193665298432 v a c →
      Fits v 76561193665298432 (hiMask 76561193665298432) → False) : False := by
  obtain ⟨f,hf,hm⟩ := classifyPrefix z hz
  have ends := pinsHeavy z hz f hf hm
  let m : Nat := 76561193665298432
  have pin (i : Nat) : m.testBit i = true ↔ i=f (z 0) ∨ i=f (z 26) := by
    have aux : m.testBit i = true ↔ i=52 ∨ i=56 := by
      by_cases h : i < 64
      · have checked : ∀ j : Fin 64, m.testBit j.val = true ↔ j.val=52 ∨ j.val=56 := by unfold m; decide +kernel
        exact checked ⟨i,h⟩
      have lt : m < 2^i := lt_of_lt_of_le (by decide : 76561193665298432 < 2^64) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow lt]
      simp; omega
    rw [aux]; omega
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cut valid (sceneFit b bb z y hy ey meet f hf hm m pin)

end Q6TwoAxis.Pair26
end
section
open Q6TwoAxis Q6TwoAxis.Pair26 Cert26.L
theorem middleFromPrefix : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H2 := by
  intro a b c sum hb ha
  subst b
  rintro ⟨l,m,r,_,_,hl,hm,hr,lm,mr,sep⟩
  have hz : ordered 27 m := by
    refine ⟨hm.1,fun i j => ?_⟩
    change edge6 _ _ ↔ _
    rw [show edge6 (m i) (m j) ↔ _ from hm.2 i j]
    unfold Pair26.seq
    omega
  have el (i j) : edge6 (l i) (l j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hl.2 i j
  have er (i j) : edge6 (r i) (r j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hr.2 i j
  let z := fun i : Fin 25 => if h : i.val ≤ a then l ⟨i.val,by omega⟩ else r ⟨i.val-(a+1),by omega⟩
  have both (i j : Fin 25) : (z i = z j → i = j) ∧ (edge6 (z i) (z j) ↔ along a i j) := by
    dsimp only [z,along]
    split_ifs
    · rw [el]; refine ⟨fun e => Fin.ext (congrArg (@Fin.val (a+1)) (hl.1 e)),?_⟩; dsimp; omega
    · have e := sep ⟨i.val,by omega⟩ ⟨j.val-(a+1),by omega⟩
      exact ⟨fun t => False.elim (e.1 t),iff_of_false e.2 (by omega)⟩
    · have e := sep ⟨j.val,by omega⟩ ⟨i.val-(a+1),by omega⟩
      refine ⟨fun t => False.elim (e.1 t.symm),iff_of_false ?_ (by omega)⟩
      rintro ⟨a,n,t⟩
      exact e.2 ⟨a,n.symm,fun j ne => (t j ne).symm⟩
    · rw [er]
      exact ⟨fun e => by have := congrArg Fin.val (hr.1 e); dsimp at this; omega,by dsimp; omega⟩
  refine scenePrefix a (by omega) m hz z (fun {i j} => (both i j).1) (fun i j => (both i j).2) ?_ stop25
  intro i j
  unfold z touch
  split
  · rw [eq_comm,lm]; dsimp; omega
  · rw [mr]; dsimp; omega
end
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.main Q6TwoAxis.Mid25.closedChartTarget middleFromPrefix
theorem exactParent :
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
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) := OMA.solution
#print axioms middleFromPrefix
#print axioms OMA.solution
#print axioms exactParent
