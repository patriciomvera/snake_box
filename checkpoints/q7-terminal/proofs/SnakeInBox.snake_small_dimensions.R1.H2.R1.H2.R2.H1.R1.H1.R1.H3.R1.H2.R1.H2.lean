import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
namespace Q6TwoAxis

abbrev W := Fin 5 → Bool
abbrev X := Fin 28 → Fin 6 → Bool

def edge (u v : W) : Prop :=
  ∃ a, u a ≠ v a ∧ ∀ b, b ≠ a → u b = v b

def q (x : X) (i : Fin 28) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 28) : ℤ := if x i 0 then -1 else 1
def seq (i j : Fin 28) := i.val + 1 = j.val ∨ j.val + 1 = i.val
def last (i : Fin 28) : ℤ := if i = 0 ∨ i = 27 then 1 else 0
def ordered (x : X) :=
  Function.Injective x ∧ ∀ i j,
    (∃ a, x i a ≠ x j a ∧ ∀ b, b ≠ a → x i b = x j b) ↔ seq i j

def push (x : X) (f : Fin 28 → ℤ) (u : W) : ℤ :=
  ∑ i, if q x i = u then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def ends (x : X) := push x last

def A (f : W → ℤ) (u : W) : ℤ := ∑ v, if edge u v then f v else 0

theorem sumL {α : Type} [Fintype α] (z : ℤ) (f : α → ℤ) :
    z * (∑ i, f i) = ∑ i, z * f i := by
  suffices aux : ∀ s : Finset α, z * (∑ i ∈ s, f i) = ∑ i ∈ s, z * f i from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h,Int.mul_add,ih]

theorem adjPush (x : X) (f : Fin 28 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (x : X) (hx : ordered x) (i j : Fin 28) :
    seq i j ↔
      (x i 0 = x j 0 ∧ edge (q x i) (q x j)) ∨
      (x i 0 ≠ x j 0 ∧ q x i = q x j) := by
  rw [← hx.2]
  constructor
  · rintro ⟨a,ne,r⟩
    cases a using Fin.cases with
    | zero => exact .inr ⟨ne,funext fun b => r _ (Fin.succ_ne_zero b)⟩
    | succ a =>
      exact .inl ⟨r 0 (Ne.symm (Fin.succ_ne_zero a)), a, ne,
        fun b hb => r b.succ (fun e => hb (Fin.succ_inj.mp e))⟩
  · rintro (⟨h,a,ne,r⟩|⟨ne,e⟩)
    · refine ⟨a.succ,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun _ => h
      | succ b => exact fun hb => r b (fun e => hb (congrArg Fin.succ e))
    · refine ⟨0,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ b => exact fun _ => congrFun e b

theorem degree (i : Fin 28) : (∑ j, if seq i j then (1 : ℤ) else 0) = 2 - last i := by
  have prev : (∑ j : Fin 28, if j.val+1=i.val then (1 : ℤ) else 0) =
      if i = 0 then 0 else 1 := by
    by_cases z : i = 0
    · subst i; simp
    · let p : Fin 28 := ⟨i.val-1,by omega⟩
      have e (j : Fin 28) : j.val+1=i.val ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      simp [e,z]
  have next : (∑ j : Fin 28, if i.val+1=j.val then (1 : ℤ) else 0) =
      if i = 27 then 0 else 1 := by
    by_cases z : i = 27
    · have no (j : Fin 28) : i.val+1 ≠ j.val := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val+1,by omega⟩
      have e (j : Fin 28) : i.val+1=j.val ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      simp [e,z]
  have split (j : Fin 28) : (if seq i j then (1:ℤ) else 0) =
      (if i.val+1=j.val then 1 else 0)+(if j.val+1=i.val then 1 else 0) := by
    unfold seq; split_ifs <;> omega
  simp only [split,Finset.sum_add_distrib,next,prev,last]
  split_ifs <;> omega

theorem signedEdge (x : X) (hx : ordered x) (i j : Fin 28) :
    (2*wt x i) * (if seq i j then 1 else 0) =
      wt x i * (if edge (q x i) (q x j) then 1 else 0)
      + (if edge (q x i) (q x j) then wt x j else 0)
      + wt x i * (if q x j = q x i then 1 else 0)
      - (if q x j = q x i then wt x j else 0) := by
  have same := adj x hx i j
  cases a : x i 0 <;> cases b : x j 0 <;>
    simp only [a,b] at same <;>
    simp [same,wt,a,b,eq_comm (a := q x j) (b := q x i)] <;>
    split_ifs <;> decide

theorem position (x : X) (hx : ordered x) (endsFace : x 0 0 = false ∧ x 27 0 = false)
    (i : Fin 28) :
    wt x i * A (mass x) (q x i) + A (spin x) (q x i)
      + wt x i * mass x (q x i) - spin x (q x i) =
      4 * wt x i - 2 * last i := by
  have weighted : (2 * wt x i) * (2 - last i) = 4 * wt x i - 2 * last i := by
    by_cases z : i = 0 ∨ i = 27
    · rcases z with rfl|rfl <;> simp [last,wt,endsFace]
    · simp [last,z]; omega
  unfold mass spin
  rw [adjPush, adjPush]
  rw [← weighted,← degree, sumL, sumL]
  unfold push
  rw [sumL]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => (signedEdge x hx i j).symm)

/- Arbitrary projection into the five-dimensional cube. Multiplicity
   counts physical sites, and spin is outer minus inner occupancy.
   At a single site this is the exact signed degree constraint.
   At an internal double it forces the two incident spins to cancel. -/
theorem equation (x : X) (hx : ordered x) (endsFace : x 0 0 = false ∧ x 27 0 = false)
    (u : W) :
    mass x u * A (spin x) u + spin x u * A (mass x) u =
    4 * spin x u - 2 * ends x u := by
  have grouped (i : Fin 28) :
      A (mass x) u * (if q x i = u then wt x i else 0)
        + A (spin x) u * (if q x i = u then 1 else 0)
        + mass x u * (if q x i = u then wt x i else 0)
        - spin x u * (if q x i = u then 1 else 0)
       = 4 * (if q x i = u then wt x i else 0) - 2 * (if q x i = u then last i else 0) := by
    by_cases e : q x i = u
    · subst u
      simp only [ite_true,Int.mul_one]
      rw [Int.mul_comm (A (mass x) _),Int.mul_comm (mass x _)]
      exact position x hx endsFace i
    · simp [e]
  have factor : A (mass x) u * spin x u + A (spin x) u * mass x u
      + mass x u * spin x u - spin x u * mass x u =
      4 * spin x u - 2 * ends x u := by
    unfold mass spin ends push
    rw [sumL,sumL,sumL,sumL,sumL,sumL]
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => grouped i)
  rw [Int.mul_comm (mass x u) (spin x u),Int.add_sub_cancel] at factor
  rw [Int.add_comm,Int.mul_comm (spin x u),Int.mul_comm (mass x u)]
  exact factor

end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis

def crossed (x : X) (i : Fin 27) : Prop := q x i.castSucc = q x i.succ
def doubl (x : X) (v : W) : ℤ :=
  ∑ i : Fin 27, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v

theorem atMostTwo (x : X) (hx : ordered x) (i j : Fin 28) (e : q x i = q x j) :
    i = j ∨ seq i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj x hx i j).mpr (.inr ⟨z,e⟩))

theorem crossing (x : X) (hx : ordered x) (i : Fin 27) :
    crossed x i ↔ x i.castSucc 0 ≠ x i.succ 0 := by
  have ed := (adj x hx i.castSucc i.succ).mp (.inl rfl)
  constructor
  · intro same e
    have eq := hx.1 (show x i.castSucc = x i.succ from
      funext fun k => Fin.cases e (fun t => congrFun same t) k)
    have c : i.castSucc.val + 1 = i.succ.val := rfl
    omega
  · exact fun ne => (ed.resolve_left fun h => ne h.1).2

theorem columnTypes (x : X) (hx : ordered x) (v : W) :
    (occ x v = 0 ∧ mass x v = 0 ∧ spin x v = 0 ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 1 ∧ (spin x v = -1 ∨ spin x v = 1) ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 2 ∧ spin x v = 0 ∧ doubl x v = 1) := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 28 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 28) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']
    have ne := (crossing x hx i).mp (hi.trans hj.symm)
    have row (j : Fin 27) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega
    refine ⟨if_pos ⟨_,hi⟩,?_,?_,?_⟩
    · unfold mass; rw [pushTwo]; rfl
    · unfold spin; rw [pushTwo]; unfold wt
      cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
        simp only [e,h] at ne <;> first | contradiction | decide
    · unfold doubl; simp only [row]; exact Fintype.sum_ite_eq' i (fun _ => 1)
  have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  have noDouble : doubl x v = 0 := by simp [doubl,notBoth]
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 27 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 27 := ⟨i.val,by omega⟩
        have a : k.castSucc = i := Fin.ext rfl
        have b : k.succ = j := Fin.ext e
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))
    have singleton (f) : push x f v = f i := by simp only [push,unique,Fintype.sum_ite_eq']
    refine ⟨if_pos ⟨_,hi⟩,singleton _,?_,noDouble⟩
    unfold spin
    rw [singleton]
    unfold wt; split <;> simp
  · left
    have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
    exact ⟨if_neg yes,by simp [mass,push,never],by simp [spin,push,never],noDouble⟩

theorem massEq (x : X) (hx : ordered x) (v : W) :
    mass x v = occ x v + doubl x v := by
  have h := columnTypes x hx v
  omega

theorem finS {n : Nat} (f : Fin (n+1) → ℤ) :
    (∑ i, f i) = f 0 + ∑ j : Fin n, f j.succ := by
  rw [Fin.univ_succ,Finset.sum_cons,Finset.sum_map]
  rfl

theorem finE {n : Nat} (f : Fin (n+1) → ℤ) :
    (∑ i, f i) = f (Fin.last n) + ∑ j : Fin n, f j.castSucc := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finS,ih (fun j => f j.succ),finS (fun j => f j.castSucc)]
    simp only [Fin.succ_castSucc,Fin.succ_last,Fin.castSucc_zero]
    exact (add_left_comm _ _ _)

theorem sumCounts {α : Type} {n : Nat} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).countP p : ℤ) = ∑ i, if p (f i) then (1:ℤ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,finS,Nat.cast_add,ih]
    split <;> norm_cast <;> omega

def count (x : X) : Nat :=
  (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP (fun t => t.1 0 != t.2 0)

theorem sumDoubl (x : X) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 27, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 27, if q x i.castSucc = v then
        (if crossed x i then f (q x i.castSucc) else 0) else 0 := by
    unfold doubl
    rw [Int.mul_comm, sumL]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold crossed
    by_cases h : q x i.castSucc = v
    · rw [h]; by_cases e : q x i.succ = v
      · simp [e]
      · simp [e,Ne.symm e]
    · simp [h]
  simp only [dist]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Fintype.sum_ite_eq (q x i.castSucc) (fun _ => _))

theorem sumPush (x : X) (g : Fin 28 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 28, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem total (x : X) (hx : ordered x) (two : count x = 2) :
    ∑ v, doubl x v = 2 ∧ ∑ v, occ x v = 26 ∧ ∑ v, hole x v = 6 := by
  have d := sumDoubl x (fun _ => 1)
  have c := sumCounts (fun i : Fin 27 => (x i.castSucc, x i.succ)) (fun t => t.1 0 != t.2 0)
  unfold count at two
  rw [two] at c
  simp only [Int.mul_one,crossing x hx] at d
  simp only [bne_iff_ne] at c
  have dbl : (∑ v, doubl x v) = 2 := d.trans c.symm
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq x hx, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have o : (∑ v, occ x v) = 26 := by omega
  refine ⟨dbl,o,?_⟩
  unfold hole
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,o]
  unfold W
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  omega
end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis
def color (x : W) : Bool := x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4

theorem oddStep {x y : W} (h : edge x y) : color y = !(color x) := by
  obtain ⟨k,diff,same⟩ := h
  have flip : y k = !(x k) := Bool.eq_not_iff.mpr diff.symm
  unfold color
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by
    simp only [Fin.ext_iff]; omega) with rfl|rfl|rfl|rfl|rfl
  · rw [flip,same 1 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor]
  · rw [flip,same 0 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]
    simp only [Bool.xor_not]

def tone (v : W) : ℤ := if color v then -1 else 1

theorem toneFlip {u v : W} (e : edge u v) : tone v = -tone u := by
  unfold tone
  rw [oddStep e]
  cases color u <;> decide

theorem tonesSum : ∑ v, tone v = 0 := by
  let f : W → W := fun v k => if k = 0 then !(v k) else v k
  have inv (v : W) : f (f v) = v := by
    funext k; by_cases h : k = 0 <;> simp [f,h]
  let e : W ≃ W := ⟨f,f,inv,inv⟩
  have flip (v : W) : tone (e v) = -tone v := by
    apply toneFlip
    change edge v (f v)
    exact ⟨0,by simp [f], fun k h => by simp [f,h]⟩
  have re := Equiv.sum_comp e tone
  simp only [flip,Finset.sum_neg_distrib] at re
  omega

theorem alternates (x : X) (hx : ordered x) (i : Fin 27) :
    wt x i.succ * tone (q x i.succ) = -(wt x i.castSucc * tone (q x i.castSucc)) ∧
    tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) := by
  rw [if_congr (crossing x hx i) rfl rfl]
  unfold wt
  rcases (adj x hx i.castSucc i.succ).mp (.inl rfl) with ⟨h,e⟩ | ⟨h,e⟩
  · rw [toneFlip e, h]
    simp
  · rw [e,if_pos h]
    have flip := Bool.eq_not_iff.mpr h.symm
    rw [flip]
    cases x i.castSucc 0 <;> simp <;> omega

theorem opposite (x : X) (hx : ordered x)
    (hf : x 0 0 = false ∧ x 27 0 = false) :
    tone (q x 27) = -tone (q x 0) := by
  let g := fun i => wt x i * tone (q x i)
  have step (n : Nat) (h : n < 28) :
      g ⟨n,h⟩ = if n % 2 = 0 then g 0 else -g 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 27 := ⟨n, by omega⟩
      have eq : g ⟨n+1,h⟩ = -g ⟨n,by omega⟩ := (alternates x hx i).1
      rw [eq, ih]
      split <;> split <;> omega
  have endEq : g 27 = -g 0 := step 27 (by decide)
  simpa [g, wt,hf] using endEq

theorem balance (x : X) (hx : ordered x)
    (hf : x 0 0 = false ∧ x 27 0 = false) :
    ∑ v, occ x v * tone v = 0 := by
  have a := sumPush x (fun _ => 1) tone
  change (∑ v, mass x v * tone v) = ∑ i, 1 * tone (q x i) at a
  simp only [Int.one_mul,massEq x hx, Int.add_mul, Finset.sum_add_distrib,sumDoubl x tone] at a
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl,opposite x hx hf] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin 27) _ => (alternates x hx i).2)
  rw [Finset.sum_add_distrib,← sumL] at d
  have e : 2 * ((∑ i : Fin 28, tone (q x i)) : ℤ) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) := by
    rw [← d, Int.add_comm, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c : ℤ, (a+b)+(-a+c)=b+c by intros; omega) _ _ _
  omega

theorem three (x : X) (hx : ordered x) (two : count x = 2)
    (hf : x 0 0 = false ∧ x 27 0 = false) (c : Bool) :
    ∑ v, (if color v = c then hole x v else 0) = 3 := by
  have a : ∑ v, hole x v * tone v = 0 := by
    simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum,balance x hx hf,sub_zero]
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have d := (total x hx two).2.2
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, a, d, Int.mul_zero] at eq
  omega

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

/-- Any coordinate separating u and v leaves exactly one candidate common
    neighbor obtained by changing that coordinate from each base. -/
theorem common (u v : W) (ne : u ≠ v) (f : W → ℤ)
    (b : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (∑ z, if edge u z ∧ edge v z then f z else 0) ≤ 2 := by
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ v k := by
    by_contra nope
    apply ne
    exact funext (fun i => Classical.byContradiction (fun h => nope ⟨i,h⟩))
  let t := fun (w : W) (i : Fin 5) => if i = k then !(w i) else w i
  have different : t u ≠ t v := by
    intro e
    have h := congrFun e k
    exact hk (by simpa [t] using h)
  have unique (w z : W) (e : edge w z) (diff : w k ≠ z k) : z = t w := by
    obtain ⟨j,_,same⟩ := e
    have kj : k = j := Classical.byContradiction fun h => diff (same k h)
    subst j
    funext i
    by_cases h : i = k
    · subst i
      exact (Bool.eq_not_iff.mpr diff.symm).trans (by simp [t])
    · exact (same i h).symm.trans (by simp [t,h])
  have candidates (z : W) (h : edge u z ∧ edge v z) : z = t u ∨ z = t v := by
    by_cases e : u k = z k
    · exact .inr (unique v z h.2 (fun e' => hk (e.trans e'.symm)))
    · exact .inl (unique u z h.1 e)
  let g := fun (z : W) => if edge u z ∧ edge v z then f z else 0
  have splitWeight (z : W) :
      g z = (if z = t u then g z else 0) + (if z = t v then g z else 0) := by
    by_cases a : z = t u
    · rw [if_pos a, if_neg (fun h => different (a.symm.trans h)),add_zero]
    by_cases d : z = t v
    · rw [if_neg a,if_pos d,zero_add]
    rw [if_neg a,if_neg d,zero_add]
    exact if_neg (fun e => (candidates z e).elim a d)
  have upper (z : W) : g z ≤ 1 := by
    unfold g
    split
    · exact (b z).2
    · decide
  change (∑ z, g z) ≤ 2
  rw [Finset.sum_congr rfl (fun z _ => splitWeight z),Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq']
  have l := upper (t u)
  have r := upper (t v)
  omega

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem monotoneZ {α : Type} [Fintype α] (f g : α → ℤ)
    (h : ∀ a, f a ≤ g a) : ∑ a, f a ≤ ∑ a, g a := by
  suffices z : ∀ s : Finset α, ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a from z _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Int.add_le_add (h a) ih

theorem sharpZ {α : Type} [Fintype α] (f g : α → ℤ)
    (h : ∀ a, f a ≤ g a) (t : ∑ a, g a ≤ ∑ a, f a) (a : α) : f a = g a := by
  have l := monotoneZ (fun b => f b + if a = b then g b - f b else 0) g (by
    intro b
    by_cases e : a = b
    · rw [if_pos e]; omega
    · rw [if_neg e, Int.add_zero]; exact h b)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq] at l
  have := h a
  omega

private def changeAt (x : W) (i : Fin 5) : W :=
  fun j => if j = i then !(x j) else x j

theorem five (u : W) : A (fun _ => 1) u = 5 := by
  have unique (i j : Fin 5) (e : changeAt u i = changeAt u j) : i = j := by
    by_contra h
    have t := congrFun e i
    simp [changeAt,h] at t
  have split (v : W) :
      (if edge u v then (1:ℤ) else 0) =
        ∑ i : Fin 5, if changeAt u i = v then 1 else 0 := by
    by_cases h : edge u v
    · rw [if_pos h]
      obtain ⟨i,ne,eq⟩ := h
      have e : changeAt u i = v := by
        funext j
        by_cases z : j = i
        · subst j
          exact (by simpa [changeAt] using (Bool.eq_not_iff.mpr ne.symm).symm)
        · simp [changeAt,z,eq j z]
      have f (j : Fin 5) : changeAt u j = v ↔ i = j :=
        ⟨fun a => unique i j (e.trans a.symm), fun a => a ▸ e⟩
      simp only [f,Fintype.sum_ite_eq]
    · have f (i : Fin 5) : changeAt u i ≠ v := by
        rintro rfl
        exact h ⟨i, by simp [changeAt], fun j z => by simp [changeAt,z]⟩
      simp [h,f]
  unfold A
  simp only [split]
  rw [Finset.sum_comm]
  simp

theorem massNear (x : X) (hx : ordered x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
    simp [doubl,z] at hu
  let i := a.castSucc
  let j := a.succ
  have ii : q x i = u := h₁
  have jj : q x j = u := h₂
  have diff : x i 0 ≠ x j 0 := (crossing x hx a).mp (ii.trans jj.symm)
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq i j := .inl rfl
  have ji : seq j i := .inr rfl
  have no : ¬edge u u := by rintro ⟨l,n,_⟩; exact n rfl
  have bound := monotoneZ
    (fun k : Fin 28 => (if edge u (q x k) then 1 else 0) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => (if seq i k then 1 else 0) + (if seq j k then 1 else 0)) (by
    intro k
    by_cases s : i = k
    · subst k; simp [ii,no,distinct.symm,ji]; split <;> omega
    by_cases t : j = k
    · subst k; simp [jj,no,distinct,ij]; split <;> omega
    rw [if_neg s, if_neg t]
    by_cases link : edge u (q x k)
    · rw [if_pos link]
      by_cases p : x i 0 = x k 0
      · have e := (adj x hx i k).mpr (.inl ⟨p,ii.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
      · have r : x j 0 = x k 0 := by
          cases h : x i 0 <;> cases b : x j 0 <;> cases c : x k 0 <;> simp_all
        have e := (adj x hx j k).mpr (.inl ⟨r,jj.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
    · rw [if_neg link]; split <;> split <;> omega)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree] at bound
  unfold mass
  rw [adjPush]
  unfold last at bound
  split at bound <;> split at bound <;> omega

theorem saturation (x : X) (hx : ordered x) (two : count x = 2)
    (hf : x 0 0 = false ∧ x 27 0 = false) (u : W) (hu : doubl x u = 1) :
    A (mass x) u = 2 ∧ A (hole x) u = 3 ∧
    (∀ v, color v ≠ color u → hole x v = 1 → edge u v) ∧
    (∀ v, edge u v → doubl x v = 0) := by
  let sides (v : W) := if color v = !(color u) then hole x v else 0
  have ts : ∑ v, sides v = 3 := three x hx two hf _
  have tt := massNear x hx u hu
  have hyp (v : W) : (if edge u v then 1 else 0) ≤
      (if edge u v then mass x v else 0) + sides v := by
    have c := columnTypes x hx v
    dsimp only [sides,hole]
    by_cases h : edge u v
    · rw [if_pos h,if_pos h,if_pos (oddStep h)]; omega
    · rw [if_neg h,if_neg h]; split <;> omega
  have le := monotoneZ _ _ hyp
  rw [Finset.sum_add_distrib,ts] at le
  change A (fun _ => 1) u ≤ A (mass x) u + 3 at le
  rw [five] at le
  have massEqn : A (mass x) u = 2 := by omega
  have point := sharpZ _ _ hyp (by
    rw [Finset.sum_add_distrib,ts]
    change A (mass x) u + 3 ≤ A (fun _ => 1) u
    rw [massEqn,five]; decide)
  have near (v : W) (ne : color v ≠ color u) (h : hole x v = 1) : edge u v := by
    by_contra no
    have p := point v
    dsimp only [sides] at p
    rw [if_neg no,if_neg no,if_pos (Bool.eq_not_iff.mpr ne),h] at p
    omega
  refine ⟨massEqn,?_,near,?_⟩
  · rw [← ts]
    refine Finset.sum_congr rfl ?_
    intro v _
    dsimp only [sides]
    by_cases ed : edge u v
    · rw [if_pos ed, if_pos (oddStep ed)]
    · rw [if_neg ed]; split
      next e =>
        have z : hole x v ≠ 1 := fun t => ed (near v (Bool.eq_not_iff.mp e) t)
        have c := columnTypes x hx v
        unfold hole at *
        omega
      next => rfl
  · intro v ed
    have p := point v
    dsimp only [sides] at p
    rw [if_pos ed,if_pos ed,if_pos (oddStep ed)] at p
    have c := massEq x hx v
    unfold hole at p
    omega

theorem oppositePorts (x : X) (hx : ordered x) (two : count x = 2)
    (hf : x 0 0 = false ∧ x 27 0 = false) (u v : W) (hu : doubl x u = 1)
    (hv : doubl x v = 1) (ne : u ≠ v) : color u ≠ color v ∧ ¬edge u v := by
  obtain ⟨_,_,nu,nd⟩ := saturation x hx two hf u hu
  have nv := (saturation x hx two hf v hv).2.2.1
  refine ⟨?_, fun h => by have := nd v h; omega⟩
  intro hc
  have co := common u v ne (hole x) (by
    intro z
    have := columnTypes x hx z
    unfold hole; omega)
  have bad := monotoneZ
      (fun z => if color z = !(color u) then hole x z else 0)
      (fun z => if edge u z ∧ edge v z then hole x z else 0) (by
    intro z
    have c : hole x z = 0 ∨ hole x z = 1 := by
      have := columnTypes x hx z
      unfold hole; omega
    rcases c with c|c
    · simp [c]
    by_cases p : color z = !(color u)
    · have d := Bool.eq_not_iff.mp p
      rw [if_pos p, if_pos (And.intro (nu z d c) (nv z (hc ▸ d) c))]
    · rw [if_neg p,c]; split <;> omega)
  rw [three x hx two hf] at bad
  omega

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

def flip (w : W) (i : Fin 5) : W :=
  fun j => if j = i then !(w j) else w j

def shift (u w : W) : W := fun i => u i ^^ w i

def view (p : Fin 5 ≃ Fin 5) (u : W) : W ≃ W where
  toFun w := fun i => u i ^^ w (p i)
  invFun w := fun i => u (p.symm i) ^^ w (p.symm i)
  left_inv w := by
    funext i
    simp only [Equiv.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv w := by
    funext i
    simp only [Equiv.symm_apply_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem edge_flip (w v : W) : edge w v ↔ ∃ i, flip w i = v := by
  constructor
  · rintro ⟨i,ne,h⟩
    refine ⟨i,funext fun j => ?_⟩
    by_cases e : j = i
    · subst j; simpa [flip] using (Bool.eq_not_iff.mpr ne.symm).symm
    · simp [flip,e,h j e]
  · rintro ⟨i,rfl⟩
    exact ⟨i, by simp [flip], fun j z => by simp [flip,z]⟩

theorem view_flip (p : Fin 5 ≃ Fin 5) (u w : W) (i : Fin 5) :
    view p u (flip w (p i)) = flip (view p u w) i := by
  funext j
  change (u j ^^ flip w (p i) (p j)) = if j = i then !(u j ^^ w (p j)) else u j ^^ w (p j)
  by_cases e : j = i <;> simp [flip,e]

theorem view_edge (p : Fin 5 ≃ Fin 5) (u w v : W) :
    edge (view p u w) (view p u v) ↔ edge w v := by
  rw [edge_flip,edge_flip]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨p i,(view p u).injective ((view_flip p u w i).trans h)⟩
  · rintro ⟨i,h⟩
    exact ⟨p.symm i,by rw [← view_flip,p.apply_symm_apply,h]⟩

theorem view_zero (p : Fin 5 ≃ Fin 5) (u : W) : view p u (fun _ => false) = u := by
  funext i
  exact Bool.xor_false _

theorem color_shift (u v : W) : color (shift u v) = (color u ^^ color v) := by
  have join (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    rw [Bool.xor_assoc,Bool.xor_left_comm b c,← Bool.xor_assoc]
  unfold color shift
  rw [join (u 0) (v 0), join _ _ (u 2) (v 2), join _ _ (u 3) (v 3),join _ _ (u 4) (v 4)]

theorem sum_five (g : Fin 5 → ℤ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 := by
  simp only [finS]
  simp only [Finset.univ_eq_empty,Finset.sum_empty, Int.add_zero, Int.add_assoc]
  rfl

theorem stencil_five (f : W → ℤ) (u : W) :
    A f u = f (flip u 0) + f (flip u 1) + f (flip u 2) + f (flip u 3) + f (flip u 4) := by
  have unique (i j : Fin 5) (e : flip u i = flip u j) : i = j := by
    by_contra h
    have t := congrFun e i
    simp [flip,h] at t
  have split (v : W) :
      (if edge u v then f v else 0) =
        ∑ i : Fin 5, if flip u i = v then f v else 0 := by
    by_cases h : edge u v
    · rw [if_pos h]
      obtain ⟨i,e⟩ := (edge_flip u v).mp h
      have g (j : Fin 5) : flip u j = v ↔ i = j :=
        ⟨fun a => unique i j (e.trans a.symm), fun a => a ▸ e⟩
      simp only [g,Fintype.sum_ite_eq]
    · rw [edge_flip] at h
      have g (i : Fin 5) : flip u i ≠ v := fun e => h ⟨i,e⟩
      simp [g,edge_flip]
  unfold A
  simp only [split]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  exact sum_five (fun i => f (flip u i))

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

abbrev N := Fin 32

def labels : List (N × N × N) :=
  [(7,3,3), (7,3,5), (7,3,9), (7,3,12), (7,3,24),
   (7,9,9), (7,9,17), (7,9,10), (7,9,18), (7,9,24), (7,24,24),
   (31,3,3), (31,3,5), (31,3,12)]

def near (i j : N) : Bool := [1,2,4,8,16].contains (i.val ^^^ j.val)

def single (d a b i : N) : Bool :=
  i != 0 && i != d && (!near 0 i || (i.val &&& a.val != 0)) &&
    (!near d i || ((i.val ^^^ d.val) &&& b.val != 0))

def m (d a b i : N) : ℤ :=
  if single d a b i then 1 else if i = 0 ∨ i = d then 2 else 0

def stencil (f : N → ℤ) (u : N) : ℤ := ∑ v, if near u v then f v else 0

def Model (d a b : N) (s : N → ℤ) (p q : N) : Prop :=
  (∀ i, if single d a b i then s i = -1 ∨ s i = 1 else s i = 0) ∧
  (∀ i, m d a b i * stencil s i + s i * stencil (m d a b) i =
    4 * s i - 2 * ((if i = p then 1 else 0) + (if i = q then 1 else 0)))

end Q6TwoAxis
end

namespace Q6TwoAxis

def bits (i : N) : W := fun j => i.val.testBit j.val
def pack (w : W) : N :=
  ⟨(w 0).toNat + 2*(w 1).toNat + 4*(w 2).toNat + 8*(w 3).toNat + 16*(w 4).toNat, by
    have h (i : Fin 5) : (w i).toNat ≤ 1 := by cases w i <;> decide
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
    omega⟩

theorem pack_bits : ∀ n : N, pack (bits n) = n := by decide +kernel

theorem bits_pack (w : W) : bits (pack w) = w := by
  have join : ∀ a b c d e : Bool,
      let v : W := fun i => match i.val with
        | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
      ∀ j : Fin 5, bits (pack v) j = v j := by decide +kernel
  let v : W := fun i => match i.val with
    | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | _ => w 4
  have h : w = v := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by
      simp only [Fin.ext_iff]; omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [h]
  exact funext (join (w 0) (w 1) (w 2) (w 3) (w 4))

def cube : N ≃ W := ⟨bits,pack,pack_bits,bits_pack⟩
end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem bits_zero : bits 0 = fun _ => false := by
  exact funext (by decide +kernel : ∀ j : Fin 5, bits 0 j = false)

set_option maxHeartbeats 2000000 in
theorem mask_flip : ∀ (i : N) (k : Fin 5),
    (pack (flip (bits i) k)).val ^^^ i.val = 2 ^ k.val := by
  decide +kernel

theorem flip_code (i j : N) (k : Fin 5) :
    flip (bits i) k = bits j ↔ j.val ^^^ i.val = 2 ^ k.val := by
  have t := mask_flip i k
  constructor
  · intro h
    rwa [h,pack_bits] at t
  · intro h
    have aux := congrArg (fun n : Nat => n ^^^ i.val) (t.trans h.symm)
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at aux
    have eq : pack (flip (bits i) k) = j := Fin.ext aux
    exact (bits_pack _).symm.trans (congrArg bits eq)

theorem near_edge (i j : N) : near i j = true ↔ edge (bits i) (bits j) := by
  have test (n : Nat) :
      [1,2,4,8,16].contains n = true ↔ ∃ k : Fin 5, n = 2 ^ k.val := by
    simp only [List.contains_iff_mem, List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · rintro ⟨k,rfl⟩
      exact (by decide +kernel : ∀ k : Fin 5,
        2 ^ k.val = (1:Nat) ∨ 2 ^ k.val = 2 ∨ 2 ^ k.val = 4 ∨
        2 ^ k.val = 8 ∨ 2 ^ k.val = 16) k
  unfold near
  rw [edge_flip,Nat.xor_comm,test]
  exact exists_congr fun k => (flip_code i j k).symm

theorem near_bit (i j a : N) (k : Fin 5) (he : flip (bits i) k = bits j) :
    ((j.val ^^^ i.val) &&& a.val != 0) = bits a k := by
  have bit : ∀ (a : N) (k : Fin 5), ((2 ^ k.val : Nat) &&& a.val != 0) = bits a k := by
    decide +kernel
  rw [(flip_code i j k).mp he]
  exact bit a k

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem stencil_transport (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (f : W → ℤ) (i : N) :
    stencil (fun j => f (E j)) i = A f (E i) := by
  unfold A stencil
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [hE]

theorem ends_transport (x : X) (E : N ≃ W) (i : N) :
    ends x (E i) =
      (if i = E.symm (q x 0) then 1 else 0) +
      (if i = E.symm (q x 27) then 1 else 0) := by
  have t (k : Fin 28) :
      (if q x k = E i then last k else 0) =
        (if (0:Fin 28) = k then (if i = E.symm (q x 0) then 1 else 0) else 0) +
        (if (27:Fin 28) = k then (if i = E.symm (q x 27) then 1 else 0) else 0) := by
    have e : q x k = E i ↔ i = E.symm (q x k) :=
      ⟨fun h => by rw [h,E.symm_apply_apply],fun h => by rw [h,E.apply_symm_apply]⟩
    rw [if_congr e rfl rfl]
    by_cases z : (0:Fin 28) = k
    · subst k; simp [last]
    by_cases j : (27:Fin 28) = k
    · subst k; simp [last]
    simp [z,j,last,Ne.symm z,Ne.symm j]
  unfold ends push
  simp only [t,Finset.sum_add_distrib,Fintype.sum_ite_eq]

theorem model_transport (x : X) (hx : ordered x) (hf : x 0 0 = false ∧ x 27 0 = false)
    (d a b : N) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (hm : ∀ i, m d a b i = mass x (E i)) :
    ∃ s p q, Model d a b s p q := by
  refine ⟨fun j => spin x (E j), E.symm (q x 0), E.symm (q x 27), ?_, ?_⟩
  · intro i
    have ty := columnTypes x hx (E i)
    have h := hm i
    unfold m at h
    dsimp only
    split <;> split at h <;> try contradiction
    · omega
    split at h <;> omega
  · intro i
    have mf : m d a b = fun j => mass x (E j) := funext hm
    rw [mf,stencil_transport E hE (spin x),stencil_transport E hE (mass x),
      ← ends_transport]
    exact equation x hx hf (E i)

end Q6TwoAxis
end

noncomputable section
namespace Q6TwoAxis

def occupancy (D H : Nat) (i : N) : ℤ :=
  if D.testBit i.val then 2 else if H.testBit i.val then 0 else 1

def Model3 (r : N → ℤ) (s : N → ℤ) (p q : N) : Prop :=
  p ≠ q ∧ r p = 1 ∧ r q = 1 ∧
  (∀ i, if r i = 1 then s i = -1 ∨ s i = 1 else s i = 0) ∧
  (∀ i, r i * stencil s i + s i * stencil r i =
    4 * s i - 2 * ((if i = p then 1 else 0) - (if i = q then 1 else 0)))

end Q6TwoAxis
end

def Q6TwoAxis.Linked (r s : Q6TwoAxis.N → ℤ) : Prop :=
  ∃ i j : Q6TwoAxis.N, i.val ^^^ j.val = 2 ∧ r i ≠ 0 ∧ r j ≠ 0 ∧
    (r i = 2 ∨ r j = 2 ∨ s i = s j)

namespace Q6TwoAxis

def picks : Nat → List N → List (List N)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: t => ((picks k t).map (a :: ·)) ++ picks (k+1) t

end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Area

def score (f : N → ℤ) (l : List N) := (l.map f).sum

theorem score_filter (f : N → ℤ) (p : N → Bool) :
    score f ((List.finRange 32).filter p) = ∑ i : N, if p i then f i else 0 := by
  have all : (List.finRange 32).toFinset = Finset.univ := by
    ext a; simp
  rw [←all,List.sum_toFinset _ (List.nodup_finRange 32)]
  suffices aux : ∀ l : List N, score f (l.filter p) =
      (l.map fun i => if p i then f i else 0).sum from aux _
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [score,List.filter,h] at ih ⊢ <;> exact ih

def parity (i : N) := color (bits i)

theorem frameColor (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (i : N) : color (E i) = (color (E 0) ^^ parity i) := by
  have step : ∀ i : N, i ≠ 0 → ∃ j : N, j < i ∧ near j i = true := by decide +kernel
  suffices t : ∀ n : Nat, ∀ k : N, k.val = n → color (E k) = (color (E 0) ^^ parity k) from
    t _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k e
    by_cases hz : k = 0
    · rw [hz,show parity 0 = false from rfl,Bool.xor_false]
    obtain ⟨j,l,adj⟩ := step k hz
    have p := oddStep ((hE j k).mp adj)
    have c : parity k = !(parity j) := oddStep ((near_edge j k).mp adj)
    rw [p,c,ih j.val (by subst n; exact l) j rfl,Bool.xor_not]

def neighbors (i : N) := (List.finRange 32).filter (near i)
def side (c : Bool) := (List.finRange 32).filter (fun i => parity i == c)

end Area
end Q6TwoAxis
end

namespace Q6TwoAxis.Area

def takeH (f : N → ℤ) (l : List N) : List N := l.filter fun i => f i == 1

theorem take_len (f : N → ℤ) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (l : List N) :
    ((takeH f l).length : ℤ) = score f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have z : f a = 0 ∨ f a = 1 := by have := b a; omega
    rcases z with z|z <;> simp [takeH,score,List.filter,z] at ih ⊢ <;> omega

theorem selected (f : N → ℤ) (l : List N) :
    takeH f l ∈ picks (takeH f l).length l := by
  induction l with
  | nil => simp [takeH,picks]
  | cons a l ih =>
    by_cases h : f a = 1
    · have t : takeH f (a :: l) = a :: takeH f l := by simp [takeH,h]
      rw [t,List.length_cons,picks]
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · have t : takeH f (a :: l) = takeH f l := by simp [takeH,h]
      rw [t]
      generalize (takeH f l).length = k at *
      cases k with
      | zero => simpa only [picks] using ih
      | succ k => rw [picks]; exact List.mem_append_right _ ih

theorem pick (f : N → ℤ) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (l : List N) (k : Nat)
    (t : score f l = k) : takeH f l ∈ picks k l := by
  have len : (takeH f l).length = k := by
    have := (take_len f b l).trans t
    omega
  rw [←len]
  exact selected f l

theorem liftH (l : List N) (yes no : List N) (f : N → ℤ)
    (h : ∀ i : N, i ∈ yes ∨ i ∈ no ∨ i ∈ l)
    (on : ∀ i ∈ yes, f i = 1) (off : ∀ i ∈ no, f i = 0) (i : N) :
    i ∈ yes ++ takeH f l ↔ f i = 1 := by
  simp only [takeH,List.mem_append,List.mem_filter,beq_iff_eq]
  constructor
  · rintro (e | ⟨_,r⟩)
    · exact on i e
    · exact r
  · intro e
    rcases h i with a|a|a
    · exact .inl a
    · have := off i a; omega
    · exact .inr ⟨a,e⟩

end Q6TwoAxis.Area

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Stabilizer

-- A certificate word stores the origin, five coordinate indices and a
-- 32-entry cache. The cache is checked against the isometry itself.
def origin (t : Nat) : N := ⟨t % 32,Nat.mod_lt _ (by decide)⟩
def ix (t : Nat) (i : Fin 5) : Fin 5 :=
  ⟨((t >>> (5+3*i.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩
def entry (t : Nat) (i : N) : N :=
  ⟨(t >>> (20+5*i.val)) % 32,Nat.mod_lt _ (by decide)⟩

def Rule (D t : Nat) :=
  (∀ i j, ix t i = ix t j → i=j) ∧
  (∀ i : N, D.testBit i.val = D.testBit (entry t i).val) ∧
  (∀ i : N, ∀ k : Fin 5,
     bits (entry t i) k = (bits (origin t) k ^^ bits i (ix t k)))
instance (D t : Nat) : Decidable (Rule D t) := by unfold Rule; infer_instance

def bitmap (t : Nat) : List N → Nat
  | [] => 0
  | i :: xs => (1 <<< (entry t i).val) ||| bitmap t xs

theorem sound (D t : Nat) (hr : Rule D t) :
    ∃ G : N ≃ N, (∀ i, G i = entry t i) ∧
      (∀ i j, near (G i) (G j) = near i j) ∧
      (∀ i, D.testBit (G i).val = D.testBit i.val) := by
  obtain ⟨inj,port,cache⟩ := hr
  let p := Equiv.ofBijective (ix t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨@fun i j => inj i j,rfl⟩)
  let G := cube.trans ((view p (bits (origin t))).trans cube.symm)
  have step (i : N) : bits (G i) = view p (bits (origin t)) (bits i) :=
    bits_pack _
  have lookup (i : N) : G i = entry t i := by
    apply cube.injective
    change bits (G i) = bits (entry t i)
    exact (step i).trans (funext (cache i)).symm
  refine ⟨G,lookup,?_,?_⟩
  · intro i j
    rw [Bool.eq_iff_iff,near_edge,near_edge,step,step,view_edge]
  · intro i
    rw [lookup]
    exact (port i).symm

theorem image (t : Nat) (G : N ≃ N) (same : ∀ i, G i = entry t i)
    (l : List N) (i : N) :
    (bitmap t l).testBit i.val = true ↔ G.symm i ∈ l := by
  induction l with
  | nil => simp [bitmap]
  | cons j tail ih =>
    simp only [bitmap,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih,G.symm_apply_eq,same]
    rw [← Fin.ext_iff,eq_comm]

end Stabilizer
end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

abbrev Word := Fin 6 → Bool
abbrev X := Fin 27 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 27) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 27) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 27) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 27) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 26 then 1 else 0)

def push (x : X) (f : Fin 27 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 26, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 27 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 27) :
    seq u i j ↔
      (x i 0 = x j 0 ∧ edge (q x i) (q x j)) ∨
      (x i 0 ≠ x j 0 ∧ q x i = q x j) := by
  rw [← hx.2]
  constructor
  · rintro ⟨a,ne,r⟩
    cases a using Fin.cases with
    | zero => exact .inr ⟨ne,funext fun b => r _ (Fin.succ_ne_zero b)⟩
    | succ a =>
      exact .inl ⟨r 0 (Ne.symm (Fin.succ_ne_zero a)), a, ne,
        fun b hb => r b.succ (fun e => hb (Fin.succ_inj.mp e))⟩
  · rintro (⟨h,a,ne,r⟩|⟨ne,e⟩)
    · refine ⟨a.succ,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun _ => h
      | succ b => exact fun hb => r b (fun e => hb (congrArg Fin.succ e))
    · refine ⟨0,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ b => exact fun _ => congrFun e b

theorem degree (u : Nat) (hu : u = 27) (i : Fin 27) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 27, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 27) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 27 := ⟨i.val-1,by omega⟩
      have e (j : Fin 27) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 27, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 26 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 26 ∨ i.val = u
    · have no (j : Fin 27) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 27 := ⟨i.val+1,by omega⟩
      have e (j : Fin 27) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 27) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 27) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 26) :
    q x i.castSucc = q x i.succ ↔ i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  have a : i.castSucc.val = i.val := rfl
  have b : i.succ.val = i.val+1 := rfl
  constructor
  · intro same
    have s := atMostTwo u x hx _ _ same
    unfold seq at s
    refine ⟨by omega,fun h => ?_⟩
    have eq := hx.1 (show x i.castSucc = x i.succ from
      funext fun k => Fin.cases h (fun t => congrFun same t) k)
    omega
  · rintro ⟨h,e⟩
    exact ((adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) |>.resolve_left fun g => e g.1).2

theorem columnTypes (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    (occ x v = 0 ∧ mass x v = 0 ∧ spin x v = 0 ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 1 ∧ (spin x v = -1 ∨ spin x v = 1) ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 2 ∧ spin x v = 0 ∧ doubl x v = 1) := by
  by_cases two : ∃ i : Fin 26, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 27) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 27 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 27) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 26) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 26 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 26 := ⟨i.val,by omega⟩
        have a : k.castSucc = i := Fin.ext rfl
        have b : k.succ = j := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))
    have singleton (f) : push x f v = f i := by simp only [push,unique,Fintype.sum_ite_eq']
    have me : mass x v = 1 := singleton _
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin
    rw [singleton]
    unfold wt; split <;> simp
  · left
    have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
    have me : mass x v = 0 := by simp [mass,push,never]
    have oe : occ x v = 0 := if_neg yes
    exact ⟨oe,me,by simp [spin,push,never],by unfold doubl; rw [me,oe]; decide⟩

end Q6TwoAxis.Pair26
end
namespace Cert26
def bits (m : Nat) := (List.range 64).filter (fun i => m.testBit i)
def adj (i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4, i ^^^ 8, i ^^^ 16, i ^^^ 32]
def deg (m i : Nat) : Nat := ((adj i).filter m.testBit).length
def sep (m t : Nat) : Bool := (bits m).all fun i =>
  (adj i).all fun j => !m.testBit j || t.testBit i == t.testBit j
def tip (n t : Nat) := (List.range n).map fun i => (t >>> (6*i)) % 64
def bad (l h n p t : Nat) : Bool :=
  let xs := tip n t
  decide xs.Nodup && xs.all fun i => l.testBit i && deg h i ≤ p
def saved (m : Nat) := m = 14499974248376049297
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 27)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 3 1 t
  else l == h && (if k = 96 then decide (saved l) else separated l (t % 18446744073709551616))

def run : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, single, lo, hi, code =>
    let k := code % 128
    let t := code >>> 7
    if k < 32 then
      if single.testBit k then
        let r := run fuel single (lo ||| (1 <<< k)) (hi &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) t
        if r = 0 then 0 else
        run fuel single (lo ||| (1 <<< (k+32))) (hi &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
      else 0
    else if k < 96 then
      let i := k - 32
      if lo.testBit i && (2 < deg lo i || deg hi i == 0) then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 18 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26
namespace Cert26
def Fits (v : Nat → Bool) (l h : Nat) :=
  (∀ i, l.testBit i → v i) ∧ ∀ i, v i → h.testBit i

def oriented (v : Nat → Bool) (S : Nat) :=
  ∀ i, i < 32 → S.testBit i →
    (v i = true ∧ v (i+32) = false) ∨ (v (i+32) = true ∧ v i = false)

theorem up {v : Nat → Bool} {l h : Nat} (e : Fits v l h)
    (bd : ∀ i, v i → i < 64) (a b : Nat) (ha : v a) (hb : v b = false) :
    Fits v (l ||| (1 <<< a)) (h &&& (18446744073709551615 ^^^ (1 <<< b))) := by
  constructor
  · intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with h' | h'
    · exact e.1 i h'
    · exact (of_decide_eq_true h' : a = i) ▸ ha
  · intro i hi
    have ne : b ≠ i := by rintro rfl; simp [hb] at hi
    change (h &&& ((2^64-1) ^^^ (1 <<< b))).testBit i = true
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,bd i hi,e.2 i hi]

theorem mon (l : List Nat) (a b : Nat → Bool) (h : ∀ i, a i → b i) :
    (l.filter a).length ≤ (l.filter b).length := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have := h i
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all

set_option maxHeartbeats 1500000 in
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → 1 ≤ ((adj i).filter v).length ∧ ((adj i).filter v).length ≤ 2)
    (reject : ∀ m r k t, Fits v m r → doneAt m r k t → False)
    (fuel l h code : Nat) (e : Fits v l h) : run fuel S l h code = 0 := by
  induction fuel generalizing l h code with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    dsimp only
    split
    next less =>
      split
      next hit =>
        rcases one _ less hit with ⟨a,b⟩|⟨a,b⟩
        · rw [ih _ _ _ (up e bd _ _ a b), if_pos rfl]
        · split
          · rfl
          · exact ih _ _ _ (up e bd _ _ a b)
      next => rfl
    next =>
      split
      · split
        next bad =>
          obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
          have d := degree _ (e.1 _ yes)
          have small := Nat.le_trans (mon _ _ _ e.1) d.2
          have large := Nat.le_trans d.1 (mon _ _ _ e.2)
          simp only [Bool.or_eq_true,beq_iff_eq,deg] at no
          rcases no with lt|zero
          · have := of_decide_eq_true lt; omega
          · omega
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26
namespace Cert26.L
def budget (m i : Nat) : Nat := if m.testBit i then 1 else 2
def low (m l h i : Nat) := l.testBit i && deg h i < budget m i
def out (m l h k t : Nat) : Bool :=
  let i := t % 64
  let j := (t >>> 6) % 64
  if k = 64 then (bits h).length < 25
  else if k = 65 then 25 < (bits l).length
  else if k = 66 then l.testBit i && budget m i < deg l i
  else
    let p := (t >>> 12) % 64
    i ≤ j && j ≤ p && i < p && low m l h i && low m l h j && low m l h p &&
      (i != j || deg h i + 1 < budget m i) && (j != p || deg h j + 1 < budget m j)

def verify : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    let k := c%128
    let t := c >>> 7
    if k < 64 then
      let r := verify fuel m (l ||| (1 <<< k)) h t
      if r = 0 then 0 else
      verify fuel m l (h &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
    else if out m l h k t then
      (t >>> (if k ≤ 65 then 0 else if k ≤ 67 then 6 else 18)) + 1
    else 0

structure Valid (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 25
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem noOut {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (l h k t : Nat) (fit : Fits v l h) (e : out m l h k t) : False := by
  have ge (i : Nat) (hi : l.testBit i) : budget m i ≤ deg h i + (if i = b then 1 else 0) + (if i = z then 1 else 0) :=
    (good.lower i (fit.1 _ hi)).trans (Nat.add_le_add_right (Nat.add_le_add_right (mon _ _ _ fit.2) _) _)
  have eq (i : Nat) (hit : low m l h i) : (i = b ∨ i = z) ∧ (deg h i + 1 < budget m i → i = b ∧ i = z) := by
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
    have w := ge i a
    have y := of_decide_eq_true d
    split_ifs at w <;> omega
  unfold out at e
  dsimp only at e
  split at e
  · have z : 25 ≤ (bits h).length := good.size ▸ mon _ _ _ fit.2
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · have z : (bits l).length ≤ 25 := (mon _ _ _ fit.1).trans good.size.le
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (good.upper _ (fit.1 _ a))) (of_decide_eq_true d)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,d⟩,f⟩,gi⟩,gj⟩,gp⟩,r⟩,s⟩ := e
  have x := eq _ gi
  have y := eq _ gj
  have w := eq _ gp
  omega

theorem impossible {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (fuel l h c : Nat) (fit : Fits v l h) : verify fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    rw [verify]
    dsimp only
    split
    · by_cases a : v (c%128)
      · have inc : Fits v (l ||| (1 <<< (c%128))) h := by
          refine ⟨?_,fit.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact fit.1 _ h'
          · exact (of_decide_eq_true h' : c%128 = i) ▸ a
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨fit.1,?_⟩
        intro i hi
        have ne : c%128 ≠ i := fun e => a (e.symm ▸ hi)
        change (h &&& ((2^64-1) ^^^ (1 <<< (c%128)))).testBit i = true
        rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
          Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,good.bd i hi,fit.2 i hi]
    · split
      next e => exact False.elim (noOut good _ _ _ _ fit e)
      next => rfl
end Cert26.L
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L

def along (b : Nat) (i j : Fin 25) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 25) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 25) := i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 25) : Decidable (mark b i) := by unfold mark; infer_instance
def deg25 (b : Nat) (i : Fin 25) :=
  ((List.finRange 25).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 35000000 in
theorem ranges : ∀ b : Fin 25, b.val ≤ 23 → ∀ i : Fin 25,
    let y := if mark b.val i then 1 else 2
    deg25 b.val i ≤ y ∧ y ≤ deg25 b.val i + (if i = 0 then 1 else 0) + (if i = 24 then 1 else 0) := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

def light (t : Fin 25 → Nat) (z : Nat) := decide (∃ i, t i = z)
theorem good (t : Fin 25 → Nat) (b m : Nat) (bb : b ≤ 23)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Valid m (light t) (t 0) (t 24) := by
  have nd : ((List.finRange 25).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : light t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 25) :
      ((Cert26.adj (t i)).filter (light t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (light t)).length + (if t i = t 0 then 1 else 0) + (if t i = t 24 then 1 else 0) := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 25).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (light t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,light,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins]
    have w := ranges ⟨b,by omega⟩ bb i
    simpa [l,deg25,inj.eq_iff] using w
  refine ⟨inside,?_,?_,?_⟩
  · rw [lengths ((List.nodup_range).filter _) nd (by
      intro z
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,List.mem_range]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨inside z (decide_eq_true h),decide_eq_true h⟩⟩)]
    simp
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).1
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).2

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
def host : Nat := 14499974248376049297
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j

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

theorem scene (cl : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1.H1) (b : Nat) (bb : b ≤ 23)
    (z : X) (hz : ordered 27 z) (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (cut : ∀ {v : Nat → Bool} {a c : Nat}, Valid 76561193665298432 v a c →
      Fits v 76561193665298432 (hiMask 76561193665298432) → False) : False := by
  obtain ⟨f,bd,inj,lk,hm⟩ := cl z hz.1 hz.2
  have hf : Iso f := ⟨bd,inj,lk⟩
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

theorem upper (m : Nat) (hm : m < 2^64) (i : Nat) (hi : 64 ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))

end Q6TwoAxis.Pair26
end
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s2 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76842668642009088 4023331018998800750) : False := by
  let c := 0x408102040809c2066c9912a160408102040810204081020401610d4aad5052a4499b3e787220d02005091068102040809c236455aa4502040810138444d9f3c3828488313060a0408102284a812243020408e122424e0400a106441c226081c08102284095228102184954c7091218100384089c70914709083568e0408102b84a51ab5f02040815c2528d5af810058494ac0802c24a56040161252b02b84aab84a51ab5e146c080fc23c6e0407e11e370203f08f1b815c2555c2528d5af8101f8478dc08102043094a3429604081013840cd93222c24a5429f0978d3f0201f0978d8102040ae12946ad7c0810058494a853e12f1a7a0403e12f1b020408a12a468a0400e12326142440c11d08f06810204081002848819336083407e11b3a1063c7c25e7c21a7c70f81020403410620d3e387c0810c24aa6043094c3092a343020408100f8434f8e1e560408101f847879f368c22a4e040810c24aa4ac0810203f08f0f3e6d184549c0811c2568a184a6184951a1230200b09295802c24a2c22a36040161251b0200b0928d8100584946c081020408102284a91a2041871e8100584946bf08f0f3e6c9c046113161251610d2a460408100584546ab5302047095a28612947021848c5845458435283088a10b02007089a3801c2461c2260a0400e12305020408e122568e0400a1220c1c24608ac0461150e1230e1022646040810203f08f0f3e6c9c08014244183844c140861250e1130e102460c22286040810203f08f0f3e6c9c0811c244ac3844d1c08014244183848c3844c103090830888506060408102007081230605ec0810200708123060604081003844c1034702040061210a460400e11305003844c3840918302f5640816c27ab20408102005083030489540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7c0816c27ab205b09edb0962f8102d84b17c08102284a81228100384089c709103470200308291800c2220c20a0e1848c0a18102040801420c0c122550204709103ae12a4702d84b2b84aab848d7d3090ab530205b09eac816c27b6c258a605b09edb0965b094af8102d84b14c0b612cb61295f0205b09629816c2596c252be040b612c5302d84b2d84a57c0816c252be040b61295f0204081020408a12a46881061c7a0403e10e5efc23c3cf9b81020470912b470205b094af0e123049c2360c9912b0205b094af8102d84a57c0816c252be040b61295f0204081020408a12a46881061c7a0403e10e5efc23c3cf9b26460400e11347003848c3844c10308883161150216040b612c5f02040b612c5e460400e113040c2220c0c0811c2568a047095c709103861014702d84b2984ae1848e184054cb082a14b0205b09eac816c27b6c258be05b09edb097db09625816c27b6c25f6c2596c24aa6040b612c4b02d84b2d84954c08102d84b129e81020270888326fc23c6e05b09edb0965b092a93f02040b612c4a7a04080142440c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e3e040b612c5f02d84bed84b14c0816c258be05b097db096298102d84b17c0b612fb612c530205b096298102d84b14c0816c258a6040b612c530205b096298102d84b14c0816c258a60408102984854ab550205b096298a12a46881061c78f9b810205b096290502047090ab0e102469c2360c9912b02040810204081020408a12a46881061c78f9b264604086123520c222860400e113040c2420c2220c584540c0b612cb61299612116115161014a6c21e146ade213ae2139e2118d213cd2136d2124d2114c2132c2110
  have hit : verify 40 76561193665298432 76842668642009088 4023331018998800750 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s4 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 1229482698272145408 4023049544022090094) : False := by
  let c := 0x102040809c2364498381020408101184409912a146c081021848d4a18100584546cb090854ab6040810205b086a55abd54081020401610d2a152a18102b84a97d3090ad530205709529810204b096854b02984b6184954a181020408102040ae12a526cf9e1c18140809c23644384089c70908346ae040810204b090854ab59408102b84bd4ab8102040961210a956c0810205b086a55abe040a61215b5c25ea55b255020450992a8102284c95408114264aa0408a13255020450992a8102284c95408114264aa0408114264a8840810058435285461102a4499b3e787068102284c954081020408114264a871e3e6e040461102a9c23644985083030502040809c236449838102184a52c7081a18100284181c509945095028102284c81408a1328a102551c2431c206ad1a281020408a12a048d1408102d84a52ad8102b84a51df096ab5f020408102284a8123447a040809c2220c9bf08f1b8101f8478dc081020408e103448d0a98102584842db094a55b0203f08f1b815c2555c2528ef84b55af3f020408102384841a3447a04080142068811d08f068100e847834081020408e103448d0a98102584842db094a55b0201d08f06815c2555c2528ef84b55af81020404e111064cdc0810202708191266e0400a1034502005081a281020408a12a46451400e1230a122064cd820d02040811c2420d1a27e11b3a1063c7c25e7c7408102057094a356be0407e11e367c25e7e0403a11e0c7c25e7c23e3a040161252b0200b09295810058494ac0ae12aae12946ad7c08102043094a34296040808c2204c88b092953e12f3f02040161252a7a04080142068811d08f063e12f3e11f1c16040b6125530204081023840d1234296040a6121576c24aa4fc081020408e103448d0a58102984855db092a93e11f1d02d84a6d8494f847cf843979b082ad1a3e040810204081013041884cd9f3c3830245020403e10d5e7e0403e10d5f00f84bcf8434f8e1f02040816c21abd6a58102984b55c3092a98102384ad143094c3092a343020408100f8434f8e1e560408100f8434f8e1e8c22a420408101f847879f368c22a8c2204e0404611027020230881381020403e11f1c3c6c0817c2563ed84357ad4b02040b612f1ab604046110274c25aae184954c08102b84a97ab8102284a8147095a2861298612546848c081020408100e847878e0c09115810205b094af5a2c22a960403612d1e2c24a2c22a36040861294702040a612d56a60408e12b450c2528cac081021848d4ad8100f847c71b0968f161151b02184a61848c58454584352a18101184409c0808c2204e0408101184409ab530205f0958fb61295eb52c08101184409ad8100f847c71b0968f161251b011844d184405849458434a83090910b020408101f847879f364e0408e122561c2268e0400a106441c2461c2260a040861255302043092a98102184954c0810204086125521871e8102184954bf08f0f3e6c9c0810201d08f0f1c1a04086125521420c883844c14086129861250e1130e102468604046115210204046115208a040ae1295f1c244ad1c0810201d08f0f1c1a0408a132541420c883848c14046115461100e1230e102260c24246040810203f08f0f3e6c9c0811c244ac3844d1c0806c25a3c58494584546c0801420c8a00b0928b08a8d0e1230e113040c2420c22214181f213df212ce213ae2139e2118d2136d2124d2114
  have hit : verify 40 76561193665298432 1229482698272145408 4023049544022090094 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s7 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262385823744 2870128039415243118) : False := by
  let c := 0x1a42
  have hit : verify 40 76561193665298432 76561262385823744 2870128039415243118 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s9 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592175828992 2870127970695766382) : False := by
  let c := 0x1a42
  have hit : verify 40 76561193665298432 94575592175828992 2870127970695766382 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s12 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668509696 2852113572186284398) : False := by
  let c := 0xa42
  have hit : verify 40 76561193665298432 76561193668509696 2852113572186284398 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s14 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193683189760 2852113572184187246) : False := by
  let c := 0x102040815531c454a51ab81020408a13254ad1c081142548e0408a12a4702045095238102284a91c081142548e0408a12a47020450992a8114265142548c99b3e78706048a0408102040815c25ea958d0aa52c0810c24aa60408102057097aa56a46c0861291610d4a140c0810c24a0604086125030218496184054ab8102284a81408612986125031c256891a18102040ae12946ad7c08102057094a356be04016125030200b092818100584940c0ae12aae12946ad7851b0203f08f1b8101f8478dc080fc23c6e05709557094a356be0407e11e3702040810c2528d0a58102043094a3422c24a0429f0978d3f0201f0978d8102040ae12946ad7c08100584940853e12f1a7a0403e12f1b0201f0978d8100f84bc6c08a1328a12a468811d08f068102040810204509523266d1020d01f846ce8418f1f0979f0869f1c3e0408100f8434f8e1f02040807c23e3470f81020403e12f1a3c740810204081020403460e20d0a950a9561871e8100f84386bf08f0f3e6c9c0810201d08f0f1c1a0408a132541420c8a0408100e847878e0d020450992a0a1064502040807423c3c7068102284c950508322810028419140801420c8a0408114264a914081020408102057097aa1a152a152ac2848830e3d020403e10d1c1a0403e10e1a1420c89f847879f364c1408102184954a1810058494683090858102043092a9430200b0928d061210b02040861255286040161251a0c24216040061210b02003090858100184842c08102184954a1810058494683090850c38f408100f8434721810058494683090857e11e1e7cd93810028419140810201d08f0f1c1a04086125521420c890c0810201d08f0f1c1a040161251a1420c881848428708982030200708982801c2261c20406040810203f08f0f3e6c9c0810201d08f0f1c183844c1408100584946850e1130e10202ae040810203f08f0f3e6c9c08100584946850e11303003844c3840428418147095a2810204080fc23c3cf9b2702040807423c3c7060e11305003844c38408184140c7095c709121460e0408102047090a2460dec08102047090a2460e0408102284a812345020400e11304060400e1020302384ae3848512306f5640816c27ab20408102284c8122550204709083ae12a46ae04080fc23c6cfc0807423c18f847c75f0958f5f0205b09eac816c27b6c258be040b612c5f020400e113040e0408a12a051c206891c08102d84b178581003844c103082838612302860408102284c8122550204709103ae12a4702d84b2b84aab848d7d3090ab530205b09eac816c27b6c258a605b09edb0965b094af8102d84f5640b613db612c5302d84f6d84b2d84a57c0816c27ab205b09edb09629816c27b6c2596c252be040b61295f0205b094af8102d84a57c08102040b612c521871e8100f84397bf08f0f3e6c9c08102d84a57a28102b84a57c70912b0e1134702040807423c3c7068102d84a5785083220e1230e113040c0858102d84b17c0816c258be040810203f08f0f3e6c9c0801420c883844c103030204709583811c2571c2068a184051c0b612ca612b8612386101532c20a852c0816c27ab205b09edb0962f816c27b6c25f6c2589605b09edb097db0965b092a98102d84f5640b613db612c5f02d84f6d84bed84b14c0816c258be05b097db096298102d84b17c08102b84a97ab8102284a8147095a24702d84b2984ae1848d4a181020408102040b612c521871e3e6c9c0811c244ac3844d1c0801420c883848c3844c103090830302d84bed84b2d84a658484584052858102d84b12c0b612cb61255302040b612c4a7a04081003840518326fc23c6e05b09edb0965b092a93f02040b612c4a7a04080142440c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e6c20a3c6ade213ae21396210842111
  have hit : verify 40 76561193665298432 76561193683189760 2852113572184187246 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s17 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666543618 2852113572167410030) : False := by
  let c := 0x1020408102040e1b0621b3e78706048a040807c21abcfc0807423c1a01f0979f0869f1c3e0408102b84a91ab53c1a0c4810205b092a93f0201d08f063e11f1c3c6f178312040ae12a4702b84aab848d4ab8100f847c7403e11f3e10e1b7c2563d7ad81020403e10d3e387c0810201f08f8e1e36040815c246a55c0807c21c36f84ac7af5b02040807c21a7c70f81020403e11f1c3c6c08102b848d4ab8100f84386df0958f5eb60408102f84ac7af5b020408100f843978f1ab60408102d84946ad530205f087adae1295ead1c0810205f0958f5eb60408102f84ac7af5b02040810204080d9a0c41abd5a95a6cf9e8100f843579d08f0f1c1a2848c12265020408100f843978f1ab604081020403e10e5e3c6ad4702040807423c3c7068a123048a040ae1235302b84a6b848d7d50912bea13254ea040810204081cb60c4367cf0e0c091408100f843579f8100f84357c03e12f3e10d3e387c081020408103d6c1886cf9e1c18122810201f086af3f0201d08f06807c25e7c21a7c70f8102c94188b12c0b612cb61251b02d84b2d8496d84357ad7b02040807c21a7c70f8102b84bd540ae12fae12a46ae040b61255f02d84b2d84946d3095ade613d53c4274e60408102f843d6af57020408114264a95a3e050a27030b1204081c362c4367cf40807c23ebce847878e0c09140810205f0958f5eb60408102f84ac7af5b02040815c252bd5a381020403a11e1e383450918244ca040811424609140815c246bea84895f50992a7502040810201d08f0f1c1812281020408100e847878e0c0914081020408100e847878e0c0912c8102f84ac7db0962f5af6040816c258bd6c0815c2548e984b55f309ea9e213a73020408100f847c70f5eae0408102284c952b47c4a144e251a2408103895b886cf9e8100f84bcf9d08f0f1c1812281020403e12f3e3c740810201f0979f1e3a0408102b84a57ab4702040807423c3c7068a123048994081022848c1228102b848d7d50912bea13254ea04081020403a11e1e383024502040807c25e7c78e81020408a13254ad1fb28513d9468902040f656e21b3e7a0403e12f3e7423c3c7060489ec08102040807423c3c706048a040ae12f5502b84beb84a91abe613d53c4274e6040b613d590204081020403a11e1e3830244b204081020403a11e1e38302456c258f5cc081020450918244ca040aa12b45d4264ab884e5d408102b848d52b8100f847c75f0958fb613db612c5f020408154244a9d2b81c42754c256e6d84f6d84bed84b14ad4b020408102040e1b3621b3e78706048a04081022848c12265020550912bea13254ea04081020408103d6cd886cf9e1c181227b02040ae12a46af984f54f109d398103884e9cc081c4274e6040e213a7302b84a6b848d52b5f02040ea13254ea040e613d53c4274e4f84bcfc08103a84c953a8100e847837109d393e12f3e11f1c3e040b612c5f0205b0962f816c25f6c258f5cc081020450918244ca040aa12b45d4264ab884e5d40814c256e6d84f6d84bed84b149b087ad161251a160408100f8434f8e1f02040807c23e3878d810205709529570201f0870dbe12b1ebd6c0810205f0958f5eb60408102f84ac7af5b02040807c21a7c70f81020403e11f1c3c6c08102234388354ab8100f84386df0958f5eb513281020408100f843978f1ab5140815c252bea84895f50992a7502040807c21a7c70f81020403e10d3e387c0816c24a3605b092db086af5af6040815c25ea95c0816c24a36984ad6f309ea9e213a73020408100f843978f1ab604081020403e10e5e3c6ad65020408100f843978f1ab72aa388c953a8102040b61251ab5ec08102d84946ade613d53c4274e604081020403e10e5e3c6ad65020408100f843978f1ab6284c954081020403e10e5e3c6ad81020403e10d3e387c0810201f08f8e1ebe040a65362294b0201f08f8e807c23e7c21cbc78d5aca0408100f8434f8e1f02040807c23e387af8102994d88a52c0807c23e3a01f08f9f0872f1e356c50992a75020450992a8102284c9540816c24abe05b0965b0928d5af60408a132550205b092af816c2596c24a356f309ea9e213a728a040e213a73020408102d84946ad7ae60750997109cba55020403e10d1c3e040e213a737c21eb6b84a97c08102040b61251ac9d2d81c42754c25ae6b84beb84a94c70912b4702040817c2563d7ad8102040817c2563d7ad6502040ae1295eafa84c953a8102040b610d5eb5ec0814c256b7984f54f109d398102040be12b1ebd6c08102040be12b1ebd6b28102057094af57d4264a9d40810205b086af5af6040a612b5bcc27aa7884e9cc08103a84c953a8103984f54f109d3981020750992a750207309ea9e213a7302040ea13254ea040e613d53c4274e604081020570952f56a56c08102040816c21abd5a95aca040815c25ea55f50992a7502040816c21abd6bd8102984ad6f309ea9e213a726cf9e810201f08f8d750207309ea9e213a730205f095ad3e11f3e10d5e7423c3c7068102040817c2563d7ad750207309ea9e213a7302040817c2563d7ad8102040b610d5eb5ec0814c256b7984f54b981020403e10d1c7c7c0810201f0871f1e36040816c21aa55c0807c21c36f84ac7af5bc4272e99408103984f54b98102b84a57c0810205b086ad7abe057097d3096a972ae040810201f0872f1e356f109cd5095ba8a132541420c883848c1030828381020403e10d3e387c0810201f0869f1c3e0408100f8434f8e1f0205b0960d816c2596c21abd6bd730204081020403a11e1e3830244ca040aa12b45d4264ab884e5d40810201f0869f1c3e0408100f8434f8e1f020408102040f656e21b3e78706048a040807c21abcfc0807423c1a01f0979f0869f1c3deb98102040810201d08f0f1c181226502055095a2ea13255c4272ea040b612c1b0205b0960d816c2596c21af5cc081020408100e847878e0c091328102d84b06f50992ae2139750205f0958fb613db612cb610d5eb52c08102040b612c1ab5eb981032aa388c957109cba8103884e9cc08102040b612c1ab5eb981d4265c4272e95408103884e9cad8100f843475f0968fae12a5eae0408a12a0502045095028102284a8140816c2583604509945095025af5cc08114204ca045099450812ae2139751c2568a184951c08102b84bd52b8102d84b06d3095ad8103a84c95408102040810201d08f0e0c091321ebe057097d50912a57020750992a816c25f6c25836984ad6ba81cc27bc42754c25b4c256e6184961848d48308283081a146113
  have hit : verify 40 76561193665298432 76561193666543618 2852113572167410030 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s20 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193667067912 2852113572167410028) : False := by
  let c := 0x1020408102070687106854a854ab810204081020403e11f5ead4a14a146c0807420c7a01f0979f08f8d1c3e040814c242ad4c0816c258be05b097db096294bc1a1c4e050e240b6129961214a160403e11f1d00f847cf843979b0828f1ab60408100f847c68e1f02040b612c5296040812c242942c0807c21cbcd841478d5b02040807c23e3470f810205b096294b02040961214a160403e10e5e6c20a3c6ad8102234388342c08102040810201f08faf56a50a50a360403a1063d00f84bcf847c68e1f02040b220e22c5ea6040b220e22c5f02d84bec88388b14a588d0e2442871205b094cb090a50b0201f08f8e807c23e7c21cbcd841478d5a89940810201b0828f1ab60408100f847c68e1f020408850e2054296040812c242942c0807c21cbcd841478d5a8a040817c21eb57c0814c242b6b84bd4d50912bea13254ea0408102584842a55b020403e11f5e3a04081cc21c442942c0807c21cbcd841568d1f0207a687106858102040f610e2214a146c0807420c7a01f0979f08f8d1c3e040b612c5f02d84bed84b12c0b612fb612cb61251ab5ec081020408100f847c70f1a152a18102b84bd553090ab8102d84946d3095d3090ade613d53c4274e60408102040810201f0872f56a50a50a347c08102d84b14a5810204b090a50b0201f0872f361051e356c0810201b0828f1ab60408102040810201f0872f56a50a50a347c08102d84b14a5810204b090a50b0201f0872f361051e356b28102040361051e356c08102f843d6af8102984856d7097a957d4264a9d40810201b082ad1a3e040810207b085110a50a347c0816c2589605b0965b0928d5af6040a61215702984ae984856f309ea9e213a730204081020408100f847d7ab52852851a3e040816c258a52c08102584852858100f847d79b0828f1ab60408100d841478d5b0204081020408100f847d7ab52852851a3e040816c258a52c08102584852858100f847d79b0828f1ab5940810201b0828f1ab6040817c21eb57c0814c242b6b84bd4abea13254ea0408100d841478d5b020408103d84688852851a3e040b612c4b02d84b2d84946ad7b02053090ab814c2574c242b7984f54f109d398102040b610d52956c08102040b610d52956b28102057097a957d4264a9d40810205b086a55af6040a61215bcc27aa7884e9cc0810205b086a94ab6040810205b086a94ab59408102b84bd4abea13254ea0408102d84352ad7b02053090ade613d53c4274e60408102040e1f3620d0a950a95702040a612156a6040961210b02d84b2d84354a55b02040816c21aa52ad810327cd88342c08102d84b06a98102584842c0b612cb610d52956b28102040961210a956c0810205b086a55abe040a61215b5c25ea55f50992a7502040812c242152ad8103d7cd88342c0816c2583605b0965b086a55af6040a61215702984ae984856f309ea9e213a727cf4081c4274e604081d4264a9d4081cc27aa7884e9c9f810205709529570205b094a5be12b5a7c23ebe0408102040a612b72a50a50b0205b092a9361055a7c25e7c23e34e847878e0d02040806c20a3c6ad81020408102040807c21cbd5a9429428d1f02040b612c5296040812c242942c0807c21cbcd841478d5aea0408102d84946ad7b02053090ade613d53c4274e60408102040810201f0872f56a50a50a347c08102d84b14a5810204b090a50b0201f0872f361051e356c0810201b082ad1a3e040810207b943110a50a347c0816c2589605b0965b0928d5af6040a612b4302984ae984856f309ea9730204081020408102f38d8838f2f56a50a51a160408100f84bcf9e1d0201f08f8e8100f847c740807c23e3a0403e11f1d0201f08f8e8100f847c7403e11f3e10e5ead4a14a1468f810205b0962f530205b0962f816c25f6c258a52c0816c24aa6040b612c5302d84a6584852858102d84954c03e11f3e10e5e6c20a3c6ade213974ca0408100d841478d5b02040816c24a356bd8102984856f309ea97302040be10f5abe040a61215b5c25ea60408102d84946ad7b0205f0968f810201f0870d1f02d8496d84356bd5f02b84be984b6984854b957020408102040807c23e394a14a1468f810204b082a14b02040961214a160403e10e5e6c20a3c6ade2139aa12b7514264a8284191028102040361051e356c08102040361051e356b28102040361051e356e55471192a7502040816c24a356bd810205b0928d5bcc27aa7884e9cc08102040361051e356b28102040361051e356c50992a8102040361051e356c0810201f08f8d1c3e0408102d84a57854b02040b61294a160403e10e5e6c20a3c6ad6502040807c23e3470f8102040b61295e152c08102d84a52858100f843979b0828f1ab6284c953a8102284c95408114264aa040b612c4b02d84b2d84946ad7b020450992a8102d84b12c0b612cb61251ab7984f54f109d3945020408102d84b06ad7ae6040caa8623255c4272ea040819554c464a9d40816c25836040b612c5f02d84bed84b06ba5b03984f7884ea984b5ca98103884e5d4081c4272ea040e2139750207109cba807c25e7c23e3878d0b02040b610d7ae6040b612c1bc4272ea584156c3094a58e122430207109d398102040816c24a356bd7303a84cb884e5d2a810201f0868e1f0205b0928dbe10f5b5c254be040810205b0928d64e96c0e213aa612d735c25f5c254a63848a38485587081234e11b
  have hit : verify 40 76561193665298432 76561193667067912 2852113572167410028 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s22 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193801285632 2852113572167410020) : False := by
  let c := 0x102040807423c1878e810204081020403e10e5e3c6854a854f11b71204081020403e10e5e3c6854b02b84aa184954a146ae040e326e23255c36144e1b1a240e1e6e21e8100f84bc69d08f0f1c181711b712040861294b02284ca284a81218102284c81408a1328a102551c242ad1a2810205f087ab5f020408102284a81224686040ae1235f4c242ad4f12b71386c58816040811c256891c0a612b86123532c20a852f0d9b1386c58902d84b2d84a658485285e1b3e240807423c1a05b0965b092a91d02d84a6d8494f843979b0828f1ab60408102384895a3430204081d3cdc43c8810681d3cdc43d020408102384ad0a34408e847830f1d02040a612156a6074d8b102c0810c246a6584150a5e9b36274d8b1205b094cb090a50b02040b6125523a05b0929f0872f361051e356c081020408612552ad1a1810326c28808340c9e6e21e81936144047423c1878e8102053090ab530326c5881604086123532c20a852e4d9b1326c58902d84a658485285810205b092a91d02d8494f843979b0828f1ab60408100f84bc68f1d02040b226e22c5296040812c242942c0807c21cbcd841478d5b0204081020408100f84397ab52852851a3e0408163614458a52c08102584852858100f843979b0828f1ab60408102040810201040d1042b528578f4a342c08102c6c688b14a58102c6c688b14c0b1b1a22cb61294a356c0810205b086a94ab604079b3620d0b02040b1e6e22c1aa604085e6e2210b02c79b88b2d84354a55a7a040817c256b57c0806c20ab4f84bc69d08f0f1c18140810201b0828f1ab60408102d84946ad530205f087adae1295eae0408102d84b06ad530204b082ad861294b1c25686284091a26502040807423c1878e810204b082a14b02040961214a160403e10e5e6c20a3c6ad8102040361051e356c0810201b0828f1ab60408102d84b06ad530204b082ad861294a851c0810201b0828f1ab60408102d84a528d5b020408102584842a55a7a0403e12f1a7423c3c7068a123048a040810204b082ad4a851c0817c21eb6b848d7c0814c242b6b84beb848d4d50912bea13254ea0408100e847830f1d02040b612c5e96040812c242942c0807c21cbcd841478d5b020739371192ae5b0a272d8d12072f3710f40807c25e34e847878e0c0b98db89cc2dc48102040807c25e3878d0b0204509502961055a950c08102f843d6af811426514204aa384855a3450204081020408102b84a978f1a152a146ae040f5b0a2020d03d79b887a07ad851011d08f061e3a040f726e23255eb6144f5b1a240f5e6e21e8100f84bc69d08f0f1c1817b1b713d85b89ecadc4f5b1627ad9b1207b7b7117c0811425408f84bc70f1a152a181020403e10d1c3d7c08a1328a102551c242ad1a281020408114254091a2590205f087abb612c5f0204b082a1b612fb612c4b0201b0828fb612fb612cb61251ab5ec08102040807423c3c706048a04081020403e12f1c3c6854b020408a12a048a184951a18102b84bd540ae12fae12a474c242ae040b612c4b02d84b2d84946d3095d3090ade613d53c4274e60408102043092a9428d5c0810387ce883830281020450950243020450812a8e121568d14081c3e2c40a36040810204509502448d0c0815c246be984855a9e257e270f8b1205b0965b0948d0b020408e12b448e053095c3091a99610542956c081020470912b4686040814c242ad4c08102d84a468581021848d4cb082a14ab60408102043092a9568d0c08102984855a9810205b0948d0b02043091a99610542956c0810205b086a94ab60408102d84354a55b02040816c21aa52ad8101f38d88342c08102c7ce88b06a9810217ce88842c0b1f3a22cb610d529568e0c0a040815c25ea55c0810c25296384ad0c50812344ca0408102584150a55b02040810c252950a381020408102584842a55a38345091824502057097a3815c25f5c246a6a84895f50992a7502040812c242152ad8102072f9d107060502040812c20ab52a1810228409547090ab468a0408102040f5f3620d0a950a35702040f5f3a20e0c0a0408103d7cd88342a543020450812a8e121568d140816c258be05b097db0960d816c25f6c2596c21a956bd8102043092a3430205709523a6121570205b0928da612ba61215bcc27aa7884e9cc081020408612552851ab8103878688181408102284a8121810228409547090ab468a040e1e162051b020408102284a81224686040ae1235f4c242ad4f12bd1387858902d84b2d84a46858102047095a24702984ae1848d4cb082a14ab60408102384895a34302040a612156a6040816c252342c0810c246a6584150a55b020408102184954ab4686040814c242ad4c08102d84a468581021848d4cb082a14ab60408102d84354a55b02040816c21aa52ad8101e34688342c08102c78688b06a98102178688842c0b1e1a22cb610d52956860502040ae12f52ae040861294b1c25686284091a26502040812c20a852ad8102040861294a851c08102040961210a956868a123048a040ae12f4702b84beb848d4d50912bea13254ea0408102584842a55b02072f0d103028102040961055a950c08114204aa384855a34502040810207af1b106854a851ab8103d7868818140810207af1b106854a860408a102551c242ad1a28102d84b17c0b612fb612c1b02d84bed84b2d84352ad7b02040861254686040ae12a474c242ae040b61251b4c2574c242b7984f54f109d398102040810c24aa50a35702040815c25ea55aa8102043094a543020450812a8e121568d14081c1c2c40a36040810205b0960d448d0c0815c246be984855a9e253a27070b1205b0965b0948d0b020408e12b448e053095c3091a99610542956c081020470912b4686040814c242ad4c08102d84a468581021848d4cb082a14ab60408102043092a9568d0c08102984855a9810205b0948d0b02043091a99610542956c0810205b086a94ab604038d0a20d0b02040b0e0a22c1aa604084e0a2210b02c38288b2d84354a55a0a040815c25ea55c0810c25296384ad0c50812344ca0408102584150a55b020408102584842a55a0a040810c252950c5081234502057097a3815c25f5c246a6a84895f50992a7502040812c242152ad81020408102d84352ad5ead540810204b082ad4a860408a102551c242ad1a281020408103d38d88342a5428d5c08103dbce88bd5aa8102040f4e3620d0a950c08114204aa384855a3450205b0962f816c25f6c2583605b097db0965b086a55af6040810c24a8d0c0815c2548e984855c0816c24a36984ae984856f309ea9e213a73020408102184a52a24686040810207068d106854a854c08102284c95228102184954c70912146ae040e06162051b020408102d84b06a24686040ae1235f4c242ad4f128d1381858902d84b2d84a46858102047095a24702984ae1848d4cb082a14ab60408102384895a34302040a612156a6040816c252342c0810c246a6584150a55b020408102184954ab4686040814c242ad4c08102d84a468581021848d4cb082a14ab604088d1a20d0b02040b221a22c1aa60408a11a2210b02c88688b2d84354a55b02040810298c688a52851ab60408102d84946ad5f02040b61251ab6b84bd4ab8102040b612c1ab54c0812c20ab6184a52c7095a14689940810204b082a14ab60408102584842a55b02040810298c688a52851ab60408102d84b06ad530204b082ad861294a851a28102b84bd1c0ae12fae1235354244afa84c953a81020408e121568d14081c8c2c40a360408102384ad123430205b0960d961210a956c0810204081e9a3441a152a146ae040f721a232550204081e9a3441a152a18102284c9547090ab468a040b612c5f02d84bed84b06c0b612fb612cb610d4ab5ec08102184951a18102b84a91d3090ab8102d84946d3095d3090ade613d53c4274e60408103834288342a543020408103834288342a542a788c28902040e0d0a20d0a9605709543092a9428d5c081c0a1440a36040e230a2234302057091afa612156a7894289c0a144816c2596c252342c081020570952f568e053095c3091a99610542956c081020408612552ad1a18102053090ab5302040b61291a1604086123532c20a852ad810328c2888d5c0810206468510685529728c28902040c8d0a20d0a96057097c3092a9568d0c08190a1440a36040ca30a2234302057091afa612156a729428990a144816c2596c252342c0810205b086af568e053095c3091a99610542956b28102040a8d0a20d0a950c08150a1440a360408155214452342c0810c246a6584150a55b02040816c21a956af8102040961055a950d7097a38102984856d7097d7091a957d4264a9d40810204081c9a1441a152a146ae040e450a2051b020408102b84a97ab4686040b612c1b2c242152ad8103d34288342c0f6a0a22af630a27b08513d94289e8a144f4d0a20d0a950a3570205b0962f816c25f6c2583605b097db0965b086a55af6040810c246950c081546144548e984855c0816c24a36984ae984856f309ea9e213a7302040816c21aa52ad8103a88d88342c08102d84b06a98102584842c0b612cb610d52956ba8102040b610d4ab5ec0814c242b7984f54f109d3981038c8d88342c08102d84b06a98102584842c0b612cb610d52956c0810204b090854ab6040f723620d0b0205b0960d816c2596c21a956bd8102984ad0c0a612ba61215bcc27aa5cc081020408129044410bd5a94a860408102040208162085ead4a14b0204268b110a98102994d88a55c0ae13622b806904441100d208882205961b1161a4111042f56a50a51a160408102d84b17851b02053090ab816c25f6c258354c08102d84357a18102d84b06cb09085816c25f6c2596c21aa52ade213974ca0408102584842a55b02040816c21a956bd8102984856f309ea97302040816c21a956af8102984856d7097a98102040b610d4ab5ec08103dbcd88342bd8102d84352c0b6125b610d7ab57c0ae12fa612da612152e55c081020408069044410a50a51a160408102d84b14851b02040b610d5286040b61291b2c242152ade2139aa12b7514264aa0408102040b61294a146ad750207309ea9e213a730207109d398103884e9cc0816c2589605b0965b0928d5abe0408102d84946ba5b03884ea984b5cd7097a9570207109d398102040b612c1ae96c0e213aa612d72a60408103884e9c8d0b0207109d39961055b0c25296384ad0c50994509523440830e3d02040811c256851a281020408a102468994081542568ba84c953a8102040b612c4ab5ec0814c25687984f54f109d3981020408e12b428d14081020450812344ca040aa12b45d4264a9d40810205b096255af6040a612b43cc27aa7884e9cc0810204b082a14ab60408102047095a146899408154244afa84c953a8102040b612c4ab5ec0814c25687984f54f109d3981020409610542956c081020409610542956b28102057091a957d4264a9d40810205b096255af6040a612b43cc27aa7884e9cc081c4274e604081cc27aa5cc0810205b096294ab7884e5d328102040a612172a55c0e2139aa12b7514264aa0408102984b5ca95702043094a58e12b4314265142548d1020c3a04081d4264a9d4081cc27aa7884e9cc08102a8489d2a810298485cd70952981023848515709557094a3570207109cba816c27b6c258a605b09edb0965b094a5be12b5a7c21cbe04081d4264a9d4081cc27aa7884e9cc08103a84c953a8103984f54f109d3981020750992a750207309ea9e213a730207109cba8102040aa12274a95c0e213aa612b72a60408103884e5d2a570207109cba8e12b450c2528d0a50b02040b61257ae6040ea13255c4272ea05b09edb0965b092a9361055a7c25e7c21c35f847879f
  have hit : verify 40 76561193665298432 76561193801285632 2852113572167410020 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s23 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193667067904 2852113572033192292) : False := by
  let c := 0x4081020408612552851ab810204081c3e9c43e7870605020408a12a04860408a102551c242ad1a28102070f2710f2f3fc266c4e13162712a7120408100f847d7ab5302047095a28612946852851bc26744e1e4e2403e12f3e10d3e7b84c689c261448100f847c6c08a1328a12a468811d08f061c3e040817c2563d7c081020408a12a04891a18102b848d7d3090ab53c4a9c4e13162058102047095a24702984ae1848d4cb082a14bc266c4e1316240b612cb6129961214a16040e1e4e21e3f0205b092a93e11f1d02d8494f847cf843979b0828f1ab60408102384895a343020408102043094a3429428d810201f0869f3d020408102384ad0a34408e847830e1f02040a612156a607498b102c0810c246a6584150a5e933627498b1205b094cb090a50b0201f08f8e807c23e7c21cbcd841478d5b020408102184954ab468604081020403e12f3e852851b020403e10d3e7a0649851011d08f061c3e040814c242ad4c0c931620581021848d4cb082a14b9266c4c9316240b6129961214a160403e11f1d00f847cf843979b0828f1ab60408100f847c68e1f02040b224e22c5296040812c242942c0807c21cbcd841478d5b0204081020408100f84397ab52852851a3e0408162614458a52c08102584852858100f843979b0828f1ab60408102040810201f08faf56a50a50a347c08102c4c688b14a5810204b090a50b0201f08faf361051e356c0810205b086a94ab60408102d84354a55b0203e99b106858102058fa71160d5302042fa7110858163e9c4596c21aa52ad3e7a0403e11f5f00f84bcf847c69d08f0f1c18140810201b0828f1ab60408102d84946ad530205f087adae1295eae0408102d84b06ad530204b082ad861294b1c25686284091a26502040807423c1870f810204b082a14b02040961214a160403e10e5e6c20a3c6ad8102040361051e356c0810201b0828f1ab60408102d84b06ad530204b082ad861294a851c0810201b0828f1ab60408100d841478d5b02040810204b090854ab4f9e8100f847c69d08f0f1c1a2848c1228102040812c20ab52a1470205f087adae1235f02053090adae12fae1235354244afa84c953a8102040961210a956c08102040e5f4e21f3c383028102040961055a950c08114204aa384855a34502040e5e4e21e5e7e040807420c78fc0817c25aacf847d78ee533627298b13995389cc29c4810201f0872f570201f08f8e8e12b448d0a50b0201f08f8e807c23e7c21cbcd841568d1f02040810207a99b106854a851ab810204081ebe9c43e78706050204081ea66c41a152a1810228409547090ab468a04081ebc9c43cbcffa99b13d4c589eca9c4f614e2408100f847d7ab8102284a8147095a246852851bea6744f5e4e2403e12f3e10d3e7bd4c689ea61448100f847c6c08a1328a12a468811d08f061c3e0408102045095024689640817c2563ed84b17c0812c20a86d84bed84b12c0806c20a3ed84bed84b2d84946ad7b02040807423c1870f81020408100f847c70f1a152c08102284a8122861254686040ae12f5502b84beb84a91d3090ab8102d84b12c0b612cb61251b4c2574c242b7984f54f109d39
  have hit : verify 40 76561193665298432 76561193667067904 2852113572033192292 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s21 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193667067904 2852113572167410020) : False := by
  by_cases a : v 27
  · apply stop25s22 g
    change Fits v (76561193667067904 ||| (1 <<< 27)) 2852113572167410020
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 27 = i) ▸ a
  · apply stop25s23 g
    change Fits v 76561193667067904 (2852113572167410020 &&& ((2^64-1) ^^^ (1 <<< 27)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 27 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s19 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193667067904 2852113572167410028) : False := by
  by_cases a : v 3
  · apply stop25s20 g
    change Fits v (76561193667067904 ||| (1 <<< 3)) 2852113572167410028
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 3 = i) ▸ a
  · apply stop25s21 g
    change Fits v 76561193667067904 (2852113572167410028 &&& ((2^64-1) ^^^ (1 <<< 3)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 3 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s24 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666543616 2852113572166885740) : False := by
  let c := 0x1020408102040810386d1886cf9e1c181034686040810207089b106854a854c08102040810386d1886cf9e1c181038102184954c7081a146ae040e324623255038443880e040810386d1886cf9e1c1420618140811c206860450994509502810228409547090c7081ab468b844f89c226c4e111627089f13895189c5e8c48102b84a94c08e1038612946ad0af4a146f089f138bd1890205709529815c2555c2528d5afe113627088b138951890204081020450990244a95a981023840d143094a3429429f0978d3fc22744e1e4621ee111a2408102047090ab460e0408a12a46142068811d08f068102070da310d820d01f846ce8418f1f0979f0869f1c3e071623116408102b84a91ab8100f847c75f0958f5fc528c4e21462408102040807423c3c706040e0408a12a051c206891a18102b84a91c0ae12aae1235f4c242ad4f12a3138445881788518902047081ab811c2571c206891c0b612ca612b86123532c20a852f089b1384458902d84bed84b2d84a658485285e113e240816c2589605b0965b092a93f0201d08f06816c2596c24aa4f847c740b6129b61253e11f3e10e5e6c20a3c6ad81020408103a6d1886cf9e1c181408102384881ab8102384881c08e1228e10356851c081020408102043094a356857a50a360408102b84a51ab5f020408102184a51a14a14f84bc69f81d3c8c43d020400a1220608e8478340807420c78f84bcf8434f8e1f02040be12b1ebe0408102384881a34302057091afa612156a7a95189d222c40b02040b612c5e8e053095c3091a9961054297a44d89d222c4816c2596c2532c242942c08102d849549f8102d849549f08f8e816c24a7c23e7c21cbcd841478d5b020408102040810326d1886cf9e1c1810346ae0408103244d88342a94b020408102040c9b4621b3e78706040e04086125531c206ad1a1810204081020408612946ad0af4a146c08102057094a356be0408102043094a3429429f0978d3f032791887a0408102047095a1460c11d08f068100e8418f1f0979f0869f1c3e040817c2563d7c08102040810201d08f0f1c181034686040ae1235f4c242ad4e52a31324458816040816c258bd1c0a612b86123532c20a852e489b1324458902d84b2d84a658485285810205b092a93f0205b092a93e11f1d02d8494f847cf843979b0828f1ab60408913620d0b020403e12f1a7e0403e12f1b00f84bcf8434f8e1f02040b224622c5ea6040b224622c5f02d84bec89188b14a58913624488b1205b094cb090a50b0201f08f8e807c23e7c21cbcd841478d5b02040807c21c34f8f8102058885116294b02040961214a160403e10e5e6c20a3c6ad8101134388342c08102040810201f0872f56a50a50a360403e12f1d00f84bcf843869f1f02040b110e22c5ea6040b110e22c5f02d84bec44388b14a544d0e2222871205b094cb090a50b0201f0871f807c23e7c21cbcd841478d5a0e0408100f84bc69f1f02040b111a22c5296040812c242942c0807c23ebcd841478d5b02040816c21aa52ad8102040b610d52956c0810205b086a94ab60406d13620d0b02040b1b4622c1aa604085b462210b02c6d188b2d84354a55a6cf9e8100f847d7c03e12f3e11f1a7423c3c705081860502040806c20a3c6ad81020403e10d3e387c08088a1c40a96040814a21c452942c0807c21cbcd841478d5a0e0408102d84946ad530205f087adae1295f1c206ae0408102d84b06ad530204b082ad861294b1c2571c20686284091a2650204081020408102a6d1886cf9e1c181034686040807c25e34fc0807423c1a01f0979f0869f1c3e0408102040810201d08f0f1c1810346854c0a911620581021848d4cb082a14b5226c4a9116240aa946229961214a160403e11f1d00f847cf843979b0828f1ab60408100f8434f8e1f02040891162054296040812c242942c0807c21cbcd841478d5b02040806c20a3c6ad81020403e10d3e387c08088a1c40a96040814a21c452942c0807c21cbcd841478d5a0e0408102d84b06ad530204b082ad861294b1c206851c0810201b0828f1ab60408100f843869f1f020404450e2054296040812c242942c0807c21cbcd841478d5a0e0408100d841478d5b020408102040961210a9569b3e7a0403e11f1a7423c3c705081868a123048a0408100d841478d5b020403e10d1c3e040b610d4b7c21eb57c081020408100f847c70f1a152a18102d84946d3090adae12f5302040812c20ab52a18102040807423c3c706051c2420eb84beb84a51d50912bea13254ea0408102384841ab470207288b1028d81020408e103568d0c0816c25836584842a55b020739231192a81ca21c4070204081cb68c4367cf0e0a1030c0a0408e1034302384863840d5c0801420c0e284ca284a812345ca27c4e513e2408102d84b12ad8102b84a91df096ab5e7f944f8902040b612c4ab6040ae12a477c25aad7c0810396d1886c10680fc2367420c78f84bcf8ee513627288b13995189cc28c48100f84bcfc03e12f3e11f1d0201f08f8e8e12b8e103448d0a50b02040b612c4a7e0403a11e0c7c23e3a05b0929f08f9f0872f361055a347c081ea21c4060a040810204081eb68c4367cf0e0c081c0810207a89b106854a860408102040f5b4621b3e78706051c2420d5a38103dc9188c9540f510e2038102040f5b4621b3e78705081860502047081a1811c2431c206ae0400a106071426514254091a2f513e27a89b13d44589ea27c4f654627b0a313dbd189023848a3840d5a342bd2851bea27c4f6f4624081020450990244aa0408e103455c2548d5aff513627a88b13d95189ec28c48102384ac1c08e12b8e103448d0a50a7c25e34ffa89d13d791887bd4468902040811c242ad1838102284a9185081a2047423c1a04081eb68c436083407e11b3a1063c7c25e7c21a7c70f81020408a12a048d14081020408100e84787a3060830e81020050818605020450992a811426514254091a25902040ae12a46ae0403e11f1d7c2563ed84b17c081020408a12a46091058102047081a2472c20a86d84bed84b12c081020408a12a048d1058100f847c71b0828fb612fb612cb61251ab5ec0810200508303048a040807c25e34fc0807423c1a01f0979f0869f1c3e0408100f8434f8e1f02040807c21a7c70f81020400a1030c88140810200508186440a0403e12f3f00f84bcf847c70f1a152c08102040807423c3c706040e0408a12a051c2068a184951a181020403e10d1c3d7c08102284c8122ae12f5502047081a2ae12fae12a474c242ae040b612c5f02d84bed84b12c0b612fb612cb61251b4c2574c242b7984f54f109d39
  have hit : verify 40 76561193665298432 76561193666543616 2852113572166885740 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s18 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666543616 2852113572167410028) : False := by
  by_cases a : v 19
  · apply stop25s19 g
    change Fits v (76561193666543616 ||| (1 <<< 19)) 2852113572167410028
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 19 = i) ▸ a
  · apply stop25s24 g
    change Fits v 76561193666543616 (2852113572167410028 &&& ((2^64-1) ^^^ (1 <<< 19)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 19 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s16 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666543616 2852113572167410030) : False := by
  by_cases a : v 1
  · apply stop25s17 g
    change Fits v (76561193666543616 ||| (1 <<< 1)) 2852113572167410030
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 1 = i) ▸ a
  · apply stop25s18 g
    change Fits v 76561193666543616 (2852113572167410030 &&& ((2^64-1) ^^^ (1 <<< 1)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 1 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s26 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220676381742268416 2852113572167278958) : False := by
  let c := 0x4081020401610d4a8408581020408102040ae12a5ead1a102146c08102184051a18100584046cb090854ab6040e724223255ca0144e501a27281d13979089cbe844e5b422729a11099b3e7870605cc684481020408a13204b57c08a1328a10254ae04081020408a12a04b4685030204b082ad861014b1c256851a2e503e27281f12040816c258956c0815c2548ef84b55af3fca07c4810205b096255b0205709523be12d56be04081020729a11099b44083407e11b3a1063c7c25e7c77281b120408102b84a91ab5f0200b092813e12f3f0200b092813e12f3e11f1c1604080fc23c6cfc0807423c18f847c740b61253e11f3e10e5e6c20ab468fe500e2728071394d089cb6844e5f42272f2113940e8902040812c242152ad0a1220c38f40801420c8a01f0979f0870d7e11e1e7cd9305ca01c4e5342272da11397d089cbc844e503a27280d1030e3d020408100f84357ad4a86040161251a0c24215f847879f364f940189cc2844e6542240810201d08f0f1c1a040b610d5e1420c896a54302040801420c896a58100d84b478b0928d061210a1c226080f31a113985089020408100f847c70f1a160400e113052c20ab52a181cd4844550205f0968fae12a5f1c242ae0408100584946ab0b0218494184150870898708101810204080fc23c3cf9b2702040161251a143844c0c00e1130e1010a106051c2571c242891838102040f5006201568d0c0f503620df5006240f503620d810c2462c21a950810b0207b9211192af500a27a80d13d40e89ebc844f5f4227ada113d4d0884cd9f3c38302f6342240f6f4222f811426514204a95c08103d40d88342a58103d40d88342c3092818e12b428d17a81f13d40d89ea07c4f6f42240810200b0928144aa0408e122435c2548d5af0a37d40f89ede84481020408a1320489540811c24486b84a91ab5fea06c48102040811c256891a14b02040811c256891a1161250214f84bc69ff503a27af2110f7a80d13d402890201f0978d8114265142548d1023a11e0d020408103d4d0884cda2041a03f08d9d0831e3e12f3e10d3e387fa80713d40389ea6844f5b4227afa113d79089ea07448103d40d8834285091061c7a040807c21a38340807c21c342841913f08f0f3e6c982f500e27a9a113d6d089ebe844f5e4227a81d13d406881871e8103d95088950c0802c24a34184842bf08f0f3e6c9fa80313d85089eca8444a860408100e847878e0d0200b0928d0a106440c242143844c101f634227b0a113d95089ea02c4f5036240807c25e7e01f0979f08f8e1e342a543020408101f847879f364e0408100e847878e0c1c2260a384855c0810200b0928d561604309283082a10e1130e10203020408101f847879f364e040802c24a3428708981801c2261c2021420c0a384ae3848512307020408114254091a2810200708982030200708101811c2571c242891838102058805101061d020408100e847878e0c0a0408e12b4302284ca284a812345020408102005083223e6c982810204080fc23c3cf9b2702005083220e11304060400e11305003844c384080c0801420c0a384ae3848512306b204081003844c101070204081142640912a8102384841d70952357020407e11e367e0403a11e0c7c23e3af84ac7db0962f81020400a10644081c0810200508303048a04081020403a11e1e383024502007089a3801c2461c226081810b02040801c2260818181023840d143080a396105436c25f6c2589604081023848512307020408114254091a281020408e12b448d0c0801c22608184841810b020407e11e367e0403a11e0c7c23e38d84147db097db0965b0928d5af60408102040810294d0884cd9f3c3830245020403e12f1a7e0403a11e0d00f84bcf8434f8e1f0204081020407e11e1e88f9b464e9401890299508896040807c23e3878b0928d0a069402894a03448102040801c2024cd9f3d02007089813a11e1e38340801c2260600708987080a30a10644081c0810200708981060a04081003844c083050201f0869f807c23e7c21a387af8102040801c22608281070204081020408101f847879f364c1810aca0400a106071426409157097aa8102045099024502007081018e122075c25f5c2548d5c0810201f0869f1c3e0408100f8434f8e1f02040801420c0d10281020400a1060688140807c25e7e01f0979f08f8e1e342a58102007089820702045095028e103450c24a8e040810201f08f8e1e342c0801c22608184141c3092c309181a612b430204081002841910206b2040807c23e387db0962f8102040801c226081810b6c25f6c25896040361051f6c25f6c2596c24a36984ae984856f309ea9e213a
  have hit : verify 40 76561193665298432 220676381742268416 2852113572167278958 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s27 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666412544 2707998384091423086) : False := by
  let c := 0x1020711a1111ab81020408a13254ad1f080513840689c20744e1e42270fa11386d089c26844266cf9e1c181228102040e103620d0aa52f08031207081b106c0861291610d4a140f11a11204086125030218496184054ab8102284a81408612986125031c256891a1e103e27081b13840f89c5e8448100584940c0ae12aae12946ad7851bc207c4e2f4224080fc23c6e05709557094a356bf840d8902040810c2528d0a58102043094a3422c24a0429f0978d3fc20744e1e4221ee101a270805120403e12f1b02284ca284a91a2047423c1a04081020709a11099b44083407e11b3a1063c7c25e7c21a7c70fe100e2708071384d089c36844e1f42270f2113840e8902040810207081b106854a854ab0a1220c38f408100f84347068100f8438685083227e11e1e7cd9305c201c4e1342270da11387d089c3c844e103a27080d1030e3d020403e10d1c86040161251a0c24215f847879f364f84018902040807423c3c706810218495485083224302040807423c3c70681005849468508322061210a1c226080f11a112040810203f08f0f3e6c9c0810201d08f0f1c183844c1408100584946850e1130e10202ae040810203f08f0f3e6c9c08100584946850e11303003844c3840428418147095a2810204080fc23c3cf9b2702040807423c3c7060e11305003844c38408184140c7095c709121460f8b5089c5884459c5e84481020408a1320489540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7f14a113885089020400e113040e0408a12a051c206891c0e101620581003844c103082838612302860408102284c8122550204709103ae12a4702d84b2b84aab848d7d3090ab53c4a844e101627080313840389c26844e1b4224081038406881871e8100f84397bf08f0f3e6c9c08102d84a57a28102b84a57c70912b0e1134702040807423c3c7068102d84a5785083220e1230e113040c085e214227080312040810203f08f0f3e6c9c0801420c883844c103030204709583811c2571c2068a184051c0b612ca612b8612386101532c20a852f081b13840589c200c4e21422408102b84a97ab8102284a8147095a24702d84b2984ae1848d4a1810204081038406881871e3e6c9c0811c244ac3844d1c0801420c883848c3844c103090830302d84bed84b2d84a65848458405285e103e240e1e4221e81020400e101460c9bf08f1b816c27b6c2596c24aa4fc0e1e4221e810200509103047423c1a05b09edb0965b092a93e11f1d02d84b2d84a6d8494f847cf843979b0828f1ab6040e90062010b02040802c21a9428181020408102040e9342213367cf0e0c09140810c202a6384895a343020408102057094a356bc28d8102040ae12946ad7c08100584940853e12f1a7e074f2110f4081020408e12b428d1023a11e0d0201d0831e3e12f3e10d3e387f480713a40389d26844e9b422408102005091061c7a0400a1220cfc23c3cf9b260ba40389d26844e9b422408103a406881871e8100184842bf08f0f3e6c9c0810028488321810028488303090850e113040607512111140801c22606384895c0801420c883844c38404140801c2260a00708103082818e12b8e122428c1c0eac4222c81020408e121068d5c0807c23e3af84ac7afea9422408102384881a3816c2595c246bd5c08102384881a38100184141c309181a612b42a7a95089d202c4e900624081020407e11e1e7cd93810238489587089a38102d84a5787091870898206042c081020070898206060408e122070c2028e053095c3091c3080a9961054297a40d89d202c4e90062408102384ad123814c2570c246a50c0801c2268e007091870898206121060605b0965b094cb0908b080a50bd207c48101f8478dc0b612cb6125527e0403a11e0d02d84b2d849549f08f8e816c2536c24a7c23e7c21cbcd841478d5b020648031008581020408612552ad1e48031206481b106c0861231610d4a140a181020408100584940ab5e146c0810203f08f1b56be040802c24a0429f0978d3f032790887a0648051011d08f068100e8418f1f0979f0869f1c3f240389920144c900e26480d1324d089936844810206481b106853d00f8434e847879f363898605946844810204080fc23c3cf9b2702040807423c3c7060e11304ae040810203f08f0f3e6c9c0810201d08f0f1c183844c147095a1479200c48194a8444b020403e11f1c3c584946c0810201d08f0f1c183848c3844c105810204080fc23c3cf9b2702040807423c3c7060e1130502184943844c38409183082a1020e0656211164081020470908346ae0403e11f1d7c2563d7e54a1120408100384080834702d84b2b848d7ab81020400e113040d1c0800c20a0e1848c0d3095a15394a844c9016264803120400e12327003848c3844c140b613db612cb61295e0c0858102040b612c5e0c0c0811c2560e184051c0a612b8612386101532c20a852e481b132405899200c48102040b612c5ead1c0a612b8612352860400e12327003848c3844c103090830302d84b2d84a65848458405285c903e24080fc23c6e05b0965b092a93f0201d08f06816c2596c24aa4f847c740b6129b61253e11f3e10e5e6c20a3c6ad8102240d88342c08102040810204480d1030e3c7cd93420e0408102040811203440c38f1f364c1c0802c21a941840d08503020408102040800c206050a956bc28d81020408102184940a152ad7c08100584940853e12f1a7e04081020408612502854ab5f02040161250214f84bc6c0807420c78f84bcf8434f8e1f02040ae24222b1ebe040a612b4302d84f6c89088b17a99624224480b122401891201c489342244da112040811203440c38f40807c21cbdf847879f364c1810b0204081020407e11e1e7cd930606053095c3080a9961054296240d891202c48100184841c0b612fb224222c520605b094cb0908b080a50b02040b6125527e040b6125527c23e3a05b0929f08f9f0872f361051e356c081020401610d4a8408581020401612502146c0807c25e3a01f0979f0870d3e3e0408162014458bd4c0808040c4021604040206201532c20a852a0685120408102984ad4a1030258484584052858100f8438fc03e11f3e10e5e6c20a3c6ad81020407901a21e367c7c08102040810201f08faf56a508f4a3501818902040810201f08faf56a478d810c2522c21a950810b02040b101a22c5ea6040406062010b02020303100a996105429503468902040b6125527e05b0929f08faf1f02040814c256a5081812c2422c20294d843c28d5b020408100584352a102160408162074458354c08101038188054a18100584046cb090854ab6040810200b086a542042c08102c79088b06a9810203c803100a9430200b0808d961210a956c081020401610d4a840858102058fa11160d53020407d0062015286040161011b2c242152ad8102040802c21a950810b02040b1b4222c1aa604080da00c402a50c0802c20236584842a55b02040817a68445ead4a1809a06c41a9a00c4809a06c41b02184a4584352a10216040810214d088840851b02053095a1816c25f62684458354ca9a112026803100c0a612b4d0062015286026803100c0b6129161011b2c242152ad266cf9e8102040810204b082a14ab499b3f0205f095ad3e11f5f0201b082ad3e12f3e11f1a7423c3c70681020403e10e1a7c7c08102c40388b14a5810204b090a50b0201f0872f361051e356c0810204081020403e10e5ead4a14a1468f81020589a1116294b02040961214a160403e10e5e6c20a3c6ad81020408102040807c21cbd5a9429428d1f02040b1b4222c5296040812c242942c0807c21cbcd841478d5b02040816c21aa52ad8102040b610d52956c08081c6c41a160408162074458354c0810a0744421605881d1165b086a94ab471e8100f84397c03e12f3e10e1afc23c3cf9b2702040817c2563d7ad8102040b610d5eb52c0814c256b6184954a18102040b61295eb52c0806c21eb458494683090850e113021420c0c140810201f0869f1c3e040811a00c402152c08100584052858100f843979b0828f1ab60408100d843c28d5b020408100f847c70f1a16040b612c4b02d84b2d84946ad53020403e10d1c3e040b61251b7c21eb6b84a57ab8102040361051e356c0810201b0828f1ab60408100d841478d5b020408102040814a0344529428d5a1871e8100f84386bf08f0f3e6c9c081020403e10e5e3c6ad8102040b61295eb52c0806c21eb4584946850e113031c2560e0408102d84b06ad5302040806c25a3c68586129030204b082ad86129861014b1c2571c20686284091a265020408100584352850286040807c25e34fc0807423c1a01f0979f0869f1c3e040810204080fc23c3d09f368c9d480512a406890204081003848c99b3e7a0403e11f1a7423c3c706055200c48100584946c00e1230e11304160400e11305003844c38409183082a1020e0408100f847c70f5f55284481020400e113040d1c0800c20a0e1848c0a15354a844a9016254803120400e12327003848c3844c10302160408612303021848e184054cb082a14b5206c4a901624081021848d4a181003844c103090830302aa5088a65848458405285810203f08f1b3f0201d08f063e11f1d02d8494f847cf843979b0828f1ab604081001840d08503020403e12f1a7e0403e12f1b00f84bcf8434f8e1f0204081001841418142a604081020408101f847879f364c1810b02043080a9961054296240d890204006121060604b0908b080a50b0201f08f8e807c23e7c21cbcd841478d5b02040807c21a7c70f8102046803100854b02040161014a160403e10e5e6c20a3c6ad8102040361051e356c0810201b0828f1ab60408100d841478d5b020408102040814a0344529428d5a1871e8100f84386bf08f0f3e6c9c081020403e10e5e3c6ad8102040b61295eb52c0806c21eb4584946850e113020e0408102d84b06ad5302040806c25a3c68586129030204b082ad86129861014b1c206851c0810201f0870d3e3e040812c20a852c08100584052858100f843979b0828f1ab6040810200b086a542042c08102584150a5810201f08faf1f0200b080a53610f0a356c0810204b090854ab60408102584842a55b02040812c242152ad8102040961210a956c081020401610d4a8408581020408102c4d088b14a102146c08101340188054a18100584046cb090854ab499b3e7a0403e12f3f00f84bcf847c69d08f0f1c1a0408100d841478d5b02040806c20a3c6ad8102040361051e356c08102040812c242152ad1c7a0403e10e1afc23c3cf9b2702040861294a86040161251a0c242143844c085083038a123048a0408100184842830302040961210a96040807c23e387c0802c20294d843c28d5b02040800c242141818100f8434fc03e11f3e10d1c3e040b612c1b02d84b2d84352df087ad5f0204081003844c105020e04081020403e11f1c3c6854b0200308283861250286040b612c4b02d84b2d84946d3090adae12f5302040806c21e146ad8102040806c25a3c685030204b082ad861014a860400e11305003844c384080c709083ae12fae1294754244afa84c953a
  have hit : verify 40 76561193665298432 76561193666412544 2707998384091423086 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s25 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666412544 2852113572167278958) : False := by
  by_cases a : v 57
  · apply stop25s26 g
    change Fits v (76561193666412544 ||| (1 <<< 57)) 2852113572167278958
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s27 g
    change Fits v 76561193666412544 (2852113572167278958 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s15 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666412544 2852113572167410030) : False := by
  by_cases a : v 17
  · apply stop25s16 g
    change Fits v (76561193666412544 ||| (1 <<< 17)) 2852113572167410030
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply stop25s25 g
    change Fits v 76561193666412544 (2852113572167410030 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s13 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666412544 2852113572184187246) : False := by
  by_cases a : v 24
  · apply stop25s14 g
    change Fits v (76561193666412544 ||| (1 <<< 24)) 2852113572184187246
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply stop25s15 g
    change Fits v 76561193666412544 (2852113572184187246 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s11 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666412544 2852113572186284398) : False := by
  by_cases a : v 21
  · apply stop25s12 g
    change Fits v (76561193666412544 ||| (1 <<< 21)) 2852113572186284398
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 21 = i) ▸ a
  · apply stop25s13 g
    change Fits v 76561193666412544 (2852113572186284398 &&& ((2^64-1) ^^^ (1 <<< 21)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 21 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s30 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668444192 2852113572186218862) : False := by
  let c := 0x10204081020400e113040d1a152b6040814c242b54c08102984b54a18102b84a57c70908346ae040e32162325502040807423c3c706810204080fc23c3cf9b261420c0c140811c2420e0450994509502810228409547090c7081ab468a0408102040801c226081a342a56c08102160588856a98102053096a94302057094af8e121068d5c0819302c464aa0408100e847878e0d020408101f847879f364c284181828102384841c08a1328a12a05020450812a8e1218e103568d1408102040807423c3c706040e0408100f847c70f5f4902c48481624640b12040810203f08f0f3e6c9c0810201d08f0f1c183844c10346854ad815102c4550212058886040a881622a5f0902c442b54c640b1212058902a20588aa984b54a181003844c140a881622aae1295f1c2420d1ab8881624440b13220588c95102851081858902040809902c4266cf9e8100f847d79d08f0f1c188143889902c46c816240807102c41c7a0403881620e5efc23c3cf9b261420c0c1408102040b081622c5eb54a1810204080fc23c3cf9b271c2420e0400a1060714265142540a040ae1295f02284ca28409547090c7081ab46884188102040b612c5ea56c08102b84bd4ab810204080fc23c3cf9b2702005083220e113040d1c08102047090ab460e040817c2563d7c081020400e113040d1a18102b848d7d3090ab52b60408102c88588b17a95b02040807423c3c706810204080fc23c3cf9b261420c0c140811c2420e047090c7081ab8a1024689940810204081003844c10346854ad8102047090834702005083038a123048a040ae12f5302b84beb84a51d50912bea13255c4230ea0408102384855a307020400a106060a0408e1035702284ca284a81234502040811c242ad1838102005083030502047081ab811426514254091a281020408a12a048d140810200708982460e040801420c0c140811c2420e045099450950246896408102b84a91ab8100f847c75f0958fb612c5eb5ec08102047081a24686040b612c5f4c242b6040ae12a474c25b4c242af984f54f109d7108c398102040801c226081a357020408e103568e0408100e847878e0d02007089a30a106060914081020400e113040d1ab8102047081ab4702040807423c3c70681003844d18508303048a04081020403a11e1e383020702040807c23e387af9632224081020407e11e1e7cd9381020403a11e1e3830708982068d5c08194a44464aa04081020407e11e1e7cd9307020450992a8e103568e520289290344810204095322213367cf40807c25e7ce847878e0d020408101f847879f364e04509507089a30a10606091083102040801c2268c18281020408100e847878e0c081c081023840d5a38100284181c50918244ca040811424609140815c2528ea84895f50992ae21187502040801420c0c12281020408100e847878e0c081c081023840d5a381020403a11e1e38340801c2268c2841818244f60408100284181824502057097aa815c25f5c2548d5f309ea9e213ae21187302040801420c0d10281020400a1060688140810201f0979f1e3a04081020408100e847879f36389860702040807423c3c706810204080fc23c3cf9b261420c0d1027ae60408100284181a20502040807c25e7c78e810204081020403a11e1e7cd8e26181c0810201d08f0f1c1a040810203f08f0f3e6c98508303440847109c988102040801420c0c1226502055095a2ea13255c4273c4230ea0408100284181a20502040801420c0d10281020403e12f3e3c7408102040810201d08f0f3e6c7130c0e0408100e847878e0d020408101f847879f364c284181a20420c4081020400a106060913281020400a10606091750992ae21187502040810200508303048993a810204081020400a1220c7cd93060847109d18810204081002841818244c9d408102040810204080142441871e3e6c9830423884e8c4081c42746204081020400a106060913275020407e11e3623884e8c1f810207109d183d020400a1220608e847831f08f8e1ebe04081020408102040807423c3cf9b260c1061c20c4081142640a0408a1320502040810201d0831e3e3c7328100284181c5099021061140ea132e2118aa122755c25ea95c0810200508303440b984f7884eb88462984adca98103884e4c40e2139e21187502040815c254bdeb981020570952f11c427262040ae12f55c4273c4230e95c081020407e11e1e7cd9381020403a11e1e383070898281003844c17109cf108c3a8e12b070207109c988114265142540a0408a10255c4273c4230ea384ae3840d143094a3430205b09eac8102040801420c0c1225902040801420c0c122b612c7ae6040b613d590204081002841818244f6040810028418182456c27ab047109c9881020408a123048994081542568ba84c957109cf108c3a810388461d408102a8489d2a8102384881d7095235702040e2118747e040e2118747c23e3af84ac7db09edb0962f810388461d408102a8489d2a8102384881d7095235703884eb88462984adcdb09edb097db09629961215a960408102384841a357020400a106060a0408a12a0502384863840d5a34502040811c2420d1ab810200508303050204509502811c2431c206ad1a281020408102040801c2464cd9f3c383020702042691110a98102054691115294302007089828e121068d5c08191a44464aa04081020404cd22213367cf0e0d020408100e3488838f1f364c284181828102384841c08a1328a12a05020450812a8e1218e103568d1083102040801c226081a381020408e121568c1c081002841818281023840d5c50812344ca040811424609140815c2528ea84895f50992ae211875020408114254091a281020408e121568c1c081002841818281023840d5c08a1328a12a048d13d81020408e103448d0c0815c2548e984855f309ea9e213ae2118730204081020450950246884188103a84c957108c3a8103984f54f109d7108c3981020408100284181824420c4081d4264ab88461d4081cc27aa7884eb88461cc081c427262040811426409140e2118aa12274aa04081c4274610c0e2118a6121735c254a60408e12145023848a384841d709557094a356be0407e11e370203f08f1b81020408114254091a23d02040801c2048c1937e11e3620c4081020450812344ca040aa12b45d4264ab88461d408101f8478dbd8102984855f309ea9e213ae2118727c25e7e0403a11e0d0201d08f068102040811c2420d1a23d020400a1034408e8478308310204081142048d1328102a84ad1750992ae211875020403a11e0cf6040a612157cc27aa7884eb88461c9f0979f08f8e1f0205b09eac816c27b6c258be04081020450950246896408102b84a91abb612c5f020408114254091a2b612fb612c7ae6040b613d5902d84f6d84b17c081020408a12a048d13d81020408a12a048d15b09eac810205709523576c27b6c258bc47109c988102d84b17c0816c258be040801420c0c140811c2420e284091a26502040ae1235eae0408a12305542568ba84c957109cf108c3a81020408e103448d0c0815c2548e984855c0e2118a612ba6121736c27b6c25f6c258a4d843d68b0928d8102040be10f5abd5c081020450992a568f808189c0c0c48102040e1306213367cf40807c23ebce847878e0c09140810205f087ad5eae0408102284c952b46c040c46060624081020309831099b3e7a0403e11f5e7423c3c706048a040810201f08f8e1ebd6c081023201888d6a9810201f08f8e1f02046403111a9be10f5abd5c0819100c464aa32018903220188ca057094c50992a568c80818840c0c43880623c40311f20188d900c44c806213367cf4081013201884cd9f8102f84b559f08faf3a11e1e383024420c40810205f0958f5eb60408102f84ac7af5b02040815c252bd5a381020403a11e1e383450918244ca040811424609140815c246bea84895f50992ae21187502040810201d08f0f1c1812281020408100e847878e0c0914081020408100e847878e0c0912c8102f84ac7db0962f5af6040816c258bd6c0815c2548e984b55f309ea9e213ae21187302040807c25e7c78e81020403e12f3e3c740810201f0979f1e3a0408102040807423c3d1020c39640817c2563ed84b17ad7ae60408100f84bcf8f1d020408102f84ad6af1e7e0408102040810a6444266cf9e44083408102f84ad6af8100e8418f1f0979f1e3847109c988102040810201d08f0f1c181226502055095a2ea13255c4273c4230ea040810205b0962f5af5cc081020403e12f3e3c708e213931020655471192ae2139e2118750207109d3981c4275c427262040810204081654144041872c5af5cc08102054405101061c23884e4c40ea132e2139e211874aa040e2139310207109d3981c4275c4272616c08103884e4c1f8100e847831f08f8ebe12d1f5c254bd5c08102040b612c5eb5eb981020450992a11c4272620408100e847878e0d14265142540a0408a1026502284ca2840957109cf108c3a8e12b448e04081020403e12f3e3c70831020750992ae2118750207109d188103884e8c408103884e8c1f8100e847831f08f8e1ebe0408102045099021061140e2118aa122755c25ea95c0816c258be040b612c5f0205b09eac816c27b6c258bc4188102040810201d08f0f1c181226502040810201d08f0f1c18122ea13255c4230ea984ad6c0e613de213ae2118a612da612b730c246a50c08102040817c2563d7ad1062040ea13255c4230ea040e613d53c4275c4230e60408102040be12b1ebd68831020750992ae2118750207309ea9e213ae21187302040810205f087ab5eb44188103a84c957108c3a8103984f54f109d7108c39810388461d40e213ae2118730207108c3a81c4275c4230e6040e21187503884eb88461cc081020408102b84a97ab52b44188103a84c957108c3a8103984f54f109d7108c390c38f4081c4230e6040e2118730207108c3a81c4275c4230e430e8102057094aa570207108c39be12b5a7c21cbdf847879f364e040e21187503884eb88461cc081020450992a10620408a13255c4230ea040e613d53c4275c4230e5140810388461d2a8102f84b47d70952f8102984b5cd7097d7095298e122561c2268e040e21187503884eb88461cc081c4230ea07109d7108c39810388461cc081c4230e6040e2118730207108c3a81c4275c4230e4d9f3d0204081c4230e4d9f8102f84ad69f08faf3a11e1e3834081c4230e6040e21187303884e788461d328102057097a9570388462a84add450992a0a106441c2461c226081848418b0928b0868156111
  have hit : verify 40 76561193665298432 76561193668444192 2852113572186218862 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s33 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668575234 2852113572186218830) : False := by
  let c := 0x1020408102040e1b0621b3e78706048a040807c21abcfc0807423c1a01f0979f0869f1c3e0408102b84a91ab53c1a0c4810205b092a93f0201d08f063e11f1c3c6f178312040ae12a4702b84aab848d4ab8100f847c7403e11f3e10e1b7c2563d7ad81020408102036c0310d9f3c3830245020403e10d5e7e0403a11e0d00f84bcf8434f8e1f02040815c2548d5a960d0624081025601889549f8100e847831f08f8e1e36f601890205709523815c2555c246a55c0807c23e3a01f08f9f0870dbe12b1ebd6c0811900c446ae0408102284c952b464040c42060621c40311e20188f900c46c80621b3e78706048a01a403106c03480620d8102052403114a3566900c41abcfc07880621e81020408a12a468811d08f068100e8418f1f0979a4031069f1c3e04a403112d2403120408102284c812255020408a132048ab84a91ab526900c43c8062406c80621b816100c4592900c44aa4fc07880621e81020408a12a468811d08f063e11f1c3c6de403120408102284c812255020408a132048ab84a91c03480620dae12aae12352ae0406c80621b3f0201d08f063e11f1d0252018894f847cf84386df0958f5eb441881020403e10d3e387c0810201f08f8e1e36040815c246a55c0807c21c36f84ac7af5b02040807c21a7c70f81020403e11f1c3c6c08102b848d4ab8100f84386df0958f5eb60408102f84ac7af5b020408100f843978f1ab60408102d84946ad530205f087adae1295ead1c0810205f0958f5eb60408102f84ac7af5b02040810204080d9a0c41abd5a95a6cf9e8100f843579d08f0f1c1a2848c12265020408100f843978f1ab604081020403e10e5e3c6ad4702040807423c3c7068a123048a040ae1235302b84a6b848d7d50912bea13255c4230ea040810204081cb60c4367cf0e0c091408100f843579f8100f84357c03e12f3e10d3e387c081020408103d6c1886cf9e1c18122810201f086af3f0201d08f06807c25e7c21a7c70f8102c94188b12c0b612cb61251b02d84b2d8496d84357ad7b02040807c21a7c70f8102b84bd540ae12fae12a46ae040b61255f02d84b2d84946d3095ade613d53c4275c4230e60408100f8434f8e1f02040807c23e3878d810205709529570201f0870dbe12b1ebd6c0810201f0869f1c3e0408100f847c70f1b02040ae12a52ae0403e10e1b7c2563d7ad8102040c880e23244a95c08100d203883579f8100d20388357c03e12f3480e20d3e387c08102040c880e23244a95a93480e24081025203889549f81025203889549f08f8e1e36f2038902040c880e23244aa01a407106d709529570201f08f8e807c23e7c21c36f84ac7af5a20c40810205f0958f5eb60408102f84ac7af5b02040807c21a7c70f81020403e11f1c3c6c08102234388354ab8100f84386df0958f5eb513281020408100f843978f1ab5140815c252bea84895f50992ae21187502040807c21a7c70f81020403e10d3e387c0816c24a3605b092db086af5af6040815c25ea95c0816c24a36984ad6f309ea9e213ae211873020408100f843978f1ab6040810201f0872f1e356c0810201f0869f1c3e0408100f847c70f5f19a4448100f847c7403e11f3e10e5e3c6ad106204081020403e10e5e3c6ad65020408100f843978f1ab72aa388c957108c3a8102040b61251ab5ec08102d84946ade613d53c4275c4230e604081020403e10e5e3c6ad65020408100f843978f1ab6284c95408102040807c21cbc78d5aca040810201f0872f1e356c50992a8102040807c21cbc78d5b02040807c21a7c70f81020403e11f1c3d7e4691120403e11f1d00f847cf843978f1ab5940810201f0869f1c3e0408100f847c70f5f51a4448100f847c7403e11f3e10e5e3c6ad8a1325420c4081020403e10e5e3c6ad81020403e10d3e387c0810201f08f8e1ebe040a65362294b0201f08f8e807c23e7c21cbc78d5aca0408100f8434f8e1f02040807c23e387af8102994d88a52c0807c23e3a01f08f9f0872f1e356c50992ae211875020450992a8102284c9540816c24abe05b0965b0928d5af60408a132550205b092af816c2596c24a356f309ea9e213ae2118728a040e213a7303884eb884e4c408102040b61251ab5eb981020408100f847c70f1ab447109c9881d4265c4273c4230e954081c4272620403e10d3f00f847cf843470f8103884e9cc0e213ae2139317c21eb6b84a97c081c427462040e213a3102d84b2d84946ad81c4275c42314c25ae6b84beb84a94c70912b4702040817c2563d7ad8102040be12b1ebd6c0810201a4051068e3e3e0408100f8438f8f1b02040a880a22a52ae0403e10e1b7c2563d7ad1062040810205f0958f5eb59408102b84a57abea13255c4230ea0408102d84357ad7b02053095ade613d53c4275c4230e60408102f84ac7af5b02040817c2563d7ad81020403481a20d5e7c7c081020409481a225527c78d810205440d11529570201f08f8dbe12b1ebd68831020408102f84ac7af5aca040815c252bd5f50992ae21187502040816c21abd6bd8102984ad6f309ea9e213ae211873020408102040a8e2222a5ead4ad1062040ea13255c4230ea040e613d53c4275c4230e604081020408153c44454bd5a95a20c4081d4264ab88461d4081cc27aa7884eb88461cc081020408102a7c888a97ab52b44188103a84c957108c3a8103984f54f109d7108c398102040815c254bd5a95b020408102a6d888a97ab52b6040a5b222295702040a9b2222a56be96c88902a6c888aa036691106d4d911152f56a56883102040810205b086af56a56b28102057097a957d4264ab88461d40810205b086af5af6040a612b5bcc27aa7884eb88461c9b3e7a0408100f847c688310201f08f8de2118750207309ea9e213ae21187302040e211872ae040e2118737c256b4f847cf843579d08f0f1c1a040810205f0958f5eb5d408102040be12b1ebd688e213a310207309ea9e213ae21187302040817c2563d7ad8102040be12b1ebd6c0810201f0868e3e3e0408100f8438f8f1b02040b610d52ae0403e10e1b7c2563d7ad10620408102d84357ad7b02053095ade613d53c4230e60408100f843471f1f02040807c21c7c78d810205b086a9570201f0870dbe12b1ebd6f109cf108c3a650204081020403e10e5e3c6ad1062040e613d53c4230e6040e213931020403e10d3e3e040e2139317c21eb57c08102040b61251a20c2d81c42314c25ae6b84bd4ab8102040807c21cbc78d5bc4273c423154256ea284c9505083220e123040e0408100f8434f8e1f02040807c21a7c70f81020403e10d3e387c0816c2583605b0965b086af5af5cc0810201f0869f1c3e040810204081142640912a56bd6c08100f843579f8100f84357c03e12f3e10d3e38788e2139310204081020403a11e1e3830244ca040aa12b45d4264ab884e788461d40810201f0869f1c3e0408100f8434f8e1f020408102040f656e21b3e78706048a040807c21abcfc0807423c1a01f0979f0869f1c3deb981020403e10d3e387c08102040810256c8886cf9e1c18122810201f086af3f0201d08f06807c25e7c21a7c70f11c4272620408102040807423c3c706048994081542568ba84c957109cf108c3a810205b0963d7302040b613d5823884e4c408100f847c70fb613db612c1b0204081020403a11e1e3830244ca040b612c1bd4264ab884e788461d4081020550913a54ae0403e11f1d7c2563ed84f6d84b2d84357ad4b020408102d84b06ad7ae6040810201f0869f1c3c47109c9881032aa388c957109cf108c3a8103884e9cc0e213ae213931020408102d84b06ad7ae6040810201f0869f1e3847109c9881d4265c4273c4230e954081c427262040e213a7303884eb884e4c2d8100f8434fc03e11f3e10d1d7c25a3eb84a97ab8102040816c258356bd73020408a1325423884e4c40810201d08f0f1c1a284ca284a81408114204ca045099450812ae2139e2118751c2568a184951c08102040807c21a7c70f1062040ea13255c4230ea040e213a310207109d188100f8434fc03e11f3e10d1c3d7c081020408a1320420c2281c423154244eab84bd52b8102d84b06c0816c25836040b612c5f02d84bed84b068831020750992a816c25f6c2583788461d53095ad81cc27bc4275c42314c25b4c256e6184961848d483081a146113
  have hit : verify 40 76561193665298432 76561193668575234 2852113572186218830 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s35 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193669099520 2852113572186218828) : False := by
  let c := 0x102040811c242ad1a2810387938878fc08100f8434f9e81020408a12a468811d08f061c3e0408100f847c70f1b02040ae12a46ae0403e10e1b7c2563d7f14a7120408102284a81224702d84361848d2a18102d84946c0ae12aae1235f4c242ad4ad81020408e121568d14080f309c43c7e040807c21a7cf408102045095234408e847830e1f02040807c23e3878d810205709523570201f0870dbe12b1ebe96138902040811425409123816c21b0c246950c0812b09c44a3605709557091afa612156a56c081020408612552851ab810204080fa64443e7870605020408a12a04860408a102551c242ad1a28099a4441afa64447932221e3e99c444793222403e12f3e10d3e793206889901448102284c95408a1328a12a468811d08f061c3e0408102047095a246852a6691120407932221e3f0201d08f063e11f1c3c6de991120408102284c81225502047090a2ae12a46ae0403e11f1d00f847cf84386df0958f5f4a64448532224699112040b132222c1b02284ca284a81224702c4c888b2d84361848d2a18102b84a91c0b132222c953222251b02d8436b84aab848d7d3090ab52b441881020403a11e0c387c08102f84ac7af8102057091af5702043091a5a612b42a56c0810201d08f061c3e040817c2563d7c08102b848d7ab81021848d2d3095a152b60408102d84357a95b02040816c21abd4ad8102040b610d5ea56c08102040814c256854ad3e7a0403e10d5e7423c3c7060502040ae1295eae040861294b1c25686284091a265020408100f843978f1ab60408102184a52a14702040807423c3c7068a123048a040ae1235f02b84beb848d4d50912bea13255c4230ea0408102384855a34502040be12b5abe0403a11e0d00f847cf843578e1f02040811c242ad1a28103d7938878fc08100f8434f9e81020408a12a468811d08f061c3e040b612c4b02d84b2d84946c0b612cb6125b610d5eb5ec08102184951a18102b84a91d3090ab8102d84946d3095d3090ade613d53c4275c4230e60408102043092a9428d5c081020403a11e1e3830281020450950243020450812a8e121568d14081020403a11e0c3878d810205709523570201f0870dbe12b1ebf8a5b8902040811425409123816c21b0c246950c0816c24a3605709557091afa612156a56c081020408612552851ab8102040807423c3c70605020408a12a04860408a102551c242ad1a28102040807423c1870f1b02040ae12a46ae0403e10e1b7c2563d7d2db1120408102284a81224702d84361848d2a1810256d888946c0ae12aae1235f4c242ad4ad81020403a11e0c3c740810256c888950a98db2224095b2222581536444550c24aa50a35702064d911192a6c80a23640d1203cd9110f408114264a8e847878e0c0a36c8890256c888960450994509502430204509902811426514204aa384855a345020408102384ad1234295b34888d9e44480f364443d0204081142548d1023a11e0c3878dbdb2224081020450990244aa0408e121455c2548d5c08100e847830e816c24a7c21c36f84ac7afa5b22242d911236c88902058d911160d8114265142540912381636444596c21b0c246950c0815c2548e058d911164ad911128d816c21b5c2555c246be984855a95a20c40810201d08f061e3a040817c2563d7c08102b848d7ab81021848d2d3095a152b60408100e847830f1d02040be12b1ebe040815c246bd5c0810c24696984ad0a95b02040816c21abd4ad8102040b610d5ea56c0810205b086af52b60408102053095a152b4f40807c21abce847878e0c0a040815c252bd5c0810c25296384ad0c50812344ca040810201f0872f1e356c08102043094a5428e0408100e847878e0d1424609140815c246be057097d7091a9aa12257d4264ab88461d40810205f0958f5eb6040810201d08f0f1c1814081020408a12a04b52a1810228409547090ab468a0408100e847830f1d020408100e847878e0c0a040f656e22543020450812a8e121568d140816c2589605b0965b0928d816c2596c24b6c21abd6bd8102043092a3430205709523a6121570205b0928da612ba61215bcc27aa7884eb88461cc08102047090ab468a0408102047095a246852c081021848d2a18102b848d7d3090ab52b60408102384855a345020408102384ad1234296040810c246950c0815c246be984855a95b020408102184954a146ae04080f9c4441c181408102284a8121810228409547090ab468a0408102b84a91ab5f2be44485f222408102a7c888a97ab8102284a8147095a246852d2f91120408102284a81224701f34888361848d2a18102b84a91c0ae12aae1235f4c242ad4ad10620408102984ad0a95b02040814c256854ad81020408102053095a152b47060502047095a18a102468994081022848c1228102b848d4d50912bea13255c4230ea0408102384855a34502040811c242ad1a28102d84357c0b612cb610d4ab5ec0814c242ae053095d3090ade613d53c4275c4230e60408102384855a345020408102384ad1234296040810c246950c0815c246be984855a95b02040811c242ad1a28102040811c256891a14b02040861234a86040ae1235f4c242ad4ad8102040810c24aa50a3570203c40d1030281020450950243020450812a8e121568d14081020570952356be5788890bc4448102054f111152f5702045095028e12b448d0a5a5e22240810204509502448e03c691106c3091a5430205709523815c2555c246be984855a95a20c408102053095a152b60408102984ad0a95b020408102053095a152b43028102384ad0c50812344ca040811424609140815c246a6a84895f50992ae21187502040811c242ad1a281020408e121568d140816c21abe05b0965b086a55af6040a61215702984ae984856f309ea9e213ae21187302040811c242ad1a28102040811c256891a14b02040861234a86040ae1235f4c242ad4ad81020408e121568d14081020408e12b448d0a58102043091a54302057091afa612156a56c081020408612552851ab8102040ae12f52ad5408071014404860403880a202551c242ad1a28102040ae12a46ad7ca7111213888902040a8e2222a5eae01c40510147095a246852d2711120408071014404891c038d2220d861234a86040ae12a4702b84aab848d7d3090ab52b44188102040a612b42a56c08102053095a152b60408102053095a152b4140811c25686284091a265020408a102468a040ae1235354244afa84c957108c3a81020408e121568d1408102047090ab468a040b610d5f02d84b2d84352ad7b02053090ab814c2574c242b7984f54f109d7108c3981020408e122428d5c081020408e12b448d0a58102043091a54302057091afa612156a56c081020470912146ae0408102047095a246852c081021848d2a18102b848d7d3090ab52b604081025206889512343020409481a22542a60408114264a9140810c24aa6384890a35702040815c2548d5af9481a24240d120408151034454bd5c03481a20d8e12b448d0a5a481a2408100d2068835123806903441b0c246950c0815c2548e05709557091afa612156a56883102040814c256854ad8102040a612b42a56c08102053095a152b6040815c25ea55c0810c25296384ad0a344ca0408102043094a5428d140815c246a6a84895f50992ae211875020408102047095a246852ad81020408e121568d140816c21abe05b0965b086a55af6040a61215702984ae984856f309ea9e213ae211873020408102184954a146ae0408102040ae12a5ead1a14b02040861234a86040ae1235f4c242ad4ad8102040810c24aa50a357020408102054c051152f568d0a58102043091a54302046c05111afa612156a56c0811901444686040812901444a854c64051204a405112c0a880a22a8612552851ab8102040a880a22a46ad7ca40512120289190144815101445500d2028836a20288a97ab46852d240512046405111c03480a20d861234a8601a405106c0a880a22a8c80a2235f4c242ad4ad10620408102984ad0a95b020408102184954ab46860408102040b610d5ead1a14b02040ae1235eae040861234b4c256854ad650204081021848d4a14ab6040ae12f4702b84beb848d4abea13255c4230ea0408102040815c254bd5a342956c0810207b285112a146ae040b610d5f02d84b2d84352ad7b02053090ab814c2574c242b7984f54f109d7108c398102040814c256854ad75020408102984ad0a95a23884e8c4081cc27aa7884eb88461cc08102053095a152b60408102984ad0a95b02065291112a18103284888852c08102d84357ab8102d84352d3095a152b44188102040b610d4ab5ec0814c242b7984f54f108c3981020408102520888217ab52950c0810205b086af4296040816c21abd5c0816c21a96984ad0a95bc4273c4230e994081020408102a34888354a14ab44188103984f54f108c398103884e4c4081c427262040816c21af5cc08102d8435288e213930b57c08102053090ad1062053096d3090b9ae12f52ae040810205b086a942956f109cf108c55095ba8a132550207109d1881c4275c4230e6040e2139310207109c988103884e9cc0e213ae213930b57c08103884e8c2d81c42314c25ae6b84bd4ab8103884e4c4081c427262040e213a7303884eb884e4c2d4b02040e213a30b607108c53096b986125531c25686284ca284a91a2041871e81020408102284a91a204187408102d84954ad3e10e1b02040810204509523440830e810205b092a95a7c21c360408102384ad0a34502040811c256851a28102040a612b42a56c08102053095a152b60408a1325502284ca284a91a204187408102047095a1468a040b612c4b02d84b2d84954ad3e10e1a20c40807c21c360403e10e1b02040807c21a383028102384ad0c50812344ca040815c246a55c081142460aa84ad1750992ae2118750201f0870d8100f8434740810204081142548d1020c3a05b0929f0870d5af6040a612b4302984ae984856f309ea9e213ae2118730207108c3a81c4275c4230e60408154244e9540814c242e6b84a94c0811c2428ab84aab84a51ab8103884e4c40e2139e21187502d84f6d84b2d84954df095ad3e10e3e10d5efc23c3cf9b81020403a1063c387c08102f84ac7af810205b086a543020570952fa612156a56c0810201d0831e1c3e040817c2563d7c08102d84352a18102b84a97d3090ab52b60408102520388950a9570203c40710f1f8040c1c40d0201a4071069f2060e2063c387c0810201f08f8e1e360408103220388c912a570201f0870dbe12b1ebe9203890901c4816101c4596c21a950c08103220388c912a816c21b5c254be984855a95a20c40810205b086af52b60408102d84357a95b02040807420c7870f81020571071158f5f0205b0928d816c24b6c21abd4ad44ca04081020403e10e5e3c6ad4502057097a9aa12257d4264ab88461d40810201f086af1c3e0408100e8418f0e1f0205b0928d816c24b6c21abd6bd8102984855c0a612ba61215bcc27aa7884eb88461cc08102053090ab52b60408102984855a95b020408100d2028834f9e1c3e040817c2563d7c08102d84352a18102a20288a97d3090ab52b44188102040816c21abd4ad6502040ae12f52afa84c957108c3a8102040b610d5eb5ec0814c242b7984f54f109d7108c398102040a612156a56c08102053090ab52b604080f103443c7c7c08102f84ac7af810205b086a5430205440d1152fa612156a568831020408102d84357a95aca040815c25ea55f50992ae21187502040816c21abd6bd8102984856f309ea9e213ae211873020408102053090ab52b44188103a84c957108c3a8103984f54f109d7108c3981020408102984855a95a20c4081d4264ab88461d4081cc27aa7884eb88461cc08102053090ab52b60408102984855a95b02040812be4444a854ab810217c888852c08101f34888352a18102a7c888a97d3090ab52b44188102040814c256854ad6502040ae12f52afa84c957108c3a8102040b610d4ab5ec0814c242b7984f54f109d7108c393e7a0408100f847c688310201f08f8de2118750207309ea9e213ae21187302040ae12a52ae040b6125537c256b4f847cf843579d08f0f1c1a040810205b086af52b5d408102040b610d5ea5688e213a310207309ea9e213ae21187302040816c21abd4ad8102040b610d5ea56c081020403e10d3e7870f810205f0958f5f0205b0928d816c24b6c21abd4ad10620408102d84357ad7b02053090ade613d53c4230e6040810201f0869f3c387c08102f84ac7af8102d84946c0b6125b610d5ea56f109cf108c3a650204081020403e10e5e3c6ad1062040e613d53c4230e6040e213931020403e10d1c3e040e2139317c21eb57c08102053090ad1062053096d3090b9ae12f52ae040810201f0872f1e356f109cf108c55095ba8a132541420c8814081020408100f843978f1ab441881032aa388c957108c3a8103984f54f109d7108c398102284c95408114264aa04081020403e10e5e3c6ad65020408100f843978f1ab6284c95083102040810201f0872f1e356b28102040807c21cbc78d5b14264ab88461d40810205b0928d5af6040816c24a356f309ea9e213ae2118728a040e21393103884e788461d4081c42726207109cf108c3a8103884e4c40b612fb612c1b0205b0960de2139e211874b52c081c4230ea0408102d84b0688310205b0960de211874b607109d7108c53096b986125531c24486040e2139310207109c9881c4273c4230e95408100f843470f8103884e4c5f087adae12a5f02040b61251ab607108c53096b9ae12fae12a531c2451c242ac384091a708d83
  have hit : verify 40 76561193665298432 76561193669099520 2852113572186218828 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s36 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668575232 2852113572185694540) : False := by
  let c := 0x102040811c206851ab810200508186050204509502811c2431c206ad1a281c226c41b03844d8836040815c2528d59f086af3f038791887a04080142068811d08f068100e8418f1f0979f0869f1c3e0408102047081a246852f089b12040816c25894fc0807423c18f847c70f1bc5e8c481020408a1320489540811c2068ab84a91ab8100f847c7403e11f3e10e1b7c2563d7f14a31388518902040810201d08f0f1c181038102284a8147081a24702d84b2d84361848d2a181020408a1320489540811c2068ab84a91c0b610dae12aae1235f4c242ad4ad81020408e103428d5c081002840c3028102284a81408e1218e103568d1406113620d80c226c41b02040ae12946acf843579f80f308c43d020400a1034408e8478340807420c78f84bcf8434f8e1f0204081023840d1234295844d8902040b184622c4a7e0403a11e0c7c23e3878dbd84624081020450990244aa0408e103455c2548d5c0807c23e3a01f08f9f0870dbe12b1ebe9611890b08c481020408100e847878e0c081c081142540a3840d123816308c4596c21b0c246950c081020450990244aa0408e103455c2548e05b086d709557091afa612156a56c0810204081020406d12221b3e78706040d1a1810204a891112a1530204081020406d12221b3e78706040e04086125531c206851ab8103244888c95404480e20381020406d12221b3e78705081860502022407101a18114265142540a0408a102551c2431c206ad1a244f22222691106a27911113488836f448890205709529815c2555c2528d59f086af3e89c4447912221e4481a2408102047090ab460e0408a12a46142068811d08f06810203689110d820d01b448886ce8418f1f0979f0869f1c3e0588911164a891121448890204709583811c2571c206891a14a89a44444f222406d12221b816c27b6224445894fc07912221e8102005081a2047423c18f847c70f1b7a2444ad122254891120648911194080142061a284c8122550204709083811c2431c2068ab84a91ab8102058891116253f0201d08f063e11f1d02d8494f847cf84386df0958f5f4a244485122246891111203888901444481a2408101b448886cf9e8100f847c69d08f0f1c181038102c44888b06c08a1328a12a051c206891c0b612fb112222cb610d861234a86b44889522444819224446502005081868a13204895408102040807423c3c706040e0408a132051c2068ab84a91c095122225b610dae12aae1235f4c242ad4ad106204081023840d5a147020403e10d5e7e0403a11e0d00f84bcf8434f8e1f02040807c23e3878d81020408e121068d5c0807c21c36f84ac7afea9462408102384881a3816c21b5c246bd5c08102384881a3816c21b0c24696984ad0a95b02040811c206ad1a1810201f086af3f0201d08f06807c25e7c21a7c70f81020403e11f1c3c6c081020470908346ae0403e10e1b7c2563d7e54a3120408102040807423c3c706040d1c0b610dae1235eae0408102040807423c3c706040d1c0b610d861234b4c256854ad81020403e10d3e387c08102b89188ac7af8102d84946c0b6125b610d5ea56c0810205b086af52b60408100f843471f1f02040ad10e22b1ebe040b61251b02d8496d84357a95a0e0408102d84357a95b020408102040a612b42a569b3e7a0403e10d5e7423c3c705081860502040810201f0872f1e356838102b84a57c7081ab8102184a52c7095c7081a18a1024689940810201f0869f1c3e04081021848d4a14b5226c48100f847c7403e11f3e10e5e3c6ad8102040807c21cbc78d5b02040810201f0872f1e356838102184a52c7081a14702040810201f0872f1e35683810201d08f0f1c142061a2848c122810205f087ad5f02053090adae12f530204709083ae12fae1294754244afa84c957108c3a810204081023840d5a342956c081002840c30281023840d5c08a1328a12a048d140810205b092af5a360408102d84b12ad1b0205f096ab3e10d5e7e0408100e847832d1b0205f096ab3e10d5f0201d0831e3e12f3e10d3e387c0810204709083568e040801420618140811c206ae0450994509502468a07a89b106c0f513620d810205709523567c21abcfc0f5e4621e8102005081a2047423c1a0403a1063c7c25e7c21a7c70f81020408114254091a25902040811c206891a1b612c4b020403e11f1c3ed84b2d84946c0817c2563ed84b2d8496d84357ad7b02040807c21a7c70f8102040807c21a7c70f4b02047081a2861254686040ae12f5502b84beb84a91d3090ab8102d84957c0b612cb61251b4c2574c242b7984f54f109d7108c39
  have hit : verify 40 76561193665298432 76561193668575232 2852113572185694540 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s34 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668575232 2852113572186218828) : False := by
  by_cases a : v 19
  · apply stop25s35 g
    change Fits v (76561193668575232 ||| (1 <<< 19)) 2852113572186218828
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 19 = i) ▸ a
  · apply stop25s36 g
    change Fits v 76561193668575232 (2852113572186218828 &&& ((2^64-1) ^^^ (1 <<< 19)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 19 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s32 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668575232 2852113572186218830) : False := by
  by_cases a : v 1
  · apply stop25s33 g
    change Fits v (76561193668575232 ||| (1 <<< 1)) 2852113572186218830
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 1 = i) ▸ a
  · apply stop25s34 g
    change Fits v 76561193668575232 (2852113572186218830 &&& ((2^64-1) ^^^ (1 <<< 1)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 1 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s37 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668444160 2852113572186087758) : False := by
  let c := 0x102040810204081c2a9c4266cf9e1c181228102040ae12f54ad4c08102184054ab8102284a8147095a24686070a9b106c0e1e5621e81c2a9c426fc23c6cfc0e1e5621e81020408a12a468811d08f068100e8418f1f0979f0869f1c3f854389c2a0c4e150e270aa71386d58902040e151a2061c7a0403e10d1cfc23c3cf9b26840f0a85138546890204081003840499b3e7a0400e113027423c3c706810204080fc23c3cf9b27020408612552843844c0850832205c46ac48100384049c00e1130e10104ae0400e10127003840428418147095a281003844c1400e1130e102031c2571c2448518381c58ac459c4aac481020400e113040c0c0811c2068a184051a14bc2a6c4e153e240e1e5621e81020400e101460c9bf08f1b3f038795887a04080142440c11d08f063e11f1c3c6f17ab138ad589c54ac481c64ac46502005083038a1320489540811c244860470914709083ae12a46ae04080fc23c6cfc0807423c18f847c740b61253e11f3e10e1b7c2563d7f14ab138ad589c54ac481c64ac46502005083038a13204895408102284c812281003840414709103ae12a4702d8496d8436b84aab848d7abe2156270a8312040810203f08f0f3e6c9c0801420c883844c10303020400e113040e0408a12a051c2068a184051c0b612cb610d86123861014b4c256854ad810204081020406154e213367cf0e0c091408102057097aa56a604080c2a0c402a55c081142540a384ad1234301854d883603cc2b10f406154e2137985621e367e03cc2b10f408102045095234408e8478340807420c78f84bcf8434f8e1ec2a1c461506230a8711855388db0ac48102030a8d1030e3d0201f0868e7e11e1e7cd934205854288c2a3448102040801c2024cd9f3d02007089813a11e1e3834081020407e11e1e7cd938102043092a9421c22604284191028d856240801c2024e0070898708082570200708093801c2021420c0a384ad140801c2260a00708987081018e12b8e122428c1c0b185622c9585624081020070898206060408e103450c2028d0a561536230a9f1203cc2b10f408102007080a3064de6158878d9f80f30ac43d020400a1220608e847831f08f8e1e36f615895b0ac4a9856240c98562328100284181c50990244aa0408e12243023848a384841d70952357020407985621e367e0403a11e0c7c23e3a05b0929f08f9f0870dbe12b1ebe9615895b0ac4a9856240c98562328100284181c50990244aa040811426409140801c2020a384881d709523812b0ac44b6c21b5c2555c246bd5c2c2b11854189020408101f847879f364e0400a106441c226081818102007089820702045095028e103450c2028e058c2b1165b086c3091c3080a5a612b42a56c0811aa44446ae0408102284c952b46a901445481a22a71111e54888faa4446d52222a9911099b3e78706048a02a403100d2a911205ea91117c08102284c8122ae12f54ad4c6a911202a403100c0861255480620152ae02a403100c08a1328a12a051c256891a154f2222a691106bea9111e5488879b54888aa644426f2a4443c6cfaa71111e5488879520688a901448102284c95408a1328a12a468811d08f06810204080aa6444266d1020d01f846ce8418f1f0979f0869f1c3d520388a900c45480e22a99111b54888faa4447952222a711115206881871e8102184954c03e12f3e10d1cfc23c3cf9b26840aa40511520688a9c4447952223ea9111b5488902040812aa4444a854ab0e101266cf9e81020403e10d3e6c9c08100f8434fa10e113027423c3c7065480e22a99111b548890202a7111071e8102284c953f08f0f3e6c9aa4031204aa91112c08102284c952b8612552843844c08508322051aa44480a900c4030204080fc23c3cf9b0e1012702040807423c3c7060e1130e10104ae02a403100c0810203f08f0f3e6c384049c00e1130e1010a106051c2568a040810203f08f0f3e6c9c0810201d08f0f1c183844c140861250e1130e102031c2571c24485183b5522258a911164aa9112154888a900c4810204080fc23c3cf9b2702005083220e113040c0c0811c2560e047095c7081a28610146852aa6911153c888faa4447952221e6d52222a991120400e1010500384083840518326f2a4443c6cfaa71111e5488879520689020408a12a468a0400e10146142440c11d08f063e11f1c3c6dea9112b5488952a44489522264a9111940810204080aa6444266cf9e1c1a0400e113021420c0e284c812255020408a132048a040548062014b1c244860400e101051c2451c2420eb84a91ab54f222407952221e81020400e101040c9bca9110f1b3f01e548887a04080142440c11d08f063e11f1d02c54888b2d8494f847cf84386df0958f5f4aa444ad522254a911225488992a4446502040807423c3c706810255488894685083038a1320489546a9112064a9111940810201d08f0f1c1a284c81228102554888946c00e1130e101051c2440eb84a91c0b152222c95522225b610dae12aae1235eae154888a900c45480e22a99111b54889020405481a2061c7a0403e10e1afc23c3cf9b2702040807423c3c7068102c54888b0685083220e113040c0c6a9112040810203f08f0f3e6c9c0810201d08f0f1c183844c1038102c54888b06c08a1328a12a051c2068a184051c0b612fb152222cb610d86123861014b4c256854ad10620408102384895a343020407e11e367e0403a11e0d00f84bcf8434f8e1f0204081020407e11e1e7cd934206040810203f08f0f3e6c9c08100284883210e113020a0408e12257003844c38404140801c20406384ae384890a30702040810c2028d0a5e95362408101f8478d9f8100e847831f08f8e1e37abd589d56ac48102384890c08e1228e121068d5c0807c23e3a01f08f9f0870dbe12b1ebfaa5589d56ac481020408100e847878e0c09140801c2020a384881a3816c24b6c21b5c246bd5c081020070898206060408e122070c2028e05b086c3091c3080a5a612b42a56c081020408610152ad1a1810203f08f1b3f0201d08f06807c25e7c21a7c70f810204081020403a11e1e7cd8e2618164a8312040810203f08f0f3e6c9c0810201d08f0f1c183844c12103946ac48100384049c00e1130e10104ae0400e11305003844c384080c7095a1460e0408102184051a14b92a6c4810203f08f1b3f0201d08f063e11f1c3c6e57ab132ad58902040861014a860400e101051c2420d1ab8100f847c7403e11f3e10e1b7c2563d7e54ab132ad589946ac48102d84946c00e1130e101040d1c0b6125b610dae1235eae04081003844c10347020400e113040e1848c0c0b610d86123861014b4c256854ad810204081020408112a3440c38f1f364c18143020407e11e367e0403e10d5f00f84bcf8434f8e1f02040807c23e3878d815c4ac4570201f0870dae25622b1ebe9895895c4ac4812c4ac44b6c21abd5c081020408101f847879f364c181816c21b0c20296984ad0a95b02040807c21a38f8f8102056a851158f5f02040b610d5eae040542062014b4c256854ad81020407951a21e367c7c08102b54688ac7af810205b086af570202a303100a5a612b42a56c08102053095a152b60408102984ad0a95b02040814c256854ad8102040a612b42a56c0810205eaa7117ab528604080aa60c402852c0810154cd88357ab810154c188052d3095a152b499b3e7a0403e11f1b00f847cf843579d08f0f1c1a0408102d84357a95b02040816c21abd4ad8102040b610d5ea56c08102040814c256854ad1c7a0403e10d5efc23c3cf9b2702040817c2563d7ad8102040b610d5eb52c0814c256b6184954a10e113021420c0c14081020403e10e5e3c6ad8102040b61251ab54c0817c21eb6b84a57ab81020408100f843978f1ab40c0810203f08f0f3e6c384049c7095838102184054c086129861014b1c2571c20686284091a26502040807c21a7c70f8102040807423c3c7060552a0c481003844c1400e1130e102468408381020408612302854d52ab120408612303021848e184054a14b52a6c4810203f08f1b3f0201d08f063e11f1d02d8494f847cf843978f1ab60408100f8434f8e1f02040810c202a50a589536240807c23e3a01f08f9f0872f1e356c081020403e10e5e3c6ad81020408100f843978f1ab40c0810203f08f0f3e6c384049838102184054c086129861014b1c206851c081020403e10e5e3c6ad8102040807c23ebc78d5b020408102040810154c188054a14ab499b3e7a0403e11f1a7423c3c706810204080fc23c3cf9b2702040861294a843844c085083038a123048a040810201f08f8e1e356c08100f843470f8102d84352df087ad5f02040861250286040b61251b4c242b6b84bd4c08102184052a181003840414709083ae12fae1294754244afa84c957108c3a8102040810c2028d0a55b020408102040e554e213367cf0e0c0a0408114204a95c081142540a384ad0a34502040816c24abd68d81020407e11e36b46c0817c25aacf843579f81020403a11e0cb46c0817c25aacf84357c0807420c78f84bcf8434f8e1fcaa1c4e5506272a8713955389cb6ac4e61562732ab1204081caa3440c38f40807c21abdf84787ad4a7cd934207954289caa3448102040801c2024cd9f3d0201f086af3a11e1e3834081020407e11e1e7cd938102040816c21abd6a5421c2260428419102e6356240e6a5622a8102f84b47d70952f5702040801c226096a5801c2261c20406384ad0c0801c2024e00708085083028e12b8e121448c1c0810207aa83100ab4686040810204081eaa9c4266cf9e1c1814081022840952b8102284a8147095a1468a07aa9b106c0f5e5621e81eaa9c426fc23c6cfc0f5e5621e81020408a12a468811d08f068100e8418f1f0979f0869f1c3fd54389eaa0c4f550e27aaa713d6d589ec2ac4f65562253e6c9a103eaa144f551a24081020400e101266cf9e81003844c09d08f0f1c1a040810203f08f0f3e6c9c081ecaac44a843844c0850832205ec6ac48100384049c00e1130e10104ae07b2ab112c00e1130e102031c256860400e10127003840428418147095c7090a2460e04081023848512307020408114254091a2810200508322050200708101811c2571c242891835902040801420c8810381020400e113040c0c0811c2068a184051a1b612c4b02040811c24289183810203f08f1b3f0201d08f063e11f1c3ed84b2d84946c08102b84a91ab8100f847c75f0958fb612cb6125b610d5eb5ec0810201f0869f1c3e040810203f08f0f3e6c9c0810201d08f0f1c1a0400e101461420c8810381020403e10d1c3d7c08102284c8122ae12f550204709103ae12fae12a46ae040810201f0869f1c3d2c081003844c103861250302047081a28612586101474c25686040b255622c4b02d84b2d84957c0b612fb612cb61251b4c2574c242b7984f54f109d7108c39
  have hit : verify 40 76561193665298432 76561193668444160 2852113572186087758 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s31 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668444160 2852113572186218830) : False := by
  by_cases a : v 17
  · apply stop25s32 g
    change Fits v (76561193668444160 ||| (1 <<< 17)) 2852113572186218830
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply stop25s37 g
    change Fits v 76561193668444160 (2852113572186218830 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s29 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193668444160 2852113572186218862) : False := by
  by_cases a : v 5
  · apply stop25s30 g
    change Fits v (76561193668444160 ||| (1 <<< 5)) 2852113572186218862
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 5 = i) ▸ a
  · apply stop25s31 g
    change Fits v 76561193668444160 (2852113572186218862 &&& ((2^64-1) ^^^ (1 <<< 5)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 5 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s39 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220676381742202880 2852113572184121710) : False := by
  let c := 0x40810200708123260e040e54162051b02040811c2560d1a18102d84b06cb090854ab6040e725223255020408102040e5446211266cf9e1c1a040809c2226c98508303050204709083811c2431c206ae0400a106071426514254091a2e543e272a1f12040816c258956c0815c2548ef84b55af3fca87c4810205b096255b0205709523be12d56be04081020400a122064cd820d01f846ce8418f1f0979f1dca86c4e54162732a913985489020403e10e5eae0403e11f1d1c2560e0403e11f1d1c2571c206891a14a1604080fc23c6cfc0807423c18f847c740b61253e11f3e10e5e6c20ab468fe5406272a0313951189ca89c4e5b52272fa913979489ca8744e541a272a05120408102284c952d4b02284aa184951a2041871e81020403e10d5eb52c0811c2568a184951bf08f0f3e6c9a123ca82c4e5406272a2313951389cb6a44e655224081020408102284a91a2041871e8100f84397bf08f0f5a7cd932302584b61848c184450a5e54362408102047095a24686040810204081020408a12a46881061c78f9b260c242456c0807c25e7e01f0979f08f8e3612d1e2c24a342f2a0713951389cb6a448102072a0d1030e3d02003090857e11e1e7cdc04e11b0612106105224e0408100e847878e0d02003088a10a106450200b0928d06121061110a1c2260a072a23108c0802c24a34184442c0861250611106105421c2261c2048c18181020408103d50d88342a5428d5c081020408103d6d4886cf9e1c8c302810204081020270889b3e787060502047090ab0e102464c1c081ee4a4464aa040810204081ea88c4224cd9f3c38340810138444d930a106060a0408e1210702384863840d5c0801420c0e284ca284a812345ea87c4f543627aa0b13d50f89ecaa44f615227b7a91204709147081ab46857a50a37d50f89edea4481020408a1320489540811c2420eb84a91ab5fea86c4f541627b2a913d854890204709583811c2571c206891a14a14f84bc69ff543a27af2910f7aa0d12040801c2464c1c081142548c2840d1023a11e0d02040810200509103266c10680fc2367420c78f84bcf8434f8e1fea80c4f540627aa2313d51389eb6a44f5f5227af2913d50e89ea8344f540a240f655222581142550c24a8d1020c38f40f65522258102384ad143092a37e11e1e7cd934247d50189ea88c4f544e27ada913d7d489ebca44f543a27aa0d13d50289020450992a8114265142548d1020c38f40f6552225807c21c2c24a35f847879f364c8faa0b13d50d89ec2a44810201f0872f570201f08f8e8e12b448c78d81020403e12f3e3c7430918b086a5061114217d50389ea89c4f5b522408103d506881871e8100184842bf08f0f3e6e02708d8309083082912702040807423c3c7068100184450850832281002841910309083088850e1130503d51188460408e12b440c222160430928308883082a10e1130e102460c0c0810204509502468a04081020407e11e1e7cd93230200708982801c2261c2048c18181020400e102464c1c08100284181828102384841c08a1328a12a048d140b1416205b1446258a2712c6d4890204081020408a12a46881061c7a04081020408a12a46881061cfc23c3cf9b2646040800c20a449c0801420c883844c140800c20a843844c3840918302b204081003844c103030204081142640912a8102384841d70952357020407e11e367e0403a11e0c7c23e3af84ac7db0962f81020400a10644081c0810200508303048a04081020407e11e1e7cd932302007089820611106042c081001844418181023840d143080a396105436c25f6c2589604081023848512307020408114254091a28100184848c0061210611106042c08101f8478d9f8100e847831f08f8e361051f6c25f6c2596c24a356bd810204081020408102040a543620d0a04893367cf0e0c091408100f84bc69f8100e84783403e12f3e10d3e387c081020404e111368919381020403a11e1e38340801c2268c28419102810200709193230200b0928d061110b02003088850e1230e11304041c0810200708982060604081003844c103030201f0869f807c23e7c21a387af8102040061110a0c0c081020400611106140b28100284181c509902455c25eaa040811426409140801c20406384881d7097d7095235702040807c21a7c70f81020403e10d3e387c0810200508303440a0408100284181a2050201f0979f807c25e7c23e3878d0a96040801c2044c1c081142540a3840d143092a38100184442c00611106105070c24b0c24606984ad0c081020400e11304041ac810201f08f8e1f6c258be0408100184441810b6c25f6c25896040361051f6c25f6c2596c24a36984ae984856f309ea9e213ae2118
  have hit : verify 40 76561193665298432 220676381742202880 2852113572184121710 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s41 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 364791569818058752 2707998384108265838) : False := by
  let c := 0x102040810028488313060a040811c244ad0c081023848909381002841910708982068e04081020408102184a51ab42bd2851b02040815c2528d5af8102040810c2528d0a50a7c25e34fc0e9e5221e810200509103047423c1a0403a1063c7c25e7c21a7c70fe9406274a0313a51189d289c4e9b5224081020408102074a1b106ab46881061c7a040161251afc23c3cf9b26442f4a0313a51189d289c4e9b5224081020408102184951a2041871e8102184951bf08f0f3e6c99181020403e11f1c3c6c0861231610d4a0c222150c081003848c99181003844d18308885810018444287091870898281003844c1400e1130e102460c2220c20a8418181d58a445902040811c2420d1ab8100f847c75f0958f5fd52a448102047091034702d84b2b848d7ab81020470910347020030828386123034c256854f52a913a50589d280c4e9446274a2713a6d4890204081020408102b84bd4ab46881061c7a0403e10e5efc23c3cf9b26460400e11347003848c3844c103088830216040800c2220c0c0811c2440e184051c0a612b8612386101532c20a852f4a1b13a5058902040810204081020408102b84bd4ab46881061c78f9b264604086123520c222860400e113040c2420c2220c0c0b612cb612996121161014a17a50f890203f08f1b816c2596c24aa4fc0807423c1a05b0965b092a93e11f1d02d84a6d8494f847cf843979b0828f1ab60408102043092a9568d0c08102040810326d4886cf9e1c8c302810204081020270889b3e787060502047095a10e102464c1c081020408102043094a356857a50a360408102b84a51ab5f020408102184a51a14a14f84bc69f8193ca443d02040801c2464c1823a11e0d0201d0831e3e12f3e10d3e387e4a03132501899288c4c944e264da91204081032502880830e3d0200b0928d7e11e1e7cd9322172501899288c4c944e264da91204081032502880830e3d0201f0868e7e11e1e7cd932302040807c23e3878d810c2462c21a94184442a1c9406264a23120070918708113230200b0928d801c2461c22608184442c0801c2260a00708987081230611106105420c0c0cac5222c81020408e121068d5c0807c23e3af84ac7afca952240810200708101068e05b09657091af5702040801c2044c1a38100184141c309181a612b42a72954899282c4c9406264a2313251389936a448102040c940a2020c38f40807c21cbdf847879f364c8c0801c2260a05b0965b094af0611106042c08102384ac1a38100184441c309181814c2570c2470c202a6584150a5c9436264a0b12040810204081032502880830e3c7cd932302043091a9061114302007089820612106111060605b0965b094cb0908b080a50b9287c48101f8478dc0b612cb6125527e0403a11e0d02d84b2d849549f08f8e816c2536c24a7c23e7c21cbcd841478d5b020408102044a0d1030e3c7cd93810201f0978d3f0201f0978d807c25e7c21a7c70f81020404e11b26441c0810204080fc23c3cf9b2646040810203f08f0f3e6c983088834302040810203f08f0f3e6c991810204080fc23c3cf9b260c2220e0401610d4a0c2220c2068428181020571291158f5f02053095a1816c27b644a4458bd4cb12912250589020030888381644a44596c252bc08581020591291162f0302984ae184054cb082a14b1286c489416240800c2220e05b097d9129116290302d84a65848458405285810205b092a93f0205b092a93e11f1d02d8494f847cf843979b0828f1ab60408100184450850302040802c24a0428d8100f84bc7403e12f3e10e1a7c7c08102c50288b17a9810204081020407e11e1e7cd9322042c0810c202a6584150a550d0a2408102c50288b1481812c2422c202942c0807c21c7e01f08f9f0872f361051e356c0810201f0978d3e3e040810204080f283443c3cf9b26848c0810204080f283443c3cf9b26460401610d4a0c222842818102058a0d1162f53020408102040816c252bcf9b26440858102184054cb082a14aa1a344810205b092a93f02d8494f847d78f8102058a0d116290302584845840529b087851ab60408100184450850302040b143a22c1aa6040810c202a50c0802c20236584842a55b02040800c222842818102058f291160d5302040861015286040161011b2c242152ad81020400611142140c08102c7d488b06a98102043080a9430200b0808d961210a956c08102003088a10a0604081636a4458354c08102184054a18100584046cb090854ab6040810200b086a542042c08102c51388b06a98102028983100a9430200b0808d961210a956c080a226c41a16040816288c458354c0810a88c44216058a231165b086a94ab60408102028683106af56a56c0810205b086af5a96040a612b5b0c24aa50c0810205b096295a96040816c258a568b0928d061210a04893367cf408102040810018415081224cd9f8102f84ad69f08faf8100d841569f0979f08f8d3a11e1e38340810201f0870d3e3e040816281c458a52c08102584852858100f843979b0828f1ab60408100d841478d5b0204081020408100f84397ab52852851a3e040816288c458a52c08102584852858100f843979b0828f1ab48c0810201b0828f1ab60408102040b610d529568e3d0201f0870d7e11e1e7d38444d938102040817c2563d7ad2302043092a906111430200b0928d06121061110a1c226042841818281020403e10d3e387c0810204081020407e11e1e7cd9322042a5810200b080a50b0201f0872f361051e356c0810201b087851ab604081020408101f847879f364c8810b0205b09625816c2596c24a356a9810201f0868e1f0205b0928dbe10f5b5c252bd5c0810201b0828f1ab6040810201b0828f1ab48c08101f847879f4e111364e04081020403e10e5e3c6ad230200b0928d061110a1c22606384ac1c0810205b0960d5aa6040961055b0c25296040061110b0c2530c24a06384ae3840d0c50812344ca04081003848c11307020403e12f1a7e0403a11e0d00f84bcf8434f8e1f0204081020407e11e1e7cd93221604081020407e11e1e7cd93230200b086a5061110a86040801c2044c8c0801c22608184442c0801c2048c18444184150830302040807c23e387afaa952240810200708113068e04006105070c246050a9aa552254a0b1204081020407e11e1e7cd932302007089820611106042c0810c24606043091c3080a9961054296a50d895282c48100184450c0061210611106060554a9114cb0908b080a50b020407e11e367e0403a11e0c7c23e3a05b0929f08f9f0872f361051e356c0810201f0869f1c3e040800c2220d0c0800c2220e00308883081a10a0604081020030828302854c0810200308883021604086101532c20a852c4a1b12040800c2220c0c096121161014a160403e11f1d00f847cf843979b0828f1ab60408100f8434f8e1f0204081020408101f847879f364c8810a96040802c202942c0807c21cbcd841478d5b02040806c20a3c6ad8102040806c20a3c6ad23020407e11e1e7d38444d9381020408100f843978f1ab48c0802c24a3418444287089810702040816c258356a98102584156c3094a58100184442c3094c3092818e103428e0408100f843869f1f02040961054296040802c202942c0807c21cbcd841478d5b02040800c22284281810204b082a14b020403e11f5e3e040161014a6c21e146ad8102040961210a956c0810204b090854ab60408102584842a55b02040812c242152ad8102040961210a956c0810204b090854ab6040810c252950c0802c24a3418484281224cd9f3d0201f0979f807c25e7c23e34e847878e0d02040806c20a3c6ad8102040806c20a3c6ad23020407e11e1e7d38444d938100184450c006121061110a1c22604284181c5091824502040806c20a3c6ad810200b0928d0b0200708113800c2420c222141818102040061110a0c0c0807c21a7e01f08f9f0868e1f0205b0960d816c2596c21a96f843d6af8102040061110a0c0c08102040807c23e3878d0a9604006105070c24a050c0816c2589605b0965b0928da61215b5c25ea60408100d843c28d5b02040961055a96040061110b0c24a050c0801c2044e00708987081018e121075c25f5c2528ea84895f50992ae2118
  have hit : verify 40 76561193665298432 364791569818058752 2707998384108265838 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s42 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2419768007956554094) : False := by
  let c := 0x40810200709182260e0408102070a1b106854a854c08102184954a18100384089c70908346ae040e325223255020408102040e1446211266cf9e1c1a040809c2226c985083030502047081a18114265142540a0408a102551c2431c206ad1a2e143e270a1b13850589c287c4e25522717a912040ae12a53023840e184a51ab42bd2851bc287c4e2f5224080fc23c6e05709557094a356bf850d89c282c4e2552240810204081142640912a56a60408e103450c2528d0a50a7c25e34ff0a1d138794887b850689020400e123260e0408a12a46142068811d08f06810204081002848819336083407e11b3a1063c7c25e7c21a7c70fe1406270a0313851189c289c4e1b52270fa913879489c28744e141a270a05120408a1325502284ca284a91a2041871e81c4aa444b00f8438584946bf08f0f3e6c9910bc280c4e1446270a271386d489c3ea44e1e52270a1d13850689c281448102184954c0861298612546881061c7a0403e10d1d02184a6184951bf08f0f3e6c991e1416270a1b120403e12f3f00f84bcf847c70f1b02184a61848c584352830888543c280c4e14462404e11b0e1232646040810203f08f0f3e6c9c0811c244ac3844d1830888581c288c4230200508322061110a1c2461c2260a040810203f08f0f3e6c9c0801420c883844c140861250e1130e102460c2220c20a84181e2d52271629116717a9120408102284c8122550204709083ae12a46ae04080fc23c6cfc0807423c18f847c75f0958f5fc52a44e21522408100384089838102284a8147081a2470200308291800c2220c20a0e1848c0a181020408a1320489540811c2440eb84a91c0b612cae12aae1235f4c242ad4f12a913850589c280c4e1446270a271386d489c3ea44e1e52270a1d13850689c281448102d84b14c08a1328a12a46881061c7a04081020408a12a46881061d02d84a4f84397bf08f0f3e6c991810204080fc23c3cf9b27020470912b0e1134702005083220e1230e113040c2220c085e2152240810204080fc23c3cf9b26460400e113040c2220c0c0811c2560e047095c7081a2861014702d84b2984ae1848e184054cb082a14bc286c4e1416270a0313851189c289c4e1b52270fa913879489c28744e141a270a0512040b612c5302284ca284a91a2041871e3e6c9918102047095a24702984ae1848d483088a181003844d1c00e1230e113040c2420c2220c0c0b612fb612cb612996121161014a17850f89038794887a040809c2220c9bf08f1b816c27b6c2596c24aa4fc0e1e5221e810200509103047423c1a05b09edb0965b092a93e11f1d02d84b2d84a6d8494f847cf843979b0828f1ab604081003848c11307020408101850d88342a542a6040810c24aa50c0801c2044e384841a35702064c291192a81020408102030a2310893367cf0e0d020404e111364c2841818281023840d0c08a1328a12a05020450812a8e1218e103568d130a1f11850d88c282c46143e24ac2912f614890205709529811c2070c2528d5a15e9428d6143e25ec29120407985221e3702b84aab84a51ab5ec286c46141624ac291204081020408a132048952b5302047081a28612946852853e12f1a7d850e88f30a443cc283448102007091930702045095230a1034408e8478340810204080142440c99b041a03f08d9d0831e3e12f3e10d3e387b0a0311850188c288c46144e236c2911f61488f30a446143a230a0d11850289020450992a8114265142548d1020c38f4095852225807c21c2c24a35f847879f364c88561406230a2311851388db0a447d85223cc2911850e88c283446140a240810c24aa6043094c3092a3440830e3d0201f0868e810c2530c24a8df847879f364c8b0a0b11850d890201f0979f807c25e7c23e3878d810c2530c2462c21a94184442a161406230a231202708d870919323020408101f847879f364e0408e122561c2268c184442c061446211810028419103088850e1230e11305020408101f847879f364e0400a106441c2260a0430928708987081230611106105420c0dac2912c61488b2f614890204081142640912a8102384841d70952357020407985221e367e0403a11e0c7c23e3af84ac7afa5852242c2912040801c2044c1c081142540a3840d1238100184148c00611106105070c246050c081020450990244aa0408e122075c2548e058c291165709557091afa612156a6561488c282c461406230a2311851388db0a447d85223cc2911850e88c283446140a24081630a4458a60450994509523440830e3d02040810204509523440830e816c2527c21cbdf847879f364c8c081020407e11e1e7cd93810238489587089a381002841910709187089820611106042c2c291204081020407e11e1e7cd932302007089820611106060408e12b0702384ae3840d143080a381630a44594c2570c2470c202a6584150a561436230a0b11850188c288c46144e236c2911f61488f30a446143a230a0d1185028902058c29116298114265142548d1020c38f1f364c8c08102384ad123814c2570c246a4184450c0801c2268e00709187089820612106111060605b097d8c291165b094cb0908b080a50ac287c480f30a443d020404e111064de6148878dc0b613db185222cb6125527e03cc2910f408100284881823a11e0d02d84f6c61488b2d849549f08f8e81630a44596c2536c24a7c23e7c21cbcd841478d5b0204080a1a4441a152a181020408102036a1110d9f3c391860502040809c2226d0a38102040810138444d9f3c3830709182260e054a1111552a11121508892a844450816228691106854a854c6a111204080a1a4441a152c0a942222a86125528604081020406d42221b3e7870605020270889b0e102271c2420d1ab89422244a1113250888c952840511420688a1c4447942223ea1111b50888a2644451122211266cf9e1c19420389014448884604080a1c4441c78fa70889b261420c0c14081020270889b260e040861294b1c206860400a1060714265142540a0408a1320502284ca28409547090c7081ab468943c888a1a44450816228791125508897a84448542224081020400a106444c182ae12a53023848a3840e184a51ab42bd2851aa1e444bd4222407942221e81020270888326f284443c6e0408e121075c2555c2528d5af50d2222840b125508890a8444a5422256a1112a5088903250888ca0400a10607142640912a56a60408e12b0702384ae3840d143094a3429429f0978d3ea1c4447942221e5081a22840512040811c242ad1c0807c25e343848c9838100f84bc6c08a1328a12a46142068811d08f0650e2222840d11f50888da84448101444888451400e1230a122064cd820d02040811c2420d1a27e11b3a1063c7c25e7c21a7c70f5080622840311444888a264446d42223ea1111e50888a1c4445081a22840512064a111194080a1a4441aae284c954080a1a4441aae284ca284a91a2041871e5081624aa11112c03e12f3e10e161251afc23c3cf9b26442a840311444888a264446d42223ea1111e50888a1c4445081a2284051204aa11112c08102284c952b861255302284aa184a6184951a2041871e8102184954c03e12f3e10d1d02047095a2861298612546fc23c3cf9b2645420588a1a44481020408612946ad7c0810c2528cf84bcfc0810c2528cf84bcf847c70f1b02040807c25e7c78e86129861231610d4a0c222150a84031144488902040807420c7870f4e11b0e1232645420388a264446d42224081014206881871e8100584946bf08f0f3e6c9c08100584946a28100584946c70912b0e113460c22215420188a224442302040807423c3c70681005849468508322061110a1c2461c22609420388a264446d42224081014206881871e8100f843473f08f0f3e6c9c0810201d08f0f1c1a04086125521420c883844c14086129861250e1130e102460c2220c20a84181b5422258a111165ea1112b50889528444819284446502005083038a1320489540811c2428a0470914709083ae12a46ad43c88901e508887a040809c2220c9bca1110f1b3f01e508887a04080142440c11d08f063e11f1d7c2563d7d2a11121508891a84448102040807423c3c70605020270889b0e102260e040b142222c5f02284ca284a8147081a2470142058816040810203f08f0f3e6c9830829181003844c1030888308283861230286b50889528444819284446502005083038a13204895408102284c81228100384080c709103ae12a4702d84f6c50888b2b84aab848d7d3090ab532a84445081622840311444888a264446d42223ea1111e50888a1c4445081a228405120408a1325502d84bec50888b14c08102b84bd4ab8a1328a12a46881061c7943c888a1c4445081a22840512040b142222c5302284ca284a91a20418740b142222cb61293e10e5efc23c3cf9b2645420388a264446d42224081014206881871e8100f84397bf08f0f3e6c9c08102950888a57a28102b84a57c70912b0e1134702040807423c3c7068102d84a5785083220e1230e113040c2220c0858542222840311444888a264446d42224081020408102284c9522041871e8100f84397bf08f0f3e6c991810204080fc23c3cf9b2702005083220e113040c2220c0c08102a50888a97ab8100384089c7095838102284a8147095c7081a2861014702d84bec50888b2984ae1848e184054cb082a14aa1a4445081622840311444888a264446d42223ea1111e50888a1c4445081a228405120408a1325502d84bec50888b14c08102b84bd4ab8a1328a12a46881061c78f9b264615088902040a942222a5eae0408a12a051c256891c0b142222ca612b86123520c2228604081020405081a2061c78f9b27020470912b0e1134702005083220e1230e113040c2420c2220c0c0b613db612fb142222cb612996121161014a1543c888fa84447942221e6d4222408102040861234a840918100384051a70888326f284443c6e040a612b436c27b628444596c24aa4fa871111e5088879420689020408a12a468a0400e11302142440c11d08f068102984ad0db09ed8a111165b092a93e11f1d02d84f6c50888b2d84a6d8494f847cf843979b0828f1ab4418
  have hit : verify 40 76561193665298432 76561193666347008 2419768007956554094 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s40 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2707998384108265838) : False := by
  by_cases a : v 58
  · apply stop25s41 g
    change Fits v (76561193666347008 ||| (1 <<< 58)) 2707998384108265838
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply stop25s42 g
    change Fits v 76561193666347008 (2707998384108265838 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s38 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2852113572184121710) : False := by
  by_cases a : v 57
  · apply stop25s39 g
    change Fits v (76561193666347008 ||| (1 <<< 57)) 2852113572184121710
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s40 g
    change Fits v 76561193666347008 (2852113572184121710 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s28 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2852113572186218862) : False := by
  by_cases a : v 21
  · apply stop25s29 g
    change Fits v (76561193666347008 ||| (1 <<< 21)) 2852113572186218862
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 21 = i) ▸ a
  · apply stop25s38 g
    change Fits v 76561193666347008 (2852113572186218862 &&& ((2^64-1) ^^^ (1 <<< 21)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 21 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s10 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2852113572186284398) : False := by
  by_cases a : v 16
  · apply stop25s11 g
    change Fits v (76561193666347008 ||| (1 <<< 16)) 2852113572186284398
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply stop25s28 g
    change Fits v 76561193666347008 (2852113572186284398 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s8 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2870127970695766382) : False := by
  by_cases a : v 54
  · apply stop25s9 g
    change Fits v (76561193666347008 ||| (1 <<< 54)) 2870127970695766382
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply stop25s10 g
    change Fits v 76561193666347008 (2870127970695766382 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s6 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193666347008 2870128039415243118) : False := by
  by_cases a : v 36
  · apply stop25s7 g
    change Fits v (76561193666347008 ||| (1 <<< 36)) 2870128039415243118
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 36 = i) ▸ a
  · apply stop25s8 g
    change Fits v 76561193666347008 (2870128039415243118 &&& ((2^64-1) ^^^ (1 <<< 36)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 36 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s45 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220676381757931520 2870128039414194542) : False := by
  let c := 0x1c42
  have hit : verify 40 76561193665298432 220676381757931520 2870128039414194542 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s47 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 364791569833787392 2726012851338338670) : False := by
  let c := 0x1c42
  have hit : verify 40 76561193665298432 364791569833787392 2726012851338338670 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s50 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575660911034368 2437782475186626926) : False := by
  let c := 0x1a42
  have hit : verify 40 76561193665298432 94575660911034368 2437782475186626926 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s52 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561399840505856 2419768076677144942) : False := by
  let c := 0x102040810204081020408a12a464499b3e78706048a04080fc23c6cfc0807423c1a01f0979f0869f1c3e040810256158855191030204080fc23c3cf9b81003848c0a708d91272b01449581a24081020400e101266cf9e81003840499d08f0f1c1a0400e10127003844c3840518508322040e0409632222357020408114264a95a39480a24a40d125388892bc44495f2224ad911254c889020450992a8114265142548c893367cf0e0c0914094d2220d812bc4443d02040807c21abc8937e11e367e04af1110f408102045095234408e8478340807420c78f84bcf8434f8e1f2901c49480624a407125448892aa4442a8c8819532224ad9112040812903440c38f40801c2028df847879f370204aa9110aa3808c22a1c246053846c8939480a24a40d125388892bc44495f2224ad91120070918708093367cf40801c2460600709187080933a11e1e3834081025548885488181013846c8870809381142541c2261c2028c2841910206220408102040810254d0884cd9f3c3830245020407e11e367e0403a11e0d00f84bcf8434f8e1f0254018806040801c2024d140801c2024e384895a39500a24a80d12040810200708093367cf40801c2024ce847878e0d0200708093801c2261c2028c284191020702040807c21a7c70f81020408a12a46091408100f843579f8100e84783403e12f3e10d3e3879581020403e10d3e387c08102384895a381002841910709182068c22a060408101f847879f3702007091824e11b068c22a8c2024c8b10841081020403e10d3e387c0810200508303440a04080fc23c6cfc0807423c1a01f0979f0869f1c3c440810201f0869f1c3e040810201f0869f1c3cac0809c2360d18454991621082102040807c21a7c70f81020400a10606881408101f8478d9f8100e84783403e12f3e10d3e3878881020403e10d3e387c081020403e10d3e3879581013846c1a308a9322c4210420408100f843470f5f020408a132048ab84bd54081020400a1220c4c1828102040801424418983050201f0869f807c23e7c21a387af81020403e10d3e3c74081020403e10d3e3c7328100284181c509902455c25ea8440810201f0868e1ebe040811426409157097aa8102b84bd540810201f0868e1ebe040811426409157097aa2b0204080fc23c3cf9b810200508322049c2360d184549916210820ad4c081020403e10d3e3879081020403480620d3e387a040310808810102038840440809a044420220406211011020408101020688404061c7a0403e10d1cfc23c3cf9b2702040807423c3c7068102284c9505083220e113040e0404611527020408100f8434f8e1e560408101f847879f368c22a4c440621084611546113200c20646184a40c080c421042040815c254bc4408101184549916210820ae040810201d08f0f1c18140809c23644384089c7095838101884208408a1328a12a051c2571c2068a184a6184051a181020400a106060914081020400e102260d1ab8102047081ab4702040807423c3c70681003844d185083030488440810200508303048a0408102284a9182450204080fc23c3cf9b81003848c12708d83264588420840810200508303048a040810200708982068d5c081023840d5a381020403a11e1e38340801c2268c284181824442040810200708982068d5c081023840d5a381020403a11e1e38340801c2268c2841818244aa044420220408102284a918245020408102040807423c3c706040d1ab8102022407101ab4702005081868114265142548c122110204080fc23c3cf9b81003848c12708d8381020408100e847878e0c091408102040807423c3c706048a040810204081142548d1020c38f40807c25e39f847879f37020408e122568e0400a106441c246093846c18827020408102040807423c3c706040d1ab8102047081ab4702005081868114265142548c12262108461132044ac0810200508303048a040810200708113068d5c081023840d5a38102040810202269110893367cf0e0d02007089a30a106060910881020400a1060609140810204509523048a0408102040810204509523440830e3c7cdc0801c246093846c19322c42104204062108210203108410810188420840ae12aae12946ad7c08101f8478d8881020404e103364c8b1084103e12f3f0204062108207a04080142068811d08f063e12f3e11f1c3c584546c081020408100e847878e0c0911081020408100e847878e0c09120403108088102040810201d08f0f1c18122110204081020403a11e1e38302442204080fc23c3cfc08102040807423c3c706048a040810204081142548d1020c38f40807c25e39f847879f106c9c08102040807423c3c7060489884211844c811810204080fc23c3cf9b27020470912b0e1134702005083220e1230e113040c2220c58454584340cb090858102040801420c881037b02040ae12a46aed84f54c0810200508322040e04081020403a11e1e3830245020404e11b224e04081003840498e0d02007080a30a10644081bd81020400a10644081c081020450990244aa0408e122075c2548d5db09ea9110204081002841910206f6040815c2548d5db09ea9810205b09ea92b020400e123040d184540c0809c2360d18455184049916210821020408100284191020622040808c2024c8b1084108101884208408101f8478d8881020230809322c421040fc081018842081e810200509103047423c18f847c70fb613db61291b020310841081020408a1320489540811c2440eb84a91ab8102031084103f0201d08f063e11f1d7c2563ed84f6d84a6d84357cb090cb082ad9212c
  have hit : verify 40 76561193665298432 76561399840505856 2419768076677144942 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s54 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76578854587596800 2419767939238191470) : False := by
  let c := 0x40810200709182260e040b21622215302040ae12a52860400e102271c2420d1ab81032b1888c954081020408102040816306c41a14a91266cf9e1c1a040809c23644985083030502047090838114265142540a0408a102551c2431c206ad1a2b183e258c1b12c605896307c4b1856258c2312fb18890202708d83815c2555c2528d59322bca851b6307c4bec6224080fc23c6e05709557094a356bec60d896302c4b1856258c2312040b1e6221e0701f84793840cd93225429f0978d3f630744b1e6221eb181a24081003848c9838102284a9185081a2047423c1a04081020400a122064cd820d01f846ce8418f1f0979f0869f1c3ec601896300c4b21622594b112058c2b10ac0810203f08f0f3e6d184549ab53020404611526ae0408a12a051c2568a184a51a1236300c4b21622594b112058c2b10ac08100f843978f161151aad4c08100584546ab8102284a8147095a2861294686c605896306c4b1846258c2712c6d88900f84bcf8438f9b263c6c08102040807423c3c70604891844c58434a83090910b6301c4b184e258db112040816303440c38f40800c24215f847879f370118454184841841489381020403a11e1e38340800c2424428419140801420c881848418444287089828102003088854502003088858e1225702184a4184441841508708987081230606040b0d2220d0b020408102040b1b2221b3e787230c0a0408165244452851c08102040809c2226cf9e1c183848c1130702ca8888aaca488964244442a6c8c889642444815c25f5c254a50c0810204081636444367cf0e0c0a0404e11b221c2044e384841a357644444b22222656111192ab080a25840d12c3888963c444b1f22258d9112c4c889622444b152225840b12c3488834295224cd9f3c38358407120408102c3888838f1f3702040b0d2220d0a553846c8930a106060a040b292222943020404e11b224e384841c0801420c0e284ca284a814081142640a045099450812a8e1218e103568d15879112c348896102c4b0f22258a9112c448897d84448163644437020400a10644093846c1c0801c2040eb84aab84a51ab26457950a36c3c8897d84448163c4443d020404e111064df8478dc0811c2420eb84aab84a51ab5f61a444b0816258a9112c44889626444b1f22258f1110f0381020408e121568d13f08f270819b2644a853e12f1a7ec3888963c4443d610344b080a2408102384855a38100f84bc68709193070201f0978d8114265142548c2840d1023a11e0d61c444b081a258f9112c6c88902040816102c40a548a2801c246142440c99b041a0408102384841a344fc2367420c78f84bcf8434f8e1f6100c4b080625909112ca4889622444b1522215b1322258d911204081020408114264a91020c38f40807c21abdf847879f368c22a4d5a9b2322240b152221581020407e11e1e7cda308a93570202308a938114265142540a384ad143094a34246c20189642444b292225840b12c5488856c3488902040807c23e3912a807c23e7c21cbc78b08a8d56a6c8c88902c5488856040807c21cbc78b08a8d570200b08a8d8114265142540a384ad143094a3436102c4b0d2225889112c4c88963644480fc23c7c25e7c21c7cd931e36040810201f08f8e1ebd5c081020450992a568ec202896103448102058d9110d9f3d0201f0979f3a11e1e38302448c2262c21a5418484885b080e25899112c6c88963e444b1e2225871112c206881871e8102040807c21abd5a9430200b08a8d061210afc23c3cf9b809c2368c22a0c2420c20a449d840512c2068902040b1b2221b3e7a04006121227423c3c70681020408114264a95a94302c5488854184848850832281020403a11e1e38340802c22a342841910309083088850e113056464448102c54888548c0802c22a34184442a28102c54888548c0802c22a34184442c70912b811c2450c2520c2220c20a843844c3840918302220408102c40d88350810b020408102c40d883428142a6c8d08902040b103620d0a0605709543080a9428d5c08195884464aac40289620344b103a258f2112c7d089636844b1342213367cf0e0c0ac8d08902ca5088a60408114254082c309481430204509902811426514204aa384855a3456207c4b103625881f12fb10890200b08a81815c2555c2528d5af0a36c40f897d88448101f8478dc0ae12aae12946ad7d881b12058aa110ac08102184a51a1161150214f84bc69fb103a258f2110f5880d12c402890201f0978d8114265142548d1023a11e0d020408102c4d0884cda2041a03f08d9d0831e3e12f3e10d3e387d880712c40389626844b1b42258fa112c7908962074481020590a1110a956142441871e810201f0868e0d0201f0870d0a10644fc23c3cf9b260ac40389626844b1b42258fa112c79089620744b101a2061c7a040810201f086af56a50c0802c22a34184842bf08f0f3e6c9d880312c8508965284481020403a11e1e383408114264a82841912b52860408100e847878e0d0200b08a8d0a106440c242143844c101b23422590a112ca5088a600708987081030828143020408101f847879f364e0408100e847878e0c1c2260a040802c22a3428708987081018e12157020408101f847879f364e040802c22a3428708981801c2261c2021420c0a384ae384851230702040811c2420d1ab810200508186050204509502811c2431c206ad1a28102c44588146c08102057094a356be05888b1029f0978d3f02c791887a04080142068811d08f068100e8418f1f0979f0869f1c3e0408102384841a357020400a1030c0a0408a12a0502384863840d5a34502c54d8836058a9b106c08102b84a51ab3e10d5e7e058f2b10f4081002840d1023a11e0d0201d0831e3e12f3e10d3e387c0810201f0979f1e3a040b21162215302040ae12a5286040810201d08f0f1c181470908346ae040cac162325502c143880e040807423c3c705081860502047081a18114265142540a0408a102551c2431c206ad1a281020408102040b1b3621b3e787230c0c140816426c442a6040815c254a50c08102040816366c4367cf0e0c0a384841a3570206561b1192a8161a1c40702040816366c4367cf0e0a1030c0a0408e1034302284ca284a81408114204aa384863840d5a345020408114254091a281020408a12a4609140815c254a605709557094a356be0408102045095024688f408102045095024689f8478d9f0979f8102040811c206ad1a23d020400a1034408e847831f0979f08f8e1e3429581020408e121568d140816262c40a36040807c21a7cf408102045095234408e847830e1f020408102b84a94a146ae040810201d08f0f1c1814081652dc452860408a102551c242ad1a281020408e121568d1408102047090ab468a0408102384855a34502040811c242891ab8102040815c254a50a357020450992a8114265142548d1020c38f40807c25e3a01f0979f0870d7e11e1e7cdc0810201f08f8d1c3e0408100e847878e0d020450992a0a106440a0408e12145023848a38485587081234e11b068c22a4e0408100f8434f8e1f02040810201d08f0f1c1812281020408102058d9b10d9f3c38302450201f0979f807c25e7c23e3878d0b02040815c25ea95a98102384ad143094a30610543020408e122568e0400a106441c2460818484184141a308aa30898122c4210420408102284a81234502040061210a460400e11305003844c384091830302040801c2048c983810200508303050204709083811426514254091a2810205aa9110aa10b02040811c256891a181011844ca8309085230204006105224e0400a106441c2260a04006105421c2261c2048c18111020408114254091a2810200708982030200708101811c2571c2428918381020408102284a81234414ac0809c2360d184549c0800c20a0d184551844c091621082102040801c2048c983810200508303050204709083811426514254091a2810207ac2b10aa10b02040811c256891a181011844ca8309085230204006105224e0400a106441c2260a04006105421c2261c2048c181810207a405101061d02040810201d08f0f1c8c3028102040807423c3c706050202708d910e102464c1c081ee444464aa0408100e847878e0d020404e11b224c284181828102284c95408e12b8e1210702005083038a1328a12a048d17a40313d20189e902c4f55222154217d20189ec24448103da8888a95c081142540a384ad12343e902c481020408100e847878e0c0912308995061210a47d2038902040800c24214f9b800c2420c20a449c08102003088851c1a040061110a1420c883844c140811c2568a00308883082a10e1130e102460c088810207a805101061d020408100e847878e0c0a0408e12b4302284ca284a812345020408102005083223e6c9828102040800c24214f9b2702005083220e11304060400e11305003844c384080c0801420c0a384ae3848512307020408114254091a281020408a12a048d14081020408100e84787a3060830e81020050818605020450992a811426514254091a20a560408101f847879f3702007081234e11b068c22a4e04006105430018484184141a308aa30898122c421041ec081020070898206060408100284181824502040061210a460400610523003848c3844c103022204081003844c101070202308a93808c22a8c226048b1084108102040801c22608181110204046113024588420840810204006105220c08881020230898122c4210420406210821020408101184549910222040808c226048b10841065020408102040810118404811266cf9e1c1a0400e113021420c0e284c81225502040800c20a440a18102284c8147090a28100384080c70914709083ae12a46ae040810200708982060444081011844c09162108210203f08f1b8102040801c226081813d020404e111064df8478d888101f8478dc0808c22a4e02308aa30898122c421040fc080c421042040810200308291060444081011844c09162108207a04062108210204062108208a0400e11302142440c11d08f063e11f1d7c2563ed84f57c0810200708982020e04081020403a11e1e3830245020400a106440a0400610523003848c3844c1010622040810028419102070202308a93808c22a8c226048b1084108102040801c22608181110204046113024588420840810204006105220c08881020230898122c4210420406210821020408101184549910222040808c226048b1084106502040807423c3c70681003844c085083038a132048954080c42104204080c421041940810201d08f0f1c1a284c81228100384089c00e1130e102031c2440eb84a91ab8102040801420c0d10211020404611526458842084080c421042040810201d08f0f1c18140809c23644384089838101884208408a1328a12a051c206891c0810202a811108082a160400e113040c20a0e04046113200c20a0c206461848c0d3095a1b613db612f5302040811c2428918381020408a12a048d14081003844c1018100384080c08e12b8e121448c18881020408e121448c1c0808c22a4e02308aa30898122c4210420408102047090a2460c44081011844c09162108210203f08f1b8102040811c242891833d020404e111064df8478d888101f8478dc0808c22a4e02308aa30898122c421040fc080c4210420408102047090a2460c44081011844c09162108207a0406210821020408a12a468a0400e11302142440c11d08f063e11f1c3e0408102045095024688440810202708d8326458842084081020408a12a048d11081020408a12a048d12a8111080881020408114254091a2110202708d838102040810204081142548d1020c38f1f3702007081234e11b06209c08102045095024689884211844c8112b02040811c256891a181011844c8030909181003844c103090830888316115026c21e16d84f6d84bed84a46ad
  have hit : verify 40 76561193665298432 76578854587596800 2419767939238191470 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s55 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262401552384 2419750347052147054) : False := by
  let c := 0x408102040810202708d832644a851ab604081242c4442b54c08102984b54a18100384089c70908346ae040ca4622325502040810204081020408102d84bd4ad1a14a91266cf9e1c1a040809c23644985083030502047090838114265142540a0408a102551c2431c206ad1a29183e248c1f1204080fc23c6d6c0815c2528ef84b55af3f2307c4810201d08f065b02057094a3be12d56be04081020400a122064cd820d01f846ce8418f1f0979f1d2306c491816248c2b124611892309c491b622403e12f3e10e3e6e040807c23e38140811c242ac384091a708d832644a85810205b09ea93f0205b09ea93e11f1d02d84a4f847cf843979b082ad1a3e4601892300c4921622408101184549ab8102d84bc6d3095ad5302040aa46222a5eae0408a12a051c2568a184a51a1232302c4918562408102040807423c3c70604891844c1848489591836240810204081020408102284a91a2041871e3e6c99181021848d483088a15b0201f0979f807c25e7c23e38d84b478b08a8d0b2301c49184e248db112040812303440c38f40800c24215f847879f370118454184841841489381020403a11e1e38340800c2424428419140802c22a341848418444287089828102003088854502003088858e1225702184a418444184150870898708123060604081003848c1130702040810200708113068d0a990d2224840b12454889222444810204081024202880830e3c7cdc0801c246093846c193225428d5b02a90888aa049091110c08154844454be484888856a9923222490911205521111553096a943020408102048d9110d9f3c3830281013846c887081138e121068d5c91111248888994844464aa42028921034490e22248f111247c88923644491322248891124548892102c490d222408114264aa05b09edb097a95a34295224cd9f3c3834840712040810243888838f1f3702040810205b097a95a342954e11b224c284181828102040816c25e356a943020404e11b224e384841c0801420c0e284ca284a814081142640a045099450812a8e1218e103568d1487911243c8897c84448123c4443d020404e111064df8478dad8101f8478dc0ae12aae129477c25aad79f90f2225f21112048f1110f4081002840d1023a11e0cb60403a11e0d02b84aab84a51df096ab5f21c4449081a248f911246c88902040812102c40a548a2801c246142440c99b041a0408102384841a344fc2367420c78f84bcf8e90d2224840b1245488922244491322248d911203f08f1f0979f0871f372101c48100284191403e12f3e11f1c0a0403e11f1d023848a38485587081234e11b064c8950b21e44481ec84447b02053090abb613d527e07b21111ec0814c242aed84f549f08f8e816c27b6c2527c23e7c21cbcd841568d1f2100c4908062490911299088902454888560408101f847879f368c22a4d5c0808c22a4e05b09edb0978da612b5aa648c88902a90888aa040be12d1f54844454bd5c0808c22a4e04509945095028e12b450c2528d09190816248a91120408102f84b47af57020408114264a95a39080a24840d1204081236444367cf40807c23ebce847878e0c0912308983090912b21a444908062488911244c88923644491f22248f11124388892103449080a240816c25ea60450994509523440830e3c7cd9323020408e12b448e053095c3091a90611142b60408100184450ab5f02003088a13e12f3f02003088a13e12f3e11f1c6c25a3c584546859080e2489911246c88923e44491e22248711124206881871e8102040a612b5aa50c0802c22a34184842bf08f0f3e6e02708da308a830908308291272101449081a240810246c8886cf9e8100f843579d08f0f1c1a0408102984ad6a943024548885418484885083228122a4442b0201b0968f161151a0c2420c222143844c1491911204091522215230200b08a8d061110a8a04091522215230200b08a8d061110b1c244ae047091430948308883082a10e1130e102460c0888102040802c22a0428d5b02040810200b08a8d0a050a38102043080a343020491a1111afa61215aa55c08194884464aa4402892203449103a248f211247d08923684491342213367cf0e0c0a48d089020408114254096a98102045095020b0c252050c081142640a045099450812a8e121568d14881f12440f89020407e11e36b6040ae129477c25aad79f9103e2408100e847832d8102b84a51df096ab5f02040810244d0884cda2041a03f08d9d0831e3e12f3e3a440d8902040815c2528d5af81005845409f0979f81005845409f0979f08f8e0b02040b613d527e040b613d527c23e3a05b0949f08f9f0872f361055a347c88071244038922684491b42248fa11247908922074481020409214222156a5685091061c7a0400a1064500f84bcf84386bf08f0f3e6c9829100e2489a11246d08923e84491e4224881d124406881871e8102040a612b5aa50c0802c22a34184842bf08f0f3e6c9c880312485089020400a10644ae0400a106454c256b54a18122a8442b0201b0968f161151a0c242143844c101923422490a1129910890200708982816c27b6c25e356a9801c2261c2040c20a050c0801c2260a00708987081018102f84b47d522111557094af8e12157020408101f847879f364e040802c22a3428708981801c2261c2021420c0a384ae384851230702040815488c454a51ab810200508186050204509502811c2431c206ad1a28102040be12d56bcfc08102f84b55af8100e8418f1f0979f1d2226c4911162058100f847c7403e11f3e10e5e6c20ab468f8102040aa45622a528d5c081002840c3028102284a81408e1218e103568d140810205b094af5a360408102d84f54ad1b0205f096ab3e10d5e7e0408102d84f54ad1b0205f096ab3e10d5f0201d0831e3e12f3e10d3e387c0810201f0979f1e3a040812422c442b54c0815482c454be057097d520b1152946ae040ca41623255024143880e040807423c3c705081860502047081a18114265142540a0408a102551c2431c206ad1a281020408e121068d5c081002840c3028102284a81408e1218e103568d14081020408a12a048d13d810205709523576c27abe040a6121576c27b6c25ea56c08102057094a356be0407e11e367c25e7e0403a11e0c7c25e7c23e38d84b478d0a560408102384855a345020403e11f5e3a04898b102c0807c21cbcd841568d1f02040814c242b54ab8102040807423c3c70605020408102d84bc6ad52860408a102551c242ad1a281020408e121568d1408102047090ab468a0408102384855a34502040811c242891ab8102040a61215aa55c08114264aa0450994509523440830e3d0201f0872f807c25e7c21c35f847879f3702040806c20ab468f81020403a11e1e383408114264a8284191028102384851408e1228e121561c2048d3846c1a308a9381020403e10d3e387c08102040807423c3c706048a040816c25ea56c0807c23e38d84b478d0b02040a612b5aa60408e12b450c2528c184150c08102384895a3810028419107091820612106105068c22a8c226048b108410
  have hit : verify 40 76561193665298432 76561262401552384 2419750347052147054 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s53 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262401552384 2419767939238191470) : False := by
  by_cases a : v 44
  · apply stop25s54 g
    change Fits v (76561262401552384 ||| (1 <<< 44)) 2419767939238191470
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 44 = i) ▸ a
  · apply stop25s55 g
    change Fits v 76561262401552384 (2419767939238191470 &&& ((2^64-1) ^^^ (1 <<< 44)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 44 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s51 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262401552384 2419768076677144942) : False := by
  by_cases a : v 37
  · apply stop25s52 g
    change Fits v (76561262401552384 ||| (1 <<< 37)) 2419768076677144942
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 37 = i) ▸ a
  · apply stop25s53 g
    change Fits v 76561262401552384 (2419768076677144942 &&& ((2^64-1) ^^^ (1 <<< 37)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 37 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s49 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262401552384 2437782475186626926) : False := by
  by_cases a : v 54
  · apply stop25s50 g
    change Fits v (76561262401552384 ||| (1 <<< 54)) 2437782475186626926
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply stop25s51 g
    change Fits v 76561262401552384 (2437782475186626926 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s59 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191623424 2437782406467150190) : False := by
  let c := 0xc42
  have hit : verify 40 76561193665298432 94575592191623424 2437782406467150190 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s61 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191754240 2437782406467149934) : False := by
  let c := 0x102040811c206855a3810201f0978d3f0201d08f06807c25e7c21a7c70f8102053090ab53036445881604086123532c20a852ec89b1364458902d84a6584852858100f847c7403e11f3e10e5e6c20a3c6ad8102040810376d1886cf9e1c1814081023840d12181023840d1408e1228e10342ad1c081020408102043094a356857a50a360408102b84a51ab5f020408102184a51a14a14f84bc69f81bbc8c43d020400a1034408e8478340807420c78f84bcf8434f8e1f02040be12b1ebe04081023840d1234302057091afa612156a7795189ba22c40b020408e103448e053095c3091a9961054297744d89ba22c4816c2596c2532c242942c08102d849549f8102d849549f08f8e816c24a7c23e7c21cbcd841478d5ade04081023840d0a357020403e12f1a7e0403a11e0d00f84bcf8434f8e1f02040a612156a606488b102c0810c246a6584150a5c913626488b1205b094cb090a50b0201f08f8e807c23e7c21cbcd841478d5b02040806c20a3c6ad8102040361051e356c08102f843d6af8102984856d7097a956aa040810201b0828f1ab41c08100e847878e0a1030d142540a0408e1035702384ae3840d0c5095450812345b426eca04081023840d0ab47020403e10d5e7e0403a11e0d00f84bcf8434f8e1f02040807c23e3878d810205709523570201f0870dbe12b1ebf6a5589020408e103448e05b086c3091a5430205709523815c2555c246be984855a95b02040810206edab10d9f3c383028102047081a24302047081a2811c2451c206855a381baa6c41b03754d8836040815c2528d59f086af3f037795887a04080142068811d08f068100e8418f1f0979f0869f1c3e0408102047081a246852eea9b12040816c25894fc0807423c18f847c70f1bbdeac48102040801420618122550204709083ae12a46ae0403e11f1d00f847cf84386df0958f5fbd2ac4de1562408102040807423c3c706040e0408a12a051c206891c0b612cb610d861234a860408102005081860489540811c2440eb84a91c0b610dae12aae1235f4c242ad4ad6f02040811c206851ab810201f086af3f0201d08f06807c25e7c21a7c70f81020403e11f1c3c6c08102b84a91ab8100f84386df0958f5f952ac48102040810201d08f0f1c181034702d84361848d2a18102d84946c0ae12aae1235f4c242ad4ad8102040b610d5ea56c081020403e10e5e3c6ad810205f087ad5f02053090adae12f52ad5408102040b610d5ea5683810201d08f0f1c142061a284a8140811c206ae047095c7081a18a12a8a102468b684dd9408102053090ab52b6040811425409140815c254a6047090c7081a2568e040810201d08f0f1c181408102f84ac7af81bc22c443020570952fa612156a56c0810204081020403a11e1eb54a11c1810381bd42c45502005083038a12a048a040ae12a5f02b84beb84a94c08114204aa384863840d12b46de040810204081020403a11e1e38302068d0a95b02040a61215aa6040ae12a5f02b84beb84a94a35702040815c25ea55aa81002840c3450950281023840d5c5095450812345b426eca04081023840d1235702040801420c0d10281020408014206181225502040810201d08f0f1c18103810228409547081a246adbc08102040810201d08f0f1c1810346ae0408a12a4702284aa2848c122da1376502040810201d08f0f1c1813781020450950245b426eca04081020403a11e1e383026f020408a12a048b684dd94081b426eca040da1376502040da137647e0403a11e0c7c23e387af8103684dd9408102005081866e0a06d09bc508132455c25ea95a981020408100e847878e0c081c0815c254be3840d5c08114204ca384ae3840d143094a34302040b613d58de04081142460916d09bb2810205709523576c27b6c258a6040be12b1f6c27b6c2596c252be584856a581020408e10344ad1c0810204081bb66c4367cf0e0c0a040811425409140811c2420e047090c7081a2568dbc081020470908346ae0408a12a0502284aa284091a2da137650206d09bb28103684dd940815c254a605709557094a356be04080fc23c6dbc08102284091a2da137647c25e7e04081b426ec8f4081002840d1023a11e0c7c25e7c23e387c08102d84f563781020450812345b426eca040815c2548d5db09edb0962f8102984855db09edb097db096293610f5a2c24a3429581020403a11e0c387c08102584150a5810204b090a50b0201f0872f361051e356c081020470912146ae04081020408612946852851b020403e10d3e7a0408102284a91a2047423c1870f8102053090ab530374c5881604086123532c20a852ee99b1374c58902d84a6584852858100f847c7403e11f3e10e5e6c20a3c6ad6f02040807423c1870f810204b082a14b02040961214a160403e10e5e6c20a3c6ad8102040ae12f52ad540810201d08f0f1c1a284a8140811c25686284aa284091a2da1376502040811c244851ab810204b082a14b02040961214a160403e10e5e6c20a3c6ad81020403a11e0c3c7408102040810201f0872f1e342a542a60408114204a9140810c24aa6384890a35702040a612156a606ed8b102c0810c246a6584150a5ddb3626ed8b1205b094cb090a50b02040b6125523a05b0929f0872f361051e356b78102040810c24aa50a35702040961054296040812c242942c0807c21cbcd841478d5b02040815c25ea55aa81020403a11e1e38345095028102384ad0c5095450812345b426eca0408102584150a55b02040811c244851ab8102053090ab5302040b61291a1604086123532c20a852ad6f02040812c20a852ad8102284a81408a12a8a102468b684dd940810204b082a14ab60408102384890a35702040a612156a6040816c252342c0810c246a6584150a55ade0408102584150a55b02045095028114255142048d16d09bb281020409610542956c081020470912146ae040814c242ad4c08102d84a468581021848d4cb082a14ab5bc0810204b082a14ab60408a1025502284aa284091a2da1376502040812c20a852ad81020408e122428d5c08102984855a9810205b0948d0b02043091a99610542956b781020409610542956c08102057097a956aa0408e12b43142548d16d09bb281020409610542956c081020408612552851ab8102053090ab5302040b61291a1604086123532c20a852ad6f020408102184954a146ae040814c242ad4c08102d84a468581021848d4cb082a14ab7684dd9408102057097a956aa0408e12b43142548e0408102d84354a55b02040812c242152ad8102040b610d4ab57c0814c242b6b84bd4ab5502040ae12f52ae040861294b1c25686284a91b78102040b610d52956ed09bc509545091b2440830e3d0206d09bb28103684dd94081b426eca040da13765020408a12a46de04509545091b2440830e8102057094a3570205b094a5be12b5a7c21cbe0408102043094a342942c0816c24aa4d841569f0979f0870d7e11e1e7cdc0810201b0828f1ab60408100f847c68e1f02040b612c5296040812c242942c0807c21cbcd841478d5ade0408100d841478d5b02040806c20a3c6ad8102040361051e356c08102f843d6af8102984856d7097a956a916d09bb28102040806c20a3c6ad6f02040806c20a3c6adda13765020408100d841478d5ade0408100d841478d5bb426eca040da137650206d09bb28102040816c21aa52ad6f02040816c21aa52adda137647cf40807c23ebe01f0979f08f8d3a11e1e383408102040361051e356b78102040806c20a3c6ad6f02057097a9810205f087ad5f02053090adae12f52dd5aa8102040361051e356ed09bc5095320a106440a040da1376502040810201b0828f1ab5baa81b426f14254c9140810205b0960d5aa6040961055b0c25296384890c0815c254a605709557094af8e1228e121561c2048d3846c1a308a938102040be12b1ebd6c0810201f0869f1c3e0408100f847c70f1b02040ae12352ae0403e10e1b7c2563d7ad6f02040817c2563d7ad8102284a91c08a12a8a123048b684dd9408102040be10f5abd5b781020450918245b426eca04081020408a10254891ab6f020408a123048b684dd94081b426eca05b09edb09629816c27b6c2596c252bd6a58103684dd940807c25e7e01f0979f08f8e1f0205b0962f816c25f6c258a4d843d68b0928d0b020408102f84ac7af5ade0408102057094af56a916d09bb28103684dd94081020408100f843978f1ab5baa81b426f14254c9140815c254a605709557094af8e122568e040da137650206d09bb2810204081b426ec8d9f3d0201f086af3a11e1e383408102040ae1295edd5aa81b426f14254c8284191070918206105070206d09bb28103684dd940816c2583605b0965b086af5a96040815c25ea95c0816c25836984ad6c3092a981020570952f5702045081328e12b450c2530c24a8c184141840d0a308aa308981
  have hit : verify 40 76561193665298432 94575592191754240 2437782406467149934 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s62 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191623168 2437782406467018862) : False := by
  let c := 0x102040811c244ad1a1810203f08f1b3f0201d08f06807c25e7c21a7c70f81b2a8442bb206c48100f84bcfc03e12f3e11f1c3c6ec803120408100584546ab5302047095a28612947021848c58454584352a10217640389b201c4d934226cda11204081002848830e3d02005091067e11e1e7cd9305b200c4810204080fc23c3cf9b2702005091060e1130486040810203f08f0f3e6c9c08014244183844c1030908503b4684481b548445500384042841812281003844c1400e1130e102031c244ae0400e113050038408184140c7095c709121460e06d621116408102b84a91ab8100f847c75f0958f5fb52844810204709103470200308283861230286040ae12a4702b84aab848d7d3090ab53b4a84481b2a8442b020400e113040c584540c0b613db612cb61295e1604081003844c103030204709103861014702984ae1848e184054cb082a14bb206c4d903e24080fc23c6e05b0965b092a93f0201d08f06816c2596c24aa4f847c740b6129b61253e11f3e10e5e3f640589b2a8442b020408612352860400e113040c2420c584540c0b61299612116115161014a6c21e146ad81020408114204a91235702040815c25ea95a98102045095024502043080a98e122568d0c0dd03620d81bbc8443d0374d0884df8478d9f81bbc8443d0204081142548d1023a11e0d0201d0831e3e12f3e10d3e387ee80b1375508857740d8902040815c2528d5af8101f8478d9f0979f8100e847831f0979f08f8e1e37740189bc2844de942240dd542215810201f0872f1e2c22a355a9810200b08a8d5702045095028e12b450c2528e043094c30918b08a8b086a542042ee80713740389ba6844ddb4226efa113779089ba074481020408103740d88355a94294285091061c7a040810201f086af56a9140807c21a382848833f08f0f3e6c982dd00626e8071374d089bb6844810206e80d1030e3d0201f0868e7e11e1e7cd938102040810c24aa55aa45020403a11e1e38284883070898243ba01c4dd34226eda11204081ba03440c38f40802c22a35f847879f364e040810200b08a8d56a91408100e847878e0a1220c1c2260818484281de34226f121137a9088aa00708987080850830245020408101f847879f364e0408100e847878e0c1c2260a040802c22a3428708987081018e12257020408101f847879f364e0408100e847878e0c1c2260a0070898708103082818e12b8e122428c1ef6a1137b1088b37bd0890204081002841818244aa0408e121075c2548d5c08101f8478d9f8100e847831f08f8ebe12b1ebf7a5089bc28448102045095024502007089828e122068e040dd5422150b020070898206105070c246050c081020400a106060912a8102384881d709523816c2595c2555c246be984855a9de54226e80b137550885774018902007089a3801c2461c2260818b08a818102f84ac7db09edb0965b094af0bbc2844dd00624081020407e11e1e7cd938102d84b17870898206060408e12b4502384ae384881c3080a3816c2594c2570c2470c202a6584150a5dd03626e81f1206ef2110f408102007080a3064df8478dc0b613db612cb6125527e06ef2110f408100284881823a11e0d02d84f6d84b2d849549f08f8e816c2596c2536c24a7c23e7c21cbc7ee80b1375508857740189020408e12b448e053095c3091a94302007089a3801c2461c226081848418b08a81816c2596c2532c2422c22a2c20294d843c28d5ade0408102043080a9568d0c08101f8478d9f8100e84783403e12f3e10d3e387c0c9542215c9036240807c25e7e01f0979f08f8e1e372401890325508856040807c23e3878b08a8d810c2462c22a2c21a950810b9201c4c900a26480713240689926844c9b4224081020408103240d88355a9429429e807c21a7423c3cf9b1c4c302ca34224081020407e11e1e7cd9381020403a11e1e383070898243020408101f847879f364e0408100e847878e0c1c2260a384855a3c900624081020407e11e1e7cd9381020403a11e1e3830708982810c24a1c2261c2048d0c0801c2464e00b0928b08a8d81020403a11e1e383070918708982061210a041c0cac4222c810205709523570201f08f8ebe12b1ebf2a508902040801c226081a38100184141c309181430205709523815c2555c246be984855a9ca542240c9542215810200708982062c22a0605b09edb0965b094af0b02040816c258bc1818102384ac1c3080a3814c2570c2470c202a6584150a5c903626481f120407e11e3702d84b2d849549f8100e8478340b612cb6125527c23e3a05b094db0929f08f9f0872f1f9202c4c95422158102043091a943020070898206121062c22a0605b094cb0908b08a8b080a53610f0a356c0810201f0869f1c3e0408100f847c70f1b02040810203f08f0f3e6c983810058435283081a102160408164484458bd4c08102184054a18102d84a57cb090854b1206c48100f847c7403e11f3e10e5e3e040161150300584545840529b087851ab60408100f8434f8e1f02040807c23e3878d81020408101f847879f364c1c0802c21a941840d0810b0204081001841418142a6040810c202a50c0802c22a06584842a5a9036240807c23e3a01f08f9f0872f1f0200b08a81802c22a2c20294d843c28d5b020408100f847c70f1ab6040806c21eb46c0802c22a9600b0928b08a8d02160408100184841810b0201f0869f807c23e7c21a387c0816c2583605b0965b086a5be10f5abe04081020408101f847879f364c1810b02040802c22a342a581001840c2c309281430205b09625816c2596c24a36984856d7097a956aa040810200b086a542042c08102584842a5810201f0872f1f0200b080a53610f0a356c081020401610d4a84085810204b090854b020403e11f5e3e040161014a6c21e146ad8102040961210a956c0810204b090854ab60408102584842a55b02040812c242152ad8102040802c21a950810b02040b134222c1aa6040809a00c402a50c0802c20236584842a55a4cd9f3d0201f08faf807c25e7c23e34e847878e0d02040806c20a3c6ad8102040361051e356c0810201b087851ab60408102040961210a9568e3d0201f0870d7e11e1e7cd938102043092a9430200b08a8d061210a1c22604284181c50950281020403610f0a356c0810205b0928d5aa6040be10f5b5c252bd5c081020407e11e1e7cd93810200b08a8d0a1c22606384ac1c0810c25206043094c3080a58e12b8e1034314255142048d16d09bb2
  have hit : verify 40 76561193665298432 94575592191623168 2437782406467018862 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s60 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191623168 2437782406467149934) : False := by
  by_cases a : v 17
  · apply stop25s61 g
    change Fits v (94575592191623168 ||| (1 <<< 17)) 2437782406467149934
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply stop25s62 g
    change Fits v 94575592191623168 (2437782406467149934 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s58 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191623168 2437782406467150190) : False := by
  by_cases a : v 8
  · apply stop25s59 g
    change Fits v (94575592191623168 ||| (1 <<< 8)) 2437782406467150190
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply stop25s60 g
    change Fits v 94575592191623168 (2437782406467150190 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s65 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701492098400512 2437782406467084654) : False := by
  let c := 0x10204081020408102064405101061c78f9b2644a8581020408102064d9110d9f3c391860502040809c236450a38102040810138444d9f3c3830709182260e065511115654911328488994a4448191a4441b02040809c2360c9911610d2a152a15394644481020401610d2a152c0ae12a8612552860408102040c9b2221b3e78706050202708d910e102271c2420d1abc8f222646911323c88995e444810058494ac0ae12aae12946ad7851b91e444caf2224080fc23c6e05709557094a356bf23488902040810c2528d0a581020404e103364c88b092950a7c25e34fe4711132788887b2206899101448102047090ab470201f0978d0e123260c11d08f06810204081003848c99b06083407e11b3a1063c7c25e7c21a7c70fc88062644031324488992a4442b926444c9b222408102064405101061c7a0403e10d1cfc23c3cf9b4611526848e440313244889926444c9b222408102064405101061c7a040161251afc23c3cf9b27011844c5849458434a918192a4442b020403e11f1c3c584546c086123161151610d4a0c222842e44031324488992a4442b01184543848c38408991810204080fc23c3cf9b2702040807423c3c7060e1130502184943844c38409183088a181003848c9c016125161151b02040807423c3c7060e1230e113040c2420c22214181cad22265611116657911206551111540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7e5491132848899464448102040807423c3c706050202708d910e102260d1c0800c20a46003088830828386123028606551111540810038408083ae12a4702d84b2b84aab848d7d3090ab5394a444c8816264a9113244889926444c9b222408102064405101061c7a0403e10e5efc23c3cf9b81003848c140b612cb61295e9c2360c9912b9100c4c91222649911326c8890204081910144041871e8100f84397bf08f0f3e6c99181003844c140b612cb61295e0c2220c58454085ca1222408102b84a97ab8100384089c7095834702040b612c5e46040b612c5e0c2220e1848c0c0b612ca612b8612386101532c20a852e46911323c889032788887a040809c2220c9bf08f1b816c27b6c2596c24aa4fc0c9e2221e81020400e113020c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e3f22058992a444c91222649911326c88993e444c9e2226471113220689910144041871e3e6e0408102064f9110f9e1c18140811c242ac384091a708d832644ac081020408102064405101061c78f9b264604086123520c222860400e113040c2420c2220c584540c0b612cb61299612116115161014a6c21e146ad810204081013840cd9322542c08100f84bc69f8100f84bc6c03e12f3e10d3e387c081020408101f847879f364d0838112a4442b020030908346115264604081020407e11e1e7cd93070200b086a506103430200b08695061210610322140c08102b88888ac7af8102984ad0c0b613db222222c5ea658888902040061032206053095c3080a943020408102d84a57932256040b61295e2c22a06584842a588d222408102d849549f8102d849549f08f8e816c24a7c23e7c21cbc7c08102040b222222c524c8958102c88888b148b08a81812c2422c22a2c20294d843c28d5b0204081020270819b2644a85810201f0978d3f0201f0978d807c25e7c21a7c70f8102040810203f08f0f3e6c9a10702a548885604006121068c22a4c8c0810204080fc23c3cf9b260e0401610d4a0c206860401610d2a0c2420c2064428181020403e11f1c3d7d549112a848890200308283800c20a0c206440a15354a4448102003081910302ca8888b2184054a18102040809c2066c9912b020030888316115032c242152d46911204080fc23c6cfc0816c25294f847c740b61253e11f3e10e5e3e04081020270819b2644ac0800c2220c584540c09612116115161014a6c21e146ad8102040807c23e3878d0b02040961210a96040807c23e387c0802c22a94d843c28d5b0204081020408101f84787ad4a7cd93420e056a9110ac0800c2420d184549918100584552c00612106103230201b0968f16125161151a140c08102040809c2066c9912a16040808c22a4c8c0800c2420e00309083081910a060408100584540851b0203f08f1b3e10d3f0201d08f063e11f3e10d1c3e040b613d5902d84f6d84b06c0b613db612cb610d4b7c21eb57c0810201f0869f1e3a0408100f847c70f1b02040810203f08f0f3e6c983810058434a830819102160408100f8434f8f1d02040807c21a7c78e8102040809c2066c9912b020403e11f1c3c584546854b0200308191800c2220c20616184940a18102d84f5640b613db612c4b02d84f6d84b2d84946d3090adae12f52ad540810201a4051068e3e3e0408100f8438f8f1b020401610d4a860401610d2a0c2424408581020584051162f5302040861015286040b61295f2c2421529a405120403e10e3f00f847cf843978f8100584540c016115161014a6c21e146ad81020407881a21e367c7c0810201f0979f1e36040802c21a950c0802c21a54184848810b02040b081a22c5ea6040810c202a50c0816c252be584842a53481a2408102d849549f816c24a7c23ebc7c0802c22a0600b08a8b080a53610f0a356c081020030909102160408161c44458354c08102184054a18100584046cb090854ab60408100184848810b02040b1e2222c1aa6040810c202a50c0802c20236584842a55b02040800c242440858102058f911160d5302040861015286040161011b2c242152ad81020400611142042c08102c6c888b06a98102043080a9430200b0808d961210a956c081020401610d4a8408581020589911160d53020404c8062015286040161011b2c242152ad8102040b610d52956c08102053095a152b60408102d84b14ad1b0204b090ad1610d4a14ac08102184954a18100584946830908546115024499b3e7a040810204046115024499b3f0205f095ad3e11f5f0201b082ad3e12f3e11f1a7423c3c70681020403e10e1a7c7c08102c20388b14a5810200b08aa50b0201f0872f361051e356c0810201b0828f1ab60408100d843c28d5b02040810204b090854ab471e8100f84386bf08f0f3e6e0408100d841478d5b02040816c21abd4ad810204b090ad4b0201b087ad161251a14aa708d912702040810205f0958f5eb4a91810218495483088a181005845468309083088850e113021420c0e284a814081020401610d2a4408581020401611502152c08100f843978f81005840529b087851ab60408100d843d68d0b02040810058434a910216040b612c4b02d84b2d84946ad53020403e10d1c3e040b61251b7c21eb6b84a57ab8102040361051e356c0810203f08f0f3e6e0408100584946852a9c236449c081020408100f843978f1ab4a91810058454683088850e113031c2560e0408102d84b06ad530204b082ad861294b02003088858612986125031c2571c20686284aa284091a2da137
  have hit : verify 40 76561193665298432 95701492098400512 2437782406467084654 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s66 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191557888 2436656506560242030) : False := by
  let c := 0x10204081020270819b2644a858102040810204081020408100584352ab5414a91266cf9e1c8836c40712040810202708d9156a914081020404e111367cf0e0a1220c4c18281020408a12a04890c08102384890938100284191070898207020408a102548a04086125531c244860400e102271c2451c2420d5a3d8f2226c6911363c889b5e444810058494ac0ae12aae12946ad7851bb1e444daf2224080fc23c6e05709557094a356bf63488902040810c2528d0a581020404e103364c88b092950a7c25e34fec711136788887b620689020408a12a468a0400e12326142440c11d08f06810204081002848819336083407e11b3a1063c7c25e7c21a7c70fd880626c4031206ca9110ac0810203f08f0f3e6d184549c0811c2568a184a6184951a123b100c4d912226c9911366c8890204081020408a12a46881061c7a040161251afc23c3cf9b27011844c5849458434a918102040161151aad4c0811c2568a184a51c086123161151610d4a0c222842ec40313644889b2a4442b01184543848c38408991810204080fc23c3cf9b2702005091060e1130502184943844c38409183088a1810204080fc23c3cf9b27020470912b0e1134702005091060e1230e113040c2420c22214181dad2226d6111166d791120408102005083030489540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7ed49113684889020408a12a048a0400e102271c2440d1c0800c20a4600308883082838612302860408102005083030489540811c2440eb84a91c0b612cae12aae1235f4c242ad4ed29113620589b2a444d912226c9911366c8890204081020408a12a46881061c7a0403e10e5efc23c3cf9b81020470912b470205b094af0e123049c2360c9912bb100c4d912226c9911366c8890204081020408a12a46881061c7a0403e10e5efc23c3cf9b26460400e11347003848c3844c1030888316115021768488902040b612c5e460400e113040c2220c0c0811c2568a047095c709103861014702d84b2984ae1848e184054cb082a14bb1a444d8f22240d9e2221e81020270888326fc23c6e05b09edb0965b092a93f036788887a04080142440c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e3f620589b2a444d912226c9911366c889b3e444d9e2226c71113620689b101448102040a612152ad540816c258a6284a91a2041871e3e6e040816c258a4140811c242ac384091a708d832644ac0810204081020408102284a91a2041871e3e6c99181021848d483088a181003844c1030908308883161150302d84b2d84a658484584545840529b087851ab604081baa4442a449c0dcd2220ddd52226e8911206e407101c0810206e40d1030e3c7d3840cd9322542ee40513720289b90344dce2226ef111377c889bb6444dd32226e89113754889bc4444dea22240dcd2220d8102057097a9422c21a955aa0a54893367cf0e441b720389b90144de22226f51112040810373888838f1f3702040802c21a942954e11b22ad522dc81a26e71113778889bbe44481020408103734888355a942942a70889b3e7870509106260c16f1911378c889037a8888aa04081020408102040802c21a94295224cd9f3c383450950244877203890206f5111152281013846c8c7091212702040810376c8886cf9e1c1a04509505083220e113040f78c8890204081020408102040dcd2220d0a54893367cf0e0c0a057094c50812a4502040802c21a542a5815c2550c24aa6384890c0810204081bb6444367cf0e0c0a0404e11b221c2044e3848a384841ab47b9e444dcd2226e791137bc88902040815c254a50a581020404e11b064c88b092958102384841d709557094a356bc28ddcf2226f7911206ef1110f408101384441937e11e370204709083ae12aae12946ad7ee69113720589bca4448102040810200508303048952b5302047091038612946852eea91137448890206ef1110f0380fc23c9c2066c991161252a14f84bc69fdce2226ef1110f6e40d1372028902040807c21abd5aa8102384ad0c50952345020408e121568e0403e12f1a1c2464c284881823a11e0db9c444dc81a26ef911376c889020408102040810c2528d0a50a548a2801c246142440c99b041a04081023848908346fc2367420c78f84bcf8434f8e1fb900c4dc80626e891137548885774c889bb644481020408102040810c24aa55aa440830e3d0201f0868e7e11e1e7cda308a93810202308a935702045095028e12b450c2530c24a8d091dc80626e8911374c889bb6444ddf2226ef1113738889b90344dc80a2408103734888355aa8103734888355c509523440830e3d037948889601f0870b0928d7e11e1e7cd9381020408114204a9123568c2262c24a2c21a548ef091137a48890375488856040807c21cbc78b08a8d56a6040802c22a355c081142540a384ad143094a3810c2530c2462c22a2c21a9418445085dc80626e891137548885602708da308a87091870811323b901c4dd32226ed911204081b903440c38f40807c21a39f847879f364e0408102043092a956a91408100e847878e0a1220c1c2260a043094c30928708987081230611143b901c4dd32226ed911204081b903440c38f40802c22a35f847879f364e040dea2222a450200b08a8d8e122561c2268e040810200b08a8d56a91408100e847878e0a1220c1c2461c22608184841844428303bda444dec2222cdef2226f591137a8889bc444481020408102040808c22a04893367cf0e0d02007089810a106060912a8102384890c08e1228e121075c2548d5ee7911206ef1110f408101384441937e11e367e06ef1110f408100284881823a11e0c7c23e3af84ac7afde92226f0911378c889037a8888aa0408100e847878e0d142540914081020403a11e1e3830281013846c887081138e122068e040dd5222150b0202308a93061052302007089820611106105070c246050ef591137a8889bc444481020403a11e1e38340801c226042841818244aa04081020403a11e1e383024502007081018e122075c2548e05b09edb0965709557091afa612156a7794889b902c4dd52226e8911374c889bb6444ddf2226ef1113738889b90344dc80a2408102057097a956aa040815c25ea55c509523440830e3d02040810204509523440830e816c2527c21cbdf847879f37b901c481037a8888a9140815c252be384895a3810028488340b612cb61295e1c246093846c1932257720189ba2444dd32226ed911377c889bbc444dce2226e40d1372028902040815c25ea55aa8102057097a957142548d1020c38f40810204081142548d1020c3a05b0949f0872f7e11e1e7cd9323020408101f847879f364e0408e122561c2268e040b61295e1c2461c226081844418b08a810bbc2444dc806240808c22a4e05b09edb0962f23020408101f847879f364e040b612c5e1c226081844418181020570952f5702045095028e12b4502007081138e12b8e122070c2028e05b097db09653095c3091c3080a9961054297734889b9e444ddf2226ef1110f6ed9112040808c22a048c0801c2028d384441937e11e3702053095a1b613db612cb6125527f738889bbc4443db903448102045095234502007089810a1220608e8478340814c25686d84f6d84b2d849549f08f8e816c27b6c2596c2536c24a7c23e7c21cbc7ee40b13754889ba2444dd32226ed911377c889bbc444dce2226e40d13720289bc4444dea22240816c258be057097d3090a956aa0408e1215702d84bed84b14c509523440830e3c7cdee407120400a1220d02d84bed84b14828102384890c08e1228e121561c2048d3846c1932257720189ba2444dd32226ed911377c889bbc444dce2226e40d1372028902040815c25ea55aa8102057097a957142548d1020c38f1f364c8c08102384ad123814c2570c246a4184450c0801c2268e00709187089820612106111062c22a0605b097db0965b094cb0908b08a8b080a53610f0a356b7
  have hit : verify 40 76561193665298432 94575592191557888 2436656506560242030 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s64 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191557888 2437782406467084654) : False := by
  by_cases a : v 50
  · apply stop25s65 g
    change Fits v (94575592191557888 ||| (1 <<< 50)) 2437782406467084654
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 50 = i) ▸ a
  · apply stop25s66 g
    change Fits v 94575592191557888 (2437782406467084654 &&& ((2^64-1) ^^^ (1 <<< 50)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 50 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s67 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191557632 2437782406467084398) : False := by
  let c := 0x4081020400a1220c4c182810200708982070204709121811c2451c2420d5a381020408102b84a51ab5e146c08102057094a356be040802c24a5429f0978d3f036798887a04080142440c11d08f068100e8418f1f0979f0869f1c3f660189b300c48101184549c0861298612546848ecc0312040810203f08f0f3e6c9c0161251610d2a460408612947005845458435283088a10bb300c481b30ac42b003848c3840899181003844c1400e1130e102460c222860400e11347003848c3844c1030908308885060606d631116408102b84a91ab8100f847c75f0958f5fb52c44810204709103470200308283861230286040ae12a4702b84aab848d7d3090ab53b4ac44d981626cc2b136611890204080fc23c3cf9b81003848c12708d832644ac0810204080fc23c3cf9b26460400e113040c2220c58454085810200308883030204709103861014702984ae1848e184054cb082a14bb306c4d983e24080fc23c6e05b0965b092a93f0201d08f06816c2596c24aa4f847c740b6129b61253e11f3e10e5e3f660589b30ac4d9846240810204081020408a12a46881061c78f9b8100384091a708d832644ac0800c222860030908308883161150302d84a658484584545840529b087851ab604081020404e103364c8950b0204081020408102040810200b086a556a8295224cd9f3c39106dd80e24081020404e11b22ad5228102040809c2226cf9e1c142441898305020408114254091218102047091212702005083220e113040e0408114204a9140810c24aa6384890c0801c2044e3848a384841ab47bb07c4dd83626ec1f137bd8890200b09295815c2555c2528d5af0a37760f89bdec448101f8478dc0ae12aae12946ad7eec1b120408102184a51a14b02040809c2066c991161252a14f84bc69fdd83a26ef3110f6ec0d1204081142548d140801c2464c284881823a11e0d02040810200509103266c10680fc2367420c78f84bcf8434f8e1fbb00c4dd806240dd85621581020407e11e1e7cda308a938102384ad143094c3092a34247760189bb08c4dd84e26edb112040810204081142548d1020c38f40802c24a35f847879f364e0230898b0928b086952302040802c22a355a98102384ad143094a3810c2462c22a2c21a9418445085dd80626ec23137615885602308a87091870811323020408101f847879f364e0400a1220c1c2260a0430928708987081230611143020408101f847879f364e0408e122561c2268e0400a1220c1c2461c22608184841844428303bdac44dec6222cdef6224081020400a106060912a8102384841d70952357020407e11e367e0403a11e0c7c23e3af84ac7afde96226f0b112040811425409140801c2044e384881a38100184148c00611106105070c246050c081020400a106060912a8102384881d709523816c2595c2555c246be984855a9de56226ec0b13761589bb08c4dd84e26edb112040810204081142548d1020c38f40807c21cbdf847879f37020408e122568e040b61295e1c246093846c1932257760189bb08c4dd84e26edb112040810204081142548d1020c38f40807c21cbdf847879f364c8c0801c2268e007091870898206111062c22a042ef0b112040816c258bc8c0801c22608184441818102384ad1408e12b8e122070c2028e05b09653095c3091c3080a9961054297760d89bb07c481bbcc443d020404e111064df8478dc0b613db612cb6125527e06ef3110f408100284881823a11e0d02d84f6d84b2d849549f08f8e816c2596c2536c24a7c23e7c21cbc7eec0b13761589bb08c4dd84e26edb11377d889bbcc44dd83a26ec0d1376028902040814c242a55aa8102d84b14c509523440830e3c7cdc08102d84b1482810238485587081234e11b064c89581020408102040810204509523440830e3c7cd932302043091a9061114302007089820612106111062c22a0605b0965b094cb0908b08a8b080a53610f0a356b781020400e123044c1c08102040802c21a542a542a6040810c24aa50c0801c2044e384841a357020408102057094a356bc28d8102040ae12946ad7c0810058494a853e12f1a7e064f3110f408102007091930608e8478340807420c78f84bcf8434f8e1f9300c4c9806240c985621581020407e11e1e7cda308a934247260189020408101f847879f364e00b0928b08695230200b08a8d802c22a2c21a9418445085c9806240c9856215801c2461c2044c8c0801c2260a007089870812306111430200b08a8d801c2461c22608184841844428303032b1888b2040815c2548d5c0807c23e3af84ac7afca962240810200708113068e04006105070c246050c0815c2548e05709557091afa612156a72958899302c4c9856264c23120408101f847879f370205b094af4e11b064c89581020408101f847879f364c8c0816c252bc1844418b08a810b020408e12b068e04006111070c24606053095c3091c3080a9961054297260d899307c48101f8478dc0b612cb6125527e0403a11e0d02d84b2d849549f08f8e816c2536c24a7c23e7c21cbc7e4c0b132615899308c4810204081032602880830e3c7cdc0801c2048d3846c1932256040061114300184841844418b08a81816c2532c2422c22a2c20294d843c28d5b02040807c21a7c70f810202308a932302003081a1800c2420c2064428181020591311162f530204086101528604016115032c242152c4c1b120403e11f1d00f847cf843978f8100584540c016115161014a6c21e146ad81020403e10d3e387c081011845499181001840d0c0061210610322140c081020400610322050a98102043080a9430200b08a81961210a96a60d890201f08f8e807c23e7c21cbc7c0802c22a0600b08a8b080a53610f0a356c0810201b087851ab6040808c22a4c8c0800c2064600b0928b08a8d0a0604081001840c885030201f0869f807c23e7c21a387c0816c2583605b0965b086a5be10f5abe04081001840c8810b02040802c22a342a581001840c2c309281430205b09625816c2596c24a36984856d7097a956aa0408100184848810b02040961210a96040807c21cbc7c0802c20294d843c28d5b02040800c24244085810204b090854b020403e11f5e3e040161014a6c21e146ad8102040961210a956c0810204b090854ab60408102584842a55b02040812c242152ad8102040961210a956c0810200b086a50a56040061210a8c22a04893367cf40807c23ebe01f0979f08f8d3a11e1e38340810201b0828f1ab60408101f847879f3702040802c24a342954e11b224e0400611143001848418444287089810a10607142540a0408100d843c28d5b02040816c24a356a98102f843d6d7094af57020404e11b224e040061110a1c22606384ac1c0810c25296043094c3092818e12b8e1034314255142048d16d09bb2
  have hit : verify 40 76561193665298432 94575592191557632 2437782406467084398 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s63 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191557632 2437782406467084654) : False := by
  by_cases a : v 8
  · apply stop25s64 g
    change Fits v (94575592191557632 ||| (1 <<< 8)) 2437782406467084654
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply stop25s67 g
    change Fits v 94575592191557632 (2437782406467084654 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s57 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592191557632 2437782406467150190) : False := by
  by_cases a : v 16
  · apply stop25s58 g
    change Fits v (94575592191557632 ||| (1 <<< 16)) 2437782406467150190
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply stop25s63 g
    change Fits v 94575592191557632 (2437782406467150190 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s68 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193682075648 2419768007957668206) : False := by
  let c := 0x40810200709182260e04081020401610d2a152a153020408612552860400e102271c2420d1ab81034c9888c9540810204081020408100584352852a4499b3e78706810202708d91261420c0c140811c206860450994509502810228409547090c7081ab468b460f89a306c4d183e2697b112040161252b02b84aab84a51ab5e146e8c1f134bd8890203f08f1b815c2555c2528d5afd18362408102043094a3429604081013840cd93222c24a5429f0978d3fa30744d1e6221ed181a24081003848c9838102284a9185081a2047423c1a04081020400a122064cd820d01f846ce8418f1f0979f0869f1c3f460189a300c481a30ac42b0204080fc23c3cf9b461152702047095a2861298612546848e8c0313461189a309c4d1b6224081020408102284a91a2041871e8100584946bf08f0f3e6c9c046113161251610d2a460408100584546ab5302047095a28612947021848c5845458435283088a10ba300c4d1846268c2b10ac0461150e1230e1022646040810203f08f0f3e6c9c0801420c883844c140861250e1130e102460c22286040810203f08f0f3e6c9c0811c244ac3844d1c0801420c883848c3844c103090830888506074b5889a58c4459a5ec4481020408a1320489540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7e94b113485889020400e102260e0408a12a051c206891c0800c20a4600308883082838612302860408102284c8122550204709103ae12a4702d84b2b84aab848d7d3090ab53a4ac44d1816268c2b13461189a309c4d1b6224081020408102284a91a2041871e8100f84397bf08f0f3e6e040811c244ad1c0801420c883848c12708d832644ae8c0313461189a309c4d1b6224081020408102284a91a2041871e8100f84397bf08f0f3e6c99181003844d1c00e1230e113040c2220c58454085d21622408102d84b179181003844c10308883030204709583811c2571c2068a184051c0b612ca612b8612386101532c20a852e8c1b13460f89034798887a040809c2220c9bf08f1b816c27b6c2596c24aa4fc0d1e6221e810200509103047423c1a05b09edb0965b092a93e11f1d02d84b2d84a6d8494f847cf843978fd1816268c2b13461189a309c4d1b62268fb113479889a30744d181a268c0512040b612c5302284ca284a91a2041871e3e6e040801420c88140811c242ac384091a708d832644ac0810204081020408102284a91a2041871e3e6c99181021848d483088a181003844c1030908308883161150302d84b2d84a658484584545840529b087851ab604081020408102040d080a2020c38f1f364c8950b020408102040d1b2221b3e787230c0a04081013846c8a1470204081020270889b3e787060e123044c1c0d2a2222ad292226909113494889034348883604081013846c193222c21a542a542a748c88902040802c21a542a5815c2550c24aa50c0810204081a36444367cf0e0c0a0404e11b221c2044e384841a357a44444d22222699111192ad080a26840d13438889a3c444d1f22268d911344c889a22444d1522240d0d2220d81020408114264a95a9422c21a94295224cd9f3c3836840712040810343888838f1f3702040802c21a942954e11b224c2841818281020404e11b224c1c0810c252963840d0c0801420c0e284ca284a814081142640a045099450812a8e1218e103568d16879113434889a1e444d2f22240810205709529429604081013846c193222c24a560408e121075c2555c2528d5af0a3743c889a5e44481a3c4443d020404e111064df8478dc0811c2420eb84aab84a51ab5fa1a444d08162692911204081020408a132048952b5302047081a28612946852e8a911344488902068f1110f0380fc23c9c2066c991161252a14f84bc69fd0e22268f1110f6840d13420289020408e121568e0403e12f1a1c2464c1c0807c25e3604509945095230a1034408e847836871113420689a3e444d1b2224081020408102043094a34294295228a0070918509103266c10681020408e121068d13f08d9d0831e3e12f3e10d3e387e840313420189a22444d1522215d1322268d91120408102040810c24aa51020c38f40807c21a39f847879f368c22a4e040808c22a4d5c081142540a384ad143094c3092a34247420189a22444d1322268d911347c889a3c444d0e2226840d13420289020450992a8114265142548d1020c38f40d2522225807c21c2c24a35f847879f364e04081020403a11e1e38302448c2262c24a2c21a548e9091134a48890345488856040807c21cbc78b08a8d56a6040802c22a355c081142540a384ad143094a3810c2530c2462c22a2c21a9418445085d0806268891134548885602708da308a87091870811323a101c4d1322268d911204081a103440c38f40807c21a39f847879f364e0408100e847878e0d02043092a90a106441c2260a043094c30928708987081230611143a101c4d1322268d911204081a103440c38f40802c22a35f847879f364e040802c22a35140802c22a3638489587089a381020403a11e1e38340802c22a3428419107091870898206121061110a0c0e9691134b0888b34bc889a56444d2a22240d32222328100284181c50990244aa0408e12145023848a384841d70952357a1e44481a3c4443d020404e111064df8478d9f81a3c4443d020400a1220608e847831f08f8ebe12b1ebf4a4889a42444d232224081020403a11e1e3830281013846c88708113070205b0962f8114265142540a3840d1238103454888542c0808c22a4c184148c0801c2260818444184141c30918143a56444d2a22240d32222328100284181c50990244aa040811426409140801c20406384881d709523816c27b6c2595c2555c246be984855a9d252226840b13454889a22444d1322268d911347c889a3c444d0e2226840d134202890205b096298114265142548d1020c38f40810204081142548d1020c3a05b0949f0872f7e11e1e7cde840712040816c252bd140815c252be384895a381020403a11e1e38340816c252bc28419107091824e11b064c895d08062688911344c889a36444d1f22268f1113438889a10344d080a240816c258a60450994509523440830e3d02040810204509523440830e816c2527c21cbdf847879f364c8c081020407e11e1e7cd93810238489587089a3810028419107091870898206111062c22a042e9091134201890202308a93816c27b6c258bc8c081020407e11e1e7cd9381002841910708982061110606040815c254bd5c0801c2044e384ac1c081142540a384ae3840d143080a3816c25f6c2594c2570c2470c202a6584150a5d0d222687911347c889a3c4443da36444810202308a812302007080a34e111064df8478dc0814c25686d84f6d84b2d849549fd0e22268f1110f6840d1204081142548d140801c22604284881823a11e0d02053095a1b613db612cb6125527c23e3a05b09edb0965b094db0929f08f9f0872f1fa102c4d15222688911344c889a36444d1f22268f1113438889a10344d080a2408114264aa05b097db096298102d84b14c50994509523440830e3c7cde840712040810347c8887cf0e0d0205b096290a106440a0408e12145023848a38485587081234e11b064c895d08062688911344c889a36444d1f22268f1113438889a10344d080a240816c258a60450994509523440830e3c7cd9323020408e12b448e053095c3091a9061114302007089a3801c2461c22608184841844418b08a81816c25f6c2596c2532c2422c22a2c20294d843c28d5a220408102040810344d0884cd9f3c383024502040815c25ea95a98102043080a95702045095028e12b448d0c0d103620d81a3c8443d0344d0884df8478d9f81a3c8443d0204081142548d1023a11e0d0201d0831e3e12f3e10d3e387e880b1345508857440d8902040815c2528d5af8101f8478d9f0979f8100e847831f0979f08f8e1e37440189a42844d2942240d1542215810201f0872f1e2c22a355a9810200b08a8d5702045095028e12b450c2528e043094c30918b08a8b086a542042e880713440389a26844d1b42268fa113479089a2074481020408103440d88355a94294285091061c7a040807c21a38340807c21c342841913f08f0f3e6c982d10062688071344d089a36844810206880d1030e3d0201f0868e7e11e1e7cd9381020403a11e1e38340810c24aa4284191070898243a201c4d1342268da11204081a203440c38f40802c22a35f847879f364e0408100e847878e0d0200b08a8d0a106441c2260818484281d234224081020407e11e1e7cd9381020403a11e1e3830708982810200b08a8d0a1c2261c204055c081020407e11e1e7cd93810200b08a8d0a1c226060070898708085083028e12b45020408101f847879f364e0408100e847878e0c1c2260a0070898708103082818e12b8e122428c1e96a1134b1088b34bd0890204081142640912a8102384841d70952357020407e11e367e0403a11e0c7c23e3af84ac7afd29422690a112040801c226081c081142540a3840d1238103455088542c0801c22608184141c309181430204081142640912a8102384881d709523816c2595c2555c246be984855a9d254226880b134550885744018902007089a3801c2461c2260818b08a818102f84ac7db09edb0965b094af0ba42844d100624081020407e11e1e7cd938100284191070898206060408e12b0702384ae3840d143080a3816c2594c2570c2470c202a6584150a5d103626881f12068f2110f408102007080a3064df8478dc0b613db612cb6125527e068f2110f408100284881823a11e0d02d84f6d84b2d849549f08f8e816c2596c2536c24a7c23e7c21cbc7e880b1345508857440189020408e12b448e053095c3091a94302007089a3801c2461c226081848418b08a81816c2596c2532c2422c22a2c20294d843c28d5b02040811c206851ab810200508186050204509502811c2431c206ad1a2810204081020408612946ad0af4a146c08102057094a356be0408102043094a3429429f0978d3f034791887a04080142068811d08f068100e8418f1f0979f0869f1c3e040817c2563d7c08102047081a24686040ae1235f4c242ad4e92a31344458816040811c206891c0a612b86123532c20a852e889b1344458902d84b2d84a658485285810205b092a93f0205b092a93e11f1d02d8494f847cf843979b0828f1ab604081023840d0a357020400a1030c0a0408a12a0502384863840d5a34503454d8836068a9b106c08102b84a51ab3e10d5e7e068f2b10f4081002840d1023a11e0d0201d0831e3e12f3e10d3e387c081020408e103448d0a5d15362408102d84b129f8100e847831f08f8e1e374bd5890204081142640912a81023840d15709523570201f08f8e807c23e7c21c36f84ac7afd29562690ab1204081020403a11e1e383020702045095028e103448e05b0965b086c3091a5430204081142640912a81023840d15709523816c21b5c2555c246be984855a95b020408102040810201d08f0f1c1810346854ad8102053090ad53020570952f815c25f5c254a51ab81034c8588c9540d050e203810201d08f0f1c1420618140811c206860450994509502810228409547090c7081ab468a04081020408100e847878e0c081a357020408e103568e0400a1030d02284ca284a9182450204080142061910281020400a1030c88140810201f08f8e1ebe040811426409157097aa56a60408e1035702384ae3840d143094a3430205b09eac816c27b6c258a605b09edb0965b094af961215a960408102384841a357020400a1030c0a0408a12a0502384863840d5a34502040815c2528d5af8101f8478d9f0979f8100e847831f0979f08f8e1f0205b09eac816c27b6c258be05b09edb097db096293610f5a2c24a3429581020408e121568d1408102040810c2528d0a50a36040807c21a7cf408102045095234408e847830e1f02040a612156a606898b102c0810c246a6584150a5d133626898b1205b094cb090a50b0201f08f8e807c23e7c21cbcd841478d5b020408102184954a146ae040810201d08f0f1c181408102284a8121810228409547090ab468a040814c242ad4c0d1b1620581021848d4cb082a14ba366c4d1b16240b6129961214a16040816c24aa4740b61253e10e5e6c20a3c6ad81020408e121568d1408102984855a9810205b0948d0b02043091a99610542956c08102047090ab468a040814c242ad4c08102d84a468581021848d4cb082a14ab60408102384855a34502040a612156a6040816c252342c0810c246a6584150a55b02040811c244851ab8102053090ab5302040b61291a1604086123532c20a852ad8102040810c24aa50a35702040a612156a6040816c252342c0810c246a6584150a55b020408102d84354a55aca040815c25ea55c50992a8102384ad0c50994509523440830e3d02040810204509523440830e8102f84ad69f0872f8100d841569f0979f0870d7e11e1e7cdc0810201f08f8d1c3e040816c258a52c08102584852858100f843979b0828f1ab60408100d841478d5b02040806c20a3c6ad81020408102d84354a55a7cf40807c23e34e847878e0d020408100d841478d5aca040815c25ea55c50992a0a106440a0408114264a9140810c25296384890c0815c252be3848a38485587081234e11b068c22a4e0408100f8434f8e1f02040807c23e3878d8102057091a9570201f0870dbe12b1ebd6c08102040807423c3c706048a04081020403a11e1e38302450205b09629816c2596c252bd6a5810201f08f8e1f0205b096293610f5a2c24a342c0810205f0958f5eb60408114264a9140815c252be384895a381020403a11e1e383408114264a82841910709182061050702040816c21abd6a58102984ad6c3092a98102384ad143094c3092a30610506103428c22a8c226048b108410
  have hit : verify 40 76561193665298432 76561193682075648 2419768007957668206 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s56 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193682075648 2437782406467150190) : False := by
  by_cases a : v 54
  · apply stop25s57 g
    change Fits v (76561193682075648 ||| (1 <<< 54)) 2437782406467150190
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply stop25s68 g
    change Fits v 76561193682075648 (2437782406467150190 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s48 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193682075648 2437782475186626926) : False := by
  by_cases a : v 36
  · apply stop25s49 g
    change Fits v (76561193682075648 ||| (1 <<< 36)) 2437782475186626926
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 36 = i) ▸ a
  · apply stop25s56 g
    change Fits v 76561193682075648 (2437782475186626926 &&& ((2^64-1) ^^^ (1 <<< 36)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 36 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s46 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193682075648 2726012851338338670) : False := by
  by_cases a : v 58
  · apply stop25s47 g
    change Fits v (76561193682075648 ||| (1 <<< 58)) 2726012851338338670
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply stop25s48 g
    change Fits v 76561193682075648 (2726012851338338670 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s44 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193682075648 2870128039414194542) : False := by
  by_cases a : v 57
  · apply stop25s45 g
    change Fits v (76561193682075648 ||| (1 <<< 57)) 2870128039414194542
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s46 g
    change Fits v 76561193682075648 (2870128039414194542 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s71 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575660894257152 2870128039397417326) : False := by
  let c := 0x1a42
  have hit : verify 40 76561193665298432 94575660894257152 2870128039397417326 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s73 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561399823728640 2852113640887935342) : False := by
  let c := 0x40810204081020712a71099b3e78706048a071283100f12a713895b89c4afc4e257a27129d13894689c4a1448102284c95408a1328a12a46881061c78f9b264607129b106c0e257a21e81020403e10d5e449bf08f1b3f03895e887a0408102284a91a2047423c1a0403a1063c7c25e7c21a7c70fe250e27128313894389020712a1108228102b84a57c70912b46440f12a713895b8902040e251a2061c7a0400e10146fc23c3cf9b81020470912b4701184403848c0a708d9127c4a144e251a27129d13895e89c4afc4e256e2400e1230e101266cf9e81003848c0c00e1230e101267423c3c70681020408a13254440c0809c23644384049c08a12a0e1130e101461420c88103810204081020408102040ea506201568d1020c38f1f364c8c08101f8478d9f8100e84783403e12f3e10d3e387c081020408e122568c88181020407e11e1e7cdc0801c246053846c89381020400a1220c440c0801420c88384051c0809c236443848c38404982070204081020408194a144041871e3e6c991810203f08f1b3f0201d08f06807c25e7c21a7c70f8102040810201d08f0f56391860594a0c48102040ae1295ead1c0810201d08f0f1c183848c1110394a9c4ca56e24081020400e101041871e81003840413f08f0f3e6e0400e12305003848c384080a708d91260e04081011844009323020407e11e367e0403e10d5f00f84bcf8434f8e1f02040807c21a7c70f8102040810203f08f0f3e6c99153020403e10d1c3eb84a57ab81020404611520440c0809c23644384049c7095834702040807c21a38f8f81020408101f847879f364c8c08102040810118440091266cf9e8100f8434f9d08f0f1c1a040810118454811030202708d910e101261420c0e2848c1226502040807c21a7c70f81020400e12304440c0810203f08f0f3e6e0400e102029c2364498381020403e10d3e387c0810201f0869f1c3e040810118454811030202708d910e101260d1c0810201d08f0f1c1a0400e101261420c0e2848c1228102040809c2360c99153020403e10d1c3eb84a57c0810038404983ae12fae1294754244afa84c953a81020408102040810204509523440830e3c7cd9323020407e11e367e0403a11e0d00f84bcf8434f8e1f020408102384ad12322060408101f847879f3702007091814e11b224f994289cca3448102040801c2024cd9f3d02007080933a11e1e38340801c2024e00708987080a30a10644081c08102040810207b2a71099b3e78706048a07b283100fb2a713d95b89ecafc4f657a27b29d13d94689eca1448102284c95408a1328a12a46881061c78f9b264607b29b106c0f657a21e81020403e10d5e449bf08f1b3f03d95e887a0408102284a91a2047423c1a0403a1063c7c25e7c21a7c70ff650e27b28313d9438902040ae12a5eae07b2a110847095a246440fb2a713d95b8902040f651a2061c7a0400e10146fc23c3cf9b8102047095a24701184403848c0a708d9127eca144f651a27b29d13d95e89ecafc4f656e2400e1230e101266cf9e81003848c0c00e1230e101267423c3c70681020408a13254440c0809c23644384049c08a12a0e1130e101461420c881037b0204081020408102053283100a2041871e3e6c991810203f08f1b3f0201d08f06807c25e7c21a7c70f8102040814ca8442089191030204080fc23c3cf9b81003848c0a708d91274ca144a651a24081020400e101266cf9e81003840499d08f0f1c1a0400e10127003844c3840518508322040e04081013846c1932302040809c2360c9918100f8434fc03e11f3e10d1c3d7c0810202708d8326460408102023088012645940801420c0e284c8122ae12f55020408a132048a0400e101271c2440eb84beb84a91abe613d53c4274e60408100284181a205020407e11e367e0403a11e0d00f84bcf8434f8e1f02040801420c0d102810203f08f1b3f0201d08f06807c25e7c21a7c70f81020404e103364c8c0810204081020270889b3e787130c0e040810204081020450992a224cd9f3c3834081013846c8930a1060688140f613620d81ec2f443d020404e103224df8478d9f81ec2f443d020400a1034408e8478340807420c78f84bcf8434f8e1ef5cc0810201f0869f1c3e0408100f8434f8e1f02040807c21a7c70f81020403a11e1e3834081013846c8930a10606091328102040807c21a387af57020400a106060aa84ad1750992ae21397502040801420c0d102810203f08f1b3f0201d08f06807c25e7c21a7c70f81020403e10d3e387c0810201f0869f1c3e0408100f8434f8e1f02040807423c3c706810202708d91261420c0c1226502040807c21a7c70f81020403e10d3e387c0810201d08f0f1c1a040809c2364498508303048ba84c953a8102040809c23644983050204081013846c893060a0403e10d3f00f847cf843470f5f02040807c21a7c78e8102040807c21a7c78e6502005083038a132048ab84bd54081020404e11b224c18281020403e10d3e3c740810201f0869f1e3a0408100e847878e0d020404e11b224c2841818244ca040810202708d91260c140810202708d83264604081013840cd9323020408102040810118454811266cf9e1c1a040809c23644985083030489940807c21a7e01f08f9f0868e8100f8434fc03e11f3e10d1d0201f0869f807c23e7c21a3a040801420c0c6c0801420c0cf8434fc0801420618f847cf843470244c87af81020403e10d3e3c77509957097d50912a74ae0408100284181a205020407e11e367e0403a11e0d00f84bcf8434f8e1fcc27bc42754c256e54c0810201f0869f1c3e0408100f8434f8e1f02040810204081ea60c4266cf9e1c18122810203f08f1b3f0201d08f06807c25e7c21a7c70f7ae60408102040807423c3c706048994081542568ba84c957109cba81020408100f8434f8e1ef5cc081d4264ab884e5d408102040807420c7870f7ae6040ea13255c4272ea04081020403e10d5e3c73d73020750992ae2139750207109cba8103884e5d4081c4272ea040810207b90d1192a44f5cc081d4264ab884e5d061c7a0408100f843473d73020750992ae213974fc23c3cf9b270207109cba8103884e5d408102040e2139746cf9e8103884e5d1d08f0f1c1a04081c4272e99408154256ea284c9505083220e113040e04046115210118455184409c0808c22a4202308aa3088138102040807c21a7c70f2b02040807c21a7c70f46115210204080fc23c3cf9b461154611026f5cc0808c2204e040461102702023088138101184409c0808c2204e040810202308813367cf40808c2204ce847878e0c091328102a84ad140461154611027d4264ab884e5d0308191861290302040810201f0869f1c3deb981032aa388c957109cba8102b84a97c0815c254be040810201f0869f1e395408100f843470fae12a5ef5cc081020403e10d1cc87af81d42655c25eab884e5d2b8103884e5d4081c4272ea040e213975020408103884e5d1b3e7a040e2139747423c3c706050204080fc23c3cf9b8103884e5d2708d910e102271c2560e0408a12a0502045095028102284c95408a1328a12a04f5cc08114204ca045099450812ae2139751c2571c2068a184a6184051a18102040801c2044c1a357020408e103568e0408100e847878e0d02007089a30a106060914081020400e113040d1ab8102047081ab4702040807423c3c70681003844d18508303048a0408102284a918245020408102040807423c3c706040d1ab8102047081ab4702005081868114265142548c122210204080fc23c3cf9b81003848c12708d83461102644ac081020400e102260d1ab8102047081ab4702040810204081c206c4204499b3e7870681003844d18508303048a0408102b84a51ab5f0203f08f1b3e12f3f0201d08f063e12f3e11f1c3c584546c0810200709193060a04081003844d1830502040810200508322460c11081013846c1a308813225604081003848c983050201f0979f807c25e7c23e3878b08a8d81020400e123044c1c08102040807423c3c706040e040810201f0979f1e38840809c2360d184409912b02040801c246089838100f84bcfc03e12f3e11f1c3c584546c08102023088132256040807c23e3878b08a8d8100584546c0802c22a360408101f847879f370200b086954e11b224c1c08102023088132256040807c21cbc78b08a8d8e103568e040161151b0200b08a8d8102040810200b08695224cd9f3d0200b08a8d3a11e1e38340802c22a360408101f847879f370200b086954e11b224c284181c50918244ca0408101184409912b020403e11f1c3c584546c0802c22a36040161151b0200b08a8d81020407e11e1e7cdc0802c21a553846c893068e0408100e847878e0d020404e11b224c284181c5091824502057094a38102b84a51c08102b84a519081013846c1a3088132256040ae129470201f08f8e807c23e7c21cbc78b08a8daa12257d4264a9d40810200508303048a04081003848c11307020408e103568e0408100e847878e0d02007089a30a106060913d81020400a1060609140815c25eaa057097d70952357cc27aa60408100284181824502040810201d08f0f1c181038102047081ab4702040807423c3c70681003844d185083030489ec0810200508303048a040ae12f5502b84beb84a91abe613d53020408102284a918244f6040815c2548d5f309ea981020408a12a4609140810201f0979f1e3a040811c206ad1c080142061a04509945095230489ec0810200508303048a040ae12f5502b84beb84a91abe613d5242040e613d530207309ea98102040810204509523440830e3d0201f0978e7e11e1e7cdc08102384895a3810028419107091824e11b068c2204c89581020400a1060609140810200709182260e040811c206ad1c08102040810207a81b10811266cf9e1c1a0400e113461420c0c1227b02040801420c0c1228102b84bd540ae12fae12a46af984f54c081cc27aa6040e613d5302040ae12a46f605709557091a956be04081cc27aa4f408101384441937e11e367c25e7e04081cc27aa4f4081002840d1023a11e0c7c25e7c23e3878b08a8de213a7302040810201d08f0f1c1812281020408a12304899408154244afa84c953a8102040810201d08f0f1c181227b02040ae12a46af984f54f109d398102040810201d08f0f1c18122210204080fc23c3cf9b461102702023088138101184409c0810202308813568e0408100e847878e0d1424609132810204509182450202308813aa12257d4264a9d4081cc27aa60408102040807423c3c7060489ec08102b84a91abe613d5242040e613d530207309ea98102040810204509523440830e3d0201f0978e7e11e1e7cda308813e213a7246040e213a730207109d398103884e9cc08102040e213a721871e8103884e9cbf08f0f3e6c9c08103884e9ca28103884e9cc70912b0e1134702040807423c3c7068102284c9505083220e1230e113040c2220c58454584340cb0908581020400a10644081c0810204080fc23c3cf9b2646040809c236449c08102007080931c1a0400e101461420c881037b02040801420c88103810203f08f1b3f0201d08f063e11f1c3ed84f46c0810204080fc23c3cf9b2646040809c236449c08102007080931c1a0400e101461420c8810381020408102040810204509523440830e3c7cd9323020404e11b224e0408102040801c2024cd9f3c38340801c2028c284191020702040801420c881038102040801420c881033d020404e111064df8478d9f8102040809c236449833d020400a1220608e847831f08f8e1e3604081020403a11e1e383024502040461152006040461100302023088018102040810204509523440830e3d02040810204509523440830e7e11e1e7cd9323020408102384ad123220604081003840519f3702007091814e11b224e0400e10127020070809381003848c0c00e1230e1012638340801c2024e00708987080a30a10644081db086bd730204081003840498206f6040807c23e387db09e8d8102040809c236449837b020403e11f1c3ed84f46c0816c27a36040816c27a355c0801c2024e384ac1a381020403a11e1e38340801c2024c284181c50918244ca040b613d1b0205b09e8d8102d84f46c0801c204060070810708093068d5c0810200708093068e0400a10607142460aa84ad1750992ae2139750204081002841910206e6040ea13255c4272ea040e21397502040811426409ca281c427354244e95408102284c81228100384049c709103ae12a46ae040e213975020407e11e36e60407e11e37c4272e8fc08100e84783398100e847837109cba3e11f1d7c2563ed84f6d84357c0810200508322040e04081022848c12265020408a123048ba84c953a81020408a1320489540811c2440eb84a91c081020400a10606091328102384881c0810038404983811c207142048992381d42655c24754244a9d2b81020408101f847879f364c8c081013846c89381020400e1012638340801c2028c2841910207c42754c256e6d84f6d84bed84354cb090cb082ad9212c
  have hit : verify 40 76561193665298432 76561399823728640 2852113640887935342 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s76 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76614038942908416 2852113503448981870) : False := by
  let c := 0x40810202708d91260e040801420c0c140811c2420e0450994509502468a04081c5aac42a842c08102047095a24686040461102a0c242148c0801c2260a00708987081238100384089830908308291060604081cda14404187408102040807423c3c7230c0a04081003840919f3702007081234e11b224c1c081ce56c464aa0408100e847878e0d020404e11b224c284181828102284c95408e12b8e1210702005083038a1328a12a048d173683139b4189cda2c4e6d5621542179b4189cdb0c481039b6a88a95c081142540a384ad12343cda2c4808c2268c22054184842918102040800c24214f9b2702005083220e1130502003082a10e1130e102470200709182801c2461c2044c184841841488302e604081003844c1034702040061210a460400e102470018484184148830302040809c23644983810200309085230200708123800c2420c20a4418181020404611026440c0810201d08f0f1c1a0400e113021420c0c140811c25686047095c7090838a102468994081020030829106060408100184141910302040800c20a440a18100384080c70908346ae040811c2420d1c0801420c0e2848c155095a2ea13255c4272ea04081ef014404187408102040807423c3c7230c0a04081003840919f3702007081234e11b224c1c081ef194464aa0408100e847878e0d020404e11b224c284181828102284c95408e12b8e1210702005083038a1328a12a048d17bc0313de0189ef02c4f78562154217de0189ef10c48103de2a88a95c081142540a384ad12343ef02c4808c2268c22054184842918102040800c24214f9b2702005083220e1130502003082a10e1130e102470200709182801c2461c2044c1848418414883030204081013846c893060a04081020403a11e1e3830245020404e11b224e0400a106441c226081a3810207bd2b10aa10b02040808c2204d1a1810118440a8309085230200708982801c2261c2048e0400e102260c2420c20a44181810207b905101061d02040810201d08f0f1c8c30281020400e102467cdc0801c2048d3846c8930702040f7256215421604081ee55c4568d0c0808c220541848429181003844c1400e1130e1024702007081130612106105220c0c081020403a1063c7c78e810204081001848429f364c1c0800c2061602308aa30881322060408100184842812302040800c242140918102040810202308801224cd9f3d02040810202308801224cd9f3a11e1e3834081013846c893810018414887089810a106060a0408102040461102a140915702040061052206384ad0c0801c22606384ae384841c50812344ca04081013846c8930702040061210a460400e11305001848418414883030204081020404e11b224c1820c3a040801c226081c0800c24216003090830828322060408102023088150a048c08103d842880830e810204081eaa14404187150b02023088130610522050c0801c2044e00708987081018e121068d5c081020230881322060408100184148814302007089818e121068e0408100e847878e0d02007089810a10607142460aa84ad1750992a75020408102023088153e6c99181020407e11b3e787c0807423c3e0408102040808c22054893367cf408102040808c22054893367ce84787820c3a040811c242ad1c08102384855a3810201d08f0f1d02047090ab8102040811c242acd9f3d02040811c242acd9f3a11e1e391860502007081238100384091c081020403a11e1e383028101f8478787081233e6e040810201d08f0f1c18140808c22054384091a708d91260e04081020403a1063c7c78e6502040810201d0831e3e3c72b8102040807420c78f8f1d02040808c22054991819563440d9567c4819563440d01f846ce8418f1f1e395b255020450992a8102284c95408102040810118440a91266cf9e8102040810118440a91266cf9d08f0f1c1a0408a132550204080fc23c3cf9b810118440aa708d91261420c0c1408102384ad0b28102384855c50992a810202708d91271c2571c2420e0408100e847878e0d003844c284181c50994509502468a04081020403a11e1e383024502040810201d08f0f440830e8102040815040c4041872a5702045095028e12b448d0c08102040807423c3c706048a04080a840c4041874081020450992a568d508188a8c0c4810204055306213367cf40810154c1884cd9f3a11e1e38302445604081020403a11e1e881061d020408102a142880830e54ae0408a12a051c256891c081021553884cd9f81020407e11b3e787c2a8d1215428902040810aa9c4266cf9e8102042aa71099b3e7423c3d1020c3a040811aa14404187408102b542880830e8102054aa71099b3f0204080fc2367cf0fa951a254a85101061ca95c08114264aa04509945095028e12b448caa10b0202308a90808c22a8c2204e04046115210118455184409c0808c2204e04046110270202308a90808c22a8c2204d52b8101184409c08a1328a12a051c256891a18102040810201d08f0f1c18122210204080fc23c3cf9b461102702040810201d08f0f1c1812246113461102a0c242148c0800c24216040061210b0200309085810203f08f0f43020407e11e1e541848429f364e04081001848428e0d02003090850a106441c2260a0408102384ad1150b02384881841508708987081238102047095a24702005083220e1230501184403848c3840898309083082910607884e9cbd81020400a106060914081001848429181003844c1400612106105220c0c0810202708d91260e040811c2420d1c081020408102040461102a4499b3e7870681003844d18508303048a04081cdeac42a842c081020408a12a04891a1810118440a83090852302007089a3801c2461c2260a0400e102260c2420c20a441817302040800c20a44181810204006105220c0c08102384841a38100284181c50918244ca04081001841488303020408e121068e0400a1060714246091750992ae21397502040800c20a0c8818102040809c2364498305020400e113040e040061210b00184841841419102e60408100184141910302040800c20a0c88181020404611026440c08102040810204046110024499b3e7870681003844c08508303048997109cba81020400610506440c0810202708d832646040801c226081c0800c2421600309083082832205cc081020404611026440b28100284181c50990281020404611026440c08102023088152646040810204081ce43440c38f1f364c1c0800c2061602308aa30881322059408102040810204046110024499b3e7870681003844c085083038a13204e51408102003082832207a84cb884e6a8489d2a8103884e5d4081c4272ea0408103884e5d150b02023088130610522050c08103884e5d3281020408102040808c22004893367cf0e0d142640a38485140801c2044e00708987081018e1228e121075c2548d5c081020030829106060408100284181824502040061210a460400e1130500184841841488302e604081022848c12265020408a123048ba84c957109cba8102040800c20a441813d020404e111064df8478dc081020030829106060408100284181824502040061210a460400e11305001848418414883027a04081003848c10303020404611002460400e102029c2220c9bf08f1b73020750992a81020408a123048994081022848c122ea132547a040ea13255020404611002460400e102029c2220c9bf08f1be2139747e0408102003082910604f408100284881823a11e0d02040800c20a4418181020408e121068d1408100184842918100384091c00612106105220c09e81020400610506440c08102284a91a281003844c08509103047423c19cc081d4264aa0408102284091a265020408a102468ba84c951e8103a84c954081022848d52281003844c08509103047423c1b884e5d1f08f8ebe12b1f6c27abe04081020408e12b448d08123020400612122060400e1020302384ae3848512307020408114254091a2810204081020408102284a91a2041871e3e6c9f268313984d890207351b1152b8102284a8147095a2468409181020404e11b224c140e613622181003840898309091030200708113801c2261c204060400a106051c2571c242891837302040801c2040518381020400612122041c08100284181828102384841c50812344ca0408102384841a3570204509182aa12b45d4264ab884e5d408102047090a2460e04081020408e12b448d08123020400612122060400e1020302384ae3848512306e60408102284091a26502055095a2ea13255c4272ea0408102047090a2460cf408101384441937e11e3702040811c2428918381020408102384ad12342048c08100184848818100384080c08e12b8e121448c19e81020408a12a048d1408101184400918100384051a70888326fc23c6dcc080fc23c6e0407e11e37020400a106060a0408e12107142048d13281020408e121068d5c081142460aa84ad1750992ae2139747e0408102047090a2460cf408100284881823a11e0d02040811c2428918381020408102384ad12342048c08100184848818100384080c08e12b8e121448c19e81020400612106048c08102284a91a281003844c08509103047423c19cc0807423c1a0403a11e0d020400a1030c0a0408e12107142048d13281020408e121068d5c081142460aa84ad1750992ae2139747c23e387c0810204509502468a04081003840919307020400a106060a0408e1210702284ca284a812344e60408102284091a26502055095a2ea13255c4272ea0408102284a81234502040801c22609183810200508303050204709083811426514254091a2730204081142048d1328102a84ad1750992ae213975020408102284a812344e6040ea13255c4272ea0408102284a81234502040810204081cb6844367cf0e0c081a381020050818605020450992a811426514254091a2730204081142048d1328102a84ad1750992ae21397442040e2139750207109cba8103884e5d4081c4272ea040e2139750207109cba8103884e5d408114264aa0450994509523440830e3c7cdc0810028419102810238485107081234e11b068c2204c8958103884e5d4081c4272ea0408103884e5d2a570207109cba8e12b448d0c08101184409b98103a84c957109cba061212302007089a3801c2461c22608184841844418b08a813610f0b6c27b6c25e360408102023088150a048c081002841910281038a5588542c0801c2044c184148810702040800c20a0c09181020400610506048c081020404611026048b28100284181c50990244aa040811426409140801c20406384881d7095235702040801420c0d1028102007081130702045095028e103448e040061050700184141840c8c309181a612b4302040800c20a4408381020400610522041c0810200708981068e0400a10607142460913281020400610522041c0810200708981068e0400a1060714246091750992a81020400610506048c081020030828302460408101184409812302040807423c3c70681003844c0850830304899408102040807423c3c706048a0400e102031c2440e0408102023088150a048c0801c2044e00708987081010702040810118440a8502463840e284091324702040800c20a0c091ea132ae123aa12254ae0408102005083030489940810200508303048ba84c9540819551c464aa040810201d08f0f1c18140809c23644384089838102284099408a1328a102551c206891c081020750992a2a160400e113040c20a0e04046110260c20a0c206461848c0d3095a17502040810201d08f0f1c18122810204080fc23c3cf9b2702023088138101184409c046113461102a140918102040809c236451232702040801c2464c70681003844d1850832205020070898281003844c140801c2464e00709187089822a160400e12305003848c3840898308291020f884ea984ae98485cdb09edb097db086a9
  have hit : verify 40 76561193665298432 76614038942908416 2852113503448981870 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s78 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220694042646675456 2852078319076893038) : False := by
  let c := 0x4081020408102073605101061c78f9b2646040810204081cd8dc4367cf0e4618140810204081003848c1061c78f9b8100384091a708d91260e040e72b223255020408102040810118440a91266cf9e1c1a040809c2364498508303050204709083811c2431c206ae0400a106071426514254091a2e6c3e27361b139b0589cd87c4e6c562737d9120408102284c8122550204709083ae12a46ac8af2a146f361f139bec890204081142640912a8102384841d70952356bf9b0d89cd82c4e6c56240e6c4221081013840cda308813225429f0978d3fcd8744e6c7a21ee6c1a24081003848c9838102284a9185081a2047423c1a04081020400a122064cd820d01f846ce8418f1f0979f0869f1c3f9b0189cd80c4e6c862736471207362b10ac08100f843978f161151aae040161151b02284ca284a8147095a246842f3603139b2189cd91c48102b84a97c0461154611026ae040461102702284ca284a8147095a246879b0589cd86c48100f84bcfc03e12f3e11f1c3c6c046113461101610d2a0c242148f3607139b1389cd8dc4810207360d1030e3d02003090857e11e1e7cd9381cd90c4430200508322061210a1c2260a040811c256882c08e12206105421c2261c2048e040811c256891c0801420c883848c140461100e1230e102260c2420c20a44181810207b643110a35703db108843db1389ed8dc4f6c7e27b63d13db0e89ed8344f6c0a2020c38f1f364c8fb60713db0289ed81c4f6c1a27b61d13db1e89ed8fc4f6c6e21b3e787230c0bdb1389ed8dc4f6c7e27b63d13db0e89ed83448103db0d8834287091820c38f1f37020408103db1f887cf0e0c0a0408e121561c2048d3846c89307ed9144f6c8a27b9591192af6c0a27b60d13db0e89ed8f44f6c7e27b63713db138903db108842040f6c3620d0a8c22054893367cf0e0ded81c48102040f6c3a20e3c7cdc0808c220553846c8930a106060a07b643110c081013846c8938e12107020450992a8e1218e10357020408102040810118440a91266cf9e1c1a00708985083038a1328a12a048d17b61f13db0d89ed82c4f6c3e27b62b13dbec89ed95c4f6caa240f72b22328101184409c50990244aa0408e12145023848a384841d70952356457950a37db0f89edf644f6cae27b6551207b95911940801420c0e284c81225502047090a2811c2451c2420eb84a91ab5fed86c4f6c1627b62b13db1189ed8844210207b63d10f0380fc23c9c2066d184409912a14f84bc69ff6c3a27b63d10f7b60d13db0289020408e121568e0404e11b221c2464c1c0807c25e3604509945095230a1034408e847837b61d13db0689ed8fc4f6c6e240810204509523228a0070918509103266c10681020408e121068d13f08d9d0831e3e12f3e10d3e387fb60313db0189ed90c4f6c8e27b60b13db158857db0d8903db2a88aa01f08f9f0872f1e2c22a355c0f6c56215810201f08f8e1e2c22a360408100e847878e0d14265142540a384ad1234217db0189ed90c4f6c8e240f6caa22a810201f0868e1f5c254be0408101f847879f368c22a8c2204d5c0f6c42210808c22a8c2204e0408100e847878e0d14265142540a384ad12343ed82c4f6c3624081020230881356be04046110267c25e7e0403a11e0c7c25e7c23e3878d81020408100e847878e0c09123089a30880b08695061210a47db0389ed89c4f6c6e27b63f13db1e89ed8744f6c1a2061c7a07b643110c0802c22a34184842bf08f0f3e6c9fb60313db2188860408100e847878e0d0200b08a8d0a106440c242143844c17b60312040802c22a355c0802c22a36384ad105811c2571c2440c20a843844c384091fb60712040815c254bd5c0f6c422108e12b448e0408100e847878e0d020450992a0a106441c2460a02308aa30880709187081130612106105220c0bd81020408102040b294e213367cf0e0c0914081020408102040808c220551020c38f1f364eca418902ca4d88360230880b086950a048c08102fb2988bc28d817d94c45f02040161150214f84bc69f81652f443d02040807c25e351023a11e0d0201d0831e3e12f3e10d3e387d948712ca43896531c481020407e11e1e7cdc0808c220553846c8a2464eca42896523448102040801c2464cd9f3d02007091933a11e1e3834081013846c89381142541c2268c28419102b2906240b2956215810201f08f8e1e2c22a360400a106441c2461c226082c08102ca50884112381002841910709182808c2201c2461c2044c184148810702040808c22054991810204081020404e111367cf0e26181c081020408102040461102a4499b3e78706810202708d91261420c0d1028102040bec8622f2a146c0bec8622f8102040808c2204c8950a7c25e34fc0b217a21e8102005081a2047423c1a0403a1063c7c25e7c21a7c70f81020408102040b230a2020c38f1f364c8c08100f84bc69f8100e84783403e12f3e10d3e387c0810201f0869f1c3e0408100f843869f1f02040807c25e34f8f8102040816366c41a14d9f3d0201f08f8d3a11e1e3830281020407e11e1e7cdc0808c220553846c8870811307020408100f8434f8e1eca0408100f8434f8e1f14264aa0408100e847878e0d14265142540a3840d12381020403e10d3e387c081020403e12f3e3c715810201f08f8e1e2c22a342c081020407e11e1e7cd938100284191070898206105070202308a90808c22a8c2204c184141840c8c3091814302040801c22604182810202708d8327020401610d2a160400e102260c20a0c09181020400e113020c14081013846c193810200b086950b02007081130610506048c0810200b08a810a360407e11e367c21a7e0403a11e0c7c23e7c21a387af8102040801c2260828107020404e11b064e040802c21a542c0801c2044c184141812302040800c20614091810204081020407e11e1e7cd9306042c0810118440a93810202308813070200b08695061030a048b281020403a11e1e38340801c22604284181c509902455c25eaa040810200b086950a048c08102040802c21a5428122ca0408100e847878e0d1426409140801c2044e00708987081018e122075c25f5c2548e984855f309ea9e213a
  have hit : verify 40 76561193665298432 220694042646675456 2852078319076893038 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s79 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76578854570819584 2707963131001037166) : False := by
  let c := 0x102040810204081c58144041871e3e6c9918102040810207163710d9f3c39186050204081020400e123041871e3e6e0400e123049c2364498381c5954455c594c4e2c8622153c591c4e2c86240ae12fae12a52860408102040e2c6e21b3e78706050202708d910e102271c2420d1abe2c8a271645138cac88c9571605138b0689c58744e2c7a27163f138b1b89c589c481c58844210207161b10685461102a4499b3e78706e2c0e240810207161d1071e3e6e040461102a9c23644985083030502071653114a1810202708d91271c2420e0400a1060714265142540a0408a1320502284ca28409547090c7081ab468b8b0f89c586c4e2c1627161f138b1589c5f64481c58844210202708d8346110270204709083ae12aae12946ac8af2a146f161f138bec89038b1e887a040809c206449bf08f1b8102384841d709557094a356bf8b0d89c582c4e2c56271623138b108842040e2c7a21e0701f84793840cda308813225429f0978d3fc58744e2c7a21ee2c1a27160512040811c242ad1c0809c236443848c9838100f84bc6c08a1328a12a46142068811d08f06e2c3a27160d138b1f89c58dc481020408a12a46451400e1230a122064cd820d02040811c2420d1a27e11b3a1063c7c25e7c21a7c70fe2c06271603138b2189c594c4e2c1627162b10af161b120408100f847c7225500f847cf843978f161151aad4f16471207162b10ac08100f843978f161151aae040161151b02284ca284a8147095a28612946842f1603138b2189c594c481020403e10d1c3d7c08102284c8122ae12f550204080fc23c3cf9b461154611026ad4f164712040ae12a5f0118455184409ab8101184409c08a1328a12a051c2568a184a51a1e2c1627161b120408101184409ab5f02023088133e12f3f0201d08f063e12f3e11f1c3c6c08102040807423c3c70604891844d1844058434a830908523c581c4e2c4e271637138b1f89c58f44e2c3a27160d1030e3d020408100f84357ab5286040161151a0c24215f847879f364f8b0189c590c4e2ca6240810201d08f0f1c1a0408a132541420c895a94302040807423c3c70681005845468508322061210a1c2260b8b018902040161151a8a040161151b1c244ac2c08e1228612906105421c2261c2048f8b038902071621108228102b84a57c70912b4702040807423c3c7068102284c9505083220e123050118455184403848c3840898309083082910606040810118440a93230207564511106eac0e240810204080142441871e3e6e0400a1220c9c236449830502075653114a181020408102040810202308815224cd9f3c383024502057097a98e12242afab0389020408103ab06881871e3e6e0408e121569c236449c08102040eac6e21b3e78706811c2421420c883844c10347d587c4eac3627560b13ab0f89d58ac4eafb224081d590c442a60408e121075c2528d5915e5428deac3e2757d912040eac86221530204709083ae12946ad7f561b13ab0589d58ac481d5884421020270819b461102644a853e12f1a7fab0e89d58f443dd5834481020408e121568d140801c2464c284881823a11e0d02040810200509103266c10680fc2367420c78f84bcf8434f8e1fd580c4eac0627564313ab2989d595c4eafb2240eac56215807c21c2c22a347af56a607562b10ac08100f847c70f161151b0c2528d085eac0627564313ab2989d595c4eafb2240807c21a7e01f08f9f0868e1ebd5a98102384ad1404611546110270c2528d0f560b13ab0d890201f0979f807c25e7c23e3878d808c2268c2202c21a5418484291eac0e27562713ab1b8902040eac1a2061c7a040061210afc23c3cf9b270204081020403e10d1c3d7ab52860400a1220c0c242143844c140810238489585810c2520c20a843844c384091c08102384895a381002848830709182808c2201c2461c2044c184841841488303020408102b84bd4a146ae06562110865627132b1b89958fc4cac7a26561d132b0689958144041871e3e6c991cac0e265605132b0389958344cac3a26563d132b1f89958dc4367cf0e4618165627132b1b89958fc4cac7a26561d132b06890206561b106850e123041871e3e6e040810206563f10f9e1c18140811c242ac384091a708d91260f2b0f899586c4cac1626561f132b158995f64481958844210202708d834611026ac8af2a146e561f132bec8902065643110a98102384841d7094a356bf2b0d899582c4cac56240cac4221081013840cda308813225429f0978d3f958744cac7a21ecac1a26560512040811c242ad1c0809c236443848c983047423c1a04081020400e123266c1820d01f846ce8418f1f0979f0869f1c3f2b01899580c4cac1626562b10ae561b120403e12f3f00f84bcf847c70f161151a842e56031204081020403e10d1c3d7ab53020408100f843470f5eae184a51c0810203f08f0f3e6d18455184409a1cac1626561b120403e12f3f00f84bcf847c70f1b011844d1844058434a8309085239580c4cac86265653132b2b8995f6448100f8434fc03e11f3e10d1c3d7ab5302184a43844c384091a181958ac42b020403e11f1c3c584546c0810201d08f0f1c183848c3844c103090858102040ae1295ead1c0810201d08f0f1c183848c140461100e1230e102260c2420c20a441818102c88d88342c0b224221081644844210205911b10685461102a4c8c081020408102059143110a956457950a360408102c8a188854ab5f020408101184409912a14f84bc69f8102040b228622152ad7c08102040461102644a853e12f1b0201d0831e3e12f3e10d3e387d910312c881896441c4b224e25913712c8a189653144b2b8a25f6451201f0871f0868f5ead49f364d083b220625914312ca6289657144bec8a240b2256215807c21c2c22a347af56a50d910712c89389644dc4810205910d1030e3d0200b08a8d7e11e1e7cd93061210616059107101c08102040807c21a387af56a41840d0c0800c2420d18455184409c0810201f08f8e1e360230880b0869506121061030a440c08102040817d81445ead4a1021604081020587051071e3e6c9c0810205f605117ab52860401610d2a0c242140918102c7828878758685120408100f84bc7112b02003090911611502146c0810204081001841488142a55af8101f846cf1f0978e810200b08a810a7c25e7c21c34f8f81020407e11e367c7c08162a3442a36c18189642344b291a25958d12fb068902c546885601f08f8b08a8d1ebd5a942042c0b101a210b131a258d8d12058f0d10f40807c25e35f847879f364ec18189642344b291a25958d12fb068902c346883604046110267c21a7c7af56a50c0810201f0979f1e360230880b08695061210a048c08102040817d87445ead4a102160408163e7443e6c9c0810205f61d117ab52860401610d2a0c2421409181020408102fb1e88bd5a942042c08163cdc4364e0408102fb1e88bd5a9430200b08695061210a048c08102040817d8fc45ead4a102160408163e6c41a14ac0810205f63f117ab52860401610d2a0c242140918102c6cd88342c08102040bec6e22f56a50918102040bec6e22f56a50c0802c21a54184848850302058983100a1816266c41b6260c4b214e2594a712cad3897d89c45ead4a102160408164284442a4840810205909b110a91a1518440ac0800c242151845518440091266cf9e810204081020030829102854ab5f02040810118440091266cf84bcfc08100584540853e12f3e11f1a7423c3c7068102c34388342c08102040b100e210225428d8100f84bc7403e12f3e10e1a7c7c08102058aa710a851a3e0408102c6d5885428d1f020408161c6c41a1471e8100f84386bf08f0f3e6e0408102c405881468f21020408100f847c70f1a1518440aa708d91270204081020403e10d3e3d7ab528604046115200c24246040161151a0c2420c222143844c085083030502040810058434a850246040807c25e34fc0807c25e3601f0979f0869f1c3e040810200b086950a048c081020403e11f1c3c685810204080fc23c3cf9b276520c481020403e11f1c3c6c0461101610d2a140915302040810058434a8502460403e10d3f00f847cf843470fae1295eae0408100f8434f8e1f020408102040b291a2061c78f9b2646040807c25e34fc0807c25e3601f0979f0869f1c3d4c08100584546858101184409830829186129031c256860408100f8434f8e1f0204080fc23c3cf9b810118440aa708d912702040461152046040161151a0c222143844c0c7095c7090838a102468994081020408102059505101061c78f9b2646040810204081654dc4367cf0e4618140810204081003848c1061c78f9b81003848c12708d91260e0408102fb2a88bca851b02fb2a88be040810202308813225429f0978d3f02ca9e887a04081003848c983047423c1a0403a1063c7c25e7c21a7c70fb2a062595031205952b10ac08100f847c70f161151a842d95031205952110840461154611026860408100f847c70f1b011844058434a8309085236540c4816554c453003844c384091a18100584546c00e1230e113040c242160400e12305003848c3840898309083082910606040810118440a9323020403e12f1a7e0403e12f1b00f84bcf8434f8e1f0204081020594c51149f364d0838102ca6288a50c081020407e11e1e7cd9306121061604006103430118455184409c0802c21a54184841840c2910302040810058434a850246040807c25e34fc0807c25e3601f0979f0869f1c3e0408100f8434f8e1f020408102040b291a2061c78f9b2646040807c25e34fc0807c25e3601f0979f0869f1c3d4c0810058454685810118440983082918612902860408100f8434f8e1f0204080fc23c3cf9b810118440aa708d912702040461152046040161151a0c222143844c0c7090834702040800c2421409181020401611502146c0807c25e3a01f0979f0870d3e3e0408102ca4688a50810b020408101f847879f364e040b291a229430200b08695061210a048c081020030908502460408100184842812302040800c2421409181020400612122140c081020594a7114a10216040461102b011845518440091266cf9e8100f84bcfc03e12f3e11f1a7423c3c70681020403e10e1a7c7c0810203f08f0f3e6e040461102a9c236449c0800c2424600309083088850e113021420c0e2848c12281020403e10d3e3c7408100184842838100184842c0061210610506440c0810202708d832646040800c242141c0800c24216003090830828322060408100584540851b0203f08f1b3e10d3f0201d08f063e11f3e10d1c3d7c081020400e1130414083810202708d8327020401610d2a160400e102260c20a0c09181020404e11b064c8c0810204081020270889b3e78983041a0408102040461102644a851b0201d0831e3e10d3e3c74081005845468581003844c1030828381011844098308283081910286b84bd4c081020401610d2a1409181020403e10d3e3c7408100584546858101184409830829102860400e10227003844c384080c709083ae12fae1294754244afa84c953a
  have hit : verify 40 76561193665298432 76578854570819584 2707963131001037166 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s77 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76578854570819584 2852078319076893038) : False := by
  by_cases a : v 57
  · apply stop25s78 g
    change Fits v (76578854570819584 ||| (1 <<< 57)) 2852078319076893038
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s79 g
    change Fits v 76578854570819584 (2852078319076893038 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s75 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76578854570819584 2852113503448981870) : False := by
  by_cases a : v 45
  · apply stop25s76 g
    change Fits v (76578854570819584 ||| (1 <<< 45)) 2852113503448981870
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 45 = i) ▸ a
  · apply stop25s77 g
    change Fits v 76578854570819584 (2852113503448981870 &&& ((2^64-1) ^^^ (1 <<< 45)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 45 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s81 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220676450460631040 2852095911262937454) : False := by
  let c := 0x4081020408102073205101061c78f9b2646040810204081cc8dc4367cf0e4618140810204081003848c1061c78f9b8100384091a708d91260e040e729223255020408102040810118440a91266cf9e1c1a040809c2364498508303050204709083811c2431c206ae0400a106071426514254091a2e643e27321f120736c9116c0815c2548ef84b55af3fcc87c481cdb2445b0205709523be12d56be04081020400a122064cd820d01f846ce8418f1f0979f1dcc87c481020408102b84a91ab22542c0be12b361055abe0736c9116c08102023088132254d84b429f0979f81cdb2445b02040808c2204c8953612d0a7c25e7c23e3868fe640627320313992189cc91c481cc8ac42b0201b0968f161151aae07322b10ac0806c25a3c584546c7095a246842f320313992189cc91c481cd5244550205f0968fae12a5eae040461102702284ca284a8147095a24687990589020408101184409ab5eb60403e11f1c6c25a3c6c046113461101610d2a0c242148f320713991389cc8dc4810207320d1030e3d02003090857e11e1e7cd9381cc90c4430200b08a8d061210a1c2260a040802c22a342c08e12206105421c2261c2048e040811c256891c0801420c883848c140461100e1230e102260c2420c20a4418181020408102040f640a2020c38f1f364c8c081020408103d91b886cf9e1c8c30281020408102007091820c38f1f3702007081234e11b224c1c081ee524464aa0408102040810202308815224cd9f3c3834081013846c8930a106060a0408e1210702384863840d5c0801420c0e284ca284a812345ec87c4f643627b20b13d90f89ec8ac4f6f9224081020450990244aa0408e121075c2548d5915e5428df643e27b7c9120408102284c8122550204709083ae12a46ad7fb21b13d90589ec8ac481ec884421020270819b461102644a853e12f1a7fd90e89ec8f443dec83448102007091930702045095230a1034408e8478340810204080142440c99b041a03f08d9d0831e3e12f3e10d3e387fb20313d90189ec90c4f648e240f6456215810201f0872f1e2c22a355c0802c22a3604509945095028e12b448d085f640627b24313d92389020570952f808c22a8c2204d5c0808c2204e04509945095028e12b448d0fb20b13d90d890201f0979f807c25e7c23e3878d808c2268c2202c21a5418484291f640e27b22713d91b8902040f641a2061c7a040061210afc23c3cf9b2703d92188860400a106440c242143844c1408102384ad105811c2440c20a843844c384091c08102384ad12381002841910709182808c2201c2461c2044c18484184148830302040b640a2020c3a04081020403a11e1e391860502040801c2048cf9b8100384091a708d91260e040cad922325502040807423c3c706810202708d91261420c0c1408114264aa047095c7090838100284181c50994509502468ad901896c80c4b641625b22b10aa10b6c80c4b6486240816d524454ae0408a12a051c256891a1b641624046113461102a0c242148c08102040061210a7cd9381002841910708982810018415087089870812381003848c1400e1230e102260c2420c20a4418181020404e11b224c1c08102384841a381020408102040808c22054893367cf0e0d02007089a30a10606091408102f91588550858102040811425409123430202308815061210a460400e11347003848c3844c140801c2044c1848418414883030204081013846c893060a040801c226081c0800c242160030908308283220604081013846c19323020400e113040e040061210b0018484184141910302040808c2204c8818102040461102a4c8c0810204081032906881871e3e6c98381001840c2c0461154611026440b281020408102040808c22004893367cf0e0d02007089810a10607142640912a81020400610522050c081142640a38485140801c204063848a384841d7095235702040801420c0c122810200309085230200708982800c2420c20a44181810204006105220c0c0810200508303048a040800c242148c0801c2260a00309083082910604f408102007091820606040808c220048c0801c20405384441937e11e367e0408100184148830302040811c2420d1a2810200309085230200708123800c2420c20a441813d02040800c20a0c8818102045095234502007089810a1220608e847831f08f8ebe12b1ebe0408102284a812345020408102040810204509523440830e3c7cd9390d0624909b12040aa43622a5702045095028e12b448d0812302040809c23644982812426c44302007081130612122060400e10227003844c384080c0801420c0a384ae3848512307020408102047095a24684091810200309091030200708101811c2571c2428918381020408e121448c1c08102040811c256891a10246040800c242440c0801c20406047095c7090a2460cf40810204509502468a040808c220048c0801c2028d384441937e11e367e04081023848512307020408102047095a24684091810200309091030200708101811c2571c242891833d02040800c2420c0918102045095234502007089810a1220608e847831f08f8e1f02040801c2048c983810200508303050204709083811426514254091a281020400e113048c1c08100284181828102384841c08a1328a12a048d140810204509502468a0408102040810246d0886cf9e1c1810347020400a1030c0a0408a1325502284ca284a812344420408102040810204509523440830e3c7cdc0801c2048d3846c1a30881322560408102384ad123430202308813061212302007089820612106111062c22a04d843c2db0978d5af6040810200b086950a048c08100f84bc69f8100e84783403e12f3e10d3e387c081020404e11b228919381020403a11e1e38340801c2268c28419102a6406240802c22a3600709187089820b0200709182801c2461c2044c184148810702040810118440a850246040801420c88140816c8ac42a160400e102260c20a440838102040808c2205428123020400a106440a040be4562150b02007081130610522041c0810200308291020e040810200308291020cf408101384441937e11e367e040810200308291020cf408100284881823a11e0c7c23e387af81020400a10644081c08101f8478d9f8100e847831f08f8e1f02040808c2204c89581001844418b08a813610f0b6c25e356c0810200508303440a040807c25e34fc0807423c1a01f0979f0869f1c3e0408100f8434f8e1f020408100e847878e0c0a0404e11b221c2044c1c08114264aa04509945095028e103448e040802c22a342c0801c22608184141c0808c2204c184141840c8c309181a612d4302040800c20a0c09181020400610506048c0807c21a7e01f08f9f0868e1ebe040810018414181230204081001840c28122ca0400a106071426409157097aa8102045099024502007081018e122075c25f5c2548e984b6984855f309ea9e213a
  have hit : verify 40 76561193665298432 220676450460631040 2852095911262937454 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s82 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262384775168 2707980723187081582) : False := by
  let c := 0x40810202708d91260e04081020400e102260d1a153c486c4e241627122b1207122110840809c2360d184409912a146ad81c55244550389218886040ae12a5f4c242b54f12471389218902b84aa984b54a181020408103891b886cf9e1c18140809c23644384089c70908346af892289c49144e329223255c48144e241a27121d13891e89c48fc4e246e27122712071221108408102040b612f52b4685461102a4499b3e78706e240e240810207121d1071e3e6e040461102a9c236449850830305020408102d84bc6ad5286040809c236449c7090838100284181c509945095028102284c81408a1328a102551c2431c206ad1a2e243e27121f138be48903891e887a040809c2220c9bf08f1b5b0203f08f1b815c2555c2528ef84b55af3fc487c4e2f92240e247a21e8102005081a2047423c196c0807423c1a05709557094a3be12d56bf890e89c48344e247e271237120408102284a919145003848c2848819336083408102047090834689f846ce8418f1f0979f1dc486c4e241627122b13891189c4884421020403e12f3e6e0400e102469c2360d184409c0e244221081013846c1a3088133e12f3e11f1c44a85e243e240f789223d8102984855db09ea93f03de2488f6040a6121576c27aa4f847c740b613db61293e11f3e10e5e6c20ab468fe240627120313890589c48ac42bc486c48102047095a24702984ae1848d4ad8100f84bcfc03e12f3e11f1c6c25a3c584546a10bc480c4e24862714c912040ae12f550118455184409ab8101184409c0b613db612f1b4c256b54f12471207154911540817c25a3eb84a97ab8101184409c08a1328a12a051c2568a184a51a1e241627121b1207122110840810204081020408a12a46881061c78f9b4611026b60403e12f3f00f84bcf847c71b0968f1b02040810201d08f0f1c1812246113461101610d2a0c242148f120713891389c48dc4e247e27123d13890e89c483440c38f408102053095ad5286040161151a0c24215f847879f364f890189c490c4810200508322570200508322a612b5aa50c0e24562158100d84b478b08a8d061210a1c2260b89018902040161151a8a040161151b1c244ac2c08e1228612906105421c2261c2048f89038902071221108228102b84a57c70912b4702040807423c3c7068102284c9505083220e123050118455184403848c3840898309083082910606040810202708d91260c1408102040808c2204c8950a36040a61215702d84f6d84bc6a95b0204081020408102040810205b0978d5a4499b3e7870604894a18102040b613d1ab57c0811c24486b84bd4abea40e2408102040ea41a2061c78f9b8102384855a708d9127020408103a91b886cf9e1c1a04709085083220e113040d1f521f13a90f89020407e11e36b6040ae129477c25aad79fea43e2408100e847832d8102b84a51df096ab5f02040810200509103266c10680fc2367420c78f84bcf8eea43627520b13a9158903a91088420404e11b068c2204e04046110267c25e7c23e388950b02040b613d527e040b613d527c23e3a05b0949f08f9f0872f361055a347f520313a90189d482c4ea4562158102043091a95b0201f08f8e3612d1e2c22a35085ea40627524312040810201f0868e1ebd5c0816c25e36984ad6a98102384ad1404611546110270c2528d0f520b12040808c2204d6c0807c23e38d84b478d808c2268c2202c21a5418484291ea40e27522713a91b8902040ea41a2061c7a040061210afc23c3cf9b2702040814c256b54a1810058454683090850e1130502040161151a1604309483082a10e1130e10247020408e122568e0400a1220c1c2460a0230880709187081130612106105220c0c081020408102065205101061c78f9b2646040810204081948dc4367cf0e4618140810204081003848c1061c78f9b8100384091a708d91260e040f729223d5f9486c4ca41626522b1206522110840809c2360d184409912a146e54c9132921899491c481020408103291b886cf9e1c18140809c236443840898346860408100384089834702d8436b848d7d3090ab52b7290f899487c4810203f08f1b5b02057094a3be12d56bcfe521f12040807423c196c0815c2528ef84b55af810204081003848c99b06083407e11b3a1063c7c25e7c76521b13290589948ac481948844210202708d83461102702023088133e12f3e11f1c44a85810205b09ea93f0205b09ea93e11f1d02d84a4f847cf843979b082ad1a3f2901899480c4ca41626522b10ac081021848d4ad8100f847c71b0968f161151a842e5203132921899491c4cab922408101184409ad8100f843475f0968f5ead1c081020403e10d1c3d7ab8102d84bc6d3095ad861235287290589020404611026b60403e11f1c6c25a3c6c046113461101610d2a0c242148e520313292189020408100f843470f5eae0400e113054c256b54c0861290e1130e1024687290589948ac42b020400e11304b60403e11f1c6c25a3c58454683090858102040ae1295ead1c0810201d08f0f1c183848c140461100e1230e102260c2420c20a441818102040461102a4c8c08102040808c2204c8950a36040922862215702d84f6d84bc6a95b02040817c256b579f810205f095ad5f0201d0831e3e12f3e3a488d892442c492256240808c2204e01f0979f08f8e22542c0807c23e3a01f08f9f0872f361055a347c9103124881892441c49224e2491371248a189020409221a2061c7a040a612b5afc23c3d49f364d0839221624912b10ac08102d84bd4ad8100f847c71b0968f161151a16049107101c08102984ad6a906103430200309083461154611027020403612d1e360230880b0869506121061030a440c0810205b0978d52b604081020487051071e3e6c9c08102053095ad52860401610d2a0c242140918102478288787408101f846cf0e8102f84ad69f0872f3f21a14481020403e10e3e44ac0800c24244584540858100f8438fc03e11f3e10e5e6c20ab468f81020408102040802c22a347af56a50810b02040b613d5ea6040807c23ebc7c0816c25ea4d843c28d5b024406884244c6892363448123c3443d0201f0978d7e11e1e7cd939060624908d12040810201f0869f1ebd5c0816c25e36984ad6a943020403610f5a360230880b08695061210a048c0810205b0978d52b60408123e7443e6c9c08102053095ad52860401610d2a0c242140918102040b612f1aa56c08123cdc4364e0408102984ad6a9430200b08695061210a048c0810205b0978d52b60408102040b612f52b46852b02040814c256b54a1810058434a830908502460408100184848850302040802c22a0428d8102984ad0c0b613db612f1aa56c08102040817c89c45ead4a102160408100584540851b02053095a1816c27b6c25e354ad8102040816c25e354ad21020408102d84bd4ad1a1518440ac0800c242151845518440091266cf9e8102040810118440091266cfc0817c256b4f847d7c0806c25a14f84bcf847c69d08f0f1c1a0408102d84bc6a95b020403e10e5e7e0408102440388408950b0201f0872f361055a347c0810201b082ad1a3e0408100d841478d5b02040810205b0978d52b471e8100f84386bf08f0f3e6e040810201b082ad1a3c840810201b0968f1a1518440aa708d912702040814c256b54a18101184548030909181005845468309083088850e113021420c0c14081020401610d2a14091810201f0979f1d020403e11f1c160403e10e5e6c20ab468f8102040802c21a542812302040810058434a8502460408102040461102a140917b0201b08785b613d1ab54c08102d84f46ad8100f843475f0968fae1295eae0408100f847c70d1f02040807c21a7c70f8102d84f57c0b613db612f1ab54c08100584546858101184409830829186129031c256860408100d841568d1f0204080fc23c3cf9b810118440aa708d912702040461152046040161151a0c222143844c0c7095c7090838a1024689940810202708d91260e04081020400e102260d1a1535486c4aa41625522b1205522110840809c2360d184409912a146ad810204080fc23c6d6af3f02040807423c196af8100e8418f1f0979f1d5486c4aa41625522b12040461102700f84bcf847c7112a160403e11f1d00f847cf843979b082ad1a3ea901895480c481548ac42b0201b0968f161151a842d52031204086123530118455184409a1810201b0968f1b011844058434a8309085235480c481020400e11304b54c00e1130e102468605522b10ac0806c25a3c584546830908581003848c1400e1230e102260c2420c20a441818102040810202308813225428d5b020403e12f3e3a040810201f08f8e22542c0807c21cbcd841568d1f0204081020408101f84787ad527cd93420e04912b10ac0806c25a3c5845468581001840d0c04611546110270200b0869506121061030a440c081020401610d2a14091810201f0979f1d020403e11f1c160403e10e5e6c20ab468f81020403e11f1c347c0810201f0869f1c3e040b613d5f02d84f6d84bc6ad5302040161151a1604046110260c20a46184a40a18102040361055a347c0810203f08f0f3e6e040461102a9c236449c0810118454811810058454683088850e113031c2420d1c08102003090850246040807c25e38fc08100584540858100f843979b082ad1a3e0408100d843c28d5b020408101f847879f364e040810205b0978d5aa50c0802c21a54184842812302040800c242140918102040061210a048c08102003090850246040810200b08a810a356c081020401611502146ad810118440ac04611546110024499b3e7a0403e12f3f00f84bcf847c69d08f0f1c1a0408100d841568d1f0204080fc23c3cf9b810118440aa708d91270200309091800c2420c222143844c085083038a123048a0408100f847c70f1b02040061210a0e040061210b0018484184141910302040800c20a0c8818102040800c20a0c8817b02040161150216d84f46ad8100f8434fc03e11f3e10d1d7c25a3d7c081020030828302460408100f8434f8f1d0200308283800c20a0c206440a18102040800c20a0c0917b0201b08785b613d1b4c242b6b84bd4c081020401610d2a1409181020403e11f1c3c6c08100584546858101184409830829102860400e10227003844c384080c709083ae12fae1294754244afa84c953a
  have hit : verify 40 76561193665298432 76561262384775168 2707980723187081582 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s80 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262384775168 2852095911262937454) : False := by
  by_cases a : v 57
  · apply stop25s81 g
    change Fits v (76561262384775168 ||| (1 <<< 57)) 2852095911262937454
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s82 g
    change Fits v 76561262384775168 (2852095911262937454 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s74 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262384775168 2852113503448981870) : False := by
  by_cases a : v 44
  · apply stop25s75 g
    change Fits v (76561262384775168 ||| (1 <<< 44)) 2852113503448981870
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 44 = i) ▸ a
  · apply stop25s80 g
    change Fits v 76561262384775168 (2852113503448981870 &&& ((2^64-1) ^^^ (1 <<< 44)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 44 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s72 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262384775168 2852113640887935342) : False := by
  by_cases a : v 37
  · apply stop25s73 g
    change Fits v (76561262384775168 ||| (1 <<< 37)) 2852113640887935342
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 37 = i) ▸ a
  · apply stop25s74 g
    change Fits v 76561262384775168 (2852113640887935342 &&& ((2^64-1) ^^^ (1 <<< 37)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 37 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s70 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561262384775168 2870128039397417326) : False := by
  by_cases a : v 54
  · apply stop25s71 g
    change Fits v (76561262384775168 ||| (1 <<< 54)) 2870128039397417326
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply stop25s72 g
    change Fits v 76561262384775168 (2870128039397417326 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s86 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 131730289100587008 2870127970677940590) : False := by
  let c := 0x1b42
  have hit : verify 40 76561193665298432 131730289100587008 2870127970677940590 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s88 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 383931868233334784 2834099173658976622) : False := by
  let c := 0x1020408102040810202308a90041871e3e6c9918102040810c2528d0a51b0200b086a5810200b086a521020408102040802c21a941061c78f9b461102644a858102047095a147020408e12b428e04081020408101b40388408950a6cf9e1d02047095a18102384ad0c0811c256860408e12b4302040ae12f52ae040861294b1c25684d9f3c391860502007081238100384091c0801c2048e0400e1024702007081238102047095a147020408102040802c22a357ab52852850e123041871e3e6e0408102040808c22054f9e1c18140811c25684384091a708d91260e0408102b84a51ab5f02040815c2528d5af810058494ac0802c24a560408100584552a1530204709083ae12946ad7851b0203f08f1b8101f8478dc0810204081020230881322542a542a60408e121075c2528d5af8101f8478dc08102043094a34296040808c2204c88b092950a7c25e34fc0807c25e360408102b84a51ab5f02040161252a14f84bc69e8100f84bc6c0807c25e36040811c256851c0809c236443848c983047423c1a04081020400e123266c1820d01f846ce8418f1f0979f0869f1c3e0408100d0418834f8e1f02043092a9810c2530c24a8d0c0808c22a4202308aa3088138102184954c08612986125470204080fc23c3cf9b461154611026848c0802c24a5600b0928b08a8d8102043094a32b020403e11f1c3c584546c086123161151610d4a86040808c2204d2c08100f847c70f161251b01184405849458434a83090910b0200709193801c2461c2260a040810203f08f0f3e6c9c0810201d08f0f1c183844c140861250e1130e10246860408102b84a57ab4702040807423c3c7060e1230501184403848c384089830909181003848c9c016125161151b02040807423c3c7060e1230e113040c2420c222141818102040800c20a441817b02040800c20a4418181020404e11b224c1c08100184842918100384091c00612106105220c0bd590205b09eac8102d84f564081020030829102860400e102031c2420d1ab810203f08f1b3f0201d08f063e11f1d7c2563d7c0816c27ab205b09edb0962f8102d84f5640816c27ab20400e10227003844c384080834702d84f6d84b2b848d7ab8102d84b17c0816c258be040810201d08f0f1c18140809c2364438408983470200308283800c20a0c206461848c0d3095a1530205b09eac816c27b6c258a605b09edb0965b094af8102d84b14c0b612cb61295f0205b09629816c2596c252be040b61295f0205b09629816c2596c252bc840810203f08f0f3e6e040b61295e9c2360d184409912b0205b094af8101184409c0b612cb61295e460400e1130502d84b2d84a578308883161150216040b612c5f02040b612c5eae0400e102271c2560d1c08102d84b17838102d84b178308191861230302d84b2984ae1848e184054cb082a14b0205b09eac816c27b6c258be05b09edb097db09625816c27b6c25f6c2596c24aa6040b612c4b02d84b2d84954c08102d84b129e81020270888326fc23c6e05b09edb0965b092a93f02040b612c4a7a04081003844c083047423c1a05b09edb0965b092a93e11f1d02d84b2d84a6d8494f847cf843978f8102d84b17c0b612fb612c530205b0962f816c25f6c258a6040b612c530205b0962f816c25f6c258a48408102040810205b09629041871e3e6e0400e102469c2360d184409912b0204086123528604046110260c242460400e113040c2420c2220c584540c0b612cb61299612116115161014a6c21e146adea12ae2139ca122
  have hit : verify 40 76561193665298432 383931868233334784 2834099173658976622 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s90 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701509261492224 2545868797507264878) : False := by
  let c := 0x1020408101184409912a16040807c25e34fc0807c25e3601f0979f0869f1c3e040810204080fc23c3cf9b26841c0800c2068602308aa3088132302040810203f08f0f3e6c983810058435283081a1810058434a8309083081910a06040817c2563d7c0814c2568605b09edb0962f53c4b1448102003081910302984ae184054a18102040461102644ac0800c20644584540cb090854bc446c4810205b092a93f0205b092a93e11f1d02d8494f847cf843978f8102040461102644ac0800c20644584540c09612116115161014a6c21e146ad8102040808c2204c8950b020403e12f1a7e0403e12f1b00f84bcf8434f8e1f0204081020407e11e1e7cd93420e040061034301184551844099181020408101f847879f364c1c0802c21a941840d0c0802c21a54184841840c8850302040807c23e387afe2aa627154312040061050700184141840c88142a78aa5890204006103220605b09643080a94302040808c2204c89581001840c88b08a81961210a978a8d89020407e11e367e040b61294a7c23e3a05b0929f08f9f0872f1f02040808c2204c89581001840c88b08a81812c2422c22a2c20294d843c28d5b020408100f847c70f1a16040812c242152c08100f847c70f81005845529b087851ab60408102040810203f08f0f5a94f9b26841c0800c2068602308aa308813230200b08aa5802c24a2c22a360401610d2a0c2420c206442818102040808c2204c8950b02040461102646040061210700184841840c8850302040802c22a0428d8101f8478d9f0869f8100e847831f08f9f0868e1f0205b09eac816c27b6c2583605b09edb0965b086a5be10f5abe0408101184400932302040807c23e3878d81020408101f847879f364c1c0802c21a541840c8810b02040807c21a7c78e81020403e10d3e3c7408102023088132256040807c23e3878b08a8d0a96040061030b00184141840c8c309281430205b09eac816c27b6c2589605b09edb0965b0928da61215b5c25ea55aa81020403e10d1c7c7c0810201f0871f1e36040802c21a950c0802c21a54184848810b02040b612c5ea6040810c202a50c0816c252be584842a5e0d0a240807c21c7e01f08f9f0872f1f0200b08a81802c22a2c20294d843c28d5b020408101184409a102460408100f84bcf8f1b020401610d4a860401610d2a0c24244085810205b0962f5302040861015286040b61295f2c242152f068d12040816c24aa4fc0b61253e11f5e3e040161150300584545840529b087851ab60408100184848810b02040b612c1aa6040810c202a50c0802c20236584842a55b02040800c24244085810205b0960d5302040861015286040161011b2c242152ad81020400612122042c08102d84b06a98102043080a9430200b0808d961210a956c08102003090910216040816c258354c08102184054a18100584046cb090854ab6040810200b086a542042c08102d84b06a98102043080a9430200b0808d961210a956c08102040b610d5295690810200b086a50a8c22056040061210a8c22a8c22004893367cf408102040808c22004893367e040be12b5a7c23ebe040361055a7c25e7c23e34e847878e0d02040807c21c34f8f810205b096294b02040161154a160403e10e5e6c20a3c6ad8102040361051e356c0810201b087851ab60408102040961210a9568e3d0201f0870d7e11e1e7cdc08102040361051e35690810200b0928d0a8c220553846c8938102043092a9430202308a9006121230200b08a8d06121061110a1c22604284181c5095028102040802c21a548810b02040802c22a042a5810201f0872f1f0200b080a53610f0a356c0810201b087ad1a16040810200b0869522042c0816c2589605b0965b0928d5aa6040807c21a387c0816c24a36f843d6d7094af5702040806c20a3c6ad81020407e11e1e7cdc0808c220553846c893810202308a90230200b08a8d061110a1c22606384ac1c0810205b0960d5aa6040961055b0c2529604006105230c2530c24a06384ae3840d0c509545081238102040961210a956c08100f84bcf8e810201f08f8e0b0201f0872f361055a347c0810204081020407e11e1eb529f364d08381001840d0c046115461102646040161154b0058494584546c0802c21a54184841840c8850302040812c242152ad810201f0979f1d020403e11f1c160403e10e5e6c20ab468f8102040810204080fc23c3d6a53e6c9a10702003081a1808c22a8c2204c8c0802c22a9600b0928b08a8d810058434a8309083081910a060408100f8434f8f1d020408101184409914a56040802c22a956c0807c23e38d84b478d0b0204081020408101f84787ad4a7cd93420e04006103430118455184409918100584552c016125161151b0200b08695061210610322140c08102040461102644a85810202308813230200309083800c2420c206442818102040808c2204c8815902040161150216d84b06c0812c24216d84b2d84352ad81020401611502146c080fc23c6cf8434fc0807423c18f847cf843475f0968f5ead540810201f086af3e3e040806c25a3c6c08100584352a1810058434a830909102160408102040816c21abd6a542048c08100d843d68d810200b086a5430200b086950612122042c081020030909102160408100184848810b02040800c2424408581020400612122042c0810204b090ad4a16040461102b011845518440091266cf9e8100f847d7c03e12f3e11f1a7423c3c7068102040361055a347c0810203f08f0f3e6e040461102a9c236449c0800c2424600309083088850e113021420c0e284a81408102040461102644a85810201f0978d3f0201f0978d807c25e7c21a7c70f81020408103d9628894f9b26841c0800c2068602308aa30881323020401610d4a86040810203f08f0f3e6c98309083810058434a8309083081910a0604081020230881322542c08100f84bc69f8100f84bc6c03e12f3e10d3e387c0810204081ed52c44a7cd93420e0400610343011845518440991810200b086a543020408101f847879f364c184841c0802c21a54184841840c8850302040807c21a7c78e8102040f6b862212294afb59b12040802c24a54fc0802c24a54f847c70f1a160408102040f6b962253e6c9a10702003081a1808c22a8c2204c8c08100584352a1810204080fc23c3cf9b260c2420e0401610d2a0c2420c2064428181020404e103364c8c0f6f3620df6f56240f6f4221081013840cda30881322542c08102040810207b78d1030e3c7cd93420e0400610343011845518440991810200b086a54302040810207b78d1030e3c7cd9306121070200b08695061210610322140c08102003081852206040810118440981230200b09295802c24a2c22a0428d8102040800c206148813d020404e103224df8478d9f0869f8102040800c206148813d02040800c206148813a11e0c7c23e7c21a387af56aa0408100f843471f1f02040807c21c7c78d810200b086a5430200b086950612122042c0810207b28d112a102460408100f84bcf8f1b020401610d4a860401610d2a0c2424408581020400612122042c081020030909102160408100184848810b02040800c242440858102040802c21a950810b0202308815808c22a8c22004893367cf40807c25e7e01f0979f08f8d3a11e1e38340810201f0870d3e3e0408101f847879f3702023088154e11b224e0400612123001848418444287089810a10607142540a0408102023088132205640817c2563ed84b17c0812c24216d84bed84b12c0806c21e16d84bed84b2d84946c081020404611026440ac810201f08f8e1f6c258be040961210b6c25f6c258960403610f0b6c25f6c2596c24a3604081011844099103020408100e8418f1f1e3a0408102040061210a7cd93070200308185808c22a8c2204c8815902040800c206440a18100584540cb09085b612c4b020403e11f1c3e04016115026c21e16d84b2d84946c08102023088132206f843ed84b2d8496d84357ab550205b0962f816c25f6c2589605b097db0965b0928d8102d84b17c0b612fb612c4b02d84bed84b2d84946c0816c2583605b0965b086a58102d84b06c0b612cb610d4b0205b0960d816c2596c21a96040b612c1b02d84b2d84352c0816c2583605b0965b086a58102d84b06c0b612cb610d4b02003090854611546110024499b3e7a040810204046110024499b3f02d8494f847d7c03e12f3e11f361051a7423c3c7068102d84b12c0b612cb61251b0204080fc23c3cf9b8102d84b12a708d91816c25f6c2596c24a349c08102d84352a18102d84357830909181005845468309083088850e113021420c0e284a812d7b02040800c2064408581020400610322042c081020030819102160403e10d3f00f847cf843470f5eae0408100584546854b020030819186125034c256860408100f8434f8e1f02040807c23e3878d81020408101f847879f364c1c0802c21a541840c8810b02040807c21a7c70f81020403e10d3e387c08102023088132256040807c23e3878b08a8d0a96040061030b00184141840c8c3092814302040808c2200499181020403e11f1c3c6c0810204080fc23c3cf9b260e0401610d2a0c20644085ae12fa612156aa040810201f0869f1ebd5c0810c24a06984ad0c081020403e10d3e3d7ab8102184940d3095a18102984ad0c0814c25686040a612b4302053095a18102984ad0c0808c2205602308aa308801224cd9f3d020403e10d5eae04086125034c25684e847878e0d02053095a181020407e11e1e7cdc0808c220553846c8938102040800c222147af57001844418415087089810a10607142540a040b612c4b02d84b2d84946c0816c258be05b097db09625816c25f6c2596c24a35540816c24a36040b61251b02040810204046110024499b3e7a040361051a7423c3c706810205b0928d2702003088850e113021420c0e284a8153095d3090ade613d5302040806c25a3c6858102040802c21a548810b0205b09625816c2596c24a356bd8102040802c21a548810b0205b09625816c2596c24a356f309ea981020403612d1e342c081020401610d2a440858102d84b12c0b612cb61251ab5ec08102d84946ad8100f843475f0968f8102040802c21a548810b0201f0869f807c23e7c21a387c0b612cb6125b610d5af57c081020401610d2a44085e613dae12fa612d52ae0408102d84946ad7b02040b61251ab7984f54c081cc27aa6040e613d53020408103984f54861c7a0403e10e1afc23c3cf9b810207309ea92102040161251a1518440aa708d91270207309ea98102040b61251ab5ec08102d84946ade613d5246040161154b005849458454683088850e113031c2560e040812c20ab52c0800c20a46184940c0810200b08a8d0a9604006105230c24a06040b612c1b02040161151a16040b612c1a0c20a440c0b610d96105861014ab5ec0e613da612d8612586101531c2571c20686284aa284091b9
  have hit : verify 40 76561193665298432 95701509261492224 2545868797507264878 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s91 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701492081623040 2545868780327395694) : False := by
  let c := 0x408102040461102644a858102040810207193710d9f3c39186050204081020400e123041871e3e6e0400e123049c2364498381c6554455c654c4e328627194b1207191b106c08101184409911610d2a152a153c651c481020401610d2a152c0ae12a8612552860408102040e326e21b3e78706050202708d910e102271c2420d1abe323e27191b138c8f89c657c4810058494ac0ae12aae12946ad7851bc647c4e32be24080fc23c6e05709557094a356bf8c8d8902040810c2528d0a5810202308813222c24a5429f0978d3fc64744e327a21ee321a27190512040811c242ad1c0809c236443848c983047423c1a04081020400e123266c1820d01f846ce8418f1f0979f0869f1c3f8c8189c640c48102184954c08612986125470204080fc23c3cf9b461154611026848f19031207192b10ac08100f847c70f161151b021848c58454584352a181c652c44b020403e11f1c3c584946c046110161251610d2a0c242442f190312040810203f08f0f3e6c9c0810201d08f0f1c183844c140861250e1130e10246860408102b84a57ab4702040807423c3c7060e1230501184403848c384089830909181003848c9c016125161151b02040807423c3c7060e1230e113040c2420c22214181e32b62719591167195f1207195511540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7f1953138ca189c651c48102040807423c3c706050202708d910e102260d1c0800c20a0e003082830819186123028607195511540810038408083ae12a4702d84b2b84aab848d7d3090ab53c652c4e321627192b138c9189c64844210204080fc23c3cf9b8102d84a57a708d83461102644af190312040461102702d84b2d84a579181003844c140b612cb61295e0c2220c58454085e32862408102b84a97ab8100384089c7095834702040b612c5e0e040b612c5e0c206461848c0c0b612ca612b8612386101532c20a852f191b138c8f89038c9e887a040809c2220c9bf08f1b816c27b6c2596c24aa4fc0e327a21e81020400e113020c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e3f8c8589c64ac4e324627192110840810204081c64144041871e3e6e0400e102469c2360d184409912b0204086123528604046110260c242460400e113040c2420c2220c584540c0b612cb61299612116115161014a6c21e146ad8102040808c2204c8950b020408102040e726e21b3e787230c0a0408102040801c2460830e3c7cdc0801c2048d3846c89307039cac88b39c8d89ce42c4e7256240e724221081013846c1a308813225428de729627394312040815c254bd5c0801c2044e384ac1a34302040808c2204c895816c2582c22a36584842a55bce47c4e723e2408102d84b12ad8102b84a91df096ab5e7f9c8f8902040b612c4ab6040ae12a477c25aad7c08102040801c2464cd83041a03f08d9d0831e3e12f3e3b9c8d8902040815c2548d5af810058494a9f0979f8100e847831f0979f08f8e0b020407e11e367e0403a11e0c7c23e3a05b0929f08f9f0872f361055a347f3903139c818902040816c21abd6a581020570952f570c24a8e0408101f847879f368c22a8c2204d091e7206273943139ca389039c9588560403612d1e2c22a355a3810c2462c22a2c21a950c0810205b0962f5a960403612d1e2c24a360230880b0928b086950612122179c8189ce50c4e7296240801c2260a05b0965b086af5a960430928708987081234302040815c254bd5a381020403a11e1e3830709182808c2201c2461c2044c184848c0801c2464e00709187089828100d84b478b0928b08a8d06121061110a0c0c08102040810207b905101061c78f9b264607b91b106fb92b1207b92110840810204081ee4144041871e3e6d184409912a17dc8389ee4144f720e27b90d13dc8e89ee4f44f727e27b93710d9f3c3918605ee49c4f726e27b93f13dc9e89ee4744f721a2408103dca188852850e123041871e3e6e040810207b93f10f9e1c18140811c242ac384091a708d91260fdc8f89ee46c4f723e27b95f1207b95511540811c2420eb84a91ab5e146fb91f13dcaf8903dcaa88aa0408e121075c2548d5aff723624081020408e12b068d0a5810202308813222c24a5429f0978d3fee4744f727a21ef721a27b90512040811c242ad1c0809c236443848c983047423c1a04081020400e123266c1820d01f846ce8418f1f0979f0869f1c3fdc8189ee40c481ee52c44b02040ae12a5eae184951c0810203f08f0f3e6d18455184409a123ee40c4f728627b9471207b92b10ac08100f843978f161151aad1c086123161151610d4a8607b94b112c08100f847c70f161251b01184405849458434a83090910bee40c4f728627b94b112c0861250e1130e10246860408102b84a97ab4702040807423c3c7060e1230501184403848c384089830909181003848c9c016125161151b02040807423c3c7060e1230e113040c2420c2221418181020404e11b224c1c08100184842918100384091c00612106105220c0c081032b02880830e81020408100e847878e46181408102007081233e6e0400e102469c23644983810206562b10aa10b020408195954454ad1a1810118440a8309085230200708982801c2261c2048e0400e102260c2420c20a441815902040800c20a441818102040800c20a0c881550204709083ae12a46ae04080fc23c6cfc0807423c18f847c75f0958fb612c5f02040809c236449838102047095834702003081918612302860408101184409912b020030888316115032c24216d84bed84b12c0810200309091020e04080fc23c6cfc0807423c18f847c70f8102040461102644ac0800c2220c5845409b08785b612fb612cb61251ab5ec0810201f0869f1c3e0408100f847c70f1b9520c48100584946c0161251610d2a4408581020654c711186050204080fc23c3cf9b81003848c12708d91279520c481003848c1400e1230e1022646040161151b003848c3844c10308885020e04081001840c8810b02040809c2360c99181020403e11f1c3c6c081003844c103810058434a8308191021554081020030819102160403e10d3f00f847cf843470fae12a5f02040810058434a9102160400e10227003844c38408083ae12fae12a46ae0408100f8434f8e1f02040807c21a7c70f8102040461102644ac08100f847c70f161151a152c0810201f0869f1c3e040810201d08f0f1c18140809c236443840898386125470200308283800c20a0c20646184961848c0d3095a18102040800c20a4408359020403e11f1c3ed84b17c0810058454085b612fb612c4b0201b08785b612fb612cb61251b4c2574c242b7984f54b9
  have hit : verify 40 76561193665298432 95701492081623040 2545868780327395694 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s89 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701492081623040 2545868797507264878) : False := by
  by_cases a : v 34
  · apply stop25s90 g
    change Fits v (95701492081623040 ||| (1 <<< 34)) 2545868797507264878
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 34 = i) ▸ a
  · apply stop25s91 g
    change Fits v 95701492081623040 (2545868797507264878 &&& ((2^64-1) ^^^ (1 <<< 34)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 34 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s87 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701492081623040 2834099173658976622) : False := by
  by_cases a : v 58
  · apply stop25s88 g
    change Fits v (95701492081623040 ||| (1 <<< 58)) 2834099173658976622
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply stop25s89 g
    change Fits v 95701492081623040 (2834099173658976622 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s85 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 95701492081623040 2870127970677940590) : False := by
  by_cases a : v 55
  · apply stop25s86 g
    change Fits v (95701492081623040 ||| (1 <<< 55)) 2870127970677940590
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 55 = i) ▸ a
  · apply stop25s87 g
    change Fits v 95701492081623040 (2870127970677940590 &&& ((2^64-1) ^^^ (1 <<< 55)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 55 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s94 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 274719577269600256 2869002070771097966) : False := by
  let c := 0x408102040461102644a85810204081020408102073bdf117ab544499b3e787220dcee1c4810204081002848830e3c7cdc08014244193846c893060a073bd911673b9b139dc589ceeac481cee844210202708d83461102644a851bcef2c4e77862218102040461102644ac0b612c161151b2c242152ade778e273bc3139de389020401610d2a16040ae12a5f2c20ab55a543cef1c4e77862408102284a81058102284a814b082ad4a86040810204081020408102d84946ad5e4499b3e787060502b84be28409547090ab45cee1c4e774e273bb7139ddf89ceef44e773a273b8d1030e3c7cdc0808c2205604709147090ab4e11b224f9dc289cee344e773a273bbd139ddf89ceedc4367cf0e0d0238486284a82841910708982068f9dcf89cee7c4e77be240e77b222c8102584842db096255b0204081002841818244aa0408e121075c2548ef84b55af3fcee7c4e77be240e77b222c8102584842db096255b0204081002840c30244aa0408e121075c2548ef84b55afe773a273b8d139ddf89ceedc481020408a12a46451400e1230a122064cd820d02040811c242881a37e11b3a1063c7c25e7c773b9b139dcf89cef7c48102040801420c0c122550204709083ae12a46ad7c081020408e122068d0a5810202308813222c24a54f84bcfc0e777a21e810200509103047423c18f84bcf847c705e773e240e777a21e81020270888326fc23c6cfc0e777a21e810200509103047423c18f847c740b612cb61253e11f3e10e5e6c20ab468fe7706273b83139de189cef2c481cef64459020403e11f1c3ed84b06c0817c2563ed84b2d84357ad4bcef1c481cef544550205f0968fae12a5eae073bd511540810201d08f0f1c1a284a8147095a28612546848f3b83139de189cee2c4e77562158102047095a25b0201f08f8e3612d1e2c22a351c09612d86123161151610d4a879dc589cef2c481cef644590205f0958fb612c5eb52c08101184409ad8100f847c71b0968f161251b011844d184405849458434a83090910bcee0c4e7786273bcb139dc389cee9c4e776e24081039dc6881871e8100f84357bf08f0f3e6c9c080142441a05b0965b086af0e11304b52c08e122861250e1130e10246879dc38902073bd5115228102b84a97c70912b4702040810205f0968f5ead522810201d08f0f1c14244183848c14046115461100e1230e102260c24246040810203f08f0f3e6c9c0811c244ac3844d1c0806c25a3c58494584546c080142441a00b0928b08a8d0e1230e113040c2420c2221418181020404e103364c8c0f773620df7756240f774221081013840cda30881322542fbb8513ddc289eee344f773a27bbbd13dddf89eeedc4f774e27bbc513ddea89eef5c4f77be22f56a8893367cf0e441bddc389eee9c4f776e27bbbf13ddde89eee744810207bbc3110a50a142441871e3e6e0408103ddef88bd5aa4502040f777e21f3c382848832708d91260c17bbc713dde189eef1c4f7796240f773620d810202308813222c21a542ab4a87dde389eef0c4f7796240f77aa22a81020408102040802c21a54893367cf0e0d14254082a5430204081020408103ddef88bc893367cf0e0c0a057097c50812a8e121568bddc389eee9c4f776e27bbbf13ddde89eee744f771a2061c78f9b810118440ac08e1228e121569c236449fbb8513ddc689eee744f777a27bbbf13dddb886cf9e1c1a047090c509505083220e113040d1fbb9f13ddcd89eee7c4f77be27bbd713ddea89eef14481eee3440d020404e11b224c2841818244aa040161252b023848a384841d70952356bc28df773e27bbdf13ddeb89eef544f778a240f771a20681020270889b261420c0c122550203f08f1b811c2451c2420eb84a91ab5feee6c4f771627bbcb13dde18902047095a2811c2571c2440d1a14beeeac481eee84421020270819b46110264458494a853e12f1a7fddce89eeef443deee344f770a240810201f086af56aa0403e12f1b142548d1408102384855a381013846c887091930a1220608e847837bb9d13ddc689eeefc4f776e240810204509523228a0070918509103266c10681020408e121440d1bf08d9d0831e3e12f3e10d3e387fbb8313ddc189eef0c4f7796225f778e240815c254be02308aa3088135703ddea88aa0408100e847878e0d142540a384ad143092a34247ddc189eef0c4f778e240f7756215810201f0872f1e2c22a355c0f77aa22a81020403a11e1e38345095028e12b448e0408100f84bcf8f1d0c2462c22a2c21a950fbb8b13dde58897ddcd890201f0979f807c25e7c23e3878b0928d808c2268c2202c24a2c21a5418484885f770627bbc313dde588960470914309287089870812343eee1c48103ddea88a9140815c254be384895a38102040810201f0869f1ebd5aa45020403a11e1e382848830709182808c22a8c2201c2461c2044c184848fbb8713ddd389eeedc4810207bb8d1030e3d0200b08a8d7e11e1e7cd938103ddea88a9140802c22a3638489587089a38102040810200b08a8d1ebd5aa45020403a11e1e3828488307091870898206121061110a0c0c081020404e11b224c18281020450950245020404e11b224e0400a106441c226081a3810206f6ab10aa10b02040811c256891a1810118440a8309085230200708982801c2261c2048e0400e102260c2420c20a441818102040807420c78f8f1d0204081037b2b88ad50e441b7b038902040801424418f9b81002848832708d91260c140dec862218102047090ab5502040807423c3c7068a12a048b7b03890204080fc23c3cf9b810118440aa708d912702040807423c3c70681142541420c883844c10347bd80c4dec0626f60b137b158855085dec0626f64312040decaa22a5702045095028e12b448d0ef60b12023089a308815061210a460408102003090853e6c9c0800c242143844c140800c20a843844c384091c0801c2460a00709187081130612106105220c0ac81020400e123260c14081001848429181003844c1400612106105220c0c081020030828322060408100184141910302040808c2204c88181020408102040808c22004893367cf0e0d02007089810a106060912a8102384890c08e1228e121075c2548d5c081020030829106060408102003082910604f408101384441937e11e367e0408102003082910604f408100284881823a11e0c7c23e3af84ac7db0962f81020408101f847879f364c8c081013846c8938100284191400e1230e10126081c081020404e11b224c1828102007089820702023088130610322060408e12b4502384ae384881c3080a34302040801c2464c18281020400a106440c14081020408a12a468811081013846c1a3088132256040808c2204c8c0801c226081844418b08a81961210b6c25f6c2589604081020408e12b448d08123020400612122060400e11305003844c384080a30702040801c204051838102040801c204051833d020404e111064df8478d9f8102040801c204051833d020400a1220608e847831f08f8e1f02040801c226081a381020400e113040d1c081020408a12a048919081013846c1a3088132256040061212300184841844418b08a813610f0b6c25f6c2596c24a356bd8102040810204081037a4188051020c38f1f364c8c08101f8478d9f8100e84783403e12f3e10d3e387c081bd32c44a577a4d890201f0979f807c25e7c23e3878dde906240de996225810201f08f8e1e2c24a360230880b0928b0869522042ef487137a4389bd31c4de98a26f55311522464f7a4389bd31c481142541420c891c0810203f08f0f3e6e0400a1220c9c236443848c982de90624081037aa988a912381002848830709182808c2201c2461c2044c8c0801c2464e00b0928b08a8d8100284883070918708982061110a041c0810202708d8326460408100f847c70f1b020400e113040e0401610d2a0c2064408581020404e11b064c8c08102023088132256040801c226081c0802c21a541840c8810b02040802c22a0428d8101f8478d9f0869f8100e847831f08f9f0868e1ebe04081013846c1932302040807c23e3878d810200708982070200b086950610322042c081020230880126460408100f847c70f1b02040810203f08f0f3e6c983810058434a83081910216040810200b0869522042c081020401610d2a440858102040810202308801224cd9f3d0201f08f8d3a11e1e3834081013846c893810018444287089810a1060609157097aa8102040802c21a548810b02040810058434a910216040810200b0869522042c081020401610d2a440858102040810202308801224cd9f3d0201f08f8d3a11e1e38302450200708113801c2261c20406384881d7097d709523570204081013846c893060a040807c25e34fc0807423c1a01f0979f0869f1c3e040810202708d91260c1408101f8478d9f8100e84783403e12f3e10d3e387c081020400a1220c4c1828102040810203f08f0f3e6c9830502040810201d08f0f1c1811081013846c1a3088132256040810200509106260c140807c25e7e01f0979f08f8e1e2c22a342a581020403e10d3e387c081020403e10d3e387aa81020403a11e1e383450950245020408100e847878e0c0a0404e11b221c2044e384881c3092a3810200b08a8d0b0200708982061050702023088130610506103230c24b0c24606984ad0c0810200308291020e0408102023088150a048c081003848c98281037b1588542c0801c2044c1841488106b204081001841488107020407e11e367e0403a11e0c7c23e387db0962f81020400e10126081c0810202308813225604006111062c22a042db097db09625810201f08f8e1f0200b08a813610f0b6c25f6c2596c24a36984ae984856f309ea9e213a
  have hit : verify 40 76561193665298432 274719577269600256 2869002070771097966 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s97 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 418839163391967232 2724886882695242094) : False := by
  let c := 0x408102040810206f505101061c78f9b264606f51b106ef52b1206f52110840810204081bd4144041871e3e6d184409912a177a8389bd4144dea0e26f50d137a8e89bd4f44dea7e26f53710d9f3c3918605bd49c4dea6e26f53f137a9e89bd4744dea1a240810206f553114a14a143848c1061c78f9b8102040461102a851c0810206f53f10f9e1c183848c12708d91260f7a8f89bd46c4dea3e26f7d5117851bbd47c4defaa22fdea36240810203f08f1b4296040808c2204c88b092950a7c25e34fef51d137a9e887b7a8689bd414481020403e12f1a851c0809c236443848c983047423c1a04081020400e123266c1820d01f846ce8418f1f0979f0869f1c3f7a8189bd40c481bd4ac42bbd4844210204080fc23c3cf9b461154611026848ef5031206f52b10ac08100f847c70f161151b021848c58454584352a181bd52c44b020403e11f1c3c584946c046110161251610d2a0c242442ef50312040810203f08f0f3e6c9c0810201d08f0f1c183844c140861250e1130e102468606f547111c0810201d08f0f1c183848c140461100e1230e102260c242460400e123270058494584546c0810201d08f0f1c183848c3844c103090830888506077b6a89bd954459bdf544dea3e240dea7a21e81020270888326fc23c6cfc0dea7a21e81020400e113020c11d08f063e11f1c3d7ef553137aa189bd51c4dea0e26f505137a868902040dea6e21b3e7a0403e11f5e7423c3c706050204080fc23c3cf9b810118440aa708d910e102260d1c081bd4ac42a160400e113040c20a0e04046110260c20a0c206461848c0a153bd52c4dea1626f52b137a9189bd4844210204080fc23c3cf9b81003848c12708d83461102644aef5031206f52110840810203f08f0f3e6d1844099181003848c9c00e1230e113040c2220c58454085dea8626f54712040810201d08f0f1c18140809c236443840898347020400e113040e04046110260c206461848c0c0b612fb612c8612386101532c20a852ef51b137a8f89bd4fc4dea7a21edea6e2408101184400918100384080a70888326fc23c6cfef51d137a9e887b7a8689bd414481003848c9c00e1230e113020c11d08f063e11f1d02d84b2d84a6d8494f847cf843978fdea1626f52b137a9189bd48442102040810206f505101061c78f9b81003848c12708d83461102644ac081021848d4a18101184409830909181003844c1030908308883161150302d84b2d84a658484584545840529b087851ab604081013840cd932303788d883778958903789088420404e103368c2204c8950b02040def8a22f0a3606f7c5117c0810058494a853e12f1a7e06f7c5117c0810058494a853e12f1b0201d0831e3e12f3e10d3e387ef10313788189bc41c4de24e26f1371204081bc43440c38f40807c21a39f847879f364d08381bc41c40703789088401840d0c0800c2420d1845518440991de20626f10713789389bc4dc4810206f10d1030e3d0200b08a8d7e11e1e7cd9307037a6288a600b08a8b086a506103430200b0928d802c24a2c21a54184841840c88503037b2288b37be289020407e11e367e06f10d1031f08f8e1ebf7a6289bc50c48103789588542c081020407e11e1e7cd9306105070202308813061050610322050a9de58a26f1431204081020407e11e1e7cd9307020230881306103220605b097db09643080a943bc42c4de256240de24221081013840cda308813225604081020407e11e1e7cd9307020230881306103222c22a06584842a5de23626f11f1206f13d10f4081013840c8937e11e367e040b612c5302d84b2d84a529f08f8e816c2536c24a7c23e7c21cbc7ef10b1378958903789088420404e103368c2204c8958100184841c00612106103222c22a0605b094cb0908b08a8b080a53610f0a356c08102040810378c6881871e3e6c991810203f08f1b3f0378c6881a01f0979f0869f1c3e040de58e2252bbc66c48100f84bcfc03e12f3e11f1c3c6ef1831206f2c7112c08100f847c70f161251b01184405849458434a91021606f4c7114ef7c71204080fc23c6cfc0de31a2063e11f1c3d7ef2c71378c589bc6ac481bc6844210204080fc23c3cf9b461102644aef1831206f1a110840810203f08f0f3e6d184409911611502152ef19b1204080fc23c6cfc0de31a2063e11f1d02d8494f847cf843978f8102040461102644ac0810118440991161150302d84a4584545840529b087851ab60408103740388408950b020403e12f1a7e0403e12f1b00f84bcf8434f8e1f02040807c23e387afde50e26e28713754389ba21c4dd00e21022542a5dcd0e240810374038840895816c2522c22a942c0807c23e3a01f08f9f0872f361051e356c0810201f08f8d1c3e04081baa9c42a152c08100584552858100f843979b0828f1ab6040810201f0978e1e342c0810376d588542a5810201f0872f1f0200b08aa53610f0a356c08102040161154a146ad8102040802c22a9428d5b020408100584552851ab6040dcd1a20d0b02040dd51a2150a97734689037546885605b0948b08aa50a356861c7a0403e12f1d00f84bcf84386bf08f0f3e6e0408100d841478d5b02040807c23e3470f8103740588152c08102d84a52858100f843979b0828f1ab484081020403e10e5e3c6ad8102040b61295eb52c0806c21eb458494685461102a9c236449c0810201f0869f1c3e0408100f847c70f5fb9a0c48100f847c7403e11f3e10e5e3c6ad8102040807c21cbc78d5b02040807c21a7c70f81020403e11f1c3d7eea9b120403e11f1d00f847cf843978f1ab4ac0810201f0869f1c3e0408100f847c70f5fba06c48100f847c7403e11f3e10e5e3c6ad46115204604081020403e11f1c3d7ad2b02040b61295eb4584552c0806c21eb45849458454683088850e113020e0408102040808c2204c8950a356c08100f84bcf8e8102040807c23e388950b0201f0872f361055a347c0810204081037a46881871e3e6c991810201f0978d3f0201f0978d807c25e7c21a7c70f8102d84f5640b613db612c5f02d84f6d84bed84b06ad5302040807c21a7c70f8102040461102644ac08100f847c70f161151a16040b612c5f02d84bed84b06cb082ad861294b02040807c21a7c70f8102040807c25e7c78e2b0201b0968f161151a160404611521011845518440983082918612986125031c206851c0810204046110268409181037782887874080fc23c6e01f0979f0868e3e3e040810206f485114a12294aee685120403e12f1d00f84bcf8438f8f1bb840c481bd2144530058454584352a18100584946c0161251610d2a0c2424408581020403e10e3e3d7ef485137842890206ea8510a858101184409830829102854ef285120408101184409910302d84b2184054a18102040461102644ac081011844099116115032c242152ee68512040dde0a21e1d0203f08f1b3e10e3f02d8494f847cf843978f8102040461102644ac0800c24244584540c09612116115161014a6c21e146ad81020407e11e367c7c081020407e11e1e7cd93dc606240dd01a210808c22a8c2204d081230204081037a4688a50914a57734689037bc688be040161252a7c25e7c78ddc606240de91a229802c22a2c21a950c0802c24a3600b0928b086950612122042c081020407e11e367c7afde91a26f08d12040dd51a2150b02023088130610522050a9de51a240810202308813220605b09643080a94302040808c2204c895810202308813222c22a06584842a5dcd1a26e78d1206ef0d10f40810202308801224df8478d9f816c2536c24a7c23ebc7c0810202308813225604006121222c22a0604b0908b08a8b080a53610f0a356c081020404611026840918102040461102644ac08100584352a1810058434a8309091021604081020030829102854ee71b120408101184409912b02003090911611502146ef29d120408101184409910302d8436184054a18100584540c016115161011b2c242152ad8102040808c2204d0812302040808c2204c895810200b086a5430200b086950612122042c081020400610522050a9dde36240810202308813225604006121222c22a0428dde57a240810202308813220605b086c3080a9430200b08a81802c22a2c20236584842a55b0204081bbe844208409181020401610d4a44ac08100584352a1810058434a8309091021604081020030829102854eef9b120408102d84b14912b02003090911611502146ef2bf1204081bbe6c41a440c0b610d86101528604016115030058454584046cb090854ab6040810376d088410812302040ddb422102256040802c21a950c0802c21a54184848810b0204081001841488142a776cd8902040ddb42210225604006121222c22a0428dde56e240810376cd8834881816c21b0c202a50c0802c22a0600b08a8b0808d961210a956c081ba60c4028604081bd29c452852ee9831206f4a7114c0161151610d4a84085810204081baa9c42a140a153ba66c481baa9c42b02040b612c5284584540851bbca9c481ba60c40302d8436184054a181ba60c4030058454584046cb090854ab60408102584842a55b0206e81b106858103740588146c08102d84354a18102d84a46cb090854ab48408102040b610d52852ad8102040b612c52b46c0812c242b458435285461102b02040861294a86040161251a0c242151845518440091266cf9e8102040061210a048c08102003090850246040b612c5302d84b2d84a52ad5f02040800c242140918102040961210a956c0810204b090854ab6040461102b011845518440091266cf84bcfc08100584540858102d84a529b082ad3e12f3e11f1a7423c3c7068102040dd00e21022542c0810201f0978e0a360403e12f1d00f84bcf843869f1f0206f087110a9810205b096294302040dd00e2102256584842a5dcd0e240810374038840895812c2422c22a942c0807c21c7e01f08f9f0872f361051e356c081020403e11f1c1468f810204b090854b02040161154a160403e10e5e6c20a3c6ad8102040807c25e3878d0b02040961210a96040807c21cbc7c0802c22a94d843c28d5b02040812c242152ad8102040961210a956c0810206f49d114a14a1604081baa7442a146c08102d84354a18100584546cb090854ab471e8100f84397c03e12f3e10e1afc23c3cf9b8102040361051e356c0810204081bd284452852851a3e040812c20a852c08102584852858100f843979b0828f1ab484081020403e10e5e3c6ad810204b090ad4b0201b087ad161251a1518440aa708d9127020408100f843978f1ab60408102d84b06ad5302040b612c1ab6184a52a181020408100f843978f1ab4ac081020403e10e5e3c6ad46115200c24246040161154b00584945845468309083088850e113021420c0e2848c12281020403e10d3e3c740810206f5c3110914a577acd8902040161252a7e0403a11e0c7c23e3878d0b037b2b88b206f5c3110c08102023088132256584842a5deb362408101f8478d9f8100e847831f08f8e1f02040808c2204c895812c2422c22a94d843c28d5bbd60c4deb0626f5c3137ae589020408101f847879f364e0408100e847878e0c1c226096a5420f7ac189bd70c4deb96240808c2204e05b09edb0960d5a950c081020403a11e1e38302808c2201c2044c18484191deb0626f5c31200b08a8b086a5430200708982802c24a2c22a34184841c0802c24a3600b0928b08695061210610322140c0810202708d83264606f79b106ef7ab1206f7a110840809c2360d184409912a1604081bdf2c44a841c081bdf2c44a860400e102260c2420c8c08100584352a181003844c10309083810058434a8309083081910a060408100184141910302040800c2420c091810058494ac0161251611502146c0810204006105064409e81020270819126fc23c6cf8434fc0810204006105064409e81020400e113020c11d08f063e11f3e10d1c3e0408102003082832205ec08102003082832206d84f5640810058454085b613db612c1b0204b09085b613db612cb610d4b7c21eb57c08102040807423c3c706040e0408102040807423c3c706040c0c0810203f08f0f3e6e0400e102029c2360c99181037a658894aef49b12040802c24a54fc0807423c18f847c70f1bbd20c4810204080fc23c3cf9b2702040807423c3c7060e113040e040161251b005849458434a8308191021604081013846c19323020408102040809c2226cf9e260c10681020408101184409912a146c0807420c78f8434f8f1d02040809c2360c991810204081020404e111367cf130608340de53620d8100e8418f1f0869f1e3a0408102040807423c3c9830418740810204081020403a11e1e7cd93060830e810204081ba01c4060830e210202708d83461102644ac0810204081020404e111367cf0e0c08193810203f08f1b3f0201d08f063e11f1c3c584546854b02040161151a160400e113040c20a0e04046110260c20a0c20646184940a18102040800c20a0c0917b02040800c20a0c091b613d5902040161150216d84f6d84b12c0806c21e16d84f6d84b2d84946d3090adae12f53020408100f847c70f1ab606f183100ef1a71378db890204081bc6144041871e8100f84386bf08f0f3e6c99181020408101184409ad2294aef183120408101184409ad4b011844058494a9103bc66c4810200b08a813f0200b08a813e11f1c3e040161150300584545840529b087ad1a1604081bc214404187408102040808c2204c8ad2a16040806c20ab4fc0806c20ab4f847c70f1b02040807c21a7c78e8102040461102644ac08100f847c70f161151a16040b613d5902d84f6d84b06cb082ad4b02040807c21a7c78e8102040dd50a2020c38ac0806c25a3c584546858101184548404611546110260c20a46184940a181020403610f0a356c0810201b087851ab60408100d843c28d5b020408102040802c22a9428d5a6cf9e8100f847c69d08f0f1c18140810203f08f0f3e6e040461102a9c23644384089c0810118454811810058454683088850e1130e102031c2420eb84beb84a51d50912b
  have hit : verify 40 76561193665298432 418839163391967232 2724886882695242094 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s98 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 418834765345456128 2724882484648730990) : False := by
  let c := 0x102040809c2066c99181d6e6c41bd6eac481d6e84421020270819b461102644a85eb70a275b8513ade28888375b8713add389d6edc4eb77e275bbd13adce89020408102075bdf117ab52852850a1220c38f1f3703ade2888a04081d6efc43e78705091064e11b224c182eb78e275bc513adc289d6e344eb73a275bbd13addf89d6edc4eb74e275bc712075ba11084081d6e6c41a1518440aab224cd9f3c3830245d6f1c4eb78a275b8513adc689d6e744eb77a275bbf13addb89d6e9c481d6e84421020401610d4a1518440a91266cf9e1c181228102075bdf117854b02b84be184954c70912b43d6e1c4eb74e275bb713addf89d6ef44eb73a275b8d1030e3c7cdc0811c244ae047095c7091214e11b224fadc289d6e344eb73a275bbd13addf89d6edc4367cf0e0d02384ae384842841910708982068fadcf89d6e6c4eb73e275bdf13adeb89d6f4c4eb78624081020404e11b224c182161154a854c0802c24a560470914709083ae12946ad7851bd6e7c4eb7be275bd713ade989d6f0c4eb796275b8b13add58903add088420404e103368c2204c8950a950a98101f8478dc08e1228e121075c2528d5afeb736275b8b13ade58902075bd7115a98102384881c3094a34297add58903add088420404e103368c2204c88b092950a7c25e34ff5b9d13adde887badc689d6e144eb78a2408100f84357ab8100f84bc6c7095a1468a040811c256851c0809c236443848c98509103047423c1badce89d6e344eb77e275bb7120408102047095a146451400e1230a122064cd820d02040811c244841a37e11b3a1063c7c25e7c21a7c70feb706275b8312075bcb112c081020403e10d1c3d7ab86125530204080fc23c3cf9b46115461102702047095a2808c22a8c2204e184a6184951a123d6e0c4eb786275bd313adeb89d6f7c481d6eac42b00f84385845468f5ead4c0eb756215810201f08f8e1e2c22a36184a51c08612986123161151610d4a87adc589d6f2c44bd6e6c48100f84bcfc03e12f3e11f1c3c584946c04611346110161251610d2a0c242442f5b8313adc389d6e9c4eb76e2408103adc6881871e8100f843473f08f0f3e6c9c0eb78a222810201d08f0f1c14244183844c14086129861250e1130e1024687adc38903ade2888a040ae1295f1c244ad1c0eb78a222810201d08f0f1c14244183848c14046115461100e1230e102260c24247adc389d6e9c4eb76e2408103adc6881871e8100584546bf08f0f3e6c9c0eb78a2228100584546c70912b0e1134703ade2888a040807423c3c705091060e1230e113040c2420c22214181eb7b6275bd911675bdf13adeb89020408102040810204046110024499b3e78706048a040800c20a440c7091218100384080c7091470908346afadcf8903adde887a040809c2220c9bf08f1b3f03adde887a04080142440c11d08f063e11f1d7c2563d7f5bd313adeb89d6f1c4eb78a275b8513adc68902040810204046110024499b3e7a040810204046110024499b3e7423c3c706048a0400e10227003844c384080c7091034702f843ed84f6d84b2b848d7abeb786275bc713ade289d6e144eb71a2408102040810118440a91266cf9e8100f847d79d08f0f1c181228102040807423c3c706050202708d910e102271c2440d1c081d6eac42a160400e113040c20a0e04046110260c20a0c206461848c0d3095a153d6f2c4eb716275bab13add189d6e84421d6e9c4eb76e24081020408102040ae12f52ad1a2041871e8100f84397bf08f0f3e6e040811c244ad1c0816c252bc3848c12708d83461102644af5b8312075ba110840810203f08f0f3e6d184409c0b613db612cb61295e46040810203f08f0f3e6c9c0811c244ac3844d1c0816c252bc3848c3844c10308883161150217ade189d6e0c4810204080fc23c3cf9b270205b0962f0e113040e040461102702d84f6d84b1783081910302047095a2816c27b6c258be0400e102271c2571c2440e184051c0b612fb612ca612b8612386101532c20a852f5b9b13adcf89d6efc4eb77a21eeb76e2408101184400918100384051a70888326fc23c6e040a612b436c27b6c2596c24aa4ff5b9d13adde887badc68902040811c256851a281003844c08509103047423c1a040a612b436c27b6c2596c24aa4f847c740b613db612cb6129b61253e11f3e10e5e3fadc589d6eac4eb746275ba110875ba713addb89d6efc4eb77a275b9d13adc689d6e144eb78a240811c242ae05b097db0962946881061c78f9b810205b09629050205b096290e102469c2360d184409912bd6e0c48102047095a24702984ae1848d4a181d6e844210204081020408102040ae12f52ad1a2041871e3e6d184409830909181003844d1c00e1230e113040c2420c2220c584540c0b612fb612cb61299612116115161014a6c21e146ad
  have hit : verify 40 76561193665298432 418834765345456128 2724882484648730990 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s96 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 418834765345456128 2724886882695242094) : False := by
  by_cases a : v 42
  · apply stop25s97 g
    change Fits v (418834765345456128 ||| (1 <<< 42)) 2724886882695242094
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 42 = i) ▸ a
  · apply stop25s98 g
    change Fits v 418834765345456128 (2724886882695242094 &&& ((2^64-1) ^^^ (1 <<< 42)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 42 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s99 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 130604389193744384 2436656506543530350) : False := by
  let c := 0x4081020270819b2646071b9b106f1bab12071ba110840809c2066d184409912a178dc289c6e144e371a271b9d138dde89c6efc4e376e271ba7138de289c6f54481c6e84421020401610d4a1518440aab544499b3e787220dc6e1c4e374e271bb7138ddf89c6ef44e373a240810204081c6e6c41aad4a14a142848830e3c7cdc08102040461102aad5228102071bbf10f9e1c14244193846c893060b8de389c6f1c481c6f54455020408102040810118440a91266cf9e1c1a284a812243c6e1c4810204081c6e3440c38f1f3702047091214e11b224e0408102071bb710d9f3c383408a12a0a106441c226081f1bc71204081020408102040461102a4499b3e787060502b84a62840952281020401610d2a152c0ae12a86125531c244860408102040e376e21b3e78706050202708d910e102271c2451c2420d5a3e373e271b9b138dcf89c6f7c48102040ae12a52852c0810118440991161252b0204709083ae12aae12946ad7851bc6e7c4e37be240e377a21e81020270819126fc23c6e0408e121075c2555c2528d5afe3736271b8b138de5890204081020400a106060912a56a60408e122070c2528d0a5e3756240e374221081013840cda308813222c24a5429f0978d3fc6e744e377a21ee371a271b85120408100f84357ab5502047095a18a12a468a040811c242ad1c0809c236443848c98509103047423c1b8dce89c6e344e377e271bb7120408102284a919145003848c284881933608340810204709121068df846ce8418f1f0979f0869f1c3f8dc189c6e0c481c6f2c44b02040ae12f54ae184954c0810203f08f0f3e6d18455184409c08101184409ab8102284a8147095a2861298612546848f1b83138de189c6f4c481c6eac42b020403e10e5e3c584546ab5302040161151aae0408a12a051c2568a184a51c08612986123161151610d4a878dc589c6f2c44bc6e6c48100f84bcfc03e12f3e11f1c3c584946c04611346110161251610d2a0c242442f1b83138dc389c6e9c4e376e24081038dc6881871e8100f843473f08f0f3e6c9c081020408612552ad522810201d08f0f1c14244183844c14086129861250e1130e10246878dc38902071bd5115228102b84a57c70912b47020408102b84a57ab548a040807423c3c705091060e123050118455184403848c3840898309091e370e271ba7138ddb8902040e371a2061c7a040161151afc23c3cf9b2702071bd5115228100584546c70912b0e11347020408100584546ab548a040807423c3c705091060e1230e113040c2420c22214181e37b6271bd911671bdf138deb89c6f544e378a2408102040810204046110024499b3e7870681003844c085083030489540811c244860470914709083ae12a46af8dcf89038dde887a040809c2220c9bf08f1b3f038dde887a04080142440c11d08f063e11f1d7c2563d7f1bd3138de189c6f1c481c6f5445502040807423c3c7068a12a048a040810201d08f0f1c18140809c23644384089c7091034702071bab10a8581003844c1030828381011844098308283081918612302878deb89c6f544e378a240810201d08f0f1c1a0400e113021420c0c1225502040810201d08f0f1c181228100384080c709103ae12a4702d84f6d84b2b84aab848d7d3090ab53c6f2c4e3716271bab138dd189c6e84421c6e9c4e376e24081020408102284a91a2041871e8100f84397bf08f0f3e6e040811c244ad1c0816c252bc3848c12708d83461102644af1b8312071ba110840810203f08f0f3e6d184409c0b613db612cb61295e46040810203f08f0f3e6c9c0811c244ac3844d1c0816c252bc3848c3844c103088831611502178de189c6e0c4810204080fc23c3cf9b270205b0962f0e113040e040461102702d84f6d84b1783081910302040ae12a5eae0408a12a051c2568a0400e102271c2571c2440e184051c0b612fb612ca612b8612386101532c20a852f1b9b138dcf89c6efc4e377a21ee376e2408101184400918100384051a70888326fc23c6e040a612b436c27b6c2596c24aa4ff1b9d138dde887b8dc689020408a12a468a0400e11302142440c11d08f068102984ad0db09edb0965b092a93e11f1d02d84f6d84b2d84a6d8494f847cf843978fe3716271bab138dd189c6e84421c6e9c4e376e271bbf138dde89c6e744e371a271b85120408102984854ab550205b096298a12a46881061c78f9b810205b096290502047090ab0e102469c2360d184409912bc6e0c48102047095a24702984ae1848d4a181c6e844210204081020408102284a91a2041871e3e6d184409830909181003844d1c00e1230e113040c2420c2220c584540c0b612fb612cb61299612116115161014a6c21e146ad
  have hit : verify 40 76561193665298432 130604389193744384 2436656506543530350 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s95 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 130604389193744384 2724886882695242094) : False := by
  by_cases a : v 58
  · apply stop25s96 g
    change Fits v (130604389193744384 ||| (1 <<< 58)) 2724886882695242094
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply stop25s99 g
    change Fits v 130604389193744384 (2724886882695242094 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s93 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 130604389193744384 2869002070771097966) : False := by
  by_cases a : v 57
  · apply stop25s94 g
    change Fits v (130604389193744384 ||| (1 <<< 57)) 2869002070771097966
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s95 g
    change Fits v 130604389193744384 (2869002070771097966 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s101 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 238690780250636288 2832973273752133998) : False := by
  let c := 0x4081020404e11b224c18281020408101184409912a146c0e76862218100584546cb090854ab6040810204b082ad56950c0810204b082ad4a860408a102551c242ad173b07120408102073b0d1030e3c7cdc0811c242ad3846c893810204081cecdc4367cf0e0d02284a82841910708982068f9d8f89cec7c4810205b096255b0205709523be12d56bcff3b1f12040816c258956c0815c2548ef84b55af810204081002848819336083407e11b3a1063c7c25e7c773b1b120408102b84a91ab5f0200b092953e12f3f0201d08f063e12f3e11f1c1604080fc23c6cfc0807423c18f847c740b61253e11f3e10e5e6c20ab468fe7606273b03139da189ced2c48102d84b06c0b612cb610d5eb52c08102b84a97ab8102284a8147095a28612546848f3b03139da189039d9588560403612d1e2c22a351c086123161151610d4a860408102d84b17ad4b0201b0968f161251b01184405849458434a83090910bcec0c4e7686273b4b12040810203f08f0f3e6c9c0816c21abc3844c12d4b02184943844c384091a181020470912b4702005091060e1230501184403848c384089830909181003844d1c016125161151b0200b08a8d0e1230e113040c2420c222141818102040808c2204c8950b0204081020408102040f76be22f56a8893367cf0e441bdd8389020408102005091061c78f9b81002848832708d91260c1408102040802c21a542ab4a860408102045095020a950c08114204aa384855a2f760e2408102040f761a2061c78f9b8102384855a708d9127020408103dd9b886cf9e1c1a04509505083220e113040d1fbb1f13dd8d89eec7c4f76be24081020400a106060912a8102384841d70952356bc28df763e27bb5f120408102005083030489540811c2420eb84a91ab5feec6c48102040811c2440d1a14b0204046110264458494a853e12f1a7fdd8e89eecf443deec3448102045095234502007091930a1220608e8478340810204080142440c99b041a03f08d9d0831e3e12f3e10d3e387fbb0313dd8189eed0c4f76962258102023088135702045095028e12b450c24a8d091f760627bb4312040802c22a355c081142540a384ad123810c2462c22a2c21a950c0f7696225810201f08f8e1e2c24a360230880b0928b08695061212217dd8189eed0c4f7696225810c24a1c2261c2048d0c08102384895a381002848830709182808c2201c2461c2044c184848c081020407e11e1e7cd93810238489587089a3810028488307091870898206121061110a0c0c0810200708982068e040800c242148c0801c2048e00309083082910606040810202708d91260c1408102284a8122810202708d912702005083220e113040d1c081036b15885508581020408e12b448d0c0808c220541848429181003844c1400e1130e1024702007081130612106105220c0ac810204006105220c0c081020400a106060912a8102384841d70952357020407e11e367e0403a11e0c7c23e3af84ac7db0962f81020400e10126081c081001840c8818102384881c3080a34302040808c2204c89581001844418b08a81961210b6c25f6c258960408100384080a307020407e11e367e0403a11e0c7c23e387c0810202308813225604006111062c22a04d843c2db097db0965b0928d5af60408100f8434f8e1f02040807c23e3878dda906240802c24a3600b0928b0869522042c0810206d55311522464e040801420c891c0809c236443848c982da906240801c2460a0070918708113230200b08a8d801c2461c22608184442810702040800c2064408581020400610322042c0807c21a7e01f08f9f0868e1ebe04081001840c8810b02040800c2064408581020403a11e1e38340801c2260428418182455c25eaa04081020403a11e1e383024502007081018e122075c25f5c2548d5c0810201f0869f1c3e0408100f8434f8e1f02040808c2204c895810201f08f8e1e2c22a342a58102045095024502007081138e122070c24a8e040061050700184141840c8c3092c309181a612b430204081001841488106b2040807c23e387db0962f810200b08a810b6c25f6c258960403610f0b6c25f6c2596c24a36984ae984856f309ea9e213a
  have hit : verify 40 76561193665298432 238690780250636288 2832973273752133998 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s102 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592174780416 2688858085676278126) : False := by
  let c := 0x1020408101184409912a1604081020408102040810118440aab544499b3e787220dc6c1c4810204081002848830e3c7cdc08014244193846c893060a0408102284a812243020404e11b224e0400a106441c226081c08102284095228102184954c7091218100384089c70914709083568f8d8f89c6c6c4e363e271b5f12040161252b02b84aab84a51ab5e146f1b1f138daf890203f08f1b815c2555c2528d5afe36362408102043094a34296040808c2204c88b092950a7c25e34ff1b1d138d9e887b8d8689020408a12a468a0400e12326142440c11d08f06810204081002848819336083407e11b3a1063c7c25e7c21a7c70fe3606271b031204086125530118455184409c0811c2568a184a6184951a123c6c0c48102040161151aad4c0811c2568a184a51c086123161151610d4a86071b4b112c08100f847c70f161251b01184405849458434a83090910bc6c0c4810204080fc23c3cf9b2702005091060e1130502184943844c384091a181020470912b4702005091060e1230501184403848c3840898309091810204080fc23c3cf9b27020470912b0e1134702005091060e1230e113040c2420c22214181e36b6271b5911671b5f120408102005083030489540811c2420eb84a91ab810203f08f1b3f0201d08f063e11f1d7c2563d7f1b53138da189020408a12a048a0400e102271c2440d1c0800c20a0e00308283081918612302860408102005083030489540811c2440eb84a91c0b612cae12aae1235f4c242ad4f1b4b138d8589c6cac4e3646271b2110840810203f08f0f3e6e0400e123049c2360d184409912bc6c0c48101184409c0b612cb61295e460400e11347003848c3844c103088831611502178da189020400e113040e040b612c5e0c206440c0811c2568a047095c709103861014702d84b2984ae1848e184054cb082a14bc6c6c4e363e240e367a21e81020270888326fc23c6e05b09edb0965b092a93f038d9e887a04080142440c11d08f06816c27b6c2596c24aa4f847c740b612cb6129b61253e11f3e10e5e3f8d8589c6cac4e3646271b2110840810204081020408a12a46881061c78f9b8100384091a708d83461102644ac081021848d4a18101184409830909181003844c1030908308883161150302d84b2d84a658484584545840529b087851ab604081020230881322542c081d6d144441bad8389020408102005091061c78f9b81002848832708d91260c14081020408102040810202308815564499b3e78706048a04081020408102040808c22054893367cf0e0c09140810c24aa6384895a1eb60e2408102040eb61a2061c78f9b8102384890a708d9127020408103ad9b886cf9e1c1a04709085083220e113040d1f5b1f13ad8d89d6c7c4eb6be240810200b08aa542a60408e121075c2528d5af0a37ad8f89d6d7c481020408102040461102644a854a854c0811c2420eb84a51ab5fd6c6c481020408612946852c0810118440991161252a14f84bc69feb63a275b3d10f75b0d120408102384ad0a34502007091930a1220608e8478340810204080142440c99b041a03f08d9d0831e3e12f3e10d3e387f5b0313ad818902043092a9808c22a8c2204e04046110270c2530c24a8d091eb6062408102040802c22a347af56a6040161151b0c2528e0430918b08a8b086a54303ada58896040807c23e3878b0928d808c2202c24a2c21a5418484885eb60624081020407e11e1e7cd9381002848830708982810c24a1c2261c2048d0c08102384895a381002848830709182808c2201c2461c2044c184848c081020407e11e1e7cd93810238489587089a3810028488307091870898206121061110a0c0f5b5b13adac88b3adaf89d6d5c48102384890c08e1228e121068d5c08101f8478d9f8100e847831f08f8ebe12b1ebfada989d6d5c481020408100e847878e0c09140801c20406384881a3816c27b6c2595c246bd5f5b431204081020403a11e1e383024502007081138e122068e040061050700184141840c8c309181a612b42a7ada589d6c2c4eb656275b2313ad9088420408101f847879f3702007091824e11b068c2204c895eb606240808c2204e05b0965b094af2302007089a3801c2461c226081844418b08a810bd6d0c4810200708982070205b0962f061032206040b612c5f02384ae384881c3080a3816c2594c2570c2470c202a6584150a5eb636275b1f12075b3d10f408101384441937e11e3702d84f6d84b2d849549f81d6cf443d020400a1220608e8478340b613db612cb6125527c23e3a05b0965b094db0929f08f9f0872f1fd6c2c4eb656275b2313ad90884204081020408102040b612c528d1020c38f1f3702007081234e11b068c2204c8958102043091a9430202308813061212302007089820612106111062c22a0605b0965b094cb0908b08a8b080a53610f0a356c08102040461102644a858102040810206d53710d9f3c39186050204081020400e123041871e3e6e0400e123049c23644983810206d7d5117851b036bea88be040802c24a5429f0978d3f036a9e887a04081003848c983047423c1a0403a1063c7c25e7c21a7c70fdaa0626d5031206d52110840461154611026848ed50312040161151b0058454584352a18100584946c0161251610d2a0c242442ed503120400e11305003844c384091a181003848c1400e1230e102260c24246040161151b003848c3844c1030908308885060606d6551166d7d51204080fc23c6cfc0807423c18f847c70f5fb554c4daa8626d54712040810201d08f0f1c18140809c2364438408983470200308283800c20a0c206461848c0a153b552c4daa1626d52b1206d52110840809c2360d184409912b020404611026460400e113040c2220c5845408581020400e102260d1c0800c206461848c0c0b612c8612386101532c20a852ed51b136a8f89036a9e887a040809c2220c9bf08f1b3f036a9e887a04081003844c083047423c18f847c740b6129b61253e11f3e10e5e3f6a8589b54ac481b54844210202708d83461102644ac0800c242460030908308883161150302d84a658484584545840529b087851ab604081020230881322542c08100f84bc69f8100f84bc6c03e12f3e10d3e387c081020408101f847879f364d08381001840d0c04611546110264604081020407e11e1e7cd93070200b086a506103430200b08695061210610322140c0810201f08f8e1ebf6a6289b450c48100184141c0061050610322050a9da58a24081001840c881816c2590c202a50c0810202308813225604006103222c22a06584842a5da2362408101f8478d9f8102d84a529f08f8e816c24a7c23e7c21cbc7c0810202308813225604006103222c22a0604b0908b08a8b080a53610f0a356c0810201f0869f1c3e0408100f847c70f1bb460c48100584946c0161251610d2a4408581020403e11f1c3d7ed2c7120408101184409912b02040461102644584540854bb466c48100f847c7403e11f3e10e5e3e040161150300584545840529b087851ab60408100f8434f8e1f020408103640388408950a96040802c22a942c0807c21cbcd841478d5b02040806c20a3c6ad81020403610f0a356c08102040810200b08aa50a356861c7a0403e10e1afc23c3cf9b8102040806c20a3c6ad2102040161251a1518440aa708d9127020408100f843978f1ab604081020403e10e5e3c6ad2b020408100f843978f1ab5184548118100584552c016125161151a0c222143844c0838102040361055a347c0810201f0869f1c3e040b612c5f02d84bed84b06ad5302040161151a16040b612c1b2c20ab6184a52c0810058454685810118440983082918612986125031c206851c0810201f0868e3e3e0408100f8438f8f1b020401610d4a860401610d2a0c242440858102040800c20a440a1530204086101528604016115032c242152ec685120403e10e3f00f847cf843978f8100584540c016115161014a6c21e146ad8102040808c2204d0812302040807c25e7c78d810200b086a5430200b086950612122042c081020400610522050a98102043080a9430200b08a81961210a97634689020407e11e367e05b0929f08faf1f0200b08a81802c22a2c20294d843c28d5b02040800c2424408581020401611502146c08102184054a18100584046cb090854ab60408100184848810b02040802c22a0428d8102043080a9430200b0808d961210a956c081020030909102160408100584540851b02040861015286040161011b2c242152ad81020400612122042c0810200b08a810a36040810c202a50c0802c20236584842a55b020408100584352a102160408100584540851b02040861015286040161011b2c242152ad8102040812c242152ad21020401610d4a1518440ac0800c242151845518440091266cf9e8102040b61294ab57c0810204046110024499b3e12f3f0201b082ad3e12f3e11f1a7423c3c70681020403e10e1a7c7c08102584842a5810200b08aa50b0201f0872f361051e356c0810201b0828f1ab60408100d843c28d5b02040810204b090854ab471e8100f84386bf08f0f3e6e040810201b0828f1ab4840810058494685461102a9c236449c08102184a52a18101184548030909181005845468309083088850e113021420c0e2848c1228102040807c23e3878d0b02040961210a96040807c23e387c0802c22a94d843c28d5b020408102007089825a950838102040816c258356a5430200708113061210646040802c21a950c0802c22a34184841c0802c21a54184841840c88503020408101184409912a16040800c2420c8c0800c2420e00309083081910a060408100584540851b0203f08f1b3e10d3f0201d08f063e11f3e10d1c3e040b613d5902d84f6d84b06c0b613db612cb610d4b7c21eb57c0810202708d8326460408100f847c70f1b020400e113040e0401610d2a0c2064408581020403e10d3e3c740810201f0869f1e3a0408101184409912b020403e11f1c3c584546854b0200308283800c20a0c20646184940a18102d84f5640b613db612c4b02d84f6d84b2d84946d3090adae12f5302040810203f08f0f3e6c9918102040161252a440c08100f847c70f81005840529b087ad1a160408100f847c70f1b02040161151a16040b612c1b2c20ab52c081005845468581011844098308291861250286040810201d08f0f1c18140809c23644384089c0800c222143844c384080c709083ae12fae1294754244ad53a
  have hit : verify 40 76561193665298432 94575592174780416 2688858085676278126 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s100 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592174780416 2832973273752133998) : False := by
  by_cases a : v 57
  · apply stop25s101 g
    change Fits v (94575592174780416 ||| (1 <<< 57)) 2832973273752133998
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s102 g
    change Fits v 94575592174780416 (2832973273752133998 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s92 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592174780416 2869002070771097966) : False := by
  by_cases a : v 55
  · apply stop25s93 g
    change Fits v (94575592174780416 ||| (1 <<< 55)) 2869002070771097966
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 55 = i) ▸ a
  · apply stop25s100 g
    change Fits v 94575592174780416 (2869002070771097966 &&& ((2^64-1) ^^^ (1 <<< 55)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 55 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s84 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 94575592174780416 2870127970677940590) : False := by
  by_cases a : v 50
  · apply stop25s85 g
    change Fits v (94575592174780416 ||| (1 <<< 50)) 2870127970677940590
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 50 = i) ▸ a
  · apply stop25s92 g
    change Fits v 94575592174780416 (2870127970677940590 &&& ((2^64-1) ^^^ (1 <<< 50)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 50 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s104 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 220676381741154304 2852113572168458606) : False := by
  let c := 0x1020408101184409912a16040810204081ce8dc4367cf0e4618140810204081003848c1061c78f9b8100384091a708d91260e073a5911673a1b139d0589ce8ac481ce8844210202708d83461102644a851bce92c4e74862408102b84a97ab8100384089c70958346860408101184409912b02d84b0584546cb090854ab79d2289ce9144e74ca23255ce8144e741a273a1d139d1e89ce8fc4e746e273a2712073a2110840810058435285461102a4499b3e78706e740e2408102073a1d1071e3e6e040461102a9c23644985083030502040812c20ab52a1810202708d91271c2420e0408a132551c2431c206ae0408102040810202308815224cd9f3c383400e1130a106071426514254091a2e743e273a1f139d2f89039d2c88b2040961210b6c258956c081020450990244aa0408e121075c2548ef84b55af3fce87c4e74be240e74b222c8102584842db096255b0204081142640912a8102384841d709523be12d56bf9d0e89ce8344e747e273a37120408102284a919145003848c2848819336083408102047090834689f846ce8418f1f0979f1dce86c4e743e273a5f120408102284c8122550204709083ae12a46ad7c081020408e103448d0a5810202308813222c24a54f84bcfc0e747a21e8102005081a2047423c18f84bcf847c705e743e240e747a21e81020270888326fc23c6cfc0e747a21e8102005081a2047423c18f847c740b612cb61253e11f3e10e5e6c20ab468fe7406273a03139d2189ce92c481ce964459020403e11f1c3ed84b06c0817c2563ed84b2d84357ad4bce91c481ce9544550205f0968fae12a5eae040461102702284ca284a8147095a28612546848f3a03139d2189ce91c481ce8ac42b0201b0968f161151aae073a2b10ac0806c25a3c584546c7095a24702584b61848c58454584352a1e7416273a4b12073a5911640817c2563ed84b17ad4b020404611026b60403e11f1c6c25a3c584946c04611346110161251610d2a0c242442f3a03139d2189ce92c4e740e273a27139d1b8902040e741a2061c7a0403e10d5efc23c3cf9b2702040807423c3c7068102d8435785083220e11304b52c08e122861250e1130e10246879d038902040ae12a5eae073a2110847095a24702040807423c3c7068102284c9505083220e123050118455184403848c3840898309091810204080fc23c3cf9b2702047095a20e113470201b0968f16125161151b0200508322802c24a2c22a343848c3844c1030908308885060604081020408103dd02880830e3c7cd932303dd0d8837dd158903dd1088420408102040f740a2020c38f1f368c2204c8950bee81c4f740a27ba0713dd0689ee8744f747a27ba3f13dd1b886cf9e1c8c302f744e27ba3713dd1f89ee8f44f743a27ba0d1204081ee90c44294287091820c38f1f37020408103dd1f887cf0e0c0a0408e121561c2048d3846c89307ee9144f748a27ba651192af740a27ba0d13dd0e89ee8f44f747e27ba3713dd138903dd108842040802c21a942a308815224cd9f3c3837ba07120408103dd0e8838f1f3702023088154e11b224c284181828102040802c21a542a543020404e11b224e384841c08114264aa384863840d5c081020408102040461102a4499b3e78706801c2261420c0e284ca284a812345ee87c4f743627ba1f13dd2f89ee95c4f74aa240f74ca2328100284181c50990244aa0408e12145023848a384841d70952356bc28df743e27ba5f13dd2b89ee954481ee99446502005083038a1320489540811c2428a0470914709083ae12a46ad7fba1b13dd0589ee92c4f7486240811c2560e047095c7081a246852fba2b1207ba2110840809c2066d18440991161252a14f84bc69ff743a27ba3d10f7ba0d13dd0289020408e121568e0404e11b221c2464c1c0807c25e3604509945095230a1034408e847837ba1d13dd0689ee8fc4f746e240810204509523228a0070918509103266c10681020408e121068d13f08d9d0831e3e12f3e10d3e387fba0313dd0189ee90c4f7496225f748e240815c254be02308aa3088135702023088138114265142540a384ad143092a34247dd0189ee90c4f748e240f7456215810201f0872f1e2c22a355c0802c22a3604509945095028e12b448e0408100f84bcf8f1d0c2462c22a2c21a950fba0b13dd258897dd0d890201f0979f807c25e7c23e3878b0928d808c2268c2202c24a2c21a5418484885f740627ba4313dd2588960470914309287089870812343ee81c481020570952f5703dd108842384ad12381020403a11e1e383408114264a82841910709182808c22a8c2201c2461c2044c184848fba0713dd1389ee8dc4810207ba0d1030e3d0200b08a8d7e11e1e7cd93810200b08a8d570200b08a8d8e12b441c2268e0408100e847878e0d0200b08a8d0a106441c2461c2260818484184442830302040809c23644983810200508303050204709083811426514254091a281020696ab10aa10b02040811c256891a1810118440a8309085230200708982801c2261c2048e0400e102260c2420c20a441818102069605101061d02040810201d08f0f1c8c30281020400e102467cdc0801c2048d3846c89307020699591192a81020403a11e1e3834081013846c8930a106060a0408a1325502384ae384841c0801420c0e284ca284a812345a580c4d2c0626960b134b158855085d2c0626964312040d2caa22a5702045095028e12b448d0e960b12023089a308815061210a460408102003090853e6c9c0801420c883844c140800c20a843844c384091c0801c2460a00709187081130612106105220c0ac81020400a106060914081001848429181003844c1400612106105220c0c08102003082832206040810018414191030204081011844099102ca0400a10607142640912a8102384851408e1228e121075c2548d5c081020030829106060408102003082910604f408101384441937e11e367e0408102003082910604f408100284881823a11e0c7c23e3af84ac7db0962f81020408101f847879f364c8c081013846c89381020400e1012638340801c2028c284191020702040801420c0d1028102007089820702023088130610322060408e12b0702384ae3840d143080a34302040801420c0c12281020400a106060914081020408a12a460911081013846c1a3088132256040808c2204c8c0801c226081844418b08a81961210b6c25f6c2589604081020408e12b448d08123020400612122060400e1020302384ae384851230702040811c242891838102040811c242891833d020404e111064df8478d9f8102040811c242891833d020400a1220608e847831f08f8e1f020408114254091a281020408a12a048d14081020408a12a048d11081013846c1a3088132256040061212300184841844418b08a813610f0b6c25f6c2596c24a356bd8102040810204081034a4188051020c38f1f364c8c08101f8478d9f8100e84783403e12f3e10d3e387c081a532c44a574a4d890201f0979f807c25e7c23e3878dd2906240d2996225810201f08f8e1e2c24a360230880b0928b0869522042e9487134a4389a531c481020407e11e1e7cdc0808c220553846c8a2464f4a4289a523448102040801c2464cd9f3d02007091933a11e1e3834081013846c89381142541c2268c28419102d290624081034a50884112381002841910709182808c2201c2461c2044c8c0801c2464e00b0928b08a8d8100284191070918708982061110a041c0810202708d8326460408100f847c70f1b020400e113040e0401610d2a0c2064408581020404e11b064c8c08102023088132256040801c226081c0802c21a541840c8810b02040802c22a0428d8101f8478d9f0869f8100e847831f08f9f0868e1ebe04081013846c1932302040807c23e3878d810200708982070200b086950610322042c081020030819102160408101184400932302040807c23e3878d81020408101f847879f364c1c0802c21a541840c8810aca0408100e847878e0d02007089810a106071426409157097aa8102040802c21a548810b02040810200b0869522042b281020403a11e1e3834509902450200708113801c2261c20406384881d7097d7095235702040801420c0d102810201f0978d3f0201d08f06807c25e7c21a7c70f81020400a10606881408101f8478d9f8100e84783403e12f3e10d3e387c0810200508303440a0408100284181a2050204081002840c32204420404e11b068c2204c89581020400a1060688140807c25e7e01f0979f08f8e1e2c22a342a581020403e10d3e387c081020403a11e1e3830281013846c8870811307020450992a8114265142540a3840d143092a3810200b08a8d0b0200708982061050702023088130610506103230c24b0c24606984ad0c0810200308291020e0408102023088150a048c081002841910281034b1588542c0801c2044c1841488106b204081001841488107020407e11e367e0403a11e0c7c23e387db0962f81020400a10644081c0810202308813225604006111062c22a042db097db09625810201f08f8e1f0200b08a813610f0b6c25f6c2596c24a36984ae984856f309ea9e213a
  have hit : verify 40 76561193665298432 220676381741154304 2852113572168458606 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s107 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 364795967863521280 2707998384092602734) : False := by
  let c := 0x1020408101184409912a16040810204081a54dc4367cf0e4618140810204081003848c1061c78f9b81003848c12708d91260e04081a5f5445e146c0d2faa22f810200b092950a7c25e34fc0d2a7a21e81020400e123260c11d08f068100e8418f1f0979f0869f1c3f4a8189a540c481a54844210118455184409a123a540c48100584546c0161151610d4a86040161251b005849458434a83090910ba540c481003844c1400e1130e10246860400e12305003848c38408983090918100584546c00e1230e113040c2420c2221418181a5954459a5f544810203f08f1b3f0201d08f063e11f1c3d7e9553134aa189a551c48102040807423c3c706050202708d910e102260d1c0800c20a0e00308283081918612302854e954b134a8589a54ac481a54844210202708d83461102644ac081011844099181003844c10308883161150216040810038408983470200308191861230302d84b21848e184054cb082a14ba546c4d2a3e240d2a7a21e81020270888326fc23c6cfc0d2a7a21e81020400e113020c11d08f063e11f1d02d84a6d8494f847cf843978fd2a1626952b1206952110840809c2360d184409912b0200309091800c2420c2220c584540c0b61299612116115161014a6c21e146ad8102040808c2204c8950b020403e12f1a7e0403e12f1b00f84bcf8434f8e1f0204081020407e11e1e7cd93420e040061034301184551844099181020408101f847879f364c1c0802c21a941840d0c0802c21a54184841840c8850302040807c23e387afd298a26914312040061050700184141840c88142a74962890204006103220605b09643080a94302040808c2204c89581001840c88b08a81961210a97488d89020407e11e367e040b61294a7c23e3a05b0929f08f9f0872f1f02040808c2204c89581001840c88b08a81812c2422c22a2c20294d843c28d5b02040807c21a7c70f81020403e11f1c3c6e918312040161251b005849458434a9102160408100f847c70f5fa4b1c48102040461102644ac08101184409911611502152e919b120403e11f1d00f847cf843978f8100584540c016115161014a6c21e146ad81020403e10d3e387c08102040d100e21022542a5810200b08aa50b0201f0872f361051e356c0810201b0828f1ab60408100d843c28d5b020408102040802c22a9428d5a1871e8100f84386bf08f0f3e6e040810201b0828f1ab4840810058494685461102a9c236449c081020403e10e5e3c6ad81020408100f843978f1ab4ac081020403e10e5e3c6ad461152046040161154b005849458454683088850e113020e0408100d841568d1f02040807c21a7c70f8102d84b17c0b612fb612c1ab54c08100584546858102d84b06cb082ad861294b02040161151a1604046110260c20a46184a6184940c7081a14702040807c21a38f8f81020403e10e3e3c6c08100584352a1810058434a8309091021604081020030829102854c08102184054a18100584540cb090854ba1a1448100f8438fc03e11f3e10e5e3e040161150300584545840529b087851ab604081020230881342048c0810201f0979f1e36040802c21a950c0802c21a54184848810b0204081001841488142a6040810c202a50c0802c22a06584842a5d0d1a2408101f8478d9f816c24a7c23ebc7c0802c22a0600b08a8b080a53610f0a356c081020030909102160408100584540851b02040861015286040161011b2c242152ad81020400612122042c0810200b08a810a36040810c202a50c0802c20236584842a55b02040800c2424408581020401611502146c08102184054a18100584046cb090854ab60408100184848810b02040802c22a0428d8102043080a9430200b0808d961210a956c081020401610d4a8408581020401611502146c08102184054a18100584046cb090854ab6040810204b090854ab4840810058435285461102b02003090854611546110024499b3e7a0408102d84a52ad5f02040810118440091266cf84bcfc0806c20ab4f84bcf847c69d08f0f1c1a0408100f843869f1f02040961210a96040802c22a942c0807c21cbcd841478d5b02040806c20a3c6ad81020403610f0a356c08102040812c242152ad1c7a0403e10e1afc23c3cf9b8102040806c20a3c6ad2102040161251a1518440aa708d912702040861294a8604046115200c24246040161151a0c2420c222143844c085083038a123048a040810201f08f8e1e342c08102584842a5810201f08f8e1f0200b08aa53610f0a356c08102040801c226096a5420e040810205b0960d5a950c0801c2044c18484191810200b086a5430200b08a8d06121070200b08695061210610322140c08102040461102644a85810200309083230200309083800c2420c2064428181020401611502146c080fc23c6cf8434fc0807423c18f847cf843470f8102d84f5640b613db612c1b02d84f6d84b2d84352df087ad5f02040809c2360c99181020403e11f1c3c6c081003844c103810058434a830819102160408100f8434f8f1d02040807c21a7c78e8102040461102644ac08100f847c70f161151a152c0800c20a0e0030828308191861250286040b613d5902d84f6d84b12c0b613db612cb61251b4c242b6b84bd4c0810204080fc23c3cf9b2646040810058494a9103020403e11f1c3e040161014a6c21eb468581020403e11f1c3c6c08100584546858102d84b06cb082ad4b02040161151a1604046110260c20a46184940a18102040807423c3c706050202708d910e1022702003088850e1130e102031c2420eb84beb84a51d50912bea132
  have hit : verify 40 76561193665298432 364795967863521280 2707998384092602734 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s108 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 364791569817010176 2707993986046091630) : False := by
  let c := 0x1020408101184409912a16040eb48a2220dd681c4810204081002848830e3c7cdc08014244193846c893060a04081020408102040810118440aab224cd9f3c38302450204081020408102040461102a4499b3e78706048a04086125531c244ad0f5a07120408102075a0d1030e3c7cdc0811c244853846c893810204081d68dc4367cf0e0d02384842841910708982068fad0f89d686c4eb43e275a5f120408100584552a1530204709083ae12946ad7851bd687c4eb4be240810204081020230881322542a542a60408e121075c2528d5afeb4362408102043094a34296040808c2204c88b092950a7c25e34ff5a1d13ad1e887bad068902040811c256851a281003848c98509103047423c1a04081020400a122064cd820d01f846ce8418f1f0979f0869f1c3fad0189d680c48102184954c04611546110270202308813861298612546848f5a03120408102040161151a3d7ab530200b08a8d8612947021848c58454584352a181d692c44b020403e11f1c3c584946c046110161251610d2a0c242442f5a0312040810203f08f0f3e6c9c08014244183844c140861250e1130e1024686040811c244ad1c08014244183848c140461100e1230e102260c24246040810203f08f0f3e6c9c0811c244ac3844d1c08014244183848c3844c10309083088850607ad2d89d6964459d697c4eb4ae240811c24486047091470908346ae04080fc23c6cfc0807423c18f847c75f0958f5fd694c4eb4ae2408102040807423c3c706048a0400e102031c2440d1c0b613db612cae1235eafad218902040810201d08f0f1c181228100384089c709103470200308283800c20a0c206461848c0d3095a153d692c4eb416275a2b13ad1189d68844210204080fc23c3cf9b81003848c12708d83461102644af5a0312040461102702d84b2d84a579181003844d1c00e1230e113040c2220c58454085eb48624081003844c1038102d84b178308191030205b0962f811c2571c2440e184051c0b612ca612b8612386101532c20a852f5a1b13ad0f8903ad1e887a040809c2220c9bf08f1b816c27b6c2596c24aa4fc0eb47a21e810200509103047423c1a05b09edb0965b092a93e11f1d02d84b2d84a6d8494f847cf843978feb416275a2b13ad1189d6884421020408102040810205b0962946881061c78f9b8100384091a708d83461102644ac081021848d4a18101184409830909181003844c1030908308883161150302d84b2d84a658484584545840529b087851ab6040810204081034c82880830e3c7cd9323034c8d88374c9589034c9088420408102040d320a2020c38f1f368c2204c8950ba641c4d320a269907134c8689a64744d327a26993f134c9b886cf9e1c8c302d324e269937134c9f89a64f44d323a26990d120408102040d32be22f56a50a50a1c2460830e3c7cdc08102040d327e21f3c383028102384ad087081234e11b224c1e991f134c8d89a647c4d32be240810200b08aa542a60408e121075c2528d5af0a374c8f89a657c481020408102040461102644a854a854c0811c2420eb84a51ab5fa646c481020408612946852c0810118440991161252a14f84bc69fd323a26993d10f6990d134c8289020408e12b428e0404e11b221c2464c1823a11e0d02040810200709193360c10680fc2367420c78f84bcf8434f8e1fa640c4d3206240810c24aa6043094c3092a381020407e11e1e7cda308aa30881342474c8189034c958856040807c23e3878b08a8d810c2462c22a2c21a950c0d3296225810201f08f8e1e2c24a360230880b0928b086950612122174c8189020408101f847879f364e0408100e847878e0c1c2260a0430928708987081234302040815c252bd5a381020403a11e1e3830709182808c2201c2461c2044c184848c0801c2464e00b0928b08a8d81020403a11e1e38307091870898206121061110a0c0e995b134cac88b34caf89a655c481020400610522050c0801c20406384841a357020407e11e367e0403a11e0c7c23e3af84ac7afd32a6269957134ca3890200708113801c2261c204041a3816c27b6c2595c246bd5e9943134ca389020408100e847878e0c0a0404e11b221c2044c1a38100184141c00610506103230c24606984ad0a9d329626990b134c9589a648c4d324221081020407e11e1e7cdc0816c252bd3846c1a30881322574c81890202308813816c2596c252bc8c0801c2260a05b0965b094af06111062c22a042e994312040816c258bd5c0801c2044e384ac1a3810205b0962f070205b0962f06103230c2460605b09653095c3091c3080a99610542974c8d89a647c481a64f443d020404e111064df8478dc0b613db612cb6125527e06993d10f408102007089810608e8478340b613db612cb6125527c23e3a05b0965b094db0929f08f9f0872f1fa642c4d3256269923134c9088420408102040d320a2020c38f1f3702007081234e11b068c2204c8958102043091a9430202308813061212302007089820612106111062c22a0605b0965b094cb0908b08a8b080a53610f0a356c081020270819b264606911b106e912b1206912110840809c2066d184409912a1604081020408100584552a152ad7851b02040810204081020230881322542a542a55af810200b092950a7c25e34fc081020408102040808c2204c8950a950a956be040802c24a5429f0978d8100e8418f1f0979f0869f1c3f488189a440c4d220e26912713489b8902040d221a2061c7a0403e10d1cfc23c3cf9b26841c0d220e203810218495483081a18100184841a308aa30881323a440c4d220e26912713489b8902040d221a2061c7a040161151afc23c3cf9b260e0408102040161151a3d7ab53005845458435283081a18100584946c0161251610d2a0c2420c2064428181a5914459034ae288ae0403e11f1d7c2563d7c0d2b8a22b810200308191034c25686040a6121576c27b6c258bd4e92c51348a18902040810203f08f0f3e6c9838102d84b1783081910302d84b2984ae184054a1d221626912b1206912110840816c252bd184409912b02040810203f08f0f3e6c9838102d84a57830819116115032c242152e911b13488f890203f08f1b816c2596c24aa4fc0816c2589605b0965b092a93e11f1d02d84a6d8494f847cf843978fd221626912b1206912110840816c258a5184409912b0205b09629800c2420c20644584540c0b61299612116115161014a6c21e146ad8102040808c2204d0812302068f0510f0e8101f8478dc03e12f3e10d1c7c7c081020408102040807c21c7c7af56a50914a574342890201f0978e807c25e7c21c7c78dd02062408102040802c22a347af56a600b08a8b086a5430200b0928d802c24a2c21a54184848810b02040be12b1ebe040a612b4302d84f6d84b17a9d250a240810205b0962f2206053095c3080a9430200b08a81816c2596c252be584842a5d0d0a24081a3c1443c3a040b6125527c21c7e05b0929f08f9f0872f1f02040816c258a489581001848488b08a81812c2422c22a2c20294d843c28d5b0204080fc23c6cf8f810204080fc23c3cf9b27a0c0c48102184954c046115461102684091810204081020408102023088133e3d7ab52848a52ba1a34481020408100584552a152ad7c0802c24a54f84bcf8f1ba0c0c4810204081005845468f5ead4c0161151610d4a86040161251b005849458434a83090910216040817c2563d7c0814c2568605b09edb0962f53a4a3448102040b612c5e440c0a612b861015286040161150302d84b2d84a57cb090854ba1a344d0f1a24080fc23c6e05b0965b092a93f02d84a6d8494f847d78f8102040b612c5244ac0800c24244584540c09612116115161014a6c21e146ad8102040808c2204d0812302040808c2204c895810200b086a5430200b086950612122042c0810200b08a810a36040a612b4302d84bed84b06a9d253a2408102023088132206053095c3080a9430200b08a81802c22a2c20236584842a55b020408101184409a102460408101184409912b020401610d4a860401610d2a0c2424408581020401611502146c0814c2568605b097db0960d53a4af4481020404611026440c0a612b86101528604016115030058454584046cb090854ab60408102043092a942048c0810200b086a52256040802c21a950c0802c21a54184848810b02040802c22a0428d8102984ad0c0b612fb612c1aa7495f8902040816c21abc881814c2570c202a50c0802c22a0600b08a8b0808d961210a956c081020408612552840918102068da1108112b020401610d4a860401610d2a0c2424408581020401611502146c0814c2568605b097db0960d53a4adc48102040b610d5e440c0a612b86101528604016115030058454584046cb090854ab604081034bd388bd5a9430204081034bd388bd5a9429744c18902040d2f4e22f56a600b08a8b086a542042c0810200b08a810a36040a612b4302d84bed84b06a9d254e240d1306201814c2570c202a50c0816c258a600b08a8b0808d961210a956c0810205b086a94ab6040d103620d0b02040b612c1aa6040961210b02d84b2d84354a55a420408102984ad0a95b02040816c258a568d81025848568b086a50a8c22056040810c24aa50c0802c24a34184842a308aa308801224cd9f3d02040800c242140918102040061210a048c0810204b090854ab60408102584842a55b0202308815808c22a8c22004893367e04081020430928142a55c0816c25296f84ad69f08faf810200b08a810b0205b092a9361055a7c25e7c23e34e847878e0d0204081a201c42044a8581020403e12f1c146c0807c25e3a01f0979f0870d3e3e040816c258bd4c0816c258be05b097db096294ba1a1c48102068807108112b0258484584552858100f8438fc03e11f3e10e5e6c20a3c6ad8102040807c23e3828d1f02040b612c5296040802c22a942c0807c21cbcd841478d5b020408100f84bc70f1a16040816c258a52c08100f843978f81005845529b087851ab60408102584842a55b02040812c242152ad810204081034bce88bd5a942942c08102d84b06a98102053095a9430200b08a8d961210a9568e3d0201f0872f807c25e7c21c35f847879f3702040806c20a3c6ad81020408102040807c21cbd5a9429428d1f02040b612c5296040812c242942c0807c21cbcd841478d5a420408102d84357a95b02040961215a960403610f5a2c24a342a3088154e11b224e0408102f84ac7af5b02040816c21abd6a58102984ad6c3092a943020408102f84ac7af5a560408102f84ac7af5a8c22a40184848c0802c22a9600b0928b08a8d06121061110a1c226042841818281020403e10d3e387c0810201f08f8e1e3748c1890200b0928d802c24a2c21a548810b02040807c23e387afd258e2408102023088132256040808c2204c88b08a810a9748cd890201f08f8e807c23e7c21cbc7c0802c22a0600b08a8b080a53610f0a356c0810204080fc23c3cf9b2646040810058494a9103020403e11f1c3e040161014a6c21eb468581020408101f847879f364c8c0810201f08f8e1e374a41890200b0928d802c24a2c21a548810b0205b09eac816c27b6c2589605b09edb0965b0928d5aa6040810200b0869522042c0807c21a7e01f08f9f0868e1f0205b09625816c2596c24a36f843d6d7094af5702040807c21a7c70f810204081a201c42044a854b02040161154a160403e10e5e6c20a3c6ad8102040361051e356c0810201b087851ab604081020408100584552851ab430e3d0201f0870d7e11e1e7cdc08102040361051e35690810200b0928d0a8c220553846c8938102040807c21cbc78d5b02040810201f0872f1e356958102040807c21cbc78d5a8c22a408c0802c22a9600b0928b08a8d061110a1c22606384ac1c0810201b082ad1a3e0408100f8434f8e1f0205b0962f816c25f6c258356a9810200b08a8d0b0205b0960d961055b0c25296040802c22a342c0808c2204c184148c3094c3092818e12b8e10343142048d132
  have hit : verify 40 76561193665298432 364791569817010176 2707993986046091630 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s106 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 364791569817010176 2707998384092602734) : False := by
  by_cases a : v 42
  · apply stop25s107 g
    change Fits v (364791569817010176 ||| (1 <<< 42)) 2707998384092602734
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 42 = i) ▸ a
  · apply stop25s108 g
    change Fits v 364791569817010176 (2707998384092602734 &&& ((2^64-1) ^^^ (1 <<< 42)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 42 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s109 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2419768007940890990) : False := by
  let c := 0x1020408101184409912a16040810204081c68dc4367cf0e4618140810204081003848c1061c78f9b81003848c12708d91260e071a5511571a53138d2189c692c481c686c41b0204046110264458434a854a854f1a4712040810058434a854b02b84aa184954a1810204081038d1b886cf9e1c18140809c23644384089c70908346af8d2289c69144e34ca23255c68144e341a271a1d138d1e89c68fc4e346e271a2712071a2110840810058435285461102a4499b3e78706e340e2408102071a1d1071e3e6e040461102a9c23644985083030502040809c236449838102184a52c7081a18100284181c509945095028102284c81408a1328a102551c2431c206ad1a2e343e271a1b138d0f89c697c48102040ae12a52852c0810118440991161252b0204709083ae12aae12946ad7851bc687c4e34be240e347a21e81020270819126fc23c6e0408e121075c2555c2528d5afe3436271a0b138d25890204081020450990244a95a981023840d143094a342978d1589038d1088420404e103368c2204c88b092950a7c25e34ff1a1d138d1e887b8d0689c681448102047090ab470202708d910e123260e0403e12f1b02284ca284a9185081a2047423c1b8d0e89c68344e347e271a37120408102284a919145003848c2848819336083408102047090834689f846ce8418f1f0979f0869f1c3f8d0189c680c481c692c44b02040ae12f54ae184954c0810203f08f0f3e6d18455184409c08101184409ab8102284a8147095a2861298612546848f1a03138d2189c694c481c68ac42b020403e10e5e3c584546ab5302040161151aae0408a12a051c2568a184a51c08612986123161151610d4a878d0589c692c44bc686c48100f84bcfc03e12f3e11f1c3c584946c04611346110161251610d2a0c242442f1a03138d0389c689c4e346e24081038d06881871e8100f843473f08f0f3e6c9c0810201d08f0f1c1a04086125521420c883844c14086129861250e1130e10246878d038902071a21108228102b84a57c70912b4702040807423c3c7068102284c9505083220e123050118455184403848c3840898309091e340e271a27138d1b8902040e341a2061c7a040161151afc23c3cf9b2702040161151a8a040161151b1c244ac3844d1c0810201d08f0f1c1a040161151a1420c883848c3844c103090830888506078d2d89c6964459c697c4e34ae271a5512071a6511940801420c0e284c81225502047090a2811c2451c2420eb84a91abe343e240e347a21e81020270888326fc23c6cfc0e347a21e810200509103047423c18f847c75f0958f5fc694c4e3486271a4712040810201d08f0f1c18140809c23644384089838102d84b17c08a1328a12a051c206891c081c68ac42a160400e113040c20a0e04046110260c20a0c206461848c0a1e34ae271a5512071a6511940801420c0e284c812255020408a132048a0400e102031c2440eb84a91c0b613db612cae12aae1235f4c242ad4f1a4b138d0589c68ac4e3446271a2110871a27138d1b890204081020408a12a46881061c7a0403e10e5efc23c3cf9b81020470912b4702005083220e123049c2360d184409912bc680c481c68844210204080fc23c3cf9b461102702d84f6d84b2d84a5791810204080fc23c3cf9b27020470912b0e1134702005083220e1230e113040c2220c58454085e3486271a0312040810203f08f0f3e6c9c0801420c883844c1038101184409c0b613db612c5e0c206440c08102b84a97ab8100384089c7095838102284a8147095c7081a2861014702d84bed84b2984ae1848e184054cb082a14bc686c4e343e271a3f138d1e887b8d1b89020404611002460400e101469c2220c9bf08f1b8102984ad0db09edb0965b092a93fc68744e347a21ee341a2408102284a91a281003844c08509103047423c1a040a612b436c27b6c2596c24aa4f847c740b613db612cb6129b61253e11f3e10e5e3f8d0589c68ac4e3446271a2110871a27138d1b89c68fc4e347a271a1d138d0689c681448102d84b14c08a1328a12a46881061c78f9b8102005083220502047090ab0e102469c2360d184409912bc680c48102047095a24702984ae1848d4a181c68844210204081020408102284a91a2041871e3e6d184409830909181003844d1c00e1230e113040c2420c2220c584540c0b612fb612cb61299612116115161014a6c21e146ad
  have hit : verify 40 76561193665298432 76561193665298432 2419768007940890990 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s105 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2707998384092602734) : False := by
  by_cases a : v 58
  · apply stop25s106 g
    change Fits v (76561193665298432 ||| (1 <<< 58)) 2707998384092602734
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply stop25s109 g
    change Fits v 76561193665298432 (2707998384092602734 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s103 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2852113572168458606) : False := by
  by_cases a : v 57
  · apply stop25s104 g
    change Fits v (76561193665298432 ||| (1 <<< 57)) 2852113572168458606
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply stop25s105 g
    change Fits v 76561193665298432 (2852113572168458606 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s83 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2870127970677940590) : False := by
  by_cases a : v 54
  · apply stop25s84 g
    change Fits v (76561193665298432 ||| (1 <<< 54)) 2870127970677940590
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply stop25s103 g
    change Fits v 76561193665298432 (2870127970677940590 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s69 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2870128039397417326) : False := by
  by_cases a : v 36
  · apply stop25s70 g
    change Fits v (76561193665298432 ||| (1 <<< 36)) 2870128039397417326
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 36 = i) ▸ a
  · apply stop25s83 g
    change Fits v 76561193665298432 (2870128039397417326 &&& ((2^64-1) ^^^ (1 <<< 36)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 36 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s43 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2870128039414194542) : False := by
  by_cases a : v 24
  · apply stop25s44 g
    change Fits v (76561193665298432 ||| (1 <<< 24)) 2870128039414194542
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply stop25s69 g
    change Fits v 76561193665298432 (2870128039414194542 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s5 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 2870128039415243118) : False := by
  by_cases a : v 20
  · apply stop25s6 g
    change Fits v (76561193665298432 ||| (1 <<< 20)) 2870128039415243118
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 20 = i) ▸ a
  · apply stop25s43 g
    change Fits v 76561193665298432 (2870128039415243118 &&& ((2^64-1) ^^^ (1 <<< 20)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 20 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25s3 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 4023049544022090094) : False := by
  by_cases a : v 60
  · apply stop25s4 g
    change Fits v (76561193665298432 ||| (1 <<< 60)) 4023049544022090094
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 60 = i) ▸ a
  · apply stop25s5 g
    change Fits v 76561193665298432 (4023049544022090094 &&& ((2^64-1) ^^^ (1 <<< 60)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 60 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
namespace Cert26.L
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem stop25 {v : Nat → Bool} {b z : Nat} (g : Valid 76561193665298432 v b z) (f : Fits v 76561193665298432 4023331018998800750) : False := by
  by_cases a : v 48
  · apply stop25s2 g
    change Fits v (76561193665298432 ||| (1 <<< 48)) 4023331018998800750
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 48 = i) ▸ a
  · apply stop25s3 g
    change Fits v 76561193665298432 (4023331018998800750 &&& ((2^64-1) ^^^ (1 <<< 48)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 48 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L
open Q6TwoAxis Q6TwoAxis.Pair26 Cert26.L
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro cl edge ord a b c sum hb ha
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
  refine scene cl a (by omega) m hz z (fun {i j} => (both i j).1) (fun i j => (both i j).2) ?_ stop25
  intro i j
  unfold z touch
  split
  · rw [eq_comm,lm]; dsimp; omega
  · rw [mr]; dsimp; omega
