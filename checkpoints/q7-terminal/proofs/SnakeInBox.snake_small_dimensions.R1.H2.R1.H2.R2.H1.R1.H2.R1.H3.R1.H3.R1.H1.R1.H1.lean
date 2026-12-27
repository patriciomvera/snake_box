import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
abbrev X := Fin 28 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 28) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 28) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 28) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 28) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 27 then 1 else 0)

def push (x : X) (f : Fin 28 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 27, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 28 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) :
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

theorem degree (u : Nat) (hu : 13 ≤ u ∧ u ≤ 26) (i : Fin 28) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 28, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 28) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val-1,by omega⟩
      have e (j : Fin 28) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 28, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 27 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 27 ∨ i.val = u
    · have no (j : Fin 28) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val+1,by omega⟩
      have e (j : Fin 28) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 28) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 27) :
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
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 27 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 27 := ⟨i.val,by omega⟩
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
namespace Q6TwoAxis.Pair26

def segment (k : Nat) (v : Fin (k+1) → Word) :=
  Function.Injective v ∧ ∀ i j, edge6 (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem glue (u v : Nat) (huv : u + v = 26) (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : ∃ x : X, ordered u x := by
  let x := fun i : Fin 28 =>
    if h : i.val ≤ u then a ⟨i.val,by omega⟩ else b ⟨i.val - (u+1),by omega⟩
  have both (i j : Fin 28) : (x i = x j → i = j) ∧ (edge6 (x i) (x j) ↔ seq u i j) := by
    dsimp only [x,seq]
    by_cases hi : i.val ≤ u <;> by_cases hj : j.val ≤ u
    · rw [dif_pos hi,dif_pos hj,ha.2]
      refine ⟨fun e => Fin.ext (congrArg (@Fin.val (u+1)) (ha.1 e)),?_⟩
      dsimp; omega
    · rw [dif_pos hi,dif_neg hj]
      have h := sep ⟨i.val,by omega⟩ ⟨j.val-(u+1),by omega⟩
      exact ⟨fun e => False.elim (h.1 e),⟨fun e => False.elim (h.2 e),by omega⟩⟩
    · rw [dif_neg hi,dif_pos hj]
      have h := sep ⟨j.val,by omega⟩ ⟨i.val-(u+1),by omega⟩
      refine ⟨fun e => False.elim (h.1 e.symm),⟨?_,by omega⟩⟩
      rintro ⟨k,n,e⟩
      exact False.elim (h.2 ⟨k,n.symm,fun d l => (e d l).symm⟩)
    · rw [dif_neg hi,dif_neg hj,hb.2]
      constructor
      · intro e
        have h := congrArg Fin.val (hb.1 e)
        dsimp only at h; omega
      · dsimp; omega
  exact ⟨x,fun {i j} => (both i j).1,fun i j => (both i j).2⟩

end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 27) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 27) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 27) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 27) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 27, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have row (j : Fin 27) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 27) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 27 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 27 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 27) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 27, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 27, if q x i.castSucc = v then
        (if crossed x i then f (q x i.castSucc) else 0) else 0 := by
    rw [dblSteps u x hx v]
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

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 4 + count u x := by
  have d := sumDoubl u x hx (fun _ => 1)
  simp only [Int.mul_one,crossed,crossing u x hx] at d
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  refine ⟨d,?_⟩
  unfold hole
  change (∑ v, doubl x v) = count u x at d
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← d]
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [card,nsmul_eq_mul]
  omega

theorem charge (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 27)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 27 := ⟨u,by omega⟩
  have alt (i : Fin 27) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) +
      if i = j then tone (q x i.castSucc) + tone (q x i.succ) else 0 := by
    by_cases h : i = j
    · subst i
      have no : ¬crossed x j := fun e => ((crossing u x hx j).mp e).1 rfl
      simp [no]
    · have ne : i.val ≠ u := fun e => h (Fin.ext e)
      rw [if_neg h]
      rcases (adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,ne⟩) with ⟨_,ed⟩|⟨_,eq⟩
      · have no : ¬crossed x i := by
          intro e
          obtain ⟨k,d,_⟩ := ed
          exact d (congrFun e k)
        rw [toneFlip ed,if_neg no]; omega
      · rw [if_pos (show crossed x i from eq),eq]; omega
  have a := sumPush x (fun _ => 1) tone
  change (∑ v, mass x v * tone v) = ∑ i, 1 * tone (q x i) at a
  simp only [Int.one_mul,massEq,Int.add_mul,Finset.sum_add_distrib,sumDoubl u x hx tone] at a
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 28, tone (q x i)) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 27) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 27) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem massNear (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
    rw [dblSteps n x hx u] at hu; simp [z] at hu
  let i := a.castSucc
  let j := a.succ
  have ii : q x i = u := h₁
  have jj : q x j = u := h₂
  have pair := (crossing n x hx a).mp (ii.trans jj.symm)
  have diff : x i 0 ≠ x j 0 := pair.2
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq n i j := .inl ⟨rfl,pair.1⟩
  have ji : seq n j i := .inr ⟨rfl,pair.1⟩
  have no : ¬edge u u := by rintro ⟨l,n,_⟩; exact n rfl
  have bound := monotoneZ
    (fun k : Fin 28 => (if edge u (q x k) then 1 else 0) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => (if seq n i k then 1 else 0) + (if seq n j k then 1 else 0)) (by
    intro k
    by_cases s : i = k
    · subst k; simp [ii,no,distinct.symm,ji]; split <;> omega
    by_cases t : j = k
    · subst k; simp [jj,no,distinct,ij]; split <;> omega
    rw [if_neg s, if_neg t]
    by_cases link : edge u (q x k)
    · rw [if_pos link]
      by_cases p : x i 0 = x k 0
      · have e := (adj n x hx i k).mpr (.inl ⟨p,ii.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
      · have r : x j 0 = x k 0 := by
          cases h : x i 0 <;> cases b : x j 0 <;> cases c : x k 0 <;> simp_all
        have e := (adj n x hx j k).mpr (.inl ⟨r,jj.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
    · rw [if_neg link]; split <;> split <;> omega)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree n hn] at bound
  unfold mass
  rw [adjPush]
  have pos (i : Fin 28) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    5 ≤ A (mass x) u + A (hole x) u ∧ 3 ≤ A (hole x) u := by
  have b := massNear n x hn hx u hu
  suffices h : 5 ≤ A (mass x) u + A (hole x) u by omega
  rw [← five u]
  unfold A
  rw [← Finset.sum_add_distrib]
  apply monotoneZ
  intro v
  have ht := columnTypes n x hx v
  unfold hole
  by_cases e : edge u v
  · rw [if_pos e,if_pos e,if_pos e]
    dsimp only
    omega
  · rw [if_neg e,if_neg e,if_neg e]; decide

theorem stepOfDouble (n : Nat) (x : X) (_hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 28) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 28) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      4 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 27)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 4 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Pair26
end
namespace Q6TwoAxis.Pair26
theorem rotateMin (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 0 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  have nn : 0 ≤ count u y := by
    have q := monotoneZ (fun _ : Fin 27 => (0:ℤ)) (fun j : Fin 27 => if j.val ≠ u ∧ y j.castSucc 0 ≠ y j.succ 0 then (1:ℤ) else 0) (by intro i; split <;> omega)
    rw [Finset.sum_const_zero] at q
    exact q
  refine ⟨p,hy,nn,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 4 + k
  cap : ∀ c, score f (side c) ≤ if k = 1 then 3 else 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 4 + k)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ if k = 1 then 3 else 4)
    (need : ∀ y, doubl x y = 1 → 3 ≤ A (hole x) y)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (D : Nat)
    (d : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Shape k D (fun i => hole x (E i)) := by
  constructor
  · intro i
    have := columnTypes u x hx (E i)
    unfold hole; omega
  · have all : (List.finRange 32).toFinset = Finset.univ := by ext; simp
    unfold score
    rw [←List.sum_toFinset _ (List.nodup_finRange 32),all]
    exact (E.sum_comp (hole x)).trans total
  · intro c
    rw [side,score_filter]
    have t := capacity (color (E 0) ^^ c)
    rw [← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simpa only [beq_iff_eq,same] using t
  · intro i h
    have dbl := (d i).mp h
    constructor
    · have := columnTypes u x hx (E i)
      unfold hole; omega
    · rw [neighbors,score_filter]
      change 3 ≤ stencil (fun j => hole x (E j)) i
      rw [stencil_transport E hE (hole x) i]
      exact need (E i) dbl

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem ports3 (len : Nat) (x : X) (hx : ordered len x) (three : count len x = 3) :
    ∃ u v w : W, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ color u = color v ∧
      ∀ z, doubl x z = 1 ↔ z = u ∨ z = v ∨ z = w := by
  have tot := (total len x hx).1.trans three
  have choose (u v : W) : ∃ z, doubl x z = 1 ∧ u ≠ z ∧ v ≠ z := by
    by_contra no
    have lim := monotoneZ (doubl x)
      (fun z => (if u = z then 1 else 0) + (if v = z then 1 else 0)) (by
      intro z
      have h := columnTypes len x hx z
      by_cases l : u = z
      · rw [if_pos l]; split <;> omega
      by_cases r : v = z
      · rw [if_pos r]; split <;> omega
      have h' : doubl x z ≠ 1 := fun hz => no ⟨z,hz,l,r⟩
      rw [if_neg l,if_neg r]
      omega)
    rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq,tot] at lim
    omega
  obtain ⟨u,hu,_,_⟩ := choose (fun _ => false) (fun _ => false)
  obtain ⟨v,hv,uv,_⟩ := choose u u
  obtain ⟨w,hw,uw,vw⟩ := choose u v
  have iff (z : W) : doubl x z = 1 ↔ z = u ∨ z = v ∨ z = w := by
    have f := sharpZ
      (fun z => (if u = z then 1 else 0) + (if v = z then 1 else 0) +
        (if w = z then 1 else 0)) (doubl x) (by
      intro i
      by_cases a : u = i
      · subst i; simp [hu,uv.symm,uw.symm]
      by_cases b : v = i
      · subst i; simp [hv,a,vw.symm]
      by_cases c : w = i
      · subst i; simp [hw,a,b]
      rw [if_neg a,if_neg b,if_neg c]
      have h := columnTypes len x hx i
      omega) (by
        simp only [tot,Finset.sum_add_distrib,Fintype.sum_ite_eq]
        decide) z
    constructor
    · intro ez
      by_contra h
      have a : u ≠ z := fun e => h (.inl e.symm)
      have b : v ≠ z := fun e => h (.inr (.inl e.symm))
      have c : w ≠ z := fun e => h (.inr (.inr e.symm))
      rw [if_neg a,if_neg b,if_neg c,ez] at f
      omega
    · rintro (rfl|rfl|rfl) <;> assumption
  by_cases h : color u = color v
  · exact ⟨u,v,w,uv,uw,vw,h,iff⟩
  by_cases t : color u = color w
  · refine ⟨u,w,v,uw,uv,vw.symm,t,fun z => ?_⟩
    rw [iff z, @or_comm (z = v) (z = w)]
  have hvw := (Bool.eq_not_iff.mpr (Ne.symm h)).trans (Bool.eq_not_iff.mpr (Ne.symm t)).symm
  refine ⟨v,w,u,vw,uv.symm,uw.symm,hvw,fun z => ?_⟩
  rw [iff z,or_comm,or_assoc]
theorem ports4 (len : Nat) (x : X) (hx : ordered len x) (four : count len x = 4) :
    ∃ u v w z : W, u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ color u = color v ∧
      ∀ t, doubl x t = 1 ↔ t = u ∨ t = v ∨ t = w ∨ t = z := by
  have tot := (total len x hx).1.trans four
  have choose (u v w : W) : ∃ z, doubl x z = 1 ∧ u ≠ z ∧ v ≠ z ∧ w ≠ z := by
    by_contra no
    have lim := monotoneZ (doubl x)
      (fun z => (if u = z then 1 else 0) + (if v = z then 1 else 0) +
        (if w = z then 1 else 0)) (by
      intro z
      have h := columnTypes len x hx z
      by_cases l : u = z
      · rw [if_pos l]; split <;> split <;> omega
      by_cases r : v = z
      · rw [if_pos r]; split <;> split <;> omega
      by_cases p : w = z
      · rw [if_neg l,if_neg r,if_pos p]; omega
      have h' : doubl x z ≠ 1 := fun hz => no ⟨z,hz,l,r,p⟩
      rw [if_neg l,if_neg r,if_neg p]
      omega)
    simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,tot] at lim
    omega
  let base : W := fun _ => false
  obtain ⟨u,hu,_,_,_⟩ := choose base base base
  obtain ⟨v,hv,uv,_,_⟩ := choose u u u
  obtain ⟨w,hw,uw,vw,_⟩ := choose u v v
  obtain ⟨z,hz,uz,vz,wz⟩ := choose u v w
  have iff (t : W) : doubl x t = 1 ↔ t = u ∨ t = v ∨ t = w ∨ t = z := by
    have f := sharpZ
      (fun t => (if u = t then 1 else 0) + (if v = t then 1 else 0) +
        (if w = t then 1 else 0) + (if z = t then 1 else 0)) (doubl x) (by
      intro i
      by_cases a : u = i
      · subst i; simp [hu,uv.symm,uw.symm,uz.symm]
      by_cases b : v = i
      · subst i; simp [hv,a,vw.symm,vz.symm]
      by_cases c : w = i
      · subst i; simp [hw,a,b,wz.symm]
      by_cases d : z = i
      · subst i; simp [hz,a,b,c]
      rw [if_neg a,if_neg b,if_neg c,if_neg d]
      have h := columnTypes len x hx i
      omega) (by
        simp only [tot,Finset.sum_add_distrib,Fintype.sum_ite_eq]
        decide) t
    constructor
    · intro et
      by_contra h
      have a : u ≠ t := fun e => h (.inl e.symm)
      have b : v ≠ t := fun e => h (.inr (.inl e.symm))
      have c : w ≠ t := fun e => h (.inr (.inr (.inl e.symm)))
      have d : z ≠ t := fun e => h (.inr (.inr (.inr e.symm)))
      rw [if_neg a,if_neg b,if_neg c,if_neg d,et] at f
      omega
    · rintro (rfl|rfl|rfl|rfl) <;> assumption
  by_cases h : color u = color v
  · exact ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,h,iff⟩
  by_cases t : color u = color w
  · refine ⟨u,w,v,z,uw,uv,uz,vw.symm,wz,vz,t,fun i => ?_⟩
    rw [iff i, @or_left_comm (i = v) (i = w)]
  have hvw := (Bool.eq_not_iff.mpr (Ne.symm h)).trans (Bool.eq_not_iff.mpr (Ne.symm t)).symm
  refine ⟨v,w,u,z,vw,uv.symm,vz,uw.symm,wz,uz,hvw,fun i => ?_⟩
  rw [iff i, @or_left_comm (i = u) (i = v), @or_left_comm (i = u) (i = w)]

theorem ports4sorted (len : Nat) (x : X) (hx : ordered len x) (four : count len x = 4) :
    ∃ u v w z : W, u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ color u = color v ∧
      (color u = color w ∨ color u ≠ color z) ∧
      ∀ t, doubl x t = 1 ↔ t = u ∨ t = v ∨ t = w ∨ t = z := by
  obtain ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,c,cover⟩ := ports4 len x hx four
  by_cases e : color u = color z
  · refine ⟨u,v,z,w,uv,uz,uw,vz,vw,wz.symm,c,.inl e,fun t => ?_⟩
    rw [cover t,@or_comm (t = w) (t = z)]
  · exact ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,c,.inr e,cover⟩

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
namespace Triple

-- Two demands of three in the same color class cannot be paid from
-- disjoint sets of at most four holes.
theorem meet (len : Nat) (x : X) (hx : ordered len x) (u v : W) (same : color u = color v)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (hu : 3 ≤ A (hole x) u) (hv : 3 ≤ A (hole x) v) : ∃ z, edge u z ∧ edge v z := by
  by_contra no
  have bd := monotoneZ
    (fun y => (if edge u y then hole x y else 0) + (if edge v y then hole x y else 0))
    (fun y => if color y = !(color u) then hole x y else 0) (by
    intro y
    by_cases e : edge u y
    · have n : ¬edge v y := fun t => no ⟨y,e,t⟩
      rw [if_pos e,if_neg n,if_pos (oddStep e),Int.add_zero]
    rw [if_neg e,Int.zero_add]
    by_cases f : edge v y
    · rw [if_pos f,if_pos ((oddStep f).trans (congrArg Bool.not same.symm))]
    rw [if_neg f]
    have z := columnTypes len x hx y
    unfold hole
    split <;> omega)
  rw [Finset.sum_add_distrib] at bd
  have c := cap (!(color u))
  unfold A at hu hv
  omega

def atlas (p : Fin 5 ≃ Fin 5) (u : W) : N ≃ W := cube.trans (view p u)
theorem atlasIso (p : Fin 5 ≃ Fin 5) (u : W) (i j : N) :
    near i j = true ↔ edge (atlas p u i) (atlas p u j) := by
  rw [near_edge]
  exact (view_edge p u (bits i) (bits j)).symm

theorem start (u v : W) (uv : u ≠ v) (both : ∃ z, edge u z ∧ edge v z) :
    ∃ p : Fin 5 ≃ Fin 5, atlas p u 0 = u ∧ atlas p u 3 = v := by
  obtain ⟨z,a,b⟩ := both
  obtain ⟨i,hi⟩ := (edge_flip _ _).mp a
  obtain ⟨j,hj⟩ := (edge_flip _ _).mp b
  have invol (w : W) (k : Fin 5) : flip (flip w k) k = w := by
    funext l
    by_cases h : l=k <;> simp [flip,h]
  have ne : j ≠ i := by
    rintro rfl
    exact uv (((invol u j).symm.trans (congrArg (fun w => flip w j) (hi.trans hj.symm))).trans (invol v j))
  let t := Equiv.swap i (0:Fin 5)
  let p := t.trans (Equiv.swap (t j) 1)
  have ti : t i = 0 := Equiv.swap_apply_left _ _
  have nz : t j ≠ 0 := fun h => ne (t.injective (h.trans ti.symm))
  have pi : p i = 0 := by
    change Equiv.swap (t j) 1 (t i) = 0
    rw [ti,Equiv.swap_apply_of_ne_of_ne (Ne.symm nz) (by decide)]
  have pj : p j = 1 := Equiv.swap_apply_left _ _
  have h0 : view p u (bits 0) = u := by rw [bits_zero,view_zero]
  refine ⟨p,h0,?_⟩
  have h3 : bits 3 = flip (flip (bits 0) 0) 1 := by
    exact funext (by decide +kernel : ∀ r : Fin 5, bits 3 r = flip (flip (bits 0) 0) 1 r)
  have a1 := view_flip p u (bits 0) i
  have a2 := view_flip p u (flip (bits 0) 0) j
  rw [pi,h0,hi] at a1
  rw [pj,a1,← hj,invol] at a2
  exact (congrArg (view p u) h3).trans a2

def pop (u : W) : ℤ := ∑ i, if u i then (1:ℤ) else 0

theorem population (u : W) : color u = decide (pop u % 2 = 1) := by
  unfold color pop
  rw [sum_five]
  exact (by decide +kernel : ∀ a b c d e : Bool,
    (a ^^ b ^^ c ^^ d ^^ e) =
    decide (((if a then 1 else 0) + (if b then 1 else 0) +
    (if c then 1 else 0) + (if d then 1 else 0) + (if e then 1 else 0) : ℤ) % 2 = 1))
    (u 0) (u 1) (u 2) (u 3) (u 4)

theorem parity (p : Fin 5 ≃ Fin 5) (u : W) (i : N) :
    color (atlas p u i) = (color u ^^ color (bits i)) := by
  let w := fun j => bits i (p j)
  have m : pop w = pop (bits i) := p.sum_comp (fun j => if bits i j then (1:ℤ) else 0)
  change color (shift u w) = _
  rw [color_shift,population w,population (bits i),m]

-- Keep 0 and 3 distinguished. Each other word is classified by how
-- many of its set bits lie in the first two positions.
def mono : List N := [5,6,9,10,17,18]
def mixed : List N := [13,14,21,22,25,26,28,31]

def pair (i n : N) := ∃ j : N, near i j = true ∧ near n j = true
instance (i n : N) : Decidable (pair i n) := by unfold pair; infer_instance

set_option maxHeartbeats 4000000 in
theorem sameRows : ∀ n : N, n ≠ 0 → n ≠ 3 → pair 0 n → pair 3 n → n ∈ mono := by
  decide +kernel

theorem mixedRows : ∀ n : N, color (bits n) = true →
    near 0 n ≠ true → near 3 n ≠ true → n ∈ mixed := by decide +kernel

theorem classify (len : Nat) (x : X) (hx : ordered len x) (u v w : W)
    (uw : u ≠ w) (vw : v ≠ w) (same : color u = color v)
    (un : ¬edge u w) (vn : ¬edge v w)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (hu : 3 ≤ A (hole x) u) (hv : 3 ≤ A (hole x) v) (hw : 3 ≤ A (hole x) w)
    (p : Fin 5 ≃ Fin 5) (a : atlas p u 0 = u) (b : atlas p u 3 = v)
    (n : N) (c : atlas p u n = w) : n ∈ mono ++ mixed := by
  rw [List.mem_append]
  by_cases se : color u = color w
  · have share (i : N) (r : W) (d : atlas p u i = r)
        (sr : color r = color w) (h : 3 ≤ A (hole x) r) : pair i n := by
      obtain ⟨z,ez,fz⟩ := meet len x hx r w sr cap h hw
      obtain ⟨j,rfl⟩ := (atlas p u).surjective z
      exact ⟨j,(atlasIso p u i j).mpr (d.symm ▸ ez),(atlasIso p u n j).mpr (c.symm ▸ fz)⟩
    exact .inl (sameRows n (fun e => uw (a.symm.trans (e ▸ c))) (fun e => vw (b.symm.trans (e ▸ c)))
      (share 0 u a se hu) (share 3 v b (same.symm.trans se) hv))
  · have t := parity p u n
    rw [c] at t
    have co : color (bits n) = true := by
      cases h : color (bits n)
      · rw [h,Bool.xor_false] at t; exact (se t.symm).elim
      · rfl
    refine .inr (mixedRows n co ?_ ?_)
    · rw [ne_eq,atlasIso p u,a,c]; exact un
    · rw [ne_eq,atlasIso p u,b,c]; exact vn

-- A single relabeling for each class. For same-color triples, translate
-- by their common neighbor. For the antipodal mixed triple, exchange
-- 0 and 3 so that the third word has weight three.
def perm (n : N) : Fin 5 ≃ Fin 5 :=
  let low := Equiv.swap (0:Fin 5) (if n ∈ [6,10,18,14,22,26] then 1 else 0)
  let high := if n ∈ [9,10] then Equiv.swap (2:Fin 5) 3
    else if n ∈ [17,18,25,26] then Equiv.swap (2:Fin 5) 4
    else if n ∈ [21,22] then Equiv.swap (3:Fin 5) 4
    else Equiv.refl _
  low.trans high

def origin (n : N) : N := if n ∈ mono then 1 else if n = 31 then 3 else 0
def mask (n : N) : Nat :=
  if n ∈ mono then 22 else if n ∈ [28,31] then 268435465 else 8201
def into (n : N) : N ≃ N := (atlas (perm n) (bits (origin n))).trans cube.symm

theorem intoIso (n i j : N) :
    near (into n i) (into n j) = true ↔ near i j = true := by
  rw [near_edge]
  change edge (bits (pack (atlas (perm n) (bits (origin n)) i)))
      (bits (pack (atlas (perm n) (bits (origin n)) j))) ↔ _
  rw [bits_pack,bits_pack,atlasIso (perm n) (bits (origin n))]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem maskTable : ∀ n : N, n ∈ mono ++ mixed →
    mask n ∈ ([22,8201,268435465] : List Nat) ∧
    ∀ i : N, (mask n).testBit i.val = true ↔
      i = into n 0 ∨ i = into n 3 ∨ i = into n n := by decide +kernel
end Triple

open Triple
set_option maxHeartbeats 4000000 in
theorem portChart (len : Nat) (x : X) (hx : ordered len x) (u v w : W)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (same : color u = color v)
    (un : ¬edge u w) (vn : ¬edge v w)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (hu : 3 ≤ A (hole x) u) (hv : 3 ≤ A (hole x) v) (hw : 3 ≤ A (hole x) w) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ ([22,8201,268435465] : List Nat), ∀ i : N,
        D.testBit i.val = true ↔ E i = u ∨ E i = v ∨ E i = w := by
  obtain ⟨p,a,b⟩ := start u v uv (meet len x hx u v same cap hu hv)
  obtain ⟨n,c⟩ := (atlas p u).surjective w
  have row := classify len x hx u v w uw vw same un vn cap hu hv hw p a b n c
  obtain ⟨mem,test⟩ := maskTable n row
  let E := (into n).symm.trans (atlas p u)
  have get (j : N) : E (into n j) = atlas p u j := by simp [E]
  refine ⟨E,?_,mask n,mem,?_⟩
  · intro i j
    obtain ⟨a',rfl⟩ := (into n).surjective i
    obtain ⟨b',rfl⟩ := (into n).surjective j
    rw [get,get,intoIso,atlasIso p u]
  · intro i
    have eq (j : N) : i = into n j ↔ E i = atlas p u j := by
      rw [← get,E.injective.eq_iff]
    rw [test,eq,eq,eq,a,b,c]

end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

def charts4 : List Nat := [278,105,32790,16777238,134217750,24585,2105353,268443657,2415919113]

namespace FourPorts

-- Four distinct neighbors of a center cannot all be ports. Every hole
-- other than the center would have to pay for at most two incidences.
def fits (D : Nat) (n : N) :=
  (D ≠ 22 → Area.parity n = true) ∧
  (∀ i : N, D.testBit i.val = true →
   i ≠ n ∧ near i n ≠ true ∧ (Area.parity i = Area.parity n → Triple.pair i n))

instance (D : Nat) (n : N) : Decidable (fits D n) := by unfold fits; infer_instance

def extra (D : Nat) : List N :=
  if D = 22 then [7,8,16,15,23,24,27,29,30]
  else if D = 8201 then [14,21,25,28,31]
  else [13,14,21,22,25,26,31]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem extraTable (D : Nat) (hd : D ∈ ([22,8201,268435465] : List Nat)) :
    ∀ n : N, fits D n → n ∈ extra D := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

-- The minority word is sent to 27 when its missing coordinate is
-- among the three low bits, and to 15 for either of the high bits.
def perm (D : Nat) (n : N) : Fin 5 ≃ Fin 5 :=
  if D = 22 then
    if n = 23 ∨ n = 16 then Equiv.swap 3 4
    else if n = 29 then Equiv.swap 1 2
    else if n = 30 then Equiv.swap 0 2
    else Equiv.refl _
  else if D = 8201 then
    if n = 25 then Equiv.swap 2 3
    else if n = 31 then Equiv.swap 0 1
    else Equiv.refl _
  else
    let low := Equiv.swap (0:Fin 5) (if n ∈ [14,22,26] then 1 else 0)
    let high := if n ∈ [25,26] then Equiv.swap (2:Fin 5) 4
      else if n ∈ [21,22] then Equiv.swap (3:Fin 5) 4
      else Equiv.refl _
    low.trans high

def origin (D : Nat) (n : N) : N :=
  if D = 22 ∧ n = 7 then 1 else if D = 8201 ∧ n = 31 then 3 else 0

def target (D : Nat) (n : N) : Nat :=
  if D = 22 then
    if n = 8 ∨ n = 16 then 278 else if n = 7 then 105 else if n ∈ [15,23] then 32790 else if n = 24 then 16777238 else 134217750
  else if D = 8201 then
    if n = 14 then 24585 else if n ∈ [21,25] then 2105353 else 268443657
  else if n = 31 then 2415919113 else 268443657

def send (D : Nat) (n : N) : N ≃ N :=
  (Triple.atlas (perm D n) (bits (origin D n))).trans cube.symm

theorem sendIso (D : Nat) (n i j : N) : near (send D n i) (send D n j) = true ↔ near i j = true := by
  rw [near_edge]
  change edge (bits (pack (Triple.atlas (perm D n) (bits (origin D n)) i)))
      (bits (pack (Triple.atlas (perm D n) (bits (origin D n)) j))) ↔ _
  rw [bits_pack,bits_pack,Triple.atlasIso (perm D n) (bits (origin D n))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem sendTable (D : Nat) (hd : D ∈ ([22,8201,268435465] : List Nat)) :
    ∀ n : N, n ∈ extra D →
      target D n ∈ charts4 ∧ ∀ i : N, (target D n).testBit (send D n i).val = true ↔
        D.testBit i.val = true ∨ i = n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

theorem oddExtra (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (u v w z : W) (same : color u = color v) (sort : color u = color w ∨ color u ≠ color z)
    (D : Nat) (hd : D ∈ ([22,8201,268435465] : List Nat))
    (base : ∀ i : N, D.testBit i.val = true ↔ E i = u ∨ E i = v ∨ E i = w)
    (n : N) (nz : E n = z) (neq : D ≠ 22) : Area.parity n = true := by
  let a : N := if D = 8201 then 13 else 28
  have units : D.testBit 0 = true ∧ D.testBit 3 = true ∧ D.testBit a.val = true ∧
      Area.parity a = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · contradiction
    · unfold a; decide
    · unfold a; decide
  have same03 : color (E 3) = color (E 0) := by
    rw [Area.frameColor E hE 3,show Area.parity 3 = false from rfl,Bool.xor_false]
  have rep (i : N) (hi : D.testBit i.val = true) : color (E i) = color u ∨ E i = w := by
    rcases (base i).mp hi with r|r|r
    · exact .inl (congrArg color r)
    · exact .inl ((congrArg color r).trans same.symm)
    · exact .inr r
  have eq : color (E 0) = color u := by
    rcases rep 0 units.1 with c|m
    · exact c
    rcases rep 3 units.2.1 with c|l
    · exact same03.symm.trans c
    exact False.elim ((by decide : (0:N) ≠ 3) (E.injective (m.trans l.symm)))
  have odd : color (E a) ≠ color u := by
    rw [Area.frameColor E hE a,eq,units.2.2.2]
    cases color u <;> decide
  have sep : color u ≠ color w := by
    have h := (rep a units.2.2.1).resolve_left odd
    rw [h] at odd
    exact Ne.symm odd
  have endp := sort.resolve_left sep
  have val := Area.frameColor E hE n
  rw [nz,eq] at val
  cases co : Area.parity n
  · rw [co,Bool.xor_false] at val; exact (endp val.symm).elim
  · rfl
end FourPorts

open FourPorts in
set_option maxHeartbeats 5000000 in
theorem portChart4 (len : Nat) (x : X) (hx : ordered len x) (four : count len x = 4)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (need : ∀ y, doubl x y = 1 → 3 ≤ A (hole x) y)
    (indep : ∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts4, ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
  obtain ⟨u,v,w,z,uv,uw,uz,vw,vz,wz,same,sort,all⟩ := ports4sorted len x hx four
  have hu := (all u).mpr (.inl rfl)
  have hv := (all v).mpr (.inr (.inl rfl))
  have hw := (all w).mpr (.inr (.inr (.inl rfl)))
  have hz := (all z).mpr (.inr (.inr (.inr rfl)))
  obtain ⟨E,hE,D,hd,base⟩ := portChart len x hx u v w uv uw vw same
    (indep _ _ hu hw) (indep _ _ hv hw) cap (need _ hu) (need _ hv) (need _ hw)
  obtain ⟨n,nz⟩ := E.surjective z
  have dec (i : N) (hi : D.testBit i.val = true) : doubl x (E i) = 1 := by
    rcases (base i).mp hi with a|b|c
    · rw [a]; exact hu
    · rw [b]; exact hv
    · rw [c]; exact hw
  have dn : doubl x (E n) = 1 := nz.symm ▸ hz
  have shape : fits D n := by
    refine ⟨oddExtra E hE u v w z same sort D hd base n nz,?_⟩
    intro i hi
    have di := dec i hi
    refine ⟨?_, fun ad => indep _ _ di dn ((hE i n).mp ad),?_⟩
    · rintro rfl
      rw [← nz] at uz vz wz
      exact ((base i).mp hi).elim (Ne.symm uz)
        (fun q => q.elim (Ne.symm vz) (Ne.symm wz))
    · intro hc
      have co : color (E i) = color (E n) := by
        rw [Area.frameColor E hE i,Area.frameColor E hE n,hc]
      obtain ⟨y,yi,yn⟩ := Triple.meet len x hx _ _ co cap (need _ di) (need _ dn)
      obtain ⟨j,rfl⟩ := E.surjective y
      exact ⟨j,(hE _ _).mpr yi,(hE _ _).mpr yn⟩
  have keep := extraTable D hd n shape
  · obtain ⟨mem,image⟩ := sendTable D hd n keep
    let F := (send D n).symm.trans E
    have get (i : N) : F (send D n i) = E i := by simp [F]
    refine ⟨F,?_,_,mem,?_⟩
    · intro i j
      obtain ⟨r,rfl⟩ := (send D n).surjective i
      obtain ⟨s,rfl⟩ := (send D n).surjective j
      rw [get,get,sendIso,hE]
    · intro i
      obtain ⟨r,rfl⟩ := (send D n).surjective i
      have hit : r = n ↔ E r = z := by rw [← nz,E.apply_eq_iff_eq]
      rw [get,image,base,all,hit,or_assoc,or_assoc]
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Triple
def reorder (n : N) : Fin 5 ≃ Fin 5 :=
  if n = 11 then (Equiv.swap (2 : Fin 5) 3) else
  if n = 13 then (Equiv.swap (1 : Fin 5) 3) else
  if n = 14 then (Equiv.swap (0 : Fin 5) 3) else
  if n = 19 then (Equiv.swap (2 : Fin 5) 4) else
  if n = 21 then (Equiv.swap (1 : Fin 5) 4) else
  if n = 22 then (Equiv.swap (0 : Fin 5) 4) else
  if n = 25 then (Equiv.swap (1 : Fin 5) 3).trans (Equiv.swap (2 : Fin 5) 4) else
  if n = 26 then (Equiv.swap (0 : Fin 5) 3).trans (Equiv.swap (2 : Fin 5) 4) else
  if n = 28 then (Equiv.swap (0 : Fin 5) 3).trans (Equiv.swap (1 : Fin 5) 4) else
  Equiv.refl _
theorem part : ∀ n : N, color (bits n) = true → near 0 n ≠ true →
    ∀ i : Fin 5, bits (if n = 31 then 31 else 7) (reorder n i) = bits n i := by decide +kernel

theorem at0 (p : Fin 5 ≃ Fin 5) (u : W) : atlas p u 0 = u := by change view p u (bits 0) = u; rw [bits_zero,view_zero]

theorem chooseOne (f : W → ℤ) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (pos : 0 < ∑ i, f i) :
    ∃ i, f i = 1 := by
  by_contra! no
  have eq (i : W) : f i = 0 := by have := b i; have := no i; omega
  simp [eq] at pos

theorem smallPorts (len : Nat) (x : X) (hx : ordered len x)
    (hk : count len x = 1 ∨ count len x = 2)
    (cap : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (need : ∀ y, doubl x y = 1 → 3 ≤ A (hole x) y)
    (indep : ∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) :
    ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ (if count len x = 1 then [1] else [9,129,2147483649] : List Nat),
        ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
  have tot := (total len x hx).1
  have b (i : W) : 0 ≤ doubl x i ∧ doubl x i ≤ 1 := by have := columnTypes len x hx i; omega
  obtain ⟨u,hu⟩ := chooseOne _ b (by omega)
  rcases hk with h|h
  · have eq := sharpZ (fun i => if u = i then (1:ℤ) else 0) (doubl x)
      (by intro i; split; next e => subst i; exact hu.ge
          exact (b i).1) (by rw [Fintype.sum_ite_eq,tot,h])
    rw [if_pos h]
    let p := Equiv.refl (Fin 5)
    refine ⟨_,atlasIso p u,1,by simp,fun i => ?_⟩
    have key : ∀ j : N, Nat.testBit 1 j.val = true ↔ 0 = j := by decide +kernel
    have a : u = atlas p u i ↔ 0 = i := by
      calc _ ↔ atlas p u 0 = atlas p u i := by rw [at0]
           _ ↔ _ := Equiv.apply_eq_iff_eq _
    rw [←eq,key]; simp only [a]; split <;> simp_all
  rw [if_neg (by omega : count len x ≠ 1)]
  obtain ⟨v,hv⟩ := chooseOne (fun i => doubl x i - if u = i then 1 else 0)
    (by intro i; split; next e => subst i; omega
        exact by simpa using b i) (by rw [Finset.sum_sub_distrib,Fintype.sum_ite_eq,tot,h]; decide)
  have uv : u ≠ v := by intro e; subst v; simp [hu] at hv
  rw [if_neg uv,sub_zero] at hv
  have eq := sharpZ (fun i => (if u = i then (1:ℤ) else 0) + (if v = i then 1 else 0))
    (doubl x) (by
      intro i
      by_cases a : u = i
      · subst i; simp [uv.symm,hu]
      by_cases c : v = i
      · subst i; simp [uv,hv]
      simp [a,c,(b i).1]) (by rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq,tot,h]; decide)
  have pos : ∃ p : Fin 5 ≃ Fin 5, ∃ j ∈ ([3,7,31] : List N), atlas p u j = v := by
    by_cases same : color u = color v
    · obtain ⟨p,_,hp⟩ := start u v uv (meet len x hx u v same cap (need u hu) (need v hv))
      exact ⟨p,3,by decide,hp⟩
    let p := Equiv.refl (Fin 5)
    obtain ⟨n,hn⟩ := (atlas p u).surjective v
    have co := Triple.parity p u n
    rw [hn] at co
    have odd : color (bits n) = true := by cases c : color (bits n) <;> simp_all only [c,Bool.xor_false] <;> tauto
    have far : near 0 n ≠ true := by
      rw [Ne,atlasIso p u,at0,hn]
      exact indep u v hu hv
    refine ⟨reorder n,if n = 31 then 31 else 7,by split <;> decide,?_⟩
    rw [←hn]
    funext i
    exact congrArg (fun a => u i ^^ a) (part n odd far i)
  obtain ⟨p,j,hj,hp⟩ := pos
  have key : ∀ n ∈ ([3,7,31] : List N), ∃ D ∈ ([9,129,2147483649] : List Nat),
      ∀ i : N, D.testBit i.val = true ↔ 0 = i ∨ n = i := by decide +kernel
  obtain ⟨D,hd,dd⟩ := key j hj
  refine ⟨_,atlasIso p u,D,hd,fun i => ?_⟩
  have a : u = atlas p u i ↔ 0 = i := by
    calc _ ↔ atlas p u 0 = atlas p u i := by rw [at0]
         _ ↔ _ := Equiv.apply_eq_iff_eq _
  have c : v = atlas p u i ↔ j = i := by rw [←hp,Equiv.apply_eq_iff_eq]
  rw [dd,←eq]
  simp only [a,c]
  simp at hj
  have nz : j ≠ 0 := by rintro rfl; rw [at0] at hp; contradiction
  by_cases h : 0 = i
  · subst i; simp [nz]
  by_cases e : j = i <;> simp [h,e]
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Zero
open Area
def labels26 : List (Nat × Nat) := [(0, 15), (0, 39), (0, 4103), (0, 32775), (0, 536870919), (0, 195), (0, 2115), (0, 16451), (0, 33554499), (0, 67108931), (0, 2147483715), (0, 49155), (0, 8404995), (0, 1073758211), (0, 3221225475), (0, 24585), (0, 2105353), (0, 4202505), (0, 268443657), (0, 2415919113), (0, 1107296385)]
def family (_ : Nat) : List (List N) := (picks 1 [3, 15]).flatMap fun t => (picks 2 [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31]).map fun u => [0] ++ t ++ u
def zones : List Nat := [0]
namespace Stabilizer26
open Stabilizer
def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels26.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance


def rules : List Nat := [1529306164089893251993398561133583065992534502087755904, 1484461593663773210983194977675727550581277302506180865, 1529306494106436965612749965350519896370212380810463296, 1529306164090567669690933542736072837163256615214286944, 1480112160643133881185636919594236650902714140474265633, 1530900852477891055175872160316646010690936063784440064, 1530900286736041144156930112313408888378436290999556352, 1239071745989469221249192485497318969834896280158275686, 1239072123150147974043847310404096572858413502333094022, 1530900663896854780491091933540684445636097935799656704, 1529450475729161367557744092952911921818915236988917792, 1526406164915454946000371697505811529849975171891659104, 1484461405082736936298414750899765985526439174521397505, 1480111972062097606500856692818275085847876012489482273, 1470979463927635542171960035120397660143719492036860225, 1470979228202014616513519733252935474995893945182458209, 1432222525080286349374831669589584101921034552400484610, 1436571958100925679172389727671075001599597714432399394, 1239072453166691687663198714621033403236091381055801414, 1529451041471011278576686140956149044131415009773801504, 1529450852889975003891905914180187479076576881789018144, 1526406872092317722975692603108198085293451812454990144, 1526406164915140217741522039424649636636971519099322752, 839288670958671392337309283134188374567126807360330254, 843348820669665355680242748510451230605024273982083118, 1526454771676790405945561622923781056994180492885000992, 1526117494492783675696377213177313045551374358637200192, 1526117494492154219178677897014989259125367053052429376, 1526116787315291442203356991412602703681890412489098336, 1484461405083276470456442736181757802463016865022646529, 1484172310354127844528570384970499506940611607095958017, 1479678329968914201767076151283379459500845816100706369, 1479678329968374667609048166001387642564268125599457345, 1479677528501263520370351139652016213061661266294366305, 1479677528501038714471172812451186289338087228585564289, 1470979228201250276456313420770113734335742216972407169, 1241972075180451240861570753342027336355133489077076294, 1241971745164581944939754330727580277148177723480899942, 1241971745163907527242219349125090505977455610354368902, 843589732943955877286803041186499810207028655587641422, 843782651343885035098803516821308422006892598355581006, 843590157250073543471995584547931743473114639925545070, 1530804204696800279225420364842948170246736349332147200, 1526455054547535516735689985164735679171571149110297120, 1508478567264831034670771002413018367100008212344150560, 1526454771676160949427862306761457270568173187300230176, 1528727597470917247342999033804288871924206764059463776, 1529113434270460834708150326992744202310930996803293312, 1529112868528970613127893602510834957956149684352604288, 1484172310353588310370542399688507690004033916594708993, 1484171650321849718526909554459613571590122385402258177, 1471124011291670320977868225444034990968344430498947617, 1471123351259931729134235380215140872554432899306496801, 1470979463927096008013932049838405843207141801535611201, 1470304249527343955671930385116575701907618001847460673, 1470978662459984860775235023489034413704534942230520161, 1470304108091971400276866203996098390818922673734820449, 1479870824061961353336677771073934397374472046320715905, 1479678094242528936051429536933095533692868541036253313, 1470978662459760054876056696288204489980960904521718145, 1470304108091746594377687876795268467095348636026018433, 1432223090822136260393773717592821224233534325185368322, 1432222902241099985708993490816859659178696197200584962, 1436572523842775590191331775674312123912097487217283106, 1436572335261739315506551548898350558857259359232499746, 1385783832008018416201096534951902764123875563907109123, 1385783832007658726762411211430574886166157103572914435, 1385783266266168505182154486948665641811375791122225411, 1387233643014898192800282554312399730683396617917747235, 1387233643014538503361597230791071852725678157583552547, 1387233077273048281781340506309162608370896845132863523, 945649412613293119797274711718340059283132359127876428, 945649412612663663279575395556016272857125053543105612, 945648705435800886304254489953629717413648412979774572, 792560128834908181690007507788041870816802350671909135, 792656493744624390332631624858461302657604103314131471, 792656776615369501122759987099415924834994759539395343, 797005926765263720130189682939952202336167265346044463, 797006209636008830920318045180906824513557921571308335, 797343486820015561169502454927374835956364055819076431, 100562016224952376446368242426658350608127684385344541, 104911449245591706243926300508149250286690846417257533, 105248726429598436493110710254617261729496980665025629, 105249433606461213468431615857003817172973621228094589, 1239072453166331998224513391099705525278372920721606726, 1241972075180091551422885429820699458397415028742881606, 1239072123150822391741382292006586344029135615459625062, 1241971368003228774447564524218312902953938388179550566, 1239071745989154492990342827416157076621892627365939334, 1241971368002914046188714866137151009740934735387214214, 838999387649026025882684690428960330926461111950168334, 838999576229522766409436931922930079044721549433673998, 843349009250162096206994990004420978723284711465588782, 852336970020589381729983457378661073602816293456058926, 852481517385163694693919632984290221364018922419394894, 843782887069505960757243818688770607154718145209978990, 852481753110784620352359934851752406511844469273792878, 245775495894879516686815436489137872564549770730184986, 246064590624028142614687787700396168086955028656841242, 246065250655766734458320632929290286500866559849030426, 250124928915518846484373494570628772243112932762099770, 259112889685946132007361961944868867122644514752569914, 259113549717684723850994807173762985536556045944759098, 250558571009241785376182021387516215526720819652091994, 259257437050520444971298137550498014883847143715905882, 259932651450272497313299802272328156183370943403533146, 250559372476352932614879047736887645029327678956920954, 259258238517631592209995163899869444386454003020734842, 259932792885645052708363983392805467272066271516172922, 3189376775995606364948466016726117626204620095654047, 3382106595428023650196700157564981307808125380087967, 3382672336918245230453424639474225662589437830518943, 12080972636706683245312816320546780664934449443901855, 12081538378196904825569540802456025019715761894332831, 12756092746210365323938360295392047905328030389770911, 891238079070260493402144883202516710498168375919157517, 891236947587280050241631434238698221788605751017922829, 891719903618841536615265468554613869702177139130262029, 890562393219266589743262614745762198902993482522223117, 891719243587102944771632623325719751288265607937811213, 890562864670508441060143218480686569198644576231006989, 901868580666999972809567604078092635618824517204714029, 865915606102310387557100285617313767391135564341240365, 901867920635261380965934758849198517204912986012263213, 865916077553552238873980889352238137686786658050024237, 901048818902673607503629763750633346558098088553227085, 866253354737558969123165299098706149129592792297792333]
def refs : List Nat := [1, 1, 63, 29, 17, 1, 1, 12, 64, 12, 12, 17, 17, 1, 17, 4, 61, 25, 16, 4, 4, 13, 62, 13, 13, 16, 16, 4, 16, 2, 26, 2, 2, 14, 27, 8, 32, 21, 2, 21, 2, 2, 3, 71, 36, 18, 0, 72, 85, 84, 36, 18, 18, 18, 3, 3, 15, 28, 11, 3, 11, 33, 11, 3, 3, 37, 86, 7, 73, 37, 7, 87, 7, 7, 7, 5, 0, 38, 5, 5, 6, 10, 5, 68, 22, 8, 19, 19, 6, 10, 19, 65, 0, 0, 35, 34, 22, 0, 0, 38, 8, 89, 88, 8, 8, 9, 9, 9, 9, 69, 20, 20, 20, 66, 6, 6, 70, 10, 67, 5, 5, 2, 1, 3, 29, 30, 1, 42, 12, 49, 1, 50, 6, 30, 1, 43, 4, 25, 40, 4, 23, 45, 13, 4, 51, 10, 52, 44, 4, 41, 26, 2, 31, 14, 27, 21, 32, 53, 31, 14, 54, 14, 3, 79, 78, 76, 0, 108, 107, 106, 96, 95, 41, 83, 39, 24, 15, 28, 11, 46, 15, 33, 55, 56, 15, 77, 75, 22, 105, 94, 40, 104, 103, 39, 82, 74, 24, 93, 102, 92, 101, 24, 100, 81, 23, 23, 91, 99, 90, 98, 97, 80, 57, 58, 35, 34, 59, 60, 0, 121, 117, 123, 119, 0, 114, 115, 125, 47, 120, 113, 48, 126, 124, 111, 116, 118, 112, 122, 110, 109]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
theorem ok : Cert 0 rules refs := by decide +kernel
theorem certified (D : Nat) (hD : D ∈ zones) : ∃ a b, Cert D a b := by
  have : D = 0 := by simpa [zones] using hD
  subst D
  exact ⟨_,_,ok⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels26 := by
  obtain ⟨rules,refs,auth,len,good⟩ := certified D hD
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((family D).zip refs).length := by
    simpa only [List.length_zip,← len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change Row D rules (family D)[i] refs[i] = true at h
  unfold Row at h
  split at h
  next t ht =>
    exact ⟨t,of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)),
      List.contains_iff_mem.mp h⟩
  next => contradiction

end Stabilizer26

theorem reduce26 (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer26.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair26.Zero
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Zero
open Area
open Triple
def packEven (n : N) : Fin 5 ≃ Fin 5 :=
  if n = 5 then (Equiv.refl (Fin 5)).trans (Equiv.swap 2 1) else
  if n = 6 then (Equiv.refl (Fin 5)).trans (Equiv.swap 2 0) else
  if n = 9 then (Equiv.refl (Fin 5)).trans (Equiv.swap 3 1) else
  if n = 10 then (Equiv.refl (Fin 5)).trans (Equiv.swap 3 0) else
  if n = 12 then (Equiv.swap 2 0).trans (Equiv.swap 3 1) else
  if n = 17 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 1) else
  if n = 18 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 0) else
  if n = 20 then (Equiv.swap 2 0).trans (Equiv.swap 4 1) else
  if n = 23 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 3) else
  if n = 24 then (Equiv.swap 3 0).trans (Equiv.swap 4 1) else
  if n = 27 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 2) else
  if n = 29 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 1) else
  if n = 30 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 0) else
  Equiv.refl _
theorem how : ∀ n : N, n ≠ 0 → color (bits n) = false →
    ∃ j ∈ ([3,15] : List N), ∀ i : Fin 5, bits j (packEven n i) = bits n i := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem coverZero (x : X) (hx : ordered 13 x) (hz : count 13 x = 0) :
    ∃ H, (0,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy 0 H i = mass x (G i) := by
  obtain ⟨d,h,ct,ch,cp,need,_⟩ := bounds 13 x (by decide) hx (by omega)
  have none := sharpZ (fun _ : W => (0:ℤ)) (doubl x) (fun i => (d i).1) (by simp [ct,hz])
  obtain ⟨a,ha⟩ := chooseOne _ h (by omega)
  have eq (i : Fin 27) (h : i.val ≠ 13) : tone (q x i.castSucc) + tone (q x i.succ) = 0 := by
    rcases (adj 13 x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) with ⟨_,e⟩|⟨_,e⟩
    · rw [toneFlip e]; omega
    · have z := dblSteps 13 x hx (q x i.castSucc)
      have y := sharpZ (fun _ : Fin 27 => (0:ℤ)) (fun j : Fin 27 => if j.val ≠ 13 ∧ x j.castSucc 0 ≠ x j.succ 0 then (1:ℤ) else 0)
        (by intro j; split <;> omega) (by rw [Finset.sum_const_zero]; exact hz.le)
      have zz := y i
      rw [if_pos ((crossing 13 x hx i).mp e)] at zz
      omega
  have charge0 := charge 13 x (by decide) hx
  have totalTone : (∑ v, hole x v * tone v) = 0 := by
    have a0 := eq 0 (by decide)
    change tone (q x 0) + tone (q x 1) = 0 at a0
    have a1 := eq 1 (by decide)
    change tone (q x 1) + tone (q x 2) = 0 at a1
    have a2 := eq 2 (by decide)
    change tone (q x 2) + tone (q x 3) = 0 at a2
    have a3 := eq 3 (by decide)
    change tone (q x 3) + tone (q x 4) = 0 at a3
    have a4 := eq 4 (by decide)
    change tone (q x 4) + tone (q x 5) = 0 at a4
    have a5 := eq 5 (by decide)
    change tone (q x 5) + tone (q x 6) = 0 at a5
    have a6 := eq 6 (by decide)
    change tone (q x 6) + tone (q x 7) = 0 at a6
    have a7 := eq 7 (by decide)
    change tone (q x 7) + tone (q x 8) = 0 at a7
    have a8 := eq 8 (by decide)
    change tone (q x 8) + tone (q x 9) = 0 at a8
    have a9 := eq 9 (by decide)
    change tone (q x 9) + tone (q x 10) = 0 at a9
    have a10 := eq 10 (by decide)
    change tone (q x 10) + tone (q x 11) = 0 at a10
    have a11 := eq 11 (by decide)
    change tone (q x 11) + tone (q x 12) = 0 at a11
    have a12 := eq 12 (by decide)
    change tone (q x 12) + tone (q x 13) = 0 at a12
    have a14 := eq 14 (by decide)
    change tone (q x 14) + tone (q x 15) = 0 at a14
    have a15 := eq 15 (by decide)
    change tone (q x 15) + tone (q x 16) = 0 at a15
    have a16 := eq 16 (by decide)
    change tone (q x 16) + tone (q x 17) = 0 at a16
    have a17 := eq 17 (by decide)
    change tone (q x 17) + tone (q x 18) = 0 at a17
    have a18 := eq 18 (by decide)
    change tone (q x 18) + tone (q x 19) = 0 at a18
    have a19 := eq 19 (by decide)
    change tone (q x 19) + tone (q x 20) = 0 at a19
    have a20 := eq 20 (by decide)
    change tone (q x 20) + tone (q x 21) = 0 at a20
    have a21 := eq 21 (by decide)
    change tone (q x 21) + tone (q x 22) = 0 at a21
    have a22 := eq 22 (by decide)
    change tone (q x 22) + tone (q x 23) = 0 at a22
    have a23 := eq 23 (by decide)
    change tone (q x 23) + tone (q x 24) = 0 at a23
    have a24 := eq 24 (by decide)
    change tone (q x 24) + tone (q x 25) = 0 at a24
    have a25 := eq 25 (by decide)
    change tone (q x 25) + tone (q x 26) = 0 at a25
    have a26 := eq 26 (by decide)
    change tone (q x 26) + tone (q x 27) = 0 at a26
    change tone (q x 0) + tone (q x 13) + tone (q x 14) + tone (q x 27) = _ at charge0
    omega
  have pair : (∑ i, if color i = color a then hole x i else 0) = 2 := by
    have c := colorEq 13 x hx (color a)
    rw [hz,totalTone,mul_zero] at c
    omega
  obtain ⟨b,hb⟩ := chooseOne (fun i => (if color i = color a then hole x i else 0) - if a = i then 1 else 0)
    (by intro i; by_cases p : a=i
        · subst i; simp [ha]
        rw [if_neg p]; split <;> simp [h]) (by rw [Finset.sum_sub_distrib,pair,Fintype.sum_ite_eq]; decide)
  have ab : a ≠ b := by intro e; subst b; simp [ha] at hb
  have same : color b = color a := by by_contra no; simp [no,ab] at hb
  rw [if_neg ab,if_pos same,sub_zero] at hb
  obtain ⟨n,hn⟩ := (atlas (Equiv.refl _) a).surjective b
  have ne : n ≠ 0 := by rintro rfl; rw [at0] at hn; contradiction
  have co := Triple.parity (Equiv.refl _) a n
  rw [hn,same] at co
  have evn : color (bits n) = false := by cases c : color a <;> cases d : color (bits n) <;> simp [c,d] at co ⊢
  obtain ⟨j,hj,k⟩ := how n ne evn
  let E := atlas (packEven n) a
  have ej : E j = b := by
    rw [←hn]
    funext i
    exact congrArg (fun z => a i ^^ z) (k i)
  have hE := atlasIso (packEven n) a
  have db (i : N) : Nat.testBit 0 i.val = true ↔ doubl x (E i) = 1 := by
    have z := none (E i)
    simp only [Nat.zero_testBit,Bool.false_eq_true, false_iff]; omega
  have sh := ofPair 13 x hx 0 (by omega) (fun c => by have := cp c; rw [hz] at this; split_ifs at * <;> omega) need E hE 0 db
  let f := fun i => hole x (E i)
  have yes : f 0 = 1 := by unfold f E; rw [at0]; exact ha
  have byColor (c : Bool) : score f (side c) = 2 := by
    rw [side,score_filter]
    have t := colorEq 13 x hx (color (E 0) ^^ c)
    rw [hz,totalTone,mul_zero,← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simp only [beq_iff_eq]
    simp only [same] at t
    unfold f
    omega
  let ev : List N := [3, 15]
  let od : List N := [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31]
  have t0 := byColor false
  have t1 := byColor true
  have yj : f j = 1 := by unfold f; rw [ej,hb]
  rw [show side false = [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] by decide +kernel] at t0
  rw [show side true = od by decide +kernel] at t1
  let no : List N := [5, 6, 9, 10, 12, 17, 18, 20, 23, 24, 27, 29, 30]
  have h3 := sh.bit 3
  have h5 := sh.bit 5
  have h6 := sh.bit 6
  have h9 := sh.bit 9
  have h10 := sh.bit 10
  have h12 := sh.bit 12
  have h15 := sh.bit 15
  have h17 := sh.bit 17
  have h18 := sh.bit 18
  have h20 := sh.bit 20
  have h23 := sh.bit 23
  have h24 := sh.bit 24
  have h27 := sh.bit 27
  have h29 := sh.bit 29
  have h30 := sh.bit 30
  have count : score f ev = (1:Nat) ∧ ∀ i ∈ no, f i = 0 := by
    simp only [no,ev,score,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at t0 ⊢
    simp at hj
    rcases hj with rfl|rfl <;> (unfold f at t0 yes yj ⊢; omega)
  have p0 := pick f sh.bit ev 1 count.1
  have p1 := pick f sh.bit od 2 t1
  have hit0 := liftH (ev ++ od) [0] no f (by decide +kernel) (by simpa using yes) count.2
  have mem : [0] ++ takeH f (ev ++ od) ∈ family 0 := by
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [takeH,List.filter_append,List.append_assoc]
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce26 0 (by simp [zones]) _ mem
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy 0 H i = mass x (E (F i))
    have t := columnTypes 13 x hx (E (F i))
    have ind := (hit i).trans (hit0 (F i))
    unfold f hole at ind
    have z := none (E (F i))
    simp only [occupancy,Nat.zero_testBit,Bool.false_eq_true,if_false]
    split
    next hit => have := ind.mp hit; omega
    next hit => have := mt ind.mpr hit; omega
end Q6TwoAxis.Pair26.Zero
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
def archive : List Nat := [259489400913009600, 262853906493220800, 277083785976584640, 277153055209118400, 280448291556795840, 280517560789329600, 412329284553088050, 424385429548844850, 565314144881318340, 565452683346385860, 568678650461529540, 568817188926597060, 664810277019459090, 664812336489831600, 664812338603760690, 700841099140668600, 711913355142415890, 712476167656752690, 735726713296268400, 771755475947105400, 835950118722477000, 839314624302688200, 853613773018585800, 853683042251119560, 856978278598797000, 857047547831330760, 952620637548420240, 952690937573104800, 952690939687033890, 952759178127416850, 953253855280585770, 953324155305270330, 970635018873838740, 970775618923207860, 970775621037136950, 982691114443917090, 982693279107433770, 988719700223941800, 988790000248626360, 1000142631715391250, 1000707608893244730, 1000775795794020150, 1023535014354857040, 1023605314379541600, 1041549395680275540, 1041689995729644660, 1059634077030378600, 1059704377055063160, 1430005221595519440, 1430143760060586960, 1433369727175730640, 1433508265640798160, 2105541042375204240, 2105681642424573360, 2153345473625032624, 2167274603383884600, 2176455419181641040, 2176596019231010160, 2220895344851258224, 2390788497067881990, 2390790659617469580, 2390790661731398670, 2426819319189091500, 2434527069610627590, 2435089985204179470, 2458340530843695180, 2494369190415317100, 2565332272150879200, 2568696777731090400, 2582995926446988000, 2583065195679521760, 2586360432027199200, 2586429701259732960, 2967249212763420300, 2970653146143399600, 3010987785306165900, 3017756224266356400, 3034799083989645900, 3041567522949836400, 3081902162112602700, 3085306095492582000, 3213643583737747500, 3217008089317958700, 3258463510900218930, 3258531747226672800, 3258602047251357360, 3270519655895975730, 3270590007460267830, 3276408074336181300, 3276477892225637430, 3287971171053520800, 3305985500839331760, 3329446124033109600, 3329516424057794160, 3355521042279746400, 3373535372065557360, 3543289985850651780, 3543360337414943880, 3561304315636462740, 3561445018765046940, 3579388996986565800, 3579459348550857900, 3610839857076877380, 3610910208641169480, 3628854186862688340, 3628994889991272540, 3646938868212791400, 3647009219777083500, 3831519262423627140, 3831659965552211340, 3875959291172459404, 3893252823432307500, 3899069133649852740, 3899209836778436940, 3946873667978896204, 4078334660451948600, 4081699166032159800, 4119818890560894600, 4119889242125186700, 4137695217670403100, 4145893808807531400, 4163908190132949900, 4187368761787120200, 4187439113351412300, 4216808185613968200, 4234822566939386700, 4348832097975507004, 4352196603555718204, 4366565019356682300, 4369929524936893500, 6240342241297373640, 6240342859772664120, 6243706643798369760, 6243707416892482860, 6443001132105407640, 6443011027710055320, 6513913344248327760, 6513926486848250460, 7307665820540548260, 7307715298563786660, 7375213630182472260, 7375266200582163060, 9338676980459395650, 9342041486039606850, 9553177276488371040, 9562429666833951840, 9562499966858636400, 9571191606274182000, 9770601431666497984, 9770739970131565504, 9814983020909309040, 9859282344382089840, 9905706328079703184, 9905846928129072304, 10102861621992582240, 10102929860432965200, 10103494837610818680, 10120944241758383700, 10120946303342685300, 10129497291169254240, 10146948808440728400, 10147019160005020500, 10147513785618581880, 10147581972519357300, 10638657065500517824, 10638795603965585344, 11041845128519171160, 11102929596497672280, 11111527810719263824, 11111655320773671000, 11111668410768632944, 11111670713936456280, 11537596838456735820, 11585260667509727820, 11631684548128126084, 11631825251256710284, 11906536205233372260, 11967633867351403620, 11969450396933666884, 11969591100062251084, 11969604192187919460, 11969606391211174500, 12113318864841136170, 12113916853137619020, 12116683370421347370, 12120685292097809520, 12125692622668358220, 12129096556048337520, 12202825537691228880, 12202826207706126900, 12206190094811047620, 12206190816365553180, 12408634193205767280, 12417325832621312880, 14318090127258889440, 14382283052047343040, 14517392071629151440, 14517392071629184144, 14655858037648731840, 15176012765012900040, 15250325491741832640, 15648886602608098440, 15723196236960578640, 16243370291677574340, 16243370291677607044, 16381849400297077440, 16516955327502433440, 16581132017314511940]
def saved (m : Nat) := m ∈ archive
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 14)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 5 1 t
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
      (t >>> (if k = 97 then 30 else if k = 96 then 0 else 64)) + 1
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
namespace Cert26
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 28 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 13
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 28 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 28) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 28) :
    w j ∈ (adj (w i)).filter v ↔ seq u i j := by
  simp only [List.mem_filter,g.link,g.inside,and_true]

theorem Graph.degree (g : Graph u w v) (x : Nat) (hx : v x) :
    1 ≤ ((adj x).filter v).length ∧ ((adj x).filter v).length ≤ 2 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
  have existsN : ∃ j, seq u i j := by
    by_cases h : i.val=0 ∨ i.val=u+1
    · exact ⟨⟨i.val+1,by omega⟩,.inl ⟨rfl,by omega⟩⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp; omega)⟩
  obtain ⟨j,hj⟩ := existsN
  constructor
  · exact List.length_pos_of_mem ((g.nearby _ _).mpr hj)
  · let f := fun n : Nat => w ⟨n%28,by omega⟩
    have nd : ∀ i : Fin 64, (adj i.val).Nodup := by decide +kernel
    have sub : (adj (w i)).filter v ⊆ [f (i.val-1), f (i.val+1)] := by
      intro y hy
      obtain ⟨e,hy⟩ := List.mem_filter.mp hy
      obtain ⟨k,rfl⟩ := (g.occurs _).mp hy
      have s := (g.link i k).mp e
      unfold seq at s
      simp only [List.mem_cons,List.not_mem_nil,or_false,f,g.inj.eq_iff,Fin.ext_iff]
      omega
    exact ((nd ⟨w i,g.bound i⟩).filter v).length_le_of_subset sub

theorem Graph.tipBound (g : Graph u w v) (x : Nat) (hx : v x)
    (one : ((adj x).filter v).length = 1) :
    x ∈ [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 28).val = 0 := rfl
  have h27 : (27:Fin 28).val = 27 := rfl
  let a : Fin 28 := ⟨i.val-1,by omega⟩
  let b : Fin 28 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp [one] at le

def root (u : Nat) (i : Fin 28) : Fin 28 :=
  if i.val ≤ u then 0 else ⟨(u+1)%28,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 28) :
    t.testBit (w i) = t.testBit (w (root u i)) := by
  have hu := g.hu
  induction i using Fin.induction with
  | zero => simp [root]
  | succ i ih =>
    by_cases e : i.val=u
    · have eq : root u i.succ = i.succ := by
        simp only [root,Fin.val_succ]
        split
        · omega
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [eq]
    have step := (g.link i.castSucc i.succ).mpr (.inl ⟨rfl,e⟩)
    have a := List.all_eq_true.mp (List.all_eq_true.mp div (w i.castSucc)
      (List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩)) _ step
    have h := fit.2 _ (g.inside i.succ)
    simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at a
    have r : root u i.succ = root u i.castSucc := by
      unfold root; simp only [Fin.val_succ,Fin.val_castSucc]; split_ifs <;> first | rfl | omega
    exact a.symm.trans (ih.trans (by rw [r]))

theorem Graph.noSmall (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (a : Nat) (h : separated m a) : False := by
  obtain ⟨div,j,r⟩ := (show sep m a = true ∧ (bits m).any a.testBit = true ∧
      ((bits m).filter a.testBit).length < 14 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  obtain ⟨x,hx,vx⟩ := List.any_eq_true.mp j
  obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp hx).2)
  let f := fun n : Fin 14 => (⟨n.val+(if i.val ≤ 13 then 0 else 14),by split <;> omega⟩ : Fin 28)
  have inj : Function.Injective f := fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  have nd := (List.nodup_finRange _).map (g.inj.comp inj)
  have sub : (List.finRange 14).map (w ∘ f) ⊆ (bits m).filter a.testBit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound (f j)),fit.2 _ (g.inside _)⟩,?_⟩
    have e : root u (f j) = root u i := by
      rw [g.hu]
      by_cases p : i.val ≤ 13
      · simp [root,f,p,show j.val ≤ 13 by omega]
      · simp [root,f,p,show ¬j.val + 14 ≤ 13 by omega]
    rw [Function.comp_apply,g.fixed m fit a div,e,← g.fixed m fit a div i,vx]
  have le := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_finRange] at le
  omega

def Supported (v : Nat → Bool) := ∃ m, saved m ∧ Fits v m m

theorem Graph.reject (g : Graph u w v) (avoid : ¬ Supported v)
    (m r k t : Nat) (fit : Fits v m r) (yes : doneAt m r k t) : False := by
  have few (n p : Nat) (xs : List Nat) (count : xs.length < n)
      (lim : ∀ x, v x → ((adj x).filter v).length ≤ p → x ∈ xs) (h : bad m r n p t) : False := by
    obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp h
    have sub : tip n t ⊆ xs := by
      intro x hx
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)
      exact lim x (fit.1 x a) ((mon _ _ _ fit.2).trans (of_decide_eq_true b))
    have le := (of_decide_eq_true nd).length_le_of_subset sub
    simp [tip] at le
    omega
  unfold doneAt at yes
  split at yes
  · exact few 5 1 [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27]
      (by simp) (fun x hx p => g.tipBound x hx (Nat.le_antisymm p (g.degree x hx).1)) yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
end Cert26
namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26
namespace Cert26
end Cert26
namespace Cert26
end Cert26
namespace Cert26
end Cert26
namespace Cert26
end Cert26
namespace Cert26
def b51 : List Entry := [(0,15,31,0x478f3d2cf9b31e9c3b5ae54b926890c245c2255c8b2058b8400000002a08020831b22648db834a04887a64c352240ecdb5f5123e2e13178d095821e9d385971e885170a182ca8e4d3a63e3878b57af52abd3a72e4cb9470914445c2459c899c40b8400000002a02080831aa1628db834c08907a64c2d1220ed5b5f6123e2e13178d116841e9d38d891426f8f16b959e3ffbd7dc370fdebee1d87ef687dcc2284fded8fb98441bbc6ae993059f1e395ee4cb94b0914486c2499c899a40d8400000003202101031a91624db832c09107c68c2e1420f56b3ee123e3613174c926841f1e384ee363cd0e166a44a3d3a547554d3ee54b92a890c286c2295c8aa058d8400000003210021031b12644db832a05087c68c362440f4eb3ed123e3613174c8a5821f1e382cb5c5c7961c1c562145a2569d18367d79b5a64d9f72a56a61c040800000000018c9926a4483f36f8d2932605ae142441e7a70e954c58757ab3a64e9f72a55a61c080400000000018c9b0244483f36a8d3d326058a5a2441e7a70ea61c592951a90a2418103058f162a688b6cdca2d081c7e78dcc5222e9c3225a912952e5ea5848a24361254ec800000000000392063762c49b70658122068c2e14b0435225161c5c786372639b967a74a8d9b3e2cd9b3ee5eaa860b270d0d205938400000000000028031b22649a9120ecd9a7264c0b5c284ac10b8f2c3898b242874a8e19396cf9d32cd069430985e147468c2b36a4c9c14a440b12fceb62c7ae55b2570d130957a74e5cb97a449542c54ba9850e2f0df53471785812604480bb7430a264e1a185112709100000000a0882200c6c089026e892a16284cb942d50a10fcd9a7a64c1d5b56c48b1f7b6386e134a458a32c70b1844dc3f616226e1344e8127264c1168404cc10f4e9cb8d4eb43854a5c5b69f9bac49f1a5c284947e75f1c3c98b0e9f395bf367aad4b97aa550000000005030c00c6dc9b0244483a3669e9930d8f163b72e5d44a68d84c1e6e59e9d2a2aadcb944af30361a2560b1b0d12aa58d84000000000000e9431b126c091120e8d9a526640a3079b962ab4e89587121416b042c1c306840d3e7a58cdcb159b3574cb541c48a2617851c99307151a542053f3cfcdb52a744cda9724aba2660b170ccb2058b8400000000000170c31b22649c9120a8d0a726cc987c78b352a76ed4b96d131c2e130f8f163b5ae5da958000000000c1428031b7264989120e4dbe3464c1e6e59a9d2b724185c78509587121458206044b366d4a93c880c2e191c406170d13c830b84c372649a9120b042e3c71b966a5170a1231a9d2b366d4a95a8d99ce2c9170800058c0000000006314e043234609e73ae88b85993224883f36f4cbe3c71a953a90a262c2520c081870b8d1a25ca578d3420d891c2952e5da3848a222e1234ed0000000000003a1063762c51b70698112064c2d12b0436245161c18dc9be3c587269cd8f16a952a5579f4ee222e17064c3726d891120d8f1c2d3c8a0c2e19e4346170cf21c30b86791c185c344f20c2e1317cf20c2e116284d93c830b8443e3c71b16283aa549d3c850c2e1a9564710185c344f20c2e130dc9b6244480b14b44ac10d8f2c1c70b44283034eb95ac99c384c259f1e3972e5d912e961434bc37d2c9a5e1604480b152add0c2899586861448ac24800000003022110031b024409b9222948b132e48b522443f36f8d193079756b122c7ded8e1d84caa1624d32c2c6123b0fb85891d84c93a045d1a3049a10153043e3c72e363cd0e16283a34e9d3ee5da6860b2b0d34325958400000000000030031b126c091120ecdba3464c0b14b44ac107961c2c90a2c1c32e559d5274fa56a734b286c20001a300000000018c4b810c4c98279ceba4361664c93f36f8d0b1441b163d52b3c60609107c793161c44e242890606092ecabb8fcf5528f4e2d182888b7e6de995a24ec64d52a5679ecee243617069c1930dc9926a4483e3cb061c1c19b966a512846a74a8d0a5d3cd8b366ac9f3ac5461638d85f16766cd1e16a05283022a5ead62890c247c262c48fb448f840000000000014f031b2266e50b20a0c08246970a6a44a262cb8f0e7a644bd3874a8c8932afb29a38d85a162af4e9cab31a55b92df9b5c28f3030448087a70eadbe57cd1f0ccbe53481f0cb95850d1f0df2aa68f85811206df1a5264c2e1420f7b7ca68f84e097a74acf1698b0e2956ad5bde48a0e3613d3af58f2890c1f098b12c00000000014c03031bb266d50b20a0c086c48d0a6c78b117a656897870a1d6b53d9551c6c273795f547c3537955407c34e5615307c3bcaa9a3e1502441b7c6989930d89103deef2aa3e1395c996232c8f8e3619643071b0cb21a38d86591e1c6c32c8f8e3619645071b0cb22a38d8400000000000003031b126c0911206cd2932a0c2916a0509107bd9641c6c27379647c7c2d8f343858a3d3a56b4bbe47d41f0df2c8f8f84aad3a2678b5c296085870a2e3c98b0e1836756485064dab5664eab5e5d329a58f845d8b001c80040000000018d8122069418522c4bf36f4c93222843c3874a452a36acd9b3ea56a78caaa63e12762c000072100000000063502841a6061893224883f36f4c8b12f0e1d8a34aa42830f262c987040d36ed59b76abf7878a1c18e4d913226644995be98e1c5c259e1e38507469d53c90c1c5c251e1c3c5aa54fa6587170bc3c70b56f245071709e9a4307170cd21c38b86691d1c5c3348f8e2e19a4507170c8b2038b8400000000000002831b22649c91206d51a32a0c2a162ad9a41c5c22443e3c59e1c283864ca93264dad5e8e122888b848d9b400017020000000018d50b146d91a604481324f4cbc302443c3c70a262c3aa549d3ea55934486122e11366d005c00080000000063644c91b546940910f4cbc304480b14f0f1c4c38b44283034ead5a64dad5e5d531c58f845d8b001c40080000000018d8112065418542c53f36f8d13242443c3878a462c3ab4e9d3ea55a794cb263e12762c00007120000000006350244196061913244483f36f8d0b14f0e1e8c38b24283264e993674fa956b5700000000000000f0c64c91120acdaa34a4ca8302c5091078e262c90a261c9060608766cd9f3a34e58f8e1e2ca040a16a65ca7668d99ad33eb1c3e17c78b5f23e70f86f90c247c323e6163e1766ccbc387b7be6907c259a91282eb6f44cf8f84b2e3c2ae5d976ac5600000000003500a0c6ec992624483e2c79d9a36a459928a0c2c38a05081d3ea56a95a55121850d84559b201b00020000000018d893226d499502843e34f0c122078e3fa6d891ebb3958a7c78e3b326eb932c2eb2e3c98b0e88503091932a54a74ee5e99858c1f0ef32c70f8540a50244260c3991a30fcf1b7a6495726d48902c31e9c6a50ea50856ad5af5a3617bea0f85a3e387873020489b1a749d9a366674cfac70f85f1e1d3b7914447c323ea263e1766ccbc387b7be6907c239689184e7617ccf8f847363c4ae5da76ac4e00000000000035a0c6ec58a522443e1c79d9a36c499918c0c3438c09102d32757993a96122890d84959b20001b020000000018d48b126d899604883e34f0c0a104db163c72bbf96b851ebb599927c78e3b326e78b2698b0e8830311295264c972ee5e99850e1f0df32c70f8581260448260c5951a30fcf1b7a6454f16b44881c51e9c5a30ea50894a8d0b122c48cd2ad6a4f8d1e60488c97a656897e78e909e2d608587070c1a52ad4ad56b3f3c7699b24408d1ab469cd9b3ad4cd1c48f86668e2c7c22c000000028a000a031aa16296083439f9e6061a1c182493f36f46993a4296782488f84956a53a74db32b26943e195934b1f08b00000000c4800480c6a45895820c8d7e75818687060a7e6df0e34798122044a04a916ad2cf051247092a566ed99d9dee226e11d9c8892361582160e18ec5897c78e1bb9736914306c3c6d22836110b870c3ceb87dc68dc3ef123ed61182ac087c78e3b3664d3030c09102346db1d6f5111b0bd38fcf4f1cc09101645e997e6ce8d2956a55ad5275e9339485840080000000006316284ac10fcd9a7a65818583461c24fcf1d20466ceab4ae3030d0e10ac488bf3a786a4185130e081aa46ad473c14491c2468dabd6a6e77b891d846e722450b85608583463b1629e9d386ee5cd6450c170f1ac8a0b8442d1a30eb9e1f7193b0fdc48fb384609b021e9d38ecd9a32c0c302240952b6cb6bd4485c2f8e3f3b3c6b022405927c69f9b3c38a56a95aad49b766ca541a100200000000018c58a12b043f36f8d19606160e18708bf3a788129d368d6b8c0c12687085522fcf1d1c906144a342270c15b966e55b932e1e3c58a9a24c6870a35b3724ac1071f9e3751890ba70c91b97a55121850d8454bb20000000000e400818dd93226dc19502841a30d893420d8f34385168918bc5967a74aaf1c362cd9ad6b57bb65e187e6ce31324cf5d53a3ee2a4e1d287d527098566d58a16b043e3c729dcf747dc570b93071b1e24e4db126c48192c444a428b870c99726a9b96ab5100000000050c0300c64c93522d081a30b85085e2c4a62c50756b97a4a9b6860c270e96d06138480b90284c9b3534b225e1a9a5932f09300000000a0228800c6c899222e080b50294091068c16485170e18fcf3d38fcdbd3274ac89126accba70abd3a64c0a9739f9e3756ad7b97a8b100000000000a0000c64db1222d083a3669e9930d8f343858a1db964aa9a2613972e94d206c32bc6943617468c1e6871a1628f4e951422aca5533dae57cac2f8f1c352cd8a9d2acdcb3480000000000e8014319374488b42051c1c30f8b1a7e6cf59506259b14a4c882ab4e899556e4e3cb0e24285569d14b042d123178b5e386840c96bd7ab55b54b582c88a2617831c99307191a644093f3cfcd913b7664cb92664ce205c2cc00000000017000c319254685392266d99d245c2e4c896840c085e2df9b7c7871d687120c2956acc993a4d99d64d117080588040000000006324e082a34605d739e48b8558b122843f36f4cbe3c7130e483089d485031626123468931a1c297255e34b041cb9764d121848b844cbb40000000000e800418dd93246dc1a502441930d48b420d0e145c2862f16f8f161d3264c9b59e7d3b848b85c19305ab4f22430b864708185c384f20c2e1304c93522d08342c5178b5c284885c78e0e4d3c860c2e19e4306170cf21e30b864708185c323e58c2e19e4546170cf22c30b8709e4185c2488b8206dc1a7064c0bba79061708ab679061708910f8f1c2d10a2e1c3034d993a34cadc58f130be3c71a142cac58a10a6656f74989130966850e19ad726716384c2f8f1c2d5ae5da4c8000000000030000319324d48b420e4db83464c1e6871a16296ed2e3ca0c19546a59b142178b1c26b5cb97652aba860c2b0e97506158480b902454ab54b2aa45e1a595532f09300000000c0448800c6c499124e080b502940910fcdbe3464c1e9cdac50b1f7ba38b6132c899134aa4fba50b1584c8b9025d1a304aa1014b043e3c72e2e3cb0e0e2c90a0cb936656ad5e55a9d54d21b080688040000000006322e082932605d739e50d8558b14fcdbe344c91e9cf141814f8f16115971e4c587093890a241818253b2ce65c7e79a9408f4e4d18484937e6de996a44e95ab5ead78d3264f21030b864708185c384f20c2e130d893420284363c7034ebb325dc00000000030a0500c6d893020e0d181421d9b3279a1c4818216284c8c6989a64e79ecee143617069c193029f1e6850e1610192842abc72d18bc5ad12b4e8d0b6edcb9b266dce2764f170ac087141818a87080b562d58d3ae0000000003810200635020c2c3831a106c48b5cf675cd1b09c4831b160c50211bd74e372c5672d191c3055e3868a8b166c6ad5ae0000000003820100636a4581030b0e1424b042e143ae56f6770f1b0b83048e2428b87061811b962b3a3259d6d739e2e11811b952c292ddfa75ce170de2cb061c0959a946e59a912b3267d5cee1385c18381170c542050e8e182ce99562cef6b9dc2b0860846e957060e29102968c5e396851a24d198b56d564d56e4e9dc6911b0f73b8d0d84ce13a250d85c087064c342028e24185022f1c18d3324446c64b5ae4dbb5a7719485c3dcee322e13584e9122e17021c1a30d08332248c89389061408bc68e8e182b72cdca938b36d4e4d36e569dc6891b0f73b8d0d84cd13a448d85c107064c3726496083890a0c08dcb0634ac5092b192ceb93a4d59dc64a170f73b8c8b84d513a250b85c107068c372644cab12b040a3890a0c08dca968e182af1cbc68b7e79f9d7e6cbc4891632c9b3a53e347940a133a4bd32a048a7e78ed726d08086870b372e54a0c9b3274d9cfcf1d966c50813266c99756ad6b5334b223e199a5931f09300000000a2028080c6c89926840d167e794185870a1114fcdbd2a65f973a22529555d06144e1a1c289130d0f9448f86ba19289c35d0d144e1c2ba0a2709222d08176859a1528f8f1cb6ba0a2709d3520c19966c54e955ab55b32b2aa43e19595531f09300000000c4048080c6c49916840c957e754185870a127e6df1634fcb9e502840918126459b2aba0c289c22a559bb66b715246c3bd6e2a4e12d5c88923616841a1628ec9917c78e1bb972e914306c3c5d21836120d8b143ceb87dc695c3ef123ed61284ac107c78e3b3664d2830a050813254dbded3091b0bd38fcf572c4d40a1025e997e6ce95193664d9d32b5ea359885808400000000006326488b420fcd9a7a654186854a1c14fcf1d1026ad69b2ae2830b0e089c284bf3a78aa42831316089cb86991a749ae830a27089936af5aadc58a170ef5b8b1584ad722450b85a106854a3b2649e9d386ee5cb6450c170f16c860b848352a50eb9e1f7195b0fdc48fb384a11b041e9d38ecd9a32a0c28122054a556f7b8c285c2f8e3f3b5ca93502440a7c69f9b3c5864e993a6ccab76ad2641a021000000000018c99222d083f36f8d195061a1628704bf3a7840aad564ceb8a0c0a587044d12fcf1d2c90a0c4a542272e9c3055e3978d5e2c38f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(0,39,18,0x15ebd7ad59953b6c4c916b62c5995d36aa4561153a35521c6c2b022b06a468c5628589107181862648bf3a6c85ca94edd39d62cdb54860d8400039000000000031845234488180dd0a164483d3275d187c71d1b35513047c71f1a1c18f536565fdcb12fbc2a7d2c22dd0a1031f0e7c70f196a7681834c08114f4d94b7428d302044332bd62e58c645520f0b4082063d3a64f3438c0c302242b4eb923ee1c1e17a74e3a31106260839d0a0ce8f1a06ca9d95625d9960601b02241d9a166ca53ad6e7568d6654bb595520f098809000000000006322d08091065d180851f1c18e853f3a68f270c0ef569d7ab444810a1c189c1ba1418d3f3cfce9b5e3578e5e2c7950e7ea32a952859796160818e8f1bbef2b4ff677121b08f58356086e1c32c1c30fdbbe91c5d2184c29c386911800000001501040431879d748f1b0a70e1958352344ac1031d0a7c3878b7c7cf3cbcb070c767dd1e3665a9d2346dd6b7670712444c3850922361583863a14e040916dc3863ed4e917065d1b7478c043868ad1ab51bd4493d30e4e3c35e5839e1e1811e8d0ef4fb83070e99b366cd8bcee7d8a9b490230aa142073c18f46ab1e2cf1cb97ab4ffed6d02708f9f22daa3409c29c18c94203ab1e2dd0a0c39e8d38e8f1a12fcf9d376ade2caa92185e9d3e7ae5cff1792430bd3e78ee2e2a9218716d5490c38bcaa4861c5c552430c89f1aa9203e1560c3ae0ca468958206758aa9218450eff15524308f16fcf9e7a74e1ba76d1b70e7ee5cb9527ff8daf21847d4ba0207871aa6404c21d7065c3c7047a3463a14f4f9e3bc62caa8617a74e0b07738c5c550c2f4e9c7478d9a336ef74f36aa587fe9e6d2c275f9f3d66f5ead0d18371548e270b8aa471b846c8aa448d85604583462b06ac50b6e1c33f1e38fbb9537a6d548dc23558f1cf062b142df9f3c26f3d3ef0f1d7020e1bb36eddeb966daa8389c36d54164e1aa89c90f0836e1c32d1a25c0818a850e7e3c59f7478eb838e8d9abd52e4c7a34edbb74f1795483c38aa9081e15c187036e1df8f16f4e9feb17954b0bf3ee4e9b1811c083ce0e383464c15a95125e797a73f1e7ce9ab7b6692226137b3cba42619bb3891a2611afc7bd3a7f6cdc484c2e4e9b336dbce742938f0e65f1f746cd1e6ef35717444c2f4cbf1e75f1e3e9838e0d76edead3e6cf9ddf143ee61142c487e277171b0a70e3c33b366a6cf953e348a1c4c37511a45610cac187142c4bf36f8d3f1e78f99bd7a74f92a676b6d08938450b121c33f36f4cbf1e7cd3c3c7560d58396081810e5cb3661bbbf593861ee8f1a6e7c3dab17548d10fcf9ebee8f3b3e6958a563c5d30624d9c6a758992ac0c1120ca8b16a548d1734eda36e1cfd8917fdeda652c27de1e18ac51c522058312d4e95d70512470eb82e923875c1f491c3ae0d248e1d70712470eb824895878d70491c22060afb5c124708e1fdeb8248e1167f6d70491c278e553ad4a91337ac3b327ef5fa39e0ba48e122d4a9d90a28d4da4891848f153891185c9d3224458914645d23c9c2000000001c0804018d3830eb022e0c55c9158344bc3a65608183ec4a10ecc8b1d3a8fd9e0923848bf3aecc8e7e3dd8b3e71d0a7478dd1bd46e5ea68fbc2a483c22c1b70ee853810386353a54fb838668117479d1b306a8dab76dcdd9af061c52344bf1e2df9d3e7af5ddb57974b09d7e7cf5ebd6a6adf5c48d2b0a910246c6934489144e112b06ac101d706182873f1eec59f8cdeeadd9b5d2370a9162578f1a1c7560cf063f3e7af3d3ef0f1d6810e1ba76d1cb973ae5cd6da090f0ad1a30efdc3ec8785e9d38a840e74785094e1938f0e7ee5d9d5833a14f873f1e7cf5ebddeb53476191deb6d4d6152344ca103150a1cfc79f6f3a479b6b52f8464a1039d0a4e1938f0efcf9e3b2242b1426fb9ef891a670ab1424fbc3cf0e8c6812c08382c1debd22eac1af0e8cb02073a14ec59c767dd1e3668cd9b972346bfb6323c9617468dae1edcf871d103340830f196a75a1c2ac0c302240a17a3428d36ae4e9b3260ab1ab52bbd3e71c983a66c58b166dbd3e76fd9793ad715449c2b068f5838609762cfdfaf279b5b449c22545b52c89186daa3448c29c186583862b122de8d0e3de9f3ae851b10f8f1c3562c5ab6f8f9ebf69e7ae2a9158560e1829d8b3f7ebcae9b5522b08a511aa9103e1560d60d18ac50b0ed830f7c39f1f3ce449b10f4e9ca76ee7afb8a8785f1e38f4e9fb972fd79d62daa9308c355331026108b46a9122062b149c32f1c1c7bd3e78edff7b7dc5709f7c79e9d382c1dcbeecfba3c71c9d3668cdb71530612444c37bac18491c27960e50294091810460daa9238706d5491c383eaa48e19d2a748aa488d85604560d7870cb06a8122062b14bc70f167fac15491c27b9c1b491c2f4fbc3c74e1bb76e9dcb95274ec2d9d10f0a60e187fd854fa38578f1c11e8d1877ec1f551c2f4e9c06e850b3ee8f3a366afd3b72dd0a3572e54c1f552130e0aa4207857871e11b067c3861ef707d54b0be3c72e3a3ce0e1a160dc893ee4eb93664c15236e9d5af6addab9623a7a80001c480000000018c2030ed833d1aa04881829f0e7e3c59e7a70f9d6254899b162d5faeeef2a1c2ca9db355e5950246152346bc9e5c6d1270a818266ce00000000004700c0c69822b061950e18ac48b7a343bf1e45e953a7c557775e25d5835e1d19502076c19f0e1655f1f3c20e556b72e58af4f16d5403c38d2aa03e1563c5830ed833d1ae448818f4f9e7a70e95aae4eb12a44c9bab4dad3bd72f236d65470f0a60c1e4c799654e1f08700000000a8200808c698386581140a10ac48b7a35f8f1c30fbbaf3ba99b547c23958a5625b060eac78b7e7cf3bbeac78b7a7de1e380dc993a6cab0226191a213a74ebd7a35b55628e1224895848b42ab06a812f0e99684043c306d78b0ed021f397e9d3476ee6b85a88785a953bf60fa21e16855e1d38bc6990eac58322e8c32207dd1b342878cb76adc74f6af99f487c2c08188c101875e3c58a3f7ebdeaed0a9c5e2c38f8e9d74d21c3878465cea63870f098fa63870f09c9a42870f0cd22438786691b1c3c3348f8e1e10000000000000088c6d0ab022b06a81274c9011d4d20e1e131f4d20e1e1383052ebe690e1f08c56285c6080c3c3460d78b5e1c79f3772c58b96ea91f68ec3f5b548d611e7e7db54879186daa6908c21dc891eecf9b5834e99942d604542840caed0ade3e729d022e8d986440d0e6c19b1e293a74ebd7adc6b56e8652284c385091426122e082c1aac4bc3a6540830115835e1c5bf367ce5ca16eddfa96ae89e261b668d113087560c22d1aac4aa10d4a9d322d8c67113ca130fddb8889845ac1ab04047a74cb72adc39f2271d186441d1b342878cb76adc7b56ee5ca9500000000000017063184604483d1a30ecdbe97cd0f08d7a74e2b12a841930dca835e3c58a6e1cfde889025fb13e4c8b000000000018a01018d5836e55c9120285b9121ccbc307655abb4400000000039000031ab0655c9170417875624cbc3a605ae143d60d58216041872e558f4c19138fceb72adc3bf1e7cddca16efdfb7ad4d2e8e15429787163da953a665c3a9182372a1c7d89421d99174c1ba146c8de3e72e54a97eddcb76d5316261aa79840f0835835c896a44c9d163db9f2b183ac101065b7066f1f38e853a36619103439b066c79b142e5ab56bf5edc3460c5871f3e3d76b3de8d3acc895062e54bb72d54f5234409320c543460c587aad6c60f30aa586de11aa90d859835e1c59c30c48313244abf3a3cfd56afa862f2a80d86c62f2a811867e36bcaa1847bd1a24407783083c30f4c9c7e7ce956644dd4bf5efd4a16e1a3062c8bd3254e871ef8f9c74619107429d1b3552bdca9725d49952a5902618d54cb130870102000000000063062443d1ac08bd32545bf36748183e98384bf5efd49f0d18316f46953a9820736f8f9ca8c883e386970a5c3d70c1c18f51ab5ebb498fa870e261994487130be34793065e3c756b139d0a7c38d5c30fc79e48186047a343bd38ecd9f3a66c59b166fde90a2da8e248c36d4792461b6a8c9230a7061c32d1a2443c18e850e1eec5bb3ee8f1d386cd58b18b8caa961bfee2caa9613e7af5faf8c6f2a961c635521f0ae0c399830e3dd8b3cecf9bad1033c3c31a0410f4e9cb172fdc96e7bc6d655c2a46891f6c5ba14f870c3e7af5faf2e6551a640f8665b54c409842035c1874d18261a3062de8d0e3dd0a3cf4f9d117fdef1655c27de9d38ecd9a3366f5bb766638f30a984b0a8142075c18f46897e3c59f3cf0e1dbd2a5e0f36c2585f9f1e3ad0a3d7acdead848faa961c245521b0af0e3da040c39e0c127de1e7874e57861dd9f16cc19bb37af56b32d4cbb6a9c90f0835e1c42e183f0a9f609c32842f1e2de8d12e85061c7dd1e7870eba366af6383caa5871c1f552c38e0f2a961952e3e382a907841af0eb83291a2442e18b850e1fde382a961167fcc70792c2f4f9d3d7b1c1f552c27de1e7874e5eeb1c154b09e767dc9d377bbc707d5c2f4e9f7479c1c746cd193056c58b35ebcbd708d11f0cbd708d12b0cbc2d8d1270ad1a2443c182832f1c3e18b0e7de1e6a54e9c355ebcb97765e11be9158554c8d2287130e17469158430410f061eadde11bee61c2eb637f08c0ce8f1a14bc71c5e35c9d123e18b0e7d89532cc1b33740c11ab5ebd9b1793cbb12c0000000000011f031a608f468910b860a0c39983762df8f7878e1bb562d4b989e6007100200000000063080d7061ca0609868c18b1421e8d7e3cf3d38ecd990e7ced868728992ac8d3030c0890292e5cbb765d18356ef5abd4389144e1c2848a27094704178d7274e2e18a04185c197871cfcf1fa17af5f996ae792261b668c91308708b832d1ab862a10d4a9d383ae46ef69d91b086fbb719270af1ab862a10b830e38fceb72adc39f7478a3220e8c1a322848f8f3efcfbeaedd97460d293224e8d5c3170a3c3a7a69d55f9dac50f54587121418106dabd6aa55b33000000000000139431847a3449d7064851ef6c234b0996040a2a1060e2e182a8b2216ccaa146aa3e3958a2e14f8d1e1cdca9f0d6ecdebd668d6916d53c64e15a344b810b86062af0a1d38a850e6441d1e306af46da78de1b086b51925df368de1309d7870a045e3570c30b852e0c38f50bd7ef6b546d2f8550a1cd4a9d391ac4a10a853e383ab063c52f3838e8f186440d19bd1acbf3b6cc8634bc73f3c7c7c30e2d983664599b2f62858b57eddfb56222408d833d1aa4488783053e1c3c5b12a75f1f3cccd992272ddbb572a5e70a840e2a76cd57f655891e548d18f1e64c00000000004e0050c61140910bc6bc181978e1f0c3b30645e953a705548f7578d7e747d70ed833e1c55f1c3c2cfd56b7addfa893cc6d544c2302360cf46b9123c59e7a7de9c3a56ab93ac4a913355ab8a9712360c7a4deea37585709e767c5ac1aa048c0822f5f93cdadaa4e1131e48000000018900080634c1150a10ac4865e1c5bd1a3c73c18f4fbc3c719837264e956644d98b57addfb77ef5a889022e0cbc6ab12a842e182870f16dcab32274c9c30dcfb63cccd97bd3ad5eb0ecc9f36d023c3030e58b562fdfaf21400000000000062c063660c508722578b5e3438f6811e0c68559913aecf993672f5ab346db854205953b577c707d5c2565c98f30000000000170006318406bc3885c307cdef0a1f630a8103178f16f46b912f4a9d322a8c7660eb872aecc9b3f55e1d6854e5022607360cd8f362e519106468b13)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(0,4103,28,0x156ad56f52a56acf1818241a959b76a35ce2e90d8433e1c28599606093e34fcdbf1e782103f75e31b576d38da2695863d0e2269586fa1c44dc23832b062e409702050d7e3cdb834c091030f8f1f796e85d9f1b4717404c2107be1ce448d6c18836246df1a7c7cf52c1c5d2470e0e2488b870712444c211b063ed8f127069c9b7040c192d52cd6b76eed98f6a4281029f0e0c246bf1e2cf9e7068c313242edfb56efddb51a9a23284c2e040414bc7360ca448d1e2d89030f8d1e32dcf96664999b660c9d4bb5a7dd9b3aa528dc48a130a9104880a7c69c981265f9b16f871e3e94684bf767dfbb4c6e1a5e1a63711370d31b881b85b122029d9a7261489326c5a508f870d3cdcf96accc9372c4d3834e1938f0e44297a952b57ab5eb55af5a7c3460c5a61c946a71e1838524f8d3f364c8bd32f0c1f3d45859666c913a55add66ffae8a02614e1438636f8f9e356f36d7491c2fcf9bb75add98b6b8ba22e10b3a3711244c2a8427062930e4e143bd1a25f8f1619f1e3f9b8ba22616f7930e0e19f9f7478d9a256ab56b76728d7406c30c3b306245be1c19f1f3c6999b6648991bd5ab37bc987070cc899235562a49ae44a71e1839160de7ccba480985f1a1c9c3271e1eddac635d0170c30ecc18a16ccdb2344c95b6f3df0e4e3c39a726d8932214f3d1af4f99bd5add5ad3e7d9b521408142458e7a35f8f0cdc38560449927e6cfb834f0f383260b842156ad7ae963cf4c38349b326d5ac2d8d1170ab0649c1014e0d085e38c0b9a25f9b1e11e8d7a65f1e3e4ebb1b4e34b228616448d5ab5624dae36893844ce8dc448170a6089c18654395891620512c9c591430b22468dd36d4d3830c6dc1a6048c534e0df9b1e41e8d7a65f1e3f42c32344ad5ab5946da05617c3854316cc1be3e78dd234c8910bf7db33249c32d1a3cddab70d18316c0812df27d6470b224e081a93644bb16cc93b346e4cd12bc5bf363de8d3ef0f18a16afdb868c18b5a347bd3e7999b646893120e4c19261c8859f3e7df8f153040cba3ab062aa51d645d1170916194881c2e1ca48d0170ab0629c1a30cc8936c4882608196890af4c9b16386c58a92adeb6c74c97444c240ddbb31b4896261ba88d11308a70219837040c0b666c9b624688ad12f4ca61c1820d4abe75e936b878a2617060caa10ac1ab366850bb663c5130db33a28986d997144c36cd18a261b6798513083d6d9851309127fdb30a261366458e5f7ad9d73c5c36cf19e2e126d891a8e0c5a61c1a68908b46851f7e7d1773fe99b44ec29830e3445e991b458c6e368a18738dc6d1c24b28dc450c2c891ae636d12f0de8db5913b0a60c3855912c09383460811a0c2ace9a37103b08e4e19c897a3429220ecd3930e489988902270c9c283166e224089c3270a3db930f167a5fa6385130a60c107057a35f8f6e1cfd0b4c1dda9ffc6da2861560db060ef870abe3c5b932cc9913641b127c69e187c7cf172c76b56ad5efd7bed59914e15d1a364d70e1e1eba68f3d28d0b2ad4ab3670ba3486c2ac19170404b8322178d302e70a7e6c78426cacb8caa921858913366cd895738da456115363712206c294227061548d562858812471715490c2c4899374dad34e0c29b7065811304254bb7eef73e561320c543460c5caeb7ba32b0b30629d8b364e54e14bc5bf363c3be1cf8d1f2418f3cad5af32b37acb8da4713863d0e2471386fa1c48ec2342ab062e40a702048e7e3cdb832c08906e4db873f7e8e0e2488d870712444c211a856e1c8b7267dd1b7065c1034483189f3e7df8eb63ab062570a0d1aa52da45d21b092618c881a361c648d01b0ab0625c1930cc9136a4482e14192840af8d1b16386c548be6dd9573878c2617060d2910ac1ab14acd99122d70e0c12224089ae94f184c374af0c261ba55c6130dd2c630986e9e5184c20f6ba5184c2489ff74a30984d9a17385045c3830dbb6e9b9b6e0d18562418b868c1d264e32ba486170608127669583562459ba142dd4c63652130e33c6ca5843636d11a5844b8101198316ccdb83448c51204ccc64cb87064a106b522147df9eb67bbf6571b370b93065f1a1c252851b756c4a92c6e366e196370d1b0be1c6a89636cdc2e0d1820a442b141a284129428da4cb18dc490c2c48b8304093b34666ad56246a70a0c59b88902270c9c28f6e4c3c69e9bd94d184c2942841a19f0e7e3db873e78bdf796ecda7f6f7c237dcc2cc18b1f5c3926240893a34dad9a1c6d5270d3560c5c814e0409a810292214b07dc491c3838da48e18f1e4e0e248918442b14bc706562578d0aac18b1fbe0e248e10e49b5aa1c6d62b0d3560c5c812e040aa81033024408c7ddf7150f0b3220dad9ded715270ad1a242c76d6b7b9c58ac2b870a0c159836649890223dd8bae1c99bb2feccafa87dc270af1a2e40a123c8ca762dd0a36e045e1ce081ab4fed49f687dc2b0af1c2e409143c949762dc8936e045d1ae08383464c1fbf7ebc78cbe3ab062d28d081655a8f76ccaa648c81b0884a1189022ac48d0aecc98560c5ce14d8906272955ce3651186eadc6cac226e70f288c3752e144611b756e1e5615234499932b6a9a5614a146a812e0c98102aecda72140872608a706ec9a5081558932bc6ab142e54d562578d1738526089c2860e6df1a7c387be3e7afdf7975dde5e385d0868c1ce0000000000e20040c72b889a26108ac1865e3958916e043a14d42917041d12343685e868c1cd0000000000e40020c733891c26108ac1855e3558a16e04391239b0624e083922e0d19306c7cfb74a3540840dbe34d890f7c39b063cdc9b70edcf972d3e7cfbf7eb57868c1930cf8b1e3736dd1a77aa8dc40ec2e0c1afe36d2430bc30e8d1e244158a560cdb726d48b72c25a852e38587af5efdb7c68f478abe3ab062d30e081a4d98f7ad49aa48c8170884c1191024ac50e0cecd18560c5cd12d48855f21408562958916f873e34f0c1e364cb56ad5eb5bba379b3f0ba346e18b4e0c9135c3833c307afc9536b8d92461b6b71b2708ab5c3c9230db5384918475b5b87938550e146a54cdac713853061ca05383460409bd3a9d390a043a30488a706ec9a6081958a34bc72b122cddbb112d4e14d8906a81083e1c6df1a7860f169366cd69cac52f1c9c3167878c1b6a445cd12143c5497af56b7434717404c241d18376ecd9aa88c9130b810ac1896440c0b666c9925c28d0efee3c6130ae1c7a8d420dc9a61cd8f160c12dd64e1af9e6e58db7261da916a14b8f7a35e9f7a64e95af5ead7ab5a224081acddb15a22408198122034dd2b52e18b660c5126241d9b33669469585d1a45614e0c52f161093120bc6a70c65f9b1ef873e34f0c1e224c2873f7eedebedeede7668cb3064cdaf16bc38e1a3e2c78ab6ac746c549916cc98322d080908186cf4b3e6dd5d1d58314ecd99122d206083a3465d5a3a3bd748e0f08b664c19268405041d112040c342c3460e5cbb7664281060d5a90a04188a9637dddae0b847240c102c6f7bb9c1b0865e396851ae0c1a32284d9ab599928e1829966441938b76325481032f1c642af1a2df9b1f2eddb9bebee1a1e11a9c2b83068c83a74f08df491c2c0812233674f1c9c30d4e1418b972eed1634ab48e2268d86f91c44dc239a044e1431a604981820446dea34aac8e2470b86f91c48ec235a044e1829220e488e7261d9a32284cd9cb575f59c687845091c9c30d4e141d1a4c581024ecd11766459bb74edd3972e2e0e248898420a5e3938612bc6a70ac08127060d11329c1af16fcd8f6e4c39fbb76fcf6eec98b5b55c91131a5cbb1448dae561c689232b093724482910284d3246b9b85489764c5a706392844e182879ef873b1668db7b555cad1215991251b6b9a5c6c3385562419f0e355687f8b2ba185689762c83324159917668d938d56dff2ae88984ddb96364d130cba258ca130a910284b3246999b269c1af1645a1008bc7270c9c2871e34cd9b5199466810837261eb067c39f8f2465f9b7c68fbc3078bd5ab5ebc74b1978e1a3df1e3e4d8d7b5f48fb88e1354b091c491c249d9a37848fac8e1a049c9b30f8f1f3362cdd767cd9ab56afdd94aa9923288c22138314b44af16bc70d1eecf9e37948e34b617c79d9b3466fef848b23877c247d6c2e4db83464fbc3c62c5a6c7999b32c8d5030489872310305bf76edf8b1a1a30742d000000000000721063702198314e0d1866449ad12bc58e0b4694e000000000e020400c74b889a461109c18a722578b5e38d393045b934e1439b32347c5a2c697dac888b84d1922dc9856e1cfb624d83363c5da046840b57af5abd6b57ac558890205604480e3746ccb862d9831245910766cd5aa3164e16c68938538312bc58422c882f1c9c29a7e6c7bd1a489860ef4c9fbd7afcf6eec98b5d59d1215165cbb1448dae4e1ca892327093744882a10284d5246b9d8550a764c5a706353044e143079ef46bb1664db7b359d2e141999223175b595c5c3344d52215e8d3346b7f934ba18570a762c33224419917664d938b5adff32e90984ddb97346d1c261a268c9130aa10284b3226599b269c1af1649a1008bc6a70a9c3071e38d5ab3158c56810837261ea857a35f8f2269f9b7a64f97af7ebdfa362c45511ac8903e1ba48d123086543852d12375ca48d1c21443306ec5b224688d0ab7ad9a4385c36cd2462e14e0c53912bc58e5a353860a49d9a7244c9b263c3d16362cc5b64691170857a344b224ecd9a2645e993f6a8456315e8d32dc987aa1489a6c49b062ed02342059e1e7860ed9b166cd8a55ebd6c24712470860e7dd1e255aed7bf5ae964206c2b873a141948b1e1c6bb3e79992262049b34d4291a0ca9d7767cd9ab16afb9b5ee2ca45617c3948d14a45893e7af57bf8c6aa43e1c648d54b0869237923f0e32469118570a1c946a70c15983762c7873cecf9b117fbc5f719c2f8f1f766cd132549957f707dc4b0be3cecd9f344989322668d0b166bd6bf7a4a9aa48c9230884e0d70a12bc58e7a347860ed42bb3ee8f1b34489b522f4c9dbf5ab6122a90d863c5f709151b08d1e4e8fb848aa584cef848fab877c24552c2e8d1bdf1c2457099261e81125102863ef0f3c3a623454cb63a39edcf93b2acda9322c189bf7a1a30742c800000000000712063702198312e0c9866489ae1468daf16bcfae3c3c70d0d4a8b2bf19f0eac18f5f8d3400000000381008031d4e247118442706e85095e2d78d1c9c30f7478db83069b9f3249b930ed48b50ad4e976811a106858a94)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(0,32775,27,0x15ebd7bf76e536b7528d0a49c917468c19a54e236b2a80f86ea51a15e18195023132448444894284b16625d4a342d40844844a16254691640f84000000014110440318317d5cda4561ba98d21f0ab062c53912208d3d31550330f1a62aa18440362448251a1669551c4c29428432f0c0c254a9d389a5cdaa86178606270a0d89922413046c4833e1cf8d1c3d469d37766f4affa99b6308e9dff9d3cde119ff554cde11c21b063d21e0c7021e1e38ac51856245836468910b979b5e4c3833a2468c58b14ee588995cda01e1ff2baa4308b0dfe994a86108f873a1420603644881a7737ff3975bc23227fe732b78464508345d912e8d183d112260c12c5a897930e0d502122112858931a25903e10000000030221100c60c5f36b689386daa3447c2ac18b12e8508254f4c9640cc3c6992c861100d91220987069a5587130a60c10d3c30322244c1823c1879e8d38d4291b941853b9622636b680787fc6da50c22c2ffa633218423d1ae4488180db0664689103ce4c3d38e48993b7e958a112ed8a653481f0ba14a44887c3868c6a148997460d3624d831ea342c44bd62a98e207c2a8539122073d1a31b066c78d127260cb522d429d6841a046870a072c56bd7ab56ab1b951b260c11812316ac5a893130e0d338b222614c182498d6447170db24688b8432b06a870b50256041828412fb2591430b22469b534e0c33c18c09383461e8d3841c992215f9e3b56add62d081cb976c53b962d574c85078560e14213864810603604880d3d4ac60fa489185f712448c3848fa48e118284360cd02126841f1e38ec5b912ecd393064885a2c6c53b9622e4b22387864691203c37572221e1141960e5a246eb94888784288681063b160d81234c0c1023469d5b97ad9a4305c33487102e1b66907170d7348287841aa1629c89103968d18d833408149107669c987244cd162d08117a64e3f3c74a072d668d36b669a3adb5490f0a51a1d58b06242b028e8d122062b566562b57b16624c4a342cae2a90985285092a35521c6c36c91a43610aac1a91a2d40a581060910f87070c7181820e8d123d72e5cbb4bac18491c24a9c4952a954d183c37532aa6e10e2d40911385068d74f20c1e10c943859565440f0e974aa87843450e9428406c09107c3868c7468c1e7966c5a502844aa1f70a2708a9df3ee2a4e1b647dc270850cb022c1aa0508bc39d8b3424652c1f712470e0faa9238707d6491c3848fa48e10dee0fa48e11a174c1f491c2106126d6a9bedac5078558b0629c080d502302441b4e94ec5b81031d0abc3833a24e081a30f8f1c2d5eedc8932e4ac2889b858107468c0e0c7ab5eb97ab3a2468c0e0d1ac4ac2888f8581030f8d0eba591e1b0dd2c860d86590d206c32c8a22361ba59071b0d72c8307841b0244148b1221d18353852e1c18f0c8a106d26583e9223e1b165f712448c3848fa48e118ec5ba14244067478d503049a106810e07bb6295ca68f095f443c21c1bb16e850c7478d502461a101ad02343859a8528469d346cb17d5483c2d6b270c14f5cb96315521c3c38c8aa41e10d23c9181e19194880f0db5c8907844ae143928d4e18288681061e68718182842e7bbbea8784e5cdf07d20f0b02061a1c2971ad4eb7c550f0904a102987c71b143c583832549958b169e7afb89158560e583460a10f8f342870b126241c8972608bb16ecd19a34e9d6b972f448a983869326a58e143c36d532c7610f54f20a1e14c1c30b502844d12166595103c3a5b32c1e10b183a60c1070c6468c16b1722d6bd62cd75484878558b50284881c183b50ad020c34c0c342c50192215ae5c9326f448a98386581072814ecd0b11644b50a606166a508bd1afcf3d38f4c9d2a7eeddbb56ad16f4e35e5ce851a9123feb65d2c2284f1b58ba58443a347960c1c493834e183b408d0b38304029490b5452e3669187fa5b348c27b8a5c348c2e8f1a15245851122ad4a97b8c9c40ac2ec5b2246a32afeea502b08b0ed833624e8d1e2c402debd1800000000380810031d689a5078418000000007010200634e0c2876c49a10762db062c69e1e28b070a581160818e44b9304469c337af37bd5aa26081a8b1ad1647fceaba3844f1ad8ba38442706353854c1033024408d190e44d810d02107244cbc30f06141c1ce1abd728b1ff9c9d470b024408b93260d51636af5ab0ed50b10287360c4bfc9c450c31624591fe572286114b44ac10987070c37fd72450c217fd32450c210632246a4c8777a27fceada3842f3a58da38422b063858a1b644b810f063024e0d182046830ab7ad4499c40e130844bfdb3202e10eb042c083050e6c19c897a342b2344883930e4899397a9342072f5c5ce8518b147fd72751c244850a68ffca6403c21c1bb16e44907244cd1f39d5d470917264c455836307481420c1d418b93245a107860e1a6c19b12285af9e3b76ed9b345dd395797360c5a244ffad9b4b0860bd6963696108d8b1e5830712560d58a16e043834d0a1012622245b2b8b9a261fe55cd1309ed2570d130b63c584868a1c244bd613599553fba5406c2e891016e85090e69e183d7a86993880d8484a0000000000e20040c73a268c1e1060000000001c400818d583122dd0a7040c362469b876c78b2c10b070658106350ad4a111a72e5ca94bfeb1792c24883a3460f5ea0c1e5ead238c5c409c2b06bb162432c0839d0ab02061220e0c1aa0c3fc5c490c3fe2aa48618d1a47f8da921844ae14b040e0fb632248610dffb8a48611a17fd31490c21063a34488506449c107068c1e3972e50a68e548bbfe34a01e11a3072b14e042b122c1b60c41b127468c1ea0c223c8da62e202e1583470c0b502360cc8d122142f4499c48e13084892400000000039000831ce91c287841800000000072001063560c50b58342ac0831c8970207360c49c107068c5060e0c106c49f1a3c71b872d7aedc5ae4498b14bfdb1792c248850a68ffc65403c21c1bb16e85107448d52f3ad9e4b0927468c46583a287481820c1a7a932bcba454e2471184406911400000000381008031d691c4878418000000007020100634e0c30758344ac103073b16e853a3ce0c1a24d08340872e5eb976343460dd8b7429c8958207370ed830d18d023624d081a30d8f343859a85297284d5b522360c596041835c896a1491c72618906a50899bd7ab50b35af44d1c40e130848aa7fb6a409c22c3ac10b020c742870612f4690746091a7a64e51b97a9a39322f7f9548078470c1aac53810ac48b06c891a3115e8da810e10b8e4c3d3865b872cd42df3cd4a352274ad4ab52b3ca956b240c1420c60609102272ede7668cd1634ab59bae2e89a36171a44d270d6e2269384538d22691878adc44dc228427061dc5d1185c29c3858b2348923619112891b08a58396080eb428c1aec5890cd021a60498182046932ab6af38ba470b85c65238ac35b891c56112e3291c461e2b7123b089109c187717486170a70e1a348ca450b86448a245c22560d58203ae0c3073b16282b408c08b0304093b3464e14b956add62f2cad1232d44711286170fd3b888b84706d1c591130e93b88958530e0c1286d1285c31a444a185c21960e16b44ac083053810c0938346080db50dd8ba60db0624ecd393064885394ad5d8b712c6b50d183762c52d12b040e1a302b408c089930d0e10bb458b42044e3b3269b126c18a370e5ae56ad7993cb4b850cb311c489185c3ecee243611a174715484c3a4ee244e14a34284a1b4891b0c59122461708558345ae14b020c12e043022e0c98203acc3762e9836a148bb32e8c1a2418e51b37a35c8a9acc3460dd8b5c284ac103868c0cd02302468c343842f5264d081238ecd196a45a8528dc3b72c55f9e7e74f97af5ead5ab42a546c983047878e18ca375b430e51b6b2187fca36d0c278e49a925c08389420db224c52344218b660d99272648853b76addbf56ecc5119a5103e1660dd8b14a44887c386bc18d833408159926241d9a7260f1c2266ad1b179eccffcca67708e1b706360cd021e30d0e5234c89100b62c584f163691207c31a26903e1cab8d11f089149870d0d946b223e1d72923470860a21a047831e1e386b9c23751c2f0e18b0d0e5234c0c10862d98366488d5bd62c5aff2c50230f99632218460a10d833408c89103d424288ca207170c671038b8470a10d833408f06330649a107a35e1e38ec5b912ecd393015c913274a072d7ebd6acd6a54ba946d13240e2508159917468906bb629758e0f2584918a241d9a6244cd9b1126cc5b19a40e361660d48b74284887c386866a159923446858c635521f0cd991a47103e1c6b8d21f08adb19234b0861c2528d0aec5b3062093b34c48996841e186811e0c38503ddb942e546b7528d0a10612a241d1a30c4899a0c18912176844893254669640d845dcd9a50d86ea63346c22c54a522d40a12212870c174955344c294284660c8e9962aa185891203683122e081931418312241e18194275a14f061866459106c1893e1cf8d1cbb42ead991a3d271a407871ae9343c22818e10943858f8caa9a3e10f1a52e14b040e4a1c28c1aec5b912d83340861a106c49d9a6244cb43850b1ead5ab57b1ff51bcde13143fc636d0c241e18390c5b3061c33a3448f5cbd429106448d18b1418322440d50a8e23ef346c0f843b307685086c18212893224c99fe58a04615c2968910392870c342ffa658a18427fe658a1846322441d1a307a830644885ea11224c9319c5902e154285dad9c48b86daa3385c22d40a12213070c174996384c298304660c969962b2185912203a83224e081a31418322441e1819418322441f1a7861e0c3cf469c2d5ef58b15ac59ff2c50230f99632218463b16e85091019a04644881a7d1264cf2578d230ffe732bd844ae14206869a5787130a60c1075c18e8d183d7a85699326c671240f85983762d50a122073d1af060668109342069e187878e07b17af2e99163d471a407872aea383c22418d10983868f94cb1c3e10f164ad12b040d4c1c30c1cec5ba14c891a88d835c18d893a3478c3420d02343859a85295a84793cef2c63e11b0c587660ec896a14c1666498906a508d8a241e9c7669c986244c9d2b62c58b366ad6b576ac6bab90a1b0860ad023e1c3540c1479a166048a312a444dab55acde8b6d67122e1b6b909170860ad020e7a3540c12c08b42a519162429f9e3a4041cab76ad2b556ec7c247d117086df08df470871a15a04783198314599926041e1e28708d9bb7254814a040cb92aba18289c22a552eb06144b0f5858c2584233064ab47ad53460f083df19553708700000000c8084040c75cf20c1e106943850cd023024407281421c4a7c3940a10d89342058a4a902940818786d66aa777dc549c2a0608f777dc570ad1836b870a5a956bd1f091f486c2177c237d2c21c7066811e0c660c93420d0b14ad29f0eb42893e2cf0a1e38269478f72a5c483021eb5bbeb14361fb77dc5b0ae183b7d1f58ac29870414f8f1c0cd4a05ae1d9832ccc9312044adebd6a55197739df060ec25140c12cc1956645910104ae49ae860a2708993479c18511c3ce16308e108cc191ab1eb58e143c20f7ca658ec21c00000002a02080831d73c8287841a60e182b408c08901aa04887125e8d502443522d08152926409502065171724bd1aa0494503041566459102428716ad564bd1b644b32444b3c28f4a9c7e78e98762dd9a7664fd06152ad67878eb834e0c9c30428d27668cd9b57acd6bdfe4ba03618bfe51a04e1e32b23430881a9c2871c19a0478304bb1670d5f3cfcf9dbb7afbf3e78eddab192a69e4346170cf21c30b8689e4185c2284b810386bc1819a040adc39f7879e1d3976f3b3ee8f1d7070d18bd76d55bbfe2ba02e18dfe31a0561e31b23430881c9c3071a15a0478305383072f9d3cecfbb16ecd192052830ab7aadabd13fca7405c21a6590384c2983041c29c08783029cbe79c993a6291a211ef50a29632e0000000000002020c6ec58a7225c081c35e0c7274c986841a043945d99a440d056c19b1e28dcfb70e5a830ad76b59bb13fc67406c2165550344c2942841a25c08783031cbe75d1a3c62899211eed0a51532d0000000000004040c6ec5ba1425c081c35e0c7478d186841a043949d9aa240c866a15a9d28dcfb70edcb15660d9926644b93)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(0,536870919,27,0x13e7cfbf5e2574a542c608f8d260c5a5cb4f5e24cb0a4ca83021f1c6c48a164a552840ab833a34284d6aad56caa52aa81a461c656d5370a932608089154aa9a46110e8c3e38ecc9a5c284942a9c2a6081a244996a5f9cccd9d85499126285899940d230a91264879d4ca1b87ceb298dc241409302843e38512950b182260cf8d166649991064cf4b96eec53b179e34285bfe9b48ac2d8b1e384883922e4c19b8f29d8adcb8d9a4e14e153040cd0b1072648947448e3a30e8f1a76a4caa34205098934a6881e1089c3270a0e5cbbd5a94499feb1a05617860e7fac6da1854995060405963347130a50a108145c18f56894328d0349c241d18766550828982270a19d1e34dcab322cc9372c284b3064cbdfbd7aa4b97334a1c1e1ca668e0f090f2898e0f0980626c589733281a1e1cf298d0f091079513203e1ae89900f083724449920e8c0a969c1ad1215b1228dca9a6e4d3062c5e548b112c5697e2ea201e1f319500f09506e48bb265dd1220f8b1432b42897460d2e14b831e5871608581060d1c1e7cf8f1e3a3ad2e55aa55eb738c8307852042854818102570a3d6ad49a1f2890f089a123e68a1e1de47cd0f09528fac81a1e1ca47cd0f09470708281220c0a4c11f1e2ceccb322cc93b344c1860b0d1838f2e3cbadac8a0c2e1d64706170d121430b85408307120428dca890acc90a76683372ccc1937e78bc7952e3c3460dd932e24d2e141a5c68f0d1836e4cb965c1852d121633e2cb831e5871608581060d1d2e5d3a762c5879d72e365617c38f30287140c2021d1a2564c3932445099f3a72d9caab6cd283c2a4ca83021d1a14253850c7a74ebd59d1234aaf2c38229c9a1f2890f089b923e89a1e1ca47cd0f09028b0e2812208bb32e8c3a24693042c293850d5e354952aa50c1e114f8d1cf259060f0bc3850345089429594aac58a92aa6941e14a14ad2ca050786934a1c3c3ad32141e10ac4a916c49b06284160432b0e2830a048814f8d163c306d6ad5abb2bcd0e1097214cb23e4878468ca9f3880f0d523e4878560d18204bb32e8c3a1468aa70a98214241a2445d33e99f383c272f99f383c237e99f383c2685052911b4cfac7078667d6143c3bccfac1e12b7ccfac1e11a2be99f583c26890599f58e0f0daf267ce0f098256bc99f583c262c589b348f8a1e168542ac1aa049011e7533e1e13048558aa67ce0f0aa1423ef267c3c261d99356be99f283c2b040a7862f1a38506460898316a4cabd6a898206b16264aaa4687852851b2f15521c3c38db2241e10aa46895c297061821a0432c08b03051f1c2a4093e34f8b1e1c0e5cb553a7d89d62b4669438d8634d0286c3ac91943612215a156810a751b881587ada3286c2d021466449100cf8b1c1a7940c5060456ad5af46fb851386c558df709170d9246fb9846856854808a237ca270a81060e144c1170c6644906de68df1f0a60c5ab587c72d1824b833e2c7870a135ab52ad56c4c952fce77c55c22442e143ae0c30d0e340855385284031eab46ad89dbe533eb611d32e0c7c38f1868713866810290295ca96664999106eccbb344e5cbbd3ab4f9d228614361a2450a1b0d122050d875a24286c24483a3071408481060d4e14a3a2418d52657ab544c1035189ab891c561e357123b0880b16448a245c21560d5020645daf7123708d4e1570c0cd021960458182870812ad5a2cca54fed6f70dc24483a30715085c306a70a982140ce891a1c284cead5a8d1b57a2455834634087053030ecd19214c89228393864e141b72afcf372cdc9970e7ebd7af1e3af992e65e78e0c1afee3ca1b0ba3479a14382842d129422d18365cc98f2d7163c5c36b8a9e2e1664591024e0d186850e085a344ae14b862608b8f0e0c168658aa80784850bd1a24a99e36c101e1f31a480f0995a246885c282ae1839b063d7a3cccaa58e0f088f329160f08c0b32654a9a407872aea543c2272aa7903c2146885c3033a1439d997478d3408d0e186840a3324cc8832a589debcbef4e9cf1d186c505068d161a306dc9956c5032c08b428c3834d16868c1dead2ef5691fd4e3446110a688000000000007120635a15a042a35c107020c1438b8609766570a0c6ad47bd6a27f338b0984225a2000000000001c8418d6897020c8d6841a042860e2e18157061545d99a440d372a599926645983263af9e2f5ebd3a6eec4bb179e2c183bfe9b48ac2b871e382843912e4c19b8f25d89dcb8daa8e14e153040cb0708726448c7428e3a30e8f1a76c4cb23442f44c266d21f0d89785b54c3e112b06885c29d18343073438d833408d42b63cc08142446f4e6d79a1c28e890a35126955103c2122529542c7879840787ca65203c235c89324443a14e8c1a6841b1268706340850f44897a9ccd2c60786a99a583c223cc26583c2608d8b1332a901e1c2a9880f091b6baa60f0893221d1824d082e1469a1c5e3571e18523041c9c3270a0ca96bd7af50a162746e34891862c6e22691872ae3711c2246a70a2834592344f1708558346086811a15225253810e851838eccd220c891a2d5eb46fe58cf1f0c51a9428428d6b33244664c99fcb1bc361fe58c81b0ba1469a1010f0c1c1bfdd2463611931a1c8a3520c08513850c5652ab933f9a378ac210a7f1b8b158624ca1feb1944612294aad12342b420d021439ff519e561ffa8db2b0ffd5319584c8d5024c7f74679587fba378ac2b0e0d502541819419916c51910b460908153a54bff2b633f0ad1a25f1c746040c6449d0a355627fbdd1ab846154e153046c51b120c58f56bd5a24599214551b8a918599164404887460e15289c2a6084970a341a2449932370e205c3346e2c2e19a371b170c6e3240b86b9a3705c224cb3224857d346e0b84d499a36c9170897065c1a30d08086854e140b182260c5a5d6955abc499fdb1a44616841e18381658d51c4c2942846644a9410e8d129531f1c8c1043e34584ae14b831ead2e245ded9a31f09529342895c2a3042cb832e3c3178d1d55ad68942f79bccb2b8475c3c61a1c18d0834085999228559914e19385064ef5e9d4e75e89fcce2c2610915880000000070102006332b44ac1035a106810a3a30706116e55d121469b932d7ab4bad7a27f3387098424552000000001c0804018ccb522d0815582160418e8c1c2825d0a246a2b72b18216accc9372c4d78d1c9c3270b7cf27065c3c3460e55e557ad58644094e93423f2e2c50d879b1c58ac2102b306462d1911286170910ad0ab408528f5bb8a9584ab322d8a1270406a8121940c3071d99105853b344e1a307254dab51e3d7bd5ad909185c29021438552ef6aa48b84ab628c88260858305660c9592262c475c1a58338a0c0a1025d9976689d68f252c9b50d183764d61c30ecd192ab852c08226890a5970618bc68e9d32b4caf79d9a26d0a9c289c2a62c10353a77ab57ad228918361952f0b64486c22443a30718104810a154e15d0a0c6a52a937a25ae2c915878b5c58ac2402c591244a17085685581029177b9c54ac2553856c5032c087141832a0488153a2d4952feded715c22443a30719106c50aa70a982067428d162446b4e9326d5e8915a1528b021c24a0c3b346444b1228b270c9c28395795497665409105853b344c62f1abc7077e79f973e3e7cfaf1efd78f1ebda99532aa9348c2414891061f1c2ad8a054c119925629d9a0c58f03271e3b7a94ea5e78e0c1aff65d21b0ba3478e1220d48b52856e3ca7535717385c3ab8b9a2e1562550814e0d106a548986c48e3628d8f166e94aa62c103055b22aa4d203c22158a0aac4838f1ef5aa51ae80c2e1ff18d01b095ff69231b094a9fd91ae8613894aa428108185c28f5a914328d0345c241b146e54c2a10ac48a4c11b1e2ceccb322cc93b34182b3064cbdfbd7ac478f530b1c1e1caa58e0f090f2a90e0f09406b4485a9523d4aa0687873caa343c245589079552205e1aa79100f0836a456890a548362819d1230eccbb26a851a2c5e3c68f22a528fe36c201e1f31a500f09906d48906c49b932a61f1a6c50b965c296890ab831e5871608581060d1d7e7ce9cb6657995e1a3064ce36285929510942055625d1a141abd7889e72b140da1c28d69caa52aa81a461a656d5370b13260808914caa9a46110e8c3e38ecc9a562958906d89116c5034508942952d0d18326306d7af12254b54fce666d6c2c4c913162c4ccaa811858915224c88a7e7532a661f3aaa65708856241b022609104a3570a0a3293420d89147c70ac608f8d260c5a1a3064c71e9f3a72d9cac5094e15b160c7af4ebd3aa50ca37103709056255087460e372ad8a270a982362428d062d1a77f2c6f0f85d1a1494284a952a7f2c6f0d87f963406c2e893a146882c10f0c1c2bfed246361295161c8a55214089c2869d4a9c4a9feb1a05615821e18381658cd1c4c2942846e548906c515896c49d1a14d83163c306debd22458aa370e270c6e34813862c6e2a813873aa3709c244aa70a483459235c9170856854a10581160d123293820e891838eccca10a851a8912a549a370e170c6e2c80b8668dc6c5c31b8ca02e1ce68dc1709132ac49215f4d1b82e1352668db245c225c197068c10582160d38302d389175be68c7c2346550a45b1228dcac60898316a4cae54fe68de4b08419fc6e247618922d8d7485c3fdb1a48616a44a8958342ac10b020c39ff51ae961ffa8db4b0ffd631a584c956044c7fb46ba587fda3792c2d0e15604581829215895c31508b460510255a95876665087c71d182051d125428d4d89fed7c66e128353854c1170c5c28344a8dcabe38b850c8c11b146c49f1a4c18b1e1d356ce8922f797cc71b84b5c3c6161c28b042c083958a18355894e19385070d183265c3c7af1e3d79d3e9ce954c840c1e1e699060f09810d4a2408308b62434f5ab5224df23ec078561c1a32a7ce203c3548f8a1e1583460830982362849f1e1c542862cac52b120e9d3655abd8ad62746aa438d86348b206c36c91a4361121560d58106751b891187aba3486c2b020c56245080cf871c2a79814606084e9d3af588df712470cd8df711170e9246fb984a855834808e688df2b0a81060e36289820c5624506be68df1f0a60c3a7587c72d1814d833e1c78b12233a74a9d36c5f4bc68d86953f39be93709120d8916b850c2c38b020d4e146080c7a6c99b62b5f54cf9d84b54b851f163c6161c4e196040a2064f1a3958a56241878f1ef4eb53e748c1850d868918286c3448814361e6890a1b09120d8a1c4811408183558930d890a2d4995eb5615081546472e2470d879d1c48ec2104c891630b864489185c22560d4810649eaf7123708d562570c14e041560458143070812b56a4cca54fee6f70dc24483628706ab12a842e189821814d89161c182ceb56a8d1ad7a4495834638107033028dcb15214c892303958a56241d2bcca8d6a898206606181422dca909e347126e583bf3c5dd997669d933f5ebc7a72a75abd16d912185c2e08055811b1438ecc985e346082418b3f3cecd1fbd7a7539d7a47f538d1184449620000000001c400818caad0ab020d7041c0830d8a1c1845d996c48316357cf3f3e5e55eaf1ed578f19e40c2e1fe98c81b08dfee9231b08c99fe919e46138946a418102956c50c362418b5f2e79d9f766443b344e4289b7af5aaffd4da44612f1ea8dc205c298236281999726e08122ce0c9c8eb835f2e7829894684478f7a356485021ab57a425920000000001c800418da917040c9530b043628b021c2525d999420d16b4cc93b344c2975c1971e18bcfaf1a3abd3a75ef4e9512d8de48cc3fdb1a44617860e7f6c6d91858996060805963547130a50a11b141031b063d3a6c9aa3551230b220e8c086c5130418ecca70a19d1e34548922d39386be78baf3ebc6c326bc707560d58a562478b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(0,195,22,0x14e9d3476a55777498903255f1f1c7abb66392c88616120ecc947c78fb6a192c80616120e8c3e38f8f9eb172e5db12c8406161522440d18ecf9e3382c8861617479c9930d42b408d4eb438d08142a6a936af55f9d3eef76d6403c3d6edac1e130f8e3f3a7d8992a7ac5aaf62e5dba990d0f0c40ab023f1ea870d18e44883e79c9d32d0e3030d0a9420dac58aeecfb42a70cccb171c9d3231a1c685482a10e8c145439d1e3428152b549b57bf37995b582c235a857870e95ab3674adefa560b08818f870d2afcebe387cf302840c02bf3efd79d228532ac8118568558108087461a9478706153a35f0e3cecf9ab4e4c3b346558f562558a160c89ba1418d2a8e0e1a32608b0a34eab93a6dc1a3262d58b577f6d7450c275f1f3c70dd9b773e696450c271f1e3e76e5cfdd5d1430be3e78eb8bac8a187e716450c27da5d6450c2daeb22861717591430babac8a18400000000000c00031ad0ab022b06a812b1ea870d18ac4aa102c53f3e75f1e386cd5ab96ad52bb567dcdae81f847c8a635d00b0ab0631508563c58572246827c3853e3e78e393a6e9dbb9c34b201e138f8f1f7572452d2e8118443912f8f9d7c70f489b3fb890303c2f4e1f3b4c4ca01e189a5900f0dd4c480784f1de298900f09c1aac7aa1c315895421502142c1dce1c5d6430bb3ef8f1c7274d9a336e95abbcb6ba21613afcf9e77764d0dac893844b810f8f1c7e74fc9993ba8d1342c2f0e9e39446c22161a235910b0bc3cf0e9c18a872b1e355895421583162811bbb52e4c7c38f5bb74e75ed2c89d84750eac899868896443c2a810d562550e140df8f16f8f1fe5d5d6470bf3ee8f1b1811c083ae0e1ab56ed5bb976fba9a0ac34d1196161beea68330d344a6898400000c0000000003185080c12f1eb870d18e44b8102c51f3ce4eb838e4db83464c11216e9dbbf72dc8bb7e522a915285080c10f7c3868c7225c0816e85312061f1c3cd4e99226a952b56af3bbca870b7064e1814c29bbb337f95b402c235a85563de1c3aac4ab142ee5d952b1be9402c2ac78e178d0da01e1562c53912e040d18e4eb83864198baeeec4b0b043c30322846a1468b38d4eb13244f022172e50b97a9c96d64090f089937cab20761563c6ab122da85063863810e85106a45c993076fce5f296081a31e7ce36b1d85c193177e71a58fc2e0c19583460ea0c3471b590c2c4c9120e8c0abb6645094895830445c10583863810615891aeccab142c7d060e0c106a45e993a72e5060d48903ae8c3e3878d1b6e7cadaa56af5db5724dea52efa24343c3102ac080c12e1e3868c7225c08762c5302265f9d3ed0e18206e9d3b76efbabeac78a7260e9916c693ab133e91a443c231a045439e9d38a842a162ae5d97852d22161172f0ba8443c23d50e542c53912e040d18e4eb83860119b8eae45b2b44bd3236205681060a3ad0e303040f832376f2e9f2d6891a32e7eeb6b9d85c9930f7f75a5cfc2e4c195a3460fa2c7575a5d1c2c0c1022ecc8bb9624d8868c1aa04e48905a3c6b9126550818e8c2a162871da2c6edfa521a5d1202c22245d22e89f8550e18a840a681010f1ae44bb16e4eb830648b42072ed162d081138eccbf3a7cd9abd7ee5d912654b948800000000000000331ad0ab0203043c70d18e44b810ec5ba14d48b42064c1b34dcfb53ad0e156c78a176d56ad5a952c64eac80985ead1a31f1f356ed5b99337be9584c2a04881bbdceac2e15a3463f1ef870b147decbe637561308b660d68f5a2568c1afcf9b7b7d68f1af8fba3668c046264850b56ac4fb9b5903f08f756408170d31ac811846ab1eac48b660df0e783040a36c4c907861f1a7c7ce053a46fdbb5428906244c3d3864edcbb428906244c98b1418312240cd0714b78d8582c2cc182b224411df16d6430ef8b0b21877c56408c3e6f8ac86119cef8ac86112205f5be2b21845312241c993076fcab57655095bd2b101610445c10522440d7831d99302d7ef738b1f87adee58fc2606ce18ac58a1f3d7da786158a163de8d7830ebe1c70ddfbebe5ad123665c994266f4ac40984211704148910f4c981bbdcd2c7e1f37b963f0985a3460bb8e8c4e182879d9f7286f92c81f8483b3275d181eec5ba146df0e7c70d573e54f50a3559d5972e4dbb4fcf1f706842d1a3c552bf22e0c7021d0a3d6cf9a460858506e44b936f0e1d3262c58b166ffdbb4b2384f9dbb7e12204bc00000000302814031ad0aa812d123550e14cc18f762cebb3e6eac40af0e8c681043e3c70d5ab16ad589b3eea4f288c34c6790161660c10f7c386bc18e4488762c53b3e79c9d386ec5cbaf8f9ebeebbdda588c32f7b9a58fc23d50e7a3462a1628fdf96a3bba9688c2305af974c47901e106a810d9c3150b143df0e7c7cf39127445ffbbdda5b09f7c78e3b3668cd2b56e1a3062c522c236110b0e11ac88585e1e7874e431629983360aedfdf0696470ef830b23864cb97844b221e106a810f54386a818a0488ef7c164708b147eddf7b330a5d448c2a44881b7060f7c385ba14f8f9e3b777c1f591c27de1e7874e5de70756470bc3875d9f7478d9abf56ea56810e5ab54a5cc97303014280000000003184062168c1f0d1831609f0e14f0e1eef7c1f5b0be3ce0e1a1a15c893ee4eb93664c11ab552cc99669910205c266cc8eac70b86f916385c27e474e205c3e7523a2e114f8f9e36e0d38326168f1cb44881b106053b76c5884eadd97aa468916f8f9e666c1ccb379d9f7478da8123150e542c5520420d1d626581822d02343842fdfbb42edfa52a56f8d24058560c1c237c6e78fc2b870a043c6b912ec5ba3461891326cf50b77e63e1d7061e357a638994bcde5602c2a85021c206dc187af5f99337956388c2b44881bbc8eac7e15a3460f1cec5ba14e8f1a377e63d1b7061e726ccb50a61a913ad02573ed0e342054a5ab56ed5bbb52a5599331be9404c2b478e1b8d0ea02e15a3460508e44b810c48903b426dfa50d183043df0e1af063912e04117041e1d3864c0b147afdfb952dbdb8b460d16e0c90316e871934b21848383065d509df34b227611cf06381045c107064c4c91426245a142117041c193036e8da58fc2f0c2d1a315895421583540950e142ce0f3b76a54950984a7020c33220c5dc6162ca812218992231d1814129027c3881d7c70f1aa155855bcf6a4bfe37501308b5a3d68908b460d3d6af49a1b590270898dd590170df1ac81d8558f1aac48b1cf06381029e1e39091027429d8b7479c1c34159837264c1d20cc89bb57ad5db526f5fa55400000000000390931856811983043c70d7831c897021d8b14cc8b42065e1d3070ddfbf79d5b96e44997b22148eb4a1984000000009c0000031a40a101e553ad058413922e080c7021c8932bc68b3172dcc973000000000036000631ad0a101aa04e48b820b448d5420c985c3150b143a83a8b656897a646d50ad023c18288b420f0c1c1e76ed18562f2a1c21d18154813306ec5b43840ebb32cc89b34d8f146e7db952e4ead5af558d47a70cdbb16ac44dac88b85c591205c29560418ac48b840df8f10f468a7c78e1bb56a9c20628f3d38e4d99640991a60608053e748d0a34e9b5472ae5c95516041c30f38382110a057d58f767c58506e44b93ae8d1b3262c58b166dbd3e76ffdbb8b2384fdf868c1a80000000030221100c6b022b06b070c56245b50a3de8d7a7ce9ba7081ba362990210f8f1c3562c5ab6f8f9ebf69e4ddee7163f08f583960d18ec58a3f7e528954c6790161560c12c1a305dce367918670c562c50f7c39f1f3ce449b10f4e9ca68ee5cb0a2988b203c34c47901e11ef873d1a3148910f4f9e3b138d2c1e17c79e9d382e10a070d183762dd0a36c811a336dc54b9ce0c222613b764e12b088985a85167560d502540a181045fdf06d6470ef830b23870716448c3365611ac88585583043d60e5834673be0b238448817d6f82c8e1147dddfeb06d13f0cac296d1230a912206bc183df0e176853e3e7b9c1b591c2f4fbc3c74e1bb76e9e112c887841b2042dd0a3ee8f3a366afd3b68d9023572e54953654d3011220000000000c61410f583444244085047c3861ef77c1f5b0be3c73bdf07d6c2e8f3838685837224fb93ae4d9930469d3472a559a624080f099b3136b1c1e1be258e0f09f89b3880f0f9d44d878463e3e78eb838e0c98563c72b12205c2140cddbb162d4a7c38f43b335a85563de8d7a7ceab122e1031550208386d89960608b204c8d102b5e9daa061810237ae5db976ab92264c4f16bc78d18bad5162458107264c0cb9d60db07616041c993162c58868c1aa04c08905024419ea875b630a810e4c98b1d5f436c615020c3d323465892a842b1261d999e3458a7e3ce8ea2c6d58ab2388902e188302b408e4488762c5393a6681822d081c37458d3c226910f0c2140d902766ccd03045910347e8d3a762e236409d8b767ce9abd72f239536205583442214087391231d8b3ee4eba346019b3371a9da0608b408d08343855b1e296ed5bb56ee54b97a9c206a812e1e39e8d18e44b810c08903b46a559b852e222611b370ba8445c23d60e583460508e44b81045c107a74e19302c51fbd7aed5b4f2eac1a305393044cdaa3ce6dae8e122e4c9877427fedae81f847bd1ae44907245c9833364757c4b9d84c0d93622a50ab02392240cbc30b068c5625508560d502563c58a3a38e5cab565c3632dc8932c880215758d9b0a4409606080d7664585a60df8f2271f9d3e6e8d46352fbcab2be89c445c22960e58202ac1a30fdbbf229697448c2222717444c3744ba27e1543862a10287bd1ae448b7a7cec3460dd8b7429d9f7274d846409c1832708b2206addebd7ed3b94e0419bb3654d0000000000e40024c615604560c13922e082c103158932bc68b30f1dc989c6d22b0c4000000001b000000c6174b1c6c4c21110304e48b82035c897020c985c3158b143e8bb8961608786065408d42bd1a2c83522f4c9d1c70ddfa342dd3912afd4000000000000d818c6d42841e39e8d18e44b8100c5ba14e0e1832d489db9421d8b37548d1221d99174c1b53a44e3a30e851b640991034dcf956c79b142f2a54ab561d99376afdca96e66f8d24098423122a44992a7578d5c307b62ef8fbe38d8a1ea37ef2ede358e230ab12bc68f5831a143877ade3615c353ade3604c2b06043af8e362879d9f2accbb322eccb3066cc0e102edcbb72ead5b0f4e3930b469d2956d363c51c9d72608d72a3db973e24cd5a17bade2595c3d6f136b617264e9cae7ed1e30568d5b162f4b8a942b4083c73d1af06391220e393075d9f3379a1cae7cab63c519976644dd8a152adab14c7116461a6388f2308f5439e8d783148910f4f9e3a719976254899b7477c23891c246b956e5cfd5a95664d989000000000000000c3185083c73d1af063912e04373ed8f1d385f7c63893c2dcb95aae4eb32ec4a913262d5fdf08e24f09f6c5e81130d8f14b17d58f665dd9fb478c3b32cc89b170818a64099106468992)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(0,2115,16,0x53a74e8b0aae4e98a4dead29b7bfda95d0c279e9c1ae44824e3cea70a1dd9f7060d5ab9722c5bd229922403c2a810a5a256081c9c7871b1028c767ce9abb72ac40a30fb93ae0d186811b1e6870b1432c293b6e7cb56b88f26d6403c209a856e1db9f3a59d1e7070d52b88ee5dc696d00f0b912e040d1809b876e7cf393ae0e167068c98a54acdcb9776c64402c2e850d18ecf9e3376e45bd548706161542873f1e346370e7dd1e7064c3408d42b53ad0e0234d0b142a0cd97ad56bb6a6fcd9e3e74b52ad51bd2a8927a51a9c785bab06bc3a302027c383be3ee0c1c3c6ad58b4edf1f3c70dd9b773e696450c271f1e3e76e5cfdd6d1430be3e78eb8dac8a187e716450c27dc6d6450c2eb6b228616d7591430b6d2c8a185b59140ac3936b2286104b448a582160e5a3c3ac08b428d18fcf9d7c78e1b356ae5abb56448a646d02b0ac1c29604192443912146be3e78e393a6e9dcb972a4ffee7503f08f914ae8081e1ba9950130875a3c52c10b428d722423e1c31f1f3c75d70e34b218645fb9a5903f0ae1c3de8d18e44bd3e7455810f8f1c0771e5dab7d68f0a3463b3ef8f1c7274d9a336ddddbb56d5271b5912b0b8dac89d84750dac8958560e180853810fc7b70e146be3c71f9d3e6eed4b931f0e3d6f975b591c26e9a3c9d5910f0e4b22207856851a081bf1edc3bf367edba36f8f9e1811c083ae0e1ab56ee5dab5252aba9a0a0b0d344e507841825a2452c10b072d1e943840a3461f3ce4eb838e4db83464c162f5a9b6a6eec52b9763b6c2c60786991b583c2216894a102cadaca8f852850efc7be1c3460230f8e3f3a7ee57b961d6d6407c2eb6b207e11f2b6b203e15a3c6be1ce850818d42877c7cebe38e8c1a0678d96a55a95cb375159cdc6d00b0e6da04858560818241be1ce850d36f8f9cbb76e544529a2061619491030b08906b043a14b073f1edc3841835d1b3ee0e180478d5bbaeeee8e36b2185f1e7060e1a1a6db9f2cd42b53a5d8992b5ebd3af4eed8b916f916447c2b478d881463e3c68edaab7220c0a79d9a7274cb4080c39b3ed0e16a54acdb756263408a873c187150814fcf1f3b77575b5d1c2fcf9dbb76ccefaf7113b08e8b234892161be89112708a58396080eb428c12fc78d7c78fc56f7af6d744ec2bc78e0e36a857831f9f7878eb40870dd3b976e5d8bb34b86161ef6b970f08a582026daceb87842f7b5ed0586fba450cc3ded7dd2e108a840a4e143bf1ef870d187cf459a9c787bcde479b6b4af84649109c7873cf4f8d7226a853b2262a1c2afba8bef7c48d611b102aa1c28fbc3cf0e8c6812c08380eedd917960e787864910e448d38ecfb93a6cc82356ae5c8b16f5fbe475b470b9326c72d1edcf871b102b40830e9a6c79a1c2c5e953ad5ee5daf7cb2183e19643481f0d2aa59070b08212e85087c3978f0ed02350a3461f3cd4eb4386cd3132d0b352e558182845855ab56a3db9527dbfdd6d01309b7c6872d1e943843cb460d6e7cb56b56af3adac80b85b59038ac2dac81c16104b44ad1e3470a7021e0c660db8736dcf967879c1a3952d54b5329790284c38d2814261cb1a50130825a3c70dc68750170ad1a31c8914e04046e1db9f3ce4db83459c1c3214e97acdaeef8acaa184fdbc5d6d6430e2dacaa18664cc696d6430ad122072d1e943a508146f98b6b218461bdf1593430bf367cee98acaa185e1d39962b26861746dc1c3478b56b74b18db402c2099833766a24b38d081226112e853810302350a75c1c746cd370edcf9e6e58bd13254c55ab5eb57674acca7021f0e7428c5b326918206fcdbf1e1de1c3c7e64cb366648eb6b1d86fa6458ec27fca6475bc2f8f9e5a3c71b7068c4932b44881b1063408d0e160a76cd9b362d3c3c72f3db1fecea0461742968510b460d3d7a2c8ea048b842c5be340e1f0ad1e1d6851ad020e7831e1e38684b306fcf9b3b6ad5aa5b631a0161660c10a767cf1bbbdf18b2861397bbdb1750c3ded8a8861ef6c5013084ef6d71430851be77b62861187bbe31690c2f0f1c3b6cfbb3668cd2b36adbf3e79e1c3a8aedef3ada30b09e3b76addbd24670a1616811508583073f1e3429f7879e1d382a187660cd82bb7aca99933bbce244c23968f6e1c22d0ab460d12ecd9f7b66679b3a4898422d0a246dc18e8dbf3e79c083ae0e1abd4aedabb5664cc6f8d30b0f7b637cf841841de77b6346118fc7b70e1468a766cfda7d33cdb1a5ec2e44ae1e3475c1829c9b7e7ce827020f3838e0d193176f5e8a975ca4385c2b478d88302b4094810e6e1cd1d6e7db1e6870b17ad62cd9af62ccc998d52a04611c37191d409c2b468c12e85080ed42bb3e6ce9aa576cddb3326637d47058472814223df2c8a8f843ad0a304bf1e34d9f996ebf98caf37843b50a6de9f1b7061d0566638117061d746cd183d75b9f6a74bb408d0e5132d0b15295aab6ab52c64eac80985ead1a31f1f356ded74a1c69bb5326478962840f0870201000000000063040d409109438d9fe6f73ab610eb468c7e3df0e14fcd9f7b5d2871ae8dbe3e68c04b55e146dac8158636d640ac2f873c182054304cc18736f8fbe34f0c1c0a78e96a95aa5ab292ceaea04898568d12f87057831f1f3a6addd4929546694205863289102c22410a7021f0e7e3d2870a35e0c3ef0eb8346021e3976dc2b393ad2c861b17140c107afb4b207938568d1ef8f1c13732a1d58ac37d70f1c31c087479c1c302a9026e1cd1d6e7cb3306ccd97ad5ebdab156ecc9d7d321a461a50d18304245084a11f0e783178f1a15e1d386ecd8b33274ceef9471308414b428df3b75a270a814b468c1221f0e7e3cebe38ecd9a0e7cf5db162e4c7c38f45b3172a64747c2b4787767cdad123620518d02520420d1d6870b5ab3662bd8ad021c6e7c3c7bfb6b1ba3e17870f372cdcf875a3d68c1a25983aa14e9a666cbb030518996254893ab46ad5a8de9d49b3d60e18e4484369c1a71e1de9f7a35c183972d5abd136ba02e189c6d03b0c4da050b856045820639129c787840c70a7a34dbd3e72f5ca90d1836e1c20c7a35c9b3ee0e186409b1e6468b053a64bd3a75eb576b526d9f7191543099786061c4a1138f4a342877e75d1a3c7d1ca956ae58c625500f0e313680785e9f3a6463e3879def136b0785f1e3ee0e38326070884283b204c8d16066ecd97772ca9bdc54da04e11ce850812d42bd1a71d1e34fcf9b3b6addcf76c594309c7a74f9eb9736c5e6d0c2f4f9e3b79e5e9b8c8e202e15811b870afc78eba3461fdb171b430ed8b6aa1876c646d0c3b698b68610817ddb16d0c23463f3e79e9d386e9a38995500f0e3134807876c62403c279e9c7a34ea71f085270adcf870771e4ae317103b0c8e31710270891eb068e196043a14ecfbd3a71d1e36c811a336dddcbd654dee367138560c1a25c081cfc7b70e71f9e7e74f9bb36ee549f25489582073f1edc3846a15e8d187dd1e3ae0e3a366af54b891a853b6fadb179bc26e9a395366e344e48784485583472214081bf1edc3bf367edb936f4f9d1811c083ce0e383464c5b777b4c5c6d0c2f4eb83070c9b6e7db1e6468b172b46bd3ab5ee5588902057a3461f6c78eb4386d91a2d7ad5eab7ad4ddaf91c3b08d7e3c50e8831a040af4e9f3672e5ea68e6deef6be20f08e189c7bd1a9c28706ecd9f3b22653840dd1b1c2aac40af0e8c6812c0838c811aac79b162e66bd3af4ecd8b97ac5f54870f8550a1039f8f7a346350ae8f1a3b72e58db19151f0bf1e222051879d9a7a74c830e6cfdcac79a9d2ed02342cd0e156060a57ab5ead7b762d44dac88f8610314fc7bd1af8f1c376a9da842819e7a71c9b32c81070a7ceb2345aa544975e5d9afc79f3c66deb9b688984dbae2e8898676ae227098473f1efcd9fd5d5d1130be3e79902356dbcd722538f0e69c9b7a7cc9d6ef36717444c3eece2e26132fcdbe1cfc7be3479e9d3e9438d0b76addbd2bbe2270ac229902766cd4a9f376ba8289c2243bf1e29f9b7c68f1f0a66f5e92a44bd327cd3c3c7560e58356081810e5cb56a1bbab7d38f0ae4e996e7c3c206c810a3671b1e6468b17ad5ebdbb162ccd71b54d1f0a50a366ca8db2470b0806c00080000000063060928450282ac1a304887c39f8f7a74e1bb336a589a9e2247103c20d90212e850808f870c7e3de8d6a14ebe38e8d9a0e7cf5bb0ede58b3a38dac4e112b068818f8f3d3a7ce1b6468b5cb366ecd7e3cfbb8efc7b70edcb3f3c7de4a640960e7429604582063a3cc8b1a1a269836a14d9c6a74bb1325581860508d6ab52ad7b5626cd9f1c45123e1660c38512fc7bd1af873c1820533367ceb132718182362cd9af6318db408c38c6da04e11221e8d78303b3066de9f3a72a5db372eb54a1468c367edca7dd62f362615830708b428dd9529254788e2440f0831ca05250e1540c1025f8f7a35f9b3e7425994e045a146de1d38628996244a9ea956ad4b36ad6d8c48098453d1af063d3e78cdb9cba238a144c2e040a1cfc7bd1af06370e7de1e7064c040a74e5b6e7e8992acc1b336cc897ab5ead7b36272ebe388e1f08a1cf063f1ef46b306f0f1c376ad631c498f8610314fc7bd1a79e9c766cc870a7ceda666eb1e2f61a1ca264ab022c0c1464099166468992)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(0,16451,16,0x53a74e8b0aae4e98a4deacfbdfecf2e8613cf4e0d3a9c2a71e1dd9f7060d5ab9722c5971206141e1002e003000000000c60a9922403c2a8108149c7871b1028c7225d9f3a6aed5b9106053ee4eb83461a046c79a1c2c50cb0a4edb9f2d26556c964090b09674781097021d0a7070d52b98bcda01e16e1cf373ee4eb83859c1a3262952b3736c5e402c2e851e767ccdd8b2e6486121858463810246bf1ee85370ee8f1f7064c3408d42b53ad0e0234d0b142b46cd99b4ad52fde6d00b0823cdc396915800000000340420231cab202078426552c805841370e59d1e18e041a7a706b50ad4a3f3e74c15b52a7dd9169f634bc80585a142c786157071c9d1a8c3827021d9f30ecd19563d58a5624583365eb53af55b3f3c74f9b2d4ab546f4aa5ba76d18b0665166ba020585385462c1ba146c2020ef8fb83070f1ab562d5d776a97eda28058412b062859d7c7cf1c3766dfcd2c8a185f1e3e76e5c7b72a7eea28098422d0a3069e7e7ceddf9b591430fcbac8a187e756450c3f5eb228611bffcb228611e1fecd6450c20c59dbc7df1e386cd5ab96aed5b54a1cb4e3c3cedae80785387072245d0142c34c91a01610eb022b1e31508560c58214e44851af8f9e38e4e9ba76ee5e38f8f1fb972e548b3538f0f3baba02e14e1c2c88974040f0d32c4809843aa04ac78a58216851a1063912f8f9e3bf70d2c8617c78e0b0773ee1c590c2f8f3b3e71c9d3668cdba577975b591c3cbceb68e13cfcf9dbb6aed5f9b5912b0fd7ac8858558316fc7b70e1468a7c78ff2dac88585df2dac885855831629e1e7e7ceb8107011bbb52ddcb74fe75644cc3f5eb222615a146bf1edc3831631f1e3fcbab222617bcbab222615a1468c7479f9f3611c083ae0e1ab76add3bb56d5ca2788a0f0d13c860b840002020000000003184043053810a44851afc7b70e0c59e3ee4eb838e4db83464c162f5a9d36d4ac3bae8c38b7c7ce5dbb723c996a05085a242cadaca8f852850f1e4616302c355322c161109422b14ac485461c5bf1e3069f775d18716fcf9d775d18716f8fbc3a70c02b95ec5c75b590230badac813844cadac811856891b52c8103e1563d5891631d0a10d42877c7cebe38e8c1a3c0cd96a55a95cb376ca26d74030b0e72b6805843ab160dd0a1235f1f3672ddda76ecdcbeaa0c0b0d544a2058420c522150a122df8f6e1c18d3ee8db8386011e356eedd8963ed1c590c2f8f1abeeed2b142d6891ef0f38346160819502370e7069b6e7cb350ad4e976264ad7a75e9d7bb62e7d22c88f8620518fc7bb16f8f1a3b6aadc883029e7669c9d32d0207067cdb4385a952b36e9db74a850b06fcf1f3b76f6af3aba384f3f3e76ed9bb0d17d7a248585508141e2e77b488587ecefad1c2283fdae7223842837e3c689762df1e3f15ba2d5b5d10b0aa162b5cdb5d1c28c5a71e0c3bc1836a857879f9f3ad021c374eddc97765dc91750c0f0800000006240020663097d12286613120012000000000c6103ad0a31488123453f1e79d48fb891a6708c99f7bc38d611bf71448d611825a04542053e3c71d497a35c89542053f3cf4e1d3edfba9a5c2c27d1875428583bb76448bedf02c089c1875a1478c74785581035c89762ce3b3ee4e9b3208d5ab916e45bfac8ea2661d6475b470df4c8ea3845ad1221c9936b47b73e1c60d6812a853a69b1e6870b17a54ebd6a75eed9b17ca6903e1a57d528e1610431d0a10252851afc78706ec59e3ed4eb4386cd3132d0b352e558182845855ab56a3db33ef54fde750130845a319833cecd0b36b44ad1edc38d6e7cb56b56a4b6b20513844c90000000031012020c762c81426109946b2016104ac78d56245bc1829c08660db876e7cd967879c1a3952d54b76b179d405c38d2f202615a3068a7021c891611b873cdcfb936e0d167070c853a5eb36b7be2b268613f8bcb2a861df15954309fc5e6d6430e2f2c9a1867c7958d2f2c861108c12b14ac4851aac7a30e0c5bf3e774c56550c2f0e9c37962b26861746cd1e2d5adbea48bac5e402c22813306f0e9c3766a24f317901308c08d429d7071d1b34dc39e6e7db962f44c953156ad7af599d29767bc624d0c265d1814691824e3d18b06fcdbc387839f9932ce34c881184cd9bd5fc91e75bc37d323cee1161cf4b9712c50a1e15404101000000000c60af92258ac28c1070629d8b7e78f9b7069c1930b47ad12206c418d0234385829db366cd8b4f0f1cbdfecf3a8613d164750245c2162cb000000000c880480c71a048e1610406442060000000018d502102968f0eb428d6811e0c7878e1ab4ac53b342c4b306fcf9d376ad3eb54b6c5e402c20853306ec5bc3a70f3b3e6eef78b4ca187bdb1650c278fdedb1793430ed8bcba1867cb978c4f20561460968c14a44094e146a71e1c1f7b62f218459e753db877a35f8f156c5bf3c7ced5e319194308598f46bc18f0f3d3e75a04b020e3b3668cd2b36ed3f3c7de1c3a8aede7c79f9f3b767c79721448a161681168c50204851afc7b70ef0f1f7874e5dbcf8f3c3875d9f1629983360aed9bd6deccf3679d130845a1568f5a306ba142cf29972e2c451220785411044000000000318208b460a5a1418d8bdeae922e10b1e2800000000288800863088c12d18ac5035a1468b7e3db877e78f89bce8f3b3e6dc083ae0e1abcfaed5b54a5ed8cef15841f7b637bd8458214e043f1edc3851afcebb367cf3838e0d193176f454bae52202e198e04185a3068568129026e1cd1d6e7db1e6870b17ad62cd9af66c62f3a81387195e408c2b460d7428409762c3b50aecf9d3669f52b2ceda3160ced9bb1e37931c2c21e3cc00000000c808000cc6a05085a302a30e0df8f1a25d8b7e74d823f6663811706350a75d1b3460f5d6e7da9d2ed02343944cb42c54a56ab55b54b0f6ba50e35f1f356edda8f266a81821589071bab263e1460c3c789858a130d94c4b098442304b462b120d2871afc78a167ded74a1c6bf3e6ded74a1c6be3ee8d9a3012d57b169d6d6408c2eb6b204e113636b204615a246c6b2040f8558f56245bc1828433061df1f36f8d3c3070f053a5aa56a96acdbb291d5d0144c3ac6ea02610eb4685783048b7c7ce9ab76eaddb36afb28284c36511881610429488583048d7e3db870a2cfbc3ae0d180878e5db76e158fb2696430be3c72fbdb8b460d56247ba3ce0e18542055204dc39a1675b9f2ccc1b3365ebd6af6ac5d4f2ec4ba57d918e16104a060a102428d7e3dd8b660de1d386ecd8b32e5cd89d509170807200020000000063081400000000006c02231d92c43898422d0a3540c4608503be37531f0a306a468b1221f8f3af8e3b366839e3f76c58b37edbd523459e757140c14f8f1f130ae3d96b478d502462a16e8f0a660dd9f36d02520420d1d6870b5ab366dcb7e3cfc57b15a0438dcf87b122fbc3cac78a5a31e9f38a440d1626a85660ce9a666cbb030518996254893ab46ad5a8de9cfbdfecf2e8613cecd0b369c1a71e1de9f7a35c183972d5a870e6c481850b8400e8003000000003184a64890170ac08206271e1c5c20629c897a35e9f3672dd3b5085037a34fb936e0e186409b1e6468b053a64bd3a75ebd66b526d9f7191543099786061c4a1138f4a342bf3ae8d1e0e7e54ab38d31204613366f57ea279d6f0df4c4f37846873d366c4b18287855040101000000003184be4896330a5081c28c7a35f9e3e75c1c7064c2b1eac488170853204c8d16066ecd9b362f7fb3cda184f1cb90e26d0243c20e1cd0000000030a01080c72a048e2610806140818000000018d604103158f0eac18b6409d0a38e8f1ab8b463d38344b50afcf9d376ee5af76c594309e38f4e9fb971f1e7a7cededb179b430ed8bcba1866cd912b18de402c20862b14a44090bb637bc8611bfed8bc8611e1f6cf1790c20c59eb53db87ba35f8f14ec5bf3c7de9d386e9db46dc39fb9736c62790c279e9f3bc631328617a74e0b84281dc956043b16e853d3a71d1e767cdb20468cdbbcf9f9f3d66f3beb679b270caeb679b0b082560d58f78306ab142cf2987ee6d921e106361c79b21848a1614450050000000000c61060000000008828002634a1168c1a1412b14ac18b7e3db877e78f89bcf0f3d3e75c08386ecdbb74e6cca223090f0b2043158a70204b50af46bf1edc38316e8f1f3ae0e3a366af3eb74ee549bb633bc6610beed8def611a1063810fc7b70e0c5bd3afcd9f3ce0e383464c5bbd0d1e99c480786538106158a160d9026e1ce1b6e7db1e6468b172b46bd3ab5e9d7ab265c2440850872242bd1afc78706ec5b63c7ceb4386d91a2d6af5eb5566ed238b8b87ddaf91cc21c6c418d02057e3c53b16f4e9f386e9ed134b87851cb4e3c39fb97ae6d134b8787bdaf89ac21c63d1afc79f3b22471b44d3385e1d1826c08382e10a077a55810ec5ba1471d9f36c811aac79b162e669d7a75ecd893314c461238785902502840c12f46bf1eec5b50ae8f1a3b72e6323ca8f8620518fc7bb1679d9a7a74c87067cddcac79a9d2ed02342cd0e156060a57ab5ead7b762d7d12c88f8610314fc7bd1af8f1c376a9da842819e7a71c9b32c81070a7ceb2345aa54b376add78b060d0afcf1f376ef66f36ba384f3f3e6eddbb30febd11c4c3aded225e1fb5be24708a0a1fece2691c2ac5037e3de8d122df1e3f0dba4cdd5d1130ac1a335cdd5d1c2946a71e143ba142e9837479f9f36c811a3b56eda9b6e6da89748a170800000006840081863057d11245610d08010800000000c6083ab0629488122c63f1e79e48fb889c6708a95f77c38d6117f71444e611425902582063e3c69e49762dc89582063f3cecd1b3edfdb1c5c4c27d2875830685b76e448bedf02a049c287560c78a787865810f46b9122cd3d3ee4d9d3210e5cb50ed43bf9c4da2561ce275b470df4c4da3846ab1221c993aac7b73e1c50b640a9833671b1e6468b17af5abdbb162ccd9b2e26d2243c201b00020000000018d284040d40a1816f95b547c29428d4f3400000000009c02831d524638584125083158a0aac1a91a2c4887e3de9d386ecd3b736c4dbea88c1f0d52c438984223043150a1025a857a3578f160cebe38e8d9a0e78fdbb162cdf777548d167ad7da44e2d8453e3c7c4c4b4ee6ab1e2d40914b06bc3c31a857a7ced408c8108386d91a2d72cd98775dc36408d0d6e7c3cd8f9df2b63e1cef95c1f0ba3c694886e7c38d563d58a1625a85a60cd9c6a74bb1325581860508d6ab52ad7b76aba7be388b1f0c711448f86f8e21c5c364710e26108a06081215e8d5e3c38a16cc19f3accdb132718182366c59af66c62f368138718de408c2ac50b78304097a343b306f4f9d386edd9b766a47be37931f0878f2800000003808000c31a8182158a0a8c38308fc7bd1a245bc3874fca7d29c0838ecf8bb42998336628996244a9ea956ad4b36addadb189e4308a1679e9f336e1dab34445122e150204bd1afc78a16dc3bc3c7dc19301029d396db9fa264ab322cc1b3365ead7ab5ecd895254c451238b85a0450304097a35f8f14ec5b306f0f1c376ad6313c98f8610314fc7bd1a79e9c766cc870a7cedaac7999b2f61a1ca264ab022c0c1464099166468992)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(0,33554499,28,0x1366cd533a55d5f312840e55c187c7cd1eba95c389144c35ec9ce245c25da1628117877c78fbcb552d4a77eb8d9c4e13ec8982365893820e0d18b6eea5162448137c58dbe34f8f9e70f389130d77c58f58e1c48985f1e3f0ec9cf244c2dcf938e0cba50e12ffb21c48b857873f5e86d224491876c64248c24c93e34f0c077c7cf3522d08342cd4bb40850a8e98f2e70f244c355f973f7387922614a1ca9ebb7a943ef889c27093840dd1b24a811aa5b5c7922e1af576c2e449c24538326fcd8724f8d3f2e79a166840fb42a5025ab50e1d7138d938579f0e4e103540891b5c7951a1ca0c0a1176fdfa742a50c67609130e33bc789876c6c9c4c23843a3460212a241b9626d489e6a513872e5674ab54ed579533dee3102c21013820f0a157c589137e5cc087c68f2f1cbc39f566d58356285890a3e6cd9f3d4cf5d6ad44d9c48f86270e247c31247123e1de23891f096c623891f09028cc893840d50224fcb9b506151a14f8f0e101de953e9664c5d51f163ca850e101e7cfbf5df163cbafab362aa48b1d38813088b5b3ab92261da37491309324acdaa102883c30f8d3e2c793832e383d5af1e7f6f9c28985f1e1cacd8326c6bb69d7ac89c2611c49f1e2c43b8cb1c4c3dc698e261ee388713092150c15b34ecda3064c3919cbad5aa22389130aa0448c2b36a8d2a102873f3c5cf849cba6586841e18546822a102873c3c527df9932d56af5388ce207c2411832648dbc30f8d2a1421f161c792840ed4bbd3ed4a1516242cebd317de9943889c3c4c249a1408a8116b0403aa16e0c08342ad4ab569dde94c8116665c9923020dcb53c34712461706040990a44a8e1a389230f0d9c49186b57e31389230b32254a322cccb932560809706041b355ebdfaeda3cab58d2b1c46166455896440c0864082ab0649d9a266da142c562a59dd385130eb3ba70b84a048e0c2c44811a946a14a975e1c5db777ad36fdd6d63f0b70ecc1b72a5de14310eaef8c4dad84ad5b1244eb62e1681043c3015a1528cc8b2201d902660d997245899b92a44aa106ad5ab77ef459e2758170aa0415787560d9916441b956c50b17264958930a842b36a8d0b143a64c48a1d3c9204c36b8b5d204c26959b1626ddceb678984ddd4ba40985589566c5f173a7898550b342abd06a46a107c68b250ed4b950a10448b56abd7af2bf8db202c2099835e2c395277cb9b24f8b085c29f1a1cf0c3c287a74c9892b36ab6d8b2206ad4b660d40930c8832344c8922c16f56af5e5f111238987be2d889c2144c206a810764409927060d342c52d24acdabf74ac289849925024b2f0e15e1430a8d0b0820545af5ed5ab496ae0b22289848846441e14304855e34589855e1d78b1cfcdbf2ef4abf3c7c79dbf7efcf9d3e42d9894205312442b12ac187746850b772d983274a12204cc193aadf6bdb5cec21c2fbb36b9d87ddaf6cec21fddb36cec20cad628cc99216ee7d2975768db242c25199112a84372a083b306cc9139149502b448c2b12a840b14f8b3e3438d973d56ad5a95277deb870b8473e3c58831ad49f1a3da38b222617c78b3cd9c5d1130b62c798182442b549f3ad52f7b8c40b0827020c0a7c6999b1641f0e3ccc9372ccc1930951b964a103910a5ead5af1ebbf666df1e2c0c9b1aed0b109dedf23e7611d3a652b54b89231c2c209983762cd90db0914470b02049e1810f8d0a7c59f0e3c4d2840e442ce5d6adcb660c992a51e1daa5ec870a161681081854201056e1d983270fddaf6cec21fddb36cec20d993246e97def6f9d85d9b27f7bb4476124a812a106a97bb5f11d8492a04a844f0ea8d0ba4d083726d895e345850e9d4ad3c30fcd93ac49f1a14d8b3e1c78b94ba54fdfbf7a75e793295066449aa0421a046841a1528e8c3a245958b1469dda66489c3473b6706161ce76ce0f092051c283848813324cc19334eef43b556ac8db028585a040ad08146644c2a10dca822ccc933064e443540a58312e8c2a106852f0ebc58e365e54a512a822a55f69cf202c25d187260ca5b644dd1b2409f16b04168512e0c08355ebdfaf1e54952244250815583266df1a6850b15ab15bd2ef6697130bc30ecd9a68409d62411b1629224885a263830b11204992548910d02342c52649522444706942352814a975e1c5db775abd26840a94abedcdac7e1f77b9b5b087f6eadb5b0832b56bcca57491b616104d083c30212844e0c3856854a16abfed73cde16c58a7fee373784ab322cc197abef58dcde12acc8da30cc1b32e4899bb77e44c49436b91244c245a106854a045a144d2540ac1010f8b1726e893a30e8d9a916efcc495699d8444c34cef2e261d2ea671309620cc9114a542847851787560cb937468c4910ac4ab362c55b94eebc244099836648bbe2cbc393106df1a5e2d70a1c7aad5af3a657abed32222e168408935a2440a6811f1e2c502ceb779b9627562d5630fded1102c20998366489916841a1608525ad131c18534fcd8a7e78baf0f74aaf16bc71f1f7ebd59f3a7dfaf324a91221183266df1a16292840e15f0e2c7a72ebf3ef3b6e4cb48889022d0a25d185420d07bd22947a58d2b2076166448056e1c9f54c4d9d8599324a812b06615895420b2a342cd8a1d3e74f889024c92a44884a102c8889022d0a25d1b7c59508342c507a9512485a266084a1c28420f8d3e2c39e183c5e75f5d7ef5a6c48b489f4a96281c48f859916810833064e93420dc9965409d120eb4289542150b346de18145c73c3c52224092145ebd16831e29591230b72e4c8d7644db1724a81076810b58206ad455e1e60436a8d0e1421e187878a579122f444811e14566cd3c3c615835e38549105d78716b44ad0a3de9f7a54e8d9b367cf533d60e101cfddab552cf5838231a93ab5ee28711270b0306890aa72b6ba8449c229f1a24fcdbc307960e58202372c413836e4c3912f11204287efcfbf3ed5aa92a48db242c20882706cc99236f0c3e34b042e14dcb0e3c1cbc79efd59b7c78703adeef23eb612d5aa4ab52b89231c2c209583764cd88ba890c270a81029e1820f8d127c59f0e3c1e7d6a9ee32122e16a4483726496086e59f1e1cdc3973f3d60e4a1c2444810a1516242ddbf7e54a9b6a55d4c84058558304496040aac4881759d127c58d1b786270a5c38f5fbd797c344c8902560d58a16dc39a6e4cb4952266c8868a791b142c2e8d12056999276689b522615834e1c2ab122d6085c296041c6e54ab536ea673c8c29c3855624d8b112a44a45436b91242c245910644c902560d59b122ea2c09608087c58d3c313852e1c78bdfbd16f5f92a44ac109c1b7266cd2f16b85075811a851cd0b177878a15952a550748a97dc48d0584b03764cd94a9166c5e242470b0f123ed1387de2b909c26c1b226dcb87125620528c8b12581015820e0c083516aa54810a058f355890759b5a872ad7b22c285856046440c0804ac1bb266fef7b7d6c2ecd9a245a2240850295b54e1d36317ded1102c211a856a50a916441916044a6ab131c283b64cd3f365d787177ad5bb4a99025020c372e4c936b4f0c14ab0fddee6d6c21fdbab6d6c20cad588902056854a43aacc8d72a1d902660c9927e5cd9692a44cba5df1744d61276084224a810350254181159b506245a106854a167e5dd937449d18366a6dab57a9c3ba89d8170b22009b952fddd43eb616e5c9bc285892810621aa056c9aa10682af0eac1ab12acd8b1525489582178b5c2874ab4f0c3f362df1a9c2970e3c7c7dab56af4fb17afcf9b244eb62e158115020a1d58356259132e5882a102d70f1d5aad5635e26d6447c312c8943e1be25911f08ea625911f08856245c206c810720cc9910a59f977e3cf9b242a7df9f7e7c88b23a7122e10ab022b06ec989542859b58203971d79b57644c94a90ea532044959b122ea2c096080892a44d3eee75a5b093874189164413850ec89925409583562559b16be2ac089c287502550b1028b968b226890ab022c10b850e1f3a7cfa74e112074aa53a9c4488e261ef8d624708508448420649b962ea8107b64dd9b542058aa8b025e2cb040eacda83122c89b2204af0e2cfcb8f3e6a7df9f7ab54bf3e4718a0713844ac102dd0a6a44db2264091a5811b960ed42971d7af36bf42bca954ac8903e1562560410ac18b64083b50ae851136c89b2204a2d06a46a1058202370ed42972c6ad4853157879a145895810d2e14b040e1ef4f957861e1e7850eca952a748be895837448dad3af8fbc2825e183d22fa2560dd1236b4eaf3ef0a3c3c616891e08d0b9f3ead5bd558d2e244470b0f123ed2387de33911c26c18260488116e4de1834dcb3c3c5ca55a8dcb178850287ba55e9d3f7aad5a957da64445c245b936e1cb170b74abd3a7e8566cc38a56450c3c694ac8612bc654ac8612644b96217e989f70bc2f4edb267dd1b840c952bff774d0b613ee8d967041d1230a811ab17efcfba979b430d2da068f86ea646d0c215b952db5d4bcde16c58930664599226ac1872e6ea3e2d74a9f217dd1b7c7cd3c3af0c1ebf562fb7d321b84397ba54fbc3af0c440af0f148e9efd5f6fa241f0946e55b933eacd970eac1ad3b20c2d0a245debf7afd5f6e71b5b0958b4189168413830ed0a948adc3b72a4cb967449d18366a2af0f74a9fbeacdaf3e2d6895a756859c7878a581160e582068c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
end Cert26
namespace Cert26
def b60 : List Entry := [(0,67108931,30,0x4c993274f9e92aadb8a0c092e9e5dbab62278a1c4c28c13024d0b10506089352644bf360df973b14a944a1439fbb66cdcbab52852a50d983f3e995e344c294287b3669d384481a48f4c4c22261a995312c2612cc09100694385ef0a58470b020509917e5de9530fcd9f3aa814932a448b157122d0a76e5d7cd0b15ab765d7af2eaf785d4cf85810220c99614a44990b5e3caf30689865798544c384af302612227dee5784c265a10064da164a14aaf0efcbbf36bc59f30fabd7ab2bcea2261a65788130b93065b1268408935e2c3b62ed0a965a256857e7ce941e1040d99326cd9b3decf4a1caa932a850b9f525d7974a2753409c201c80008000000018c8f18c49a18589132421124609418064c5144a543d48f5eb7754470984935224c1a50e56bd7eefa9d3b0930ed4a94940950a52645bf36f8b3f2e7c4853b364a896e4d9832fcf9db892e3db76bad922613655c993015f9f3b76ecdbb72bcba58d53a616105ded8e13e124d0831220c9b93660cb42c943b52e14a9f7b6e5d59dd3c8170a70e17f9dd3c8c29c397064dc91726dc98335ebcaf3a48987195e204c2e4c196841a91261da166a5da852afcf9d2826ec3851ebd7a153ac10261b6a75813089c6aa48130a91264c3522c88166a50a85ff6a9e130d628d8b17244e6d53ba40b86a9de204c354e4081e1aa7748130d54ce40984cb522acd932cd4a158e5c2ab120e5025e1ceaf3e2d70a1e1045cb976fdd5b7dc9b12d42996c58b95bb56bcc68e08084a10385a54d811212e5cbab44f2282e1da89d8530f7b6344f848040adc38372445291026d8b275893f365ccc798b6f94e347c2a05291624445081e659975e3c8c28707864614382c20800000003202100231e354870584110664819336a05291625a9110942250e163fb7ca68f843cca6438d230cbaeec99b15245a912212844a1c2998f4df9bac49a9106dc9b70ed42972af8b1f30527dfaeede992a9e5ad1216ad7ab2e64913ada987292275bc2429922508c34c912046120e4c1910296894a10a160b1263671a40f86589b347c22a579b387c3bcad9c3e12d5cb1363e114244148a112857a64aa304cc933220c99b889023498f2871a46197b44f286e1540818ab7b3ceb6a6136a4c891043695e5c4c3b4af0e261da579d130cb9743195e404c241c9814a44332224cb3360c984ac49b16292d6894e0c2c44811a944a14a970f66ddfb2adc548fae4eb05e160482b70e5981420a840a660da95225c9989121c4c491dd6d85c4c3fbac202616649991265d2874a542d1afe6cf3ac612ed0b30244d8116854a0420a812b0660528aa938b230d54b671186aa5d388c31eaa5e388c3552b1c4616648b3528cc8852a8c3b32e4c1ca046150a106e448bf329d384481a4a98d2f2e261cb1a50130b224588250e17cef6a5ec2d8b1426115027244bbd2ae4d981524419b131238abb3ceb02616858bb022d0a90281168530a442932245d4af5e5cbab2ef894447c37c45123e100000000001b0088c764b10e2610821818208c13324288ad0a25e99064df9b9e2c3947c59f977a54f9db976edcaf7e457978d2a9a461c699e42308568119926841891064c439126cb52a48b6c67782c20c113a7b62f36be13744990ac49a916c59a852e60c9529225a896eebd7fdb595230ffe36c1185a1028cc9166644ab32e4dc9936601885a256853abc3ae14bc5af3e3c68e9f3e7cdbb36ed3a771c986a50883b64dd9b3225b972a169d3a72abd5a95227512c8c20001c808000000018c4f14c45918548932118182015b142d36c44f2460f8627921c4c2100000000000006e231e92c43898421660508283025a857a64a88842918224441a7ee374b1f0f76c6e8f844f7bc698f85a912b0c105b66518326fcdbf2e7438b3f2a54b932eeff73c79185c983afcf9b320eedaf3a79385f9f3b765dcbb4e9ed85cf2585b1624c4811ef1b993f0b1228c3937e5ca9406fcd9f976d7a30e4c1b936fcf9d32a0c090422eddbb4e9cdaf4ee5d3c860b870ba760cc3de17533e11010c126240b3528155895e1c1912afcbdb2665f9b3efaa3da956d79d3c5c356bb126466890e169ff73cea185c9872248f795cf3b849b6257cd9720642458f5e55cf3a78986ea5e3c4c26442304ac4ab364c1845952e79d308c3752f1846133e5cf3a6617064c5d6bce998549950604901174af0e261ba579d130dd2bca8986e95e584c322995e204c221c9824c48115624cab368c983081e4dd6bce9187cbad79dc260457c6eb5e3f093bad91e330a5081ccb523344858bfdcf1e26108dc3b50a5cad77be7773cee1766cc93a0d48b42056e186c49b172859f9f3a2e70a1f3efddbf767be6e583952eec9c910a4499362e7d5ab1120428153d46b53795f547c3bcadaa3e136c4c90235c9969647de1f0cb23cd8f87d964787c264def2c8f0f849d3a74a591b447c3eef2c83e132088b4206db12ae4cb148a101a50a56a4bb72eacadaea1e2b08a5220889329c2836e4df9b28dcb372a5c3d9b376cb8ad4e530b2a685864616302c294205461c12b140cb3024c0a10a9529c795654d1f08700000000c8400808c755322c161049438506c0916211e9964347c21da8528b022814208957e5dd93306e42b955fdee97cbc256ad5f3ba4d2f09423dd33b25e1a676112f0f74ce5858581221deb4ce5e128442fbdd2f1785b962a5d187040cc39b1729ed752f3385b162ec09312a50811eeea687f0f775343386ea68611c3529d5eeea689f0856e1c1b02458879ddd4d184a11f7bba9a30952e6055b272443b3666c5d712acb57e5cda2a1f6150b0d0f30605865798102c211b96461cbab360d89360488d9f28918330b4086d811280882d0a5640a30a4429322459f9f3df27af7e5532bcd8f8442304ac53d326caa3260ea55a92bcea2261a65790130b93065b122045b93582023628dca972c1c5c7ab56cbf3770c117a64a077e5de953eb44ad0a7654b952eedd7d72a382062ea64782c2d89362e50b1532fcf9b040d6041176ec87d2a3d7464c1a2ba99de0b0836c49b142e08b2f0e62488325579f173852d12b42ad3a3c6cb972e7dd9f766d3b91120428e4c127c59c910a543bf2eec9997e74fcabb3efddb963196479bc2d0b106a44a152e8c9b9301ccc7ab52591b247c3edf2c83e13251f162a8c9877e5cfac08b42825a756081a6c483bb36edd9b5e9d3a8942352844187a772a53ef6c689f09220601b522dc3b5285df160a56d93766d4883224fcfbf5eba7a6d48859b529c913ad9986a92275bc2224532448118443930651822441a914a102ab120d3cd56241b50a50b157a9e48de747c3bc91ba3e12c9423528d48852aecca3064cdbd9b56c48f3aa1987cd9e750c3589046c588147245c9b726148812ae4554ba5918443930e48bb266e9f76c6e97849b922e4db930a44094e0c299a936a4af3a48987195e404c2e4c1920d48b7262560808dcb3528d42952e1ebd3a75e6d4be5247130ac10104b50a1c1b52845e992b26cd45812e143022c79dd0c1384c59b152bf9ddf53b843b0245189520454181026d9926f8b3f2efcd9f3b22a54a97eedfa78d2aa06e1c699e4430856e1c1b624dc99b6244c978fe5f2b03e10f663ffe36c2185b1206dc99b6a45b872eb42bd3274abe3e5885dbbe5f4c86e13e66ef97c8c1b84ff94c869786fed4c8f1b85b162e6fcbe990dc27cc958816e1d2862ed8bb1e3d9a8dcb3528441b726fcd979e1caad0a60fa932b4e8958116081a2d70a5c3c70c99326cf493e6cf9d5ead4ef88c713090228c193566d418526450b12f8b077e5c2bd2af0a1f3a92ed57e5cfd7af5eac9b3fc6e90261362ed74f244c36c6e90261562959b162684be298c81308b666c93120e4499229c1932c1ff9cf144c29c3977861f9f3b357dd52645d7ad665dce1e4898541814cc191ef154f130b12266cd900000000002e0030c7855188161046189022ac52b06a4c8b7e6c9137c59f973e26bd06a46a107a65e182cd4bbd3e752872a16ecdaf36ed7975697174698584177c6d85d849312044527064df9b7060caf16243b42cfcb853ed0abc3a50784113a7cfabecaa9a3e14a14ad5995ead9b32288943e18d44470b08200000000000027a0c794918e1610441992660cd89e2990d230a91264893109420598b6ca7f6b94d1f08336a4c8910d02250a55e18292eadb5b5666d29a5098423930454881264a270a0db937e6db952ef8b077a74fdfbf3d6dd989424910ec9994a542ab061cbab126ead5a952ad9b34d81230a442b0627ba57344c2a4499b364000000000000b8c31e544620584130246148812cc1b1324c8907e6d2870814bd6b3663a74a143ab0645d933766cfb850fb185810226159b5220492b366cc76a15b87560c8b7266148812fcd97ba64ac8b2acda93226cc932a44887860a3e2c7e7d5915ecd7ab4c68903e1e298c81f090228c1934a10d9610b44858890248b3528eb4b6891848a706dc9964a10d885a242970ef0c3d32f4abc28f4f9d162acc9b2eecdd9759b5953cdc30ee6d63c2c2082b6b2a68f852850e5999214cc1b120f0a332e548933020dcbb77e5dd3b279b859918e15387065c98a9122acc48942842ae48b820f0a1814a38ba9708c3c5d4b2461ba96d1230d7af7526903e1e2ea64230a508143b306cc916665c991f78ba923095296080a706041b3356add95336b9e284c211e1814a44196c58b94889024cb365dd7a51bcd8e16104cc933061da16665c9916840dbc30a4c886810a155a144d7af7ebc7b33144244099926240c2b14208ab12ecca50815583266da142c56ec8915665d4cec898699de5c4c34ceba2261eeea67130936c48b1170415830815e14566cc0a922148933112049965a91926548910d02342c526596a4649910b44c706942352814a975e1c5d7af663d9ad65e1828cc91106b4289ba64a937c597877e5df9b5e2cfc448116857a55e147a7ce8f1b367cd9b3ebd4a922dc6ea04898758dd244c2449ab362aa74e204c2a8508914f8c63404c24d59b724452910648270610bdf995ea8ce207c28c1935428425086de996a5cabc301c28916f0a1dbf7e7bb972e9c3ab436c5c6d0c240ad6280893922e4c0a52204ad9157dae56cdc255c9114e4c2910253850666ecbab565d0e36c64430906649c9814a44250814a332224cb72acc1930f76aad6f512840e148a91266cad6a148c88f469c3a9b5ce0b0822441a910b2b671a3e14a143985629488560c4ad910d502560c549109423522943855224c95a5778da95cdc2e0c291265a152158914bb663c8a909102664881856294884a11a940adc3ab06259912aecc93166cbd7a8927c878626087a656891694385085de957850e8d9b76ecdaf7e654b041c18109421b0f2e1d0664a890624499b8e0d3872f5efccaf438db1908c249a10624538326e0c084a10d876a5ca052a644c8516ebbbaf5a862da04918483322cc1920e4cadf2e6ea5820f4ab936644887861e143b5ead496b44c706102c448125ad131c1a50814ac85176cb522554991221e18ac48a4448116857a55e143a5d7871b5eecd9b7644ca743bdb19c4c2489b522e0804566cc2910644c706d4a052b2145bb3fd4eae4616a548ab064d4991221e18be6de143a5d7875e345ae143df167c7c75dbb566cfa9367d3a94e571b4658584177c6d7518451220453836e4dd9b1625608081c2be1cfc7be2c5cf99bb66cd99f1d3d4a72246123e18cc2470b08200000000002700a0c754918e161042158a24412840a1d583764df9716fc79b7c588be1c24fcfbf367cd9f7e830e36c644309220d48a706dc99b5c2858958212840e15f162e3a44abf29153dae7920b0b120476ba3782c24db1624095832eacd8b1342a50bf36e90f205c32f8ba9908c22d3830e15c8936c49b62e48b2c0846c10113852e1c3e6cf9b3fdee47ccc2ecda9102c4a508dcb870b5a54ba8b025820244575e1ed93164a70a7e6df971ef8b3e1c7cc959f7efcfab76454ab538ba9910c2d8910229c1b7265852912642d4b32bcdaa861951bcd8e16104ac52b06444f14caf1b854893241b936e592852a1cb9b1752cd4b3663d64fee72aa3e106483b126fcb9b22416851374c957c58fd5913852d12556851eb022c1cb040d7861e1d785061c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(0,2147483715,14,0x12e5cb9f366a95cedd6ce248c2f8e3a306a53dddd389230957c71d186648d2304cc8933c21c993a9cb85532a6d5a72ac50889021438c880224553970ae4eb922ec99a7260cd8baf6c5ca8f8b1e91d6c91f0e323a48f849b42cd4bb522d42942054e9a9b722140ae4e99581161c506040c0eba53bb52a3d5b9236c1c161c646ce0b09029ed8d9c16138942155a742b32ecc8a30e08c33244d4991122e58b94aa6ce202c20aac79503881f0872accbb3224d6857c58a107448ea93221d187c70d1e952ac5cb962afb8c880584ab92240a3b26e891e3372890e242c251d127479c9930b022d0ab4eac3808d2c103069b120e448532a6383868c9812a24cb9ae4e9b7068c98b562d5a772ac3220099832648f1c3766dcbb2eac3d625483e3879992220c99db972c5c7b31a042af8b1420e891e3bf38712461f9a389230fcd9c491861d6a3f6e7124612acc8b220519970ec8133064c91dbc59f1e386cd5ab96ad4a9b56ad62e52862e368118487bb3691185a102856855f76c480b095665ca3220cc19372442827c5891e38e4e9b974ee3a7c78e393a451d39ae4e914e5d3850f428d39d73c80f0a70e5ca94b9538d1c4617c78e393a45916644011275728718b4811848392275f1c3d42bd54e143f78c4c9187189a388c3ded8c44613c77be31888c270ab32ec8b14664591064089130773ee1c388c2f8f1c7274d9a336ddca455b6792161461c1d1a95ba6d5242c2f0e9e39836c12161c1b3890b0bc3cf0e9c28c8b332e559916441983240899bbaf6624b5d389130d07448f3522168d6f1d4c9130ba367b074e244c2e8f3a3649a166a5c9b522d429408e08153ae0e1ab56adcb9536edcc709de3f0b22c519106244a85461c1032648f393ae0e3936e0d19302444b868a1ca971d997362191a264812d0a2644a912ae5bbb66e4c9582440b084665df1628c48112a4dd12746cf56a55be9ce242c25c994b6c89ba364af167041f1e3972e52ab33bc65102c210ab9224df1628e083a2479c9b7070cad3a68c0212a25bb9555b54d202c369b615202c3e36c1016128daa810161f316c80b0942079e9c3a559976644133244ee5ca2da27101e12346b7dbac71184b332e559912651c107448eba3ce0e1ab92ae55f693480b0f5852691849157245c102808f393ae0e383464d98bb166043972cd9b2b6c80f0b3266c89cb972dbb955b6c2a161c6b6d50b09004cc9332ecc893376ecd200000000003a000cc765528816108099977c599926040893746cd1e296ddfb656dab85997664499b7068e182ab4ea93224448512ecceda240785ddc6a51c1c3455993237255cabed33c84614a10ab922e08140479c1c7068cad3a6e39730216890a0d7871b2ad49976ae5ebb362240815c912a58a382049c9d36654095870c08b972429b0ea532044883936644c58b26c48eb481386d91d689c36c8eb64e136c89926858809972e9c4a24407840000b8c000000003182de48880f0b2045b1922203c2c81322c40903764cdd3df1b646b093726c4996a45a970e5620558104143b254dcbb2e553c686890b093a73ae7921e14e1cbb22cc8992040dc917040a947275c9b32264b832a048831254caadf48d1216129522c5fbd9090b0fdec8a9387ef70909c24539706c89872b102bc3a5191024b0202bc59c183225608386a44a932e5caa342953fbd9c30b0972c50ab922e082d0abc38206ec9ba24b4e9b3268c2d12b042c383571e183d74d9b3663db9323d3b513ac1c261c6274e1309025dd4e9c261348c113566c1b52ed48a50e10c3528554991122d5ab0eb681c46175b44e23091a6d4bb52256ac78d03881f0872accbb204cc893560df16785081236a4c887861f1a387428990a14891121c4a988ad2b360d25c5a742b0284820220a4c89be938b230df49c69186fa4e2c8c37d2d9c461be960e230df4bc711863df4ba711871be9388c2542b32e59991208c133244c19d3724ca91220c5aa522d52848812b064de1d36a4c89702083c28624285224448951e3ed7ae70587ddaf382c254b85b68c9ab360c1293226ca4e348c2a44887874c48dafb0e230887860a127c58e5ca922e54889022d0a54eba36a4c89702081890a148911226478fb5eb9c261ef6bce130932e0eea52ab4e8508a4c89aa938b230a91221d1b3052428522443a3049f167c70d4f0e34f4893355cda74e77572c5c29c3b52a5c94a460ad9a26e488506e4dbc3874c98b162c56ad52cd9877a07123e10ed42ab0674dcd6a15a9d2254bb226c81129b102bc3a51604bc5883e3c70d5ab16ad4ab1569fbb6280584bb22c55e147244802560dd932479c9d386e9d37562eb12a41f1c3ce4e910762e53ee26993b0d3ef689a3b0973a0d8112972a53a7ded8c48612e0cab922769d62ec08943cc8b320442a7ddf0d1d8487ddc8d1d84a2c0978b3e3c7095b26ecd9a332ad5ba232c90b0a3064c922a1b6090b0d0d9c48585e1e7874e47665e1872649583360aebda1d38c270d0e9c4898425b43a713842f943a71384a54ade50ea04e16a44b907449f16b850f153b766fd448713856040a55e147879e1d3909102560dd937449d1e366a6ddaaf0a1cb56a553a7b513bcbe16c58ba30e0f1a232c2c28c1930449e1c3d4ee444810a3a3ce0812b64dc1c3455c910ae4eb93664c099b526d4a9671a64408c266cb691d6d63b0b2264bc91d590c3e7523ade1644c91e36e0d383261a972cd48903a562140b76c3db172a3e2c7acd36a5d583764cdb522d42949408815347549950604ac08b0e088f163d4a962f69640ec2f8f1ab56a55edb0805873bdb602c2471be9402c2c489904ac49b3d73ebd640ec2d48b832b449d7c78d18b9299026468c363c48837265acfb7d321b84cd9566d499134acb33744c9046099926e589b522d4e942e541d49152e54948ad5f236c0587dbe9902c264da3260d91204f8d163c40c2d3a562145a242ac093c3ac38b040d19362a48b326c76a5ce886870a94082644c9132d5bb52a3245102c31b04881616440abc28089137874f56a95be9ce244c25ca92bad0abc3a52f167041f1e356ad54a72bbc63102c2089b92255f1624e083c2879c9d7068cab3670c0412a26bd994dd4cb204c371d613204c3d3ac1026124ea6810261eb1748130922079d9a364da976a442352856d5aa383689c4612346b7dbac71184b332e5599126f0a382048dbc3ce0d1cb532d53ee92c8130f785259184a137245c102410f3936e0d383864e98b70e502356acd9b6a748170b52a7489ab56aebd996bac26261c6d7531309008d4a352ed48953b76cd400000000002e0030c765518816104119977c59a9460408957874e1e2575ef76d4ea785a976a44a9d7070d1826acda93224405913544db33ba8902e17b699927068e136a548da996a9f74cf1118518226e48b8204821e7071c1a327559b8e5cc0510ac483b56ad49874e6dd4ab021cb9ecf20a1615811c1038d4a150ae4e97724413b2666f45a90d902644c84428156042cb0e083049589560cddcb922c537246d93560d59b32262c40ab020828764d3a74ae77854d0584a027274883a77281472748d3a336a7ddcf107859022cd4a1d8e14a97b940a393a441927042d93766ccdd7b1e2db43a48984235285cacd0a769b9236c9b93a6559b560c4dd7b522b50a516049409c102a75c1950244188b592d6a9f4f2382e1706084706d4e972a4a2140ab025e2cb041c34b8f0c5e1d78d1e2e6cd9f354cc974eaccb1421220448d342010a134e5c1b936e48bd2a71c983362dbbb16a93e2c7a275b247c38c4d923e12ac8b332ecc8b3064881336725da84481b936655025469418107438513224cb96b68d5b94a6340858f302451c1c2131284ba70ad5989425d3894395665d99226e488506e4eba346cc98b162c56a55acd9877a07123e10eb42b30674dcb660d99b22d0a9726d021497081ba3649502bc5883e3c70d58b156db126e4d91b556d55f7691c3b0973615811256a955abeed8c88612e149b9226ead62ec08923cd0b34085085d2af4e9c968e953a7738be2343c271c9d4e158952e44807b972c30abded8c48612eb42be2cf4a94624481e3bdc4e347617c79e9d384e112070d1d2beb8900f0b92240383764dd1236a811a336ddb899436c12261bb43adb04e13ad0ab02250210a1b38a270d0d9c48584157436713841d2add50da04e16644b907851f163dcd0d9c4e17878e9cea86ce270da3ccc8b3064899bb72ee5c994447122615a142143bf5111c4e138a810326e893a3ce8d9a976e9ba246ae5c9956aed44ef2f85b162e94385c6894d130a50a542143d56d42440893c3ce0814ba54e5c7479c1c344dc9106e4eb93664c09974a5d2a5671a62408c266cb689d6d63b0b42a53a89b590c3e7513ade16854a1e3ae0e3832619972ccc890364e112076ec3bb16a93e2c7acd5665d6857a54eb322cc1929810813386d49950604aa04a8d081b3ef5a93204a81062e499025408316ddd8970910206a048892e44a81060c9bbb637c28758c2a04186440ed72a4db172848b49536a6d8a24710270d123881385c91244221458102b93a6ccc8302560839254dc9762889a409c3444d204e17244a1084481b93676b4d7876205292dd1b840c92c0978b1c5408cc83025508341e4cb9762e5ca48ef922403c21d6857a55c9120515027449d933a6ae5eabed12306e16840ab9225a20528e4eba346019b337169d90604ac08b042c383571e19726499b6adcb84881032649c9b3a654091062d5a90a6c3c98d021420e4e99130e1c9b1138da04e1ae271b270d713ad9384eb42a5191620266cdab1289102e100003a0c00000000c6137922205c2d0216c64888170b408c8b102815e953b577c6b89cc255c9d1265991665c393840d5021048dc9536adcd99571a1c244c256aceb9e48b853872ed0b342a502057245c102649c9d726cc8992e0ca81220c1c93314ccad49a10290e1f713848987eee2244c3f771264e1fbbc22270914e5c2b42a519100e4e103746c904540af167060c9c12a841ab972e5e9316d556c5dc916040904726de95330e9456811a152108903540841628b44ad0a74c5ab522c438761910044e5835a74c8987081aa042091b9356ad4b5ee16382612411c9b2216adaa049c9b23568cba50fd9e4142c2d02022ccc91b8e0c997b54093936442947042e957a74cdb771e1d743648584133245c9cb066eab92374ab9366569d5a144db774a1b30649502704099b70654091060e4347224dca14aafddcf10784b9628e083922f4aad0a75c1c32e8d98b95beae7883c25ef1638b4ead0b2cd892708903540950834bc38d5c7970c1f4a952b521589376a6478f7265eeb058987bbe92c4c26422d12742b72ad8a179e1c6ae1ef8e1e931e3d97585903b0f57bac2184f7d7ac81d85e1e3931a046870a1d0adcab3225e787563c6ab12ecc9bb532624b97c4eb0261eefa62130993a94a8568502230eac78d5625f1c3cacd8330588138736dcda735c9d2214cab362678d5e3c3d891326dab157bdb1890c25d9167a55e14624481e3a7158f5234499931ecc7665c8859e1d78f1b326cca22389130847851e1e3a723c7b2b4eb3225c2cf0e3558f133664d9b52afddcf10b84b967851c107245e950abc3ae3c74e0feefa622f0af1e366b93aac7a91a24c9891263b32f3c3ab1e35d9930ac49b270819293366d8b56a1d1a77c91202e15810bbc2841c917a543ab06ec9923672d5ea7dd11305e164409b9225a10324e4dbc386029d336959b90604d8bd4ad438f7d1230b6188502bb324d58336423dc5a762140b081925810b4f0f2049858706ae3cb878c5409508546858a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(0,49155,16,0x53a74e8b0aae4e98a549bd6aa9c2df3a793860eecfbb1609c18356ae5c4716156818507878ae9403c22050d4e143ff92e807862ff94c819878ca9990c2206a70a1c10c7225d8b767ce9abb4a2daae72850f0b810ac58a0adc3823ee4eb83461b066811b1e6870b1432c29567478d52776acab137ce9e5628582b9721239dd40c0f0ce8183078749e5403c2106ab122c344ff29d0330869964040b0a60c1010c7429c086a14eb838e8f1ab94ae5dff1790330e98ccf218420d18e44b810d83023ce0e393ae0d196e7db872c62952b372e5dff17900b0ed8c8f218430d18ec5ba14ecf9e3376b49ae72460f0897021d8b44293870c7dd1e7064c350ad02353ad0e0234d0b142a0cd97ad4ab54a55aa374c1c20604f8fb83070f1a2f4ebd5a75eab64e1828706fcf393274f9bb562d5dbe75f1f3c70dd9b772f1c7c78f9db972fbe3e78edd850e143891400000000000c000318d18ac4aa102c5270a982070dffd9a286107ffd9228610476f1f7c78e1b356ae5aa56aadd89fae80a161ce75d01708399b40a0b0d3346805845a7061d60819fe932e8614a1c239123428a6c1813e3e78e393a6e9dcb96ea5c85fae8081e1d675d00f08599d40c130d334a809846a70a1d50815fe532e861461c10c6c18239122df1f3c77ee1c690c36dd48fb8690330fdc68d218423d1a315021560439122cede3ef8f1c0772add7923ee1c40ac3f7193886104ec58a581065810e448d0aecfbe3c71c9d3668cdba577fe5d6d1c2fcf9dbb6aadd87f2c88a161d265910b0849dc44d170d13c888b84626081958917f673ac8e1441818d6e1c28a7c78fda772627fceada3842f3a58da38420d7831583176448a7e7de1e3ae041c046eed4b7729db8bf2c8881e1ca6591130829da44b0f0d13c48878452604196891bf6b3ac8e1481828b6e1c18c7c78fdc7b2617fce6ea3841f3954ea38410b74296851b6448c7e7dd1e36e04043ae0e1ab56e953a956d5bb944f3182e1000000c000000000c63462b12a840b14142370ed8303047cf393ae0e3936e0d19305cb56a55a956b966ed989fae80c161ce75d01b08395b4090b0d52c6805845a7061d60819fe92ae8614c1c2091ae853e3e6ce5ba94edd9b95513984e1000000a000000000c63460970205a2140d307087dd1b7070c350a1811e34d4e97a74ec5aa55dda3161c13e3e78e5cb95ec5c85fb68101e1e6b6d00f089a9d40c230d54ca811846ab122d3040d32c80e1614c1810c74284350a1df1f3c77ed1c590c35db44fb4590330fdc68b218443d1a313020d502350a1cede3ef8f1c354ae5db976236c2a60784000000000000c0031ab122c0000000321000133180000000009198806316a048844293070cdb0b181e100000000c840080cc6ac50b000000000000000cc600000001908010198c5a8142246d8303c200000000024660418c58000000064200026633210021000000000c62c42214196894a1c2cd2aca89853064a1420d187cf478b5de9f1a9820689182260c1ec896a14ec46cf0f0c9522d3c3c3158916885260e1a2350af061d7022a04380ae36935e22cc03462608ac523041dd9f17644b81019a853ae8f383868c03376eec48916c59fb47101b0fda64e2184109354ad3bc02e409440c5027068c2c10346363cdc3866a16a04386db9f6a74b966264ad7a54acdba759d2214181bf3c7ceddff5757470bf3e76ed6b3761fcd22485878a9a442c222b711349c35d12224e118a840a4e143ceba2307853870635d8b1219f1e3f59bc591ff3aae8e113c6b62e8e11035e0c4e0c3d50a19f9f7878eb40870dd3b976e5d8ad32a1a1610000000000003000c6a840a00000000c480008cc600000000042664018c529102518b4e183c64e1e2060ad32b9a16100000000c480040cc6a858a000000000000000cc600000001890008198c52916265699342c200000000042660218c50000000062400046633120012000000000c6284a3161d6084819205083461f3d15bbd3e365c9b6f4f8d5420523169c3077226a853b1a25678786270a1e2c70a9c38690e44bc1876c086810e03bade456911700d189c2aa1688186747853913604076810e3b3ee4e9b3208d17a75e9d7bb62e588bf2c88e1e1ca65911f08291a4480f0d72448878452604196891bf6b22c8e14e1828818ec5be3c68edaab4ad58b95cd2182e10000005000000000c634639122118b14093860a79d9a7274c87067cddab916245b36217fae6ea3841eb94cea384108374edbac02a4884608583726ccad12346373e1ea853a69b1e6c18bb408d0e16a54eb57a54eb57b166e5754861384000000c00000000318d182442316885270a982070c0c11f3cd4eb4386cd3132d4bb42c558182845855ab56a567878e5ba8f6cad1234238386af5a84aa7750285c33a050c2e1d2c9d02b0841aac48b0d13fca7405c21a6590102c29830404f060a7020e42742a9027070d5f3ccc19bb552d5bff17902b0e58ccf218410b14e44b810d83043ce0e3834e4d996e7db872c14e97ad5ab5b7d4acddff17901b0e98d8f218420d78304b810cc1827874e1bb352cdbff17901b0e58d4f218410b74284b810d42843ae0e3a3669b9f3cdc3862f66de2fac9a1859dbb565589148c10bae1c19e7a70f9db975addb965689189420dae1c29f3d79b5ab9430b20561502063b162ab870c7ffc5e4d0c3fe2f2c861ff17901b0ffa62f218427fbe2f218438607fe58bc86104fcf9e3ad6ccc898b8b2a861d315501b0e9962aa18413e3e792870c374c68550c23048598f46bc1875c08a810e1bcb1553430b3b32a162d2c9a1872c53406c3a658a686108f8f9e461c30bcb1a134308a120ceca762dd0a36e045204e0e1a6e5cb513254c55af599d7a55aaa70a18d23041c1bf36f0e1e3e76cd9b57acd64d1615681448d878b2b406c22050d4e143ff92e80d862ff946813878cac8d0c2206a70a1c13c1819a0412ec5b30670d5f3cfcf9d376ad3ea56aaddff17900b0ed8c8f218430d78302b408ec58a660c13c3a71d9f3c6ee5dabde2ca02e1737168c1235b870a7cf5eaceae48d2880d85204196c58a6e1c31fff1793430c68d0bfc5e40ac3ff18bc861108c58a4e14207ff6c5e4308607fe58bc86104fcf9e3b55ccc918b8d32861e316502b0f1962ca18413e3e7948b14378c64650c23048598f46bc1876c086810e3b3668cd2b369f3f3e79e1c3b76f3e7e7cf1dbb5a2cf20c28586790a185c2e043b16282b408dc3863ef0f3c3a71983360aed9bd59345850f00b153b448c1e10000000005110050c62e2289183c2ac58a063520c481424b8da4cb0b08ba144c91b0a900000000a0882200c635205092062a162a2a9c03520c091c2a3168850304dc3863f6decc850bff3679dc2181f9954f3b8412d0a106dc182dd0a7e7cf09bcecfba3c6dc083ae0e1abcfa95aab75e513142c2f3299a161c687930b089483026d8cef27843469de64d2b0d744ef15844a31690604441818d6e1c2b8102813f3aecd9f3ce0e383464c17ab56c59aef6cad12343bb3e6cd5ab55ec5aff17902b0e58ccf218413b1629c89101db06767cf1b671a162d2c9a1872c5340ac3c658a686110f8f9e462c507cb191343086074813b3668cdab732cad1236e0c6c18f9ebd69549850f0070d18000000000544140318788a1850f0a70e1818d5031409111e35931c2c21e4613285c29400000002a020808318d50244441898386929700d503044b128c3a20c0c13b1628fd77b32142ffce9e7708a07e6533cee104b44881b706076c19f9f3c6e62c5a34638114811ab531c08b831b063ce4db83464c053b1635e6e7e91a6c781056e1db062ed0234385ab56b166cd7b167fc5e406c396353c86104ec5ba14244076a15d9f3a6cd527d659da442819db3763c6f2a98f843e323c98d852870b2ab795346c35cf23c3610aa060844291870635d8b12fce9b3e0accc7022e0c6a14eba3668c1e0d75b9f6a74bb408d0e5132d0b15295aa56a95ad59b76617eba03098759d7406c2163750244c364b1a02611a9c287542057f946ba18530704f060916f8f9d356e955b56ecd13c648b84000002200000000318d48304aa102c5054c1c11f7875c1a30182330678e33365ead5b172a577a9468708f8f9e356ad57b16a17eda0511879adb40ac2263750205c36531a04611aac48b4c10346b203858530604f060a10cc1877c7cf1bfb2696430d76d0bec9640ac3f7192c86110ec58a4c1035204cc1873778fbe3c68e54b56ed5b84eb09942e10000000000000c00c6b448d00000000e0400070c60000000002161a018c6a8122120c4c1c33ac2c50b8400000000042c30231ad183400000000000000c318000000070201018631aa060889d60a1708000000000858604631a00000001c08000e18c381008100000000318d1090606562518707346b261614c19183042c51f3d1e1d7767c5a6041a1460498307b2259833709b3a3c2a648b8e8f0a5a246a4189838684cc1ba146dc08a408d04b4da4d7851bab142e1c035e0c4c10526041dd9f17644b8101998336f0f383470c053b76dc2850ec59fb26901b0fda64d21842093952e3dc03640948146047070c2a102c5363cdc386660e9023475b9f666cb96ad5eb57b562955b562cd724648b84000020200000000318d5030488762c5054c1118304f0e9c3766c5984ea899236100000000000000c0c6b428d00000000001b00d0c600000000003601a18c6a40a1140c542c53ad2848d8400000000006c03231ad18340000000000000c0318000000072001180631a9060489d5091b080000000000d8064631a00000001c8000e018c039000900000000318d08a060a4e1518b07546d261615429183042441d7c71d9b347cf070d6acd9b1165c354085291636f5bff58de7708b3cdcf871116b5b751bad12361c035e0c5420543042c3373e1da047878e09aa159833a6999b2f76c58b30a146893168d0aa060706a858abeeae281828fb63c184c2af0ae3dc035409881462a16283b63c19983767cdc2660db06666cb8868129023475a1c2cc0c146265895224ead1ab56a546f5a9a7077cd9e4e183bd3ef46847060e5cb5692c3896a06142e1e2da5017088182d3830ffe8ba02e187fe9320561e34a6643088169c18708e44bd1a29e9f3672dd487691cf1142078689e2283c231589702058a06dc3843ee4db83861b066409b1e6468b053a64bd3af5a9d76b593860a1c1bf3ae8d1e3e6ecd9bd72b594d0e25a81848d878b6a406c22060b4e0c3ffa2e80d861ffa4a813878d2a950c2205a7061c2097a35a8574283320470d5f3cfcf9d376addca76dcda562848b6e1c19c7a74f9eb971f3d3e78edead6a2712406c28810a6e1c31fff1792430ff8bcba186244ff1790330ffc62f21844251a302e98ccf2184207ff6c5e43086ff3c5e4308304fcf9e7a74e1ba772e5ba973fc5e404c3b6313c8610cf468c6a1420b7429e9f3c75cca918b8d32861e31650330f1a62ca18423e3e7948d182f8c62650c2284d810f4e9c070d1d674793860e0dd8b7428db20468cdbbcf9f9f3d66f56873c490c1e1070e245c03464ee1230b84000000004414011318d90c246170ad1a302cd95c54d1308d0000000088a00a00c6b068cc0946a4181420b442910304dc3863eee55d8913feb679bc2182f5a58f378420d7831583042ed0a7e7cf09bcf4fbc3c75c08386ecdba7593239e22c60f0cf10c2078689e2183c2304b8102dd0a6a142270e181b2047dd1e3ae0e3a366af3ea76ea5c7954840f0bccaa589871a1e544c22510a05b633bcae10d1a779930bc36d13bc66112946a214092060ae040c082db8706f4ebf367cf3838e0d19305e9d3b166bbbb2ac48b0ef4f9d3972e57b173fc5e40cc3a6333c86108f468c72244076c19e9f3c75ac6898b8b2a861d31550330f1a62aa18443e3e7928d181f4c62550c2182d408f4e9c3372ecab2ac48bb429b063e7af5c5926244a98307870070d18000000000514440318788c1850f0a70e1828b5029409111e55951c4c21e2615303c28c00000002a080202318b50244421498386928f00b502844d12943a40c1423d1a30fd7772a244ffce9e6f08c0bd6933cde108ac48817685076c19f9f3c7652a562c538115021cb929c08b429b063ce4eb83864c03370e35e6e7ea1c6c782036e1db062ec81323458ad1af6add3b6e6d2b14245837e74f9ebcf9f9f3d56f5a875c49141e1070e448c9850b8700d195b85122e10000000010150404c636430a245c2b468c13369719348c234000000022a0002831ac1a330291aa0609101d106440c13b1628fb78d76448ffad9e5f08a13c6d63cbe11035e0c4e0c107ac19f9f3c16f3d3ef0f1d6810e1ba772ec6aa9c287ac18f9ebd722db22860b842c5911326141e1c02c54a0000000004151010c62e230a243c2ac58a132e96992c8c22c000000028a0002231aa162b02916a0509101d206481423d1a30fb78d6e448ffcd9e5f08c13c6d53cbe1102dd0a4e14207ac19f9f3c763264e1c33408701c3471aade767dd1e3ad0e270a113860e0dd8b7428db20468bd3ab5e9d7ab6955711440786b922283c231c8910ac58a0ad02076c181b2047db1e3ad0e1b6469b172c669d7a75ecd8ad2acd711030786b922183c230488762dd0a44083350ae8f1a3b72e587954870f0bccaa40f871ade547c22510a05b6323cae10d1a4799308c36d723c66112946a214093860a2063b1679d9a7a74c87067cdd9b97233e8cc811a6e7c3d60c786350a65a9d2ed023438d0b156060a57a952cddab59e2418182bf3c7cddbff36d7470bf3e6edd6b36e1fcd22593878a9a44bc2222711244c36d11224e118a840a4e143c4ba23078538706f468b1219f1e3f59bc391ff39ae8e113c6752e8e1102dd0a4e143d30619f9f7478db20468ed5b56ed5b86e329162610000000000000c00c6b040c00000000d08000b0c600000000040e1c018c629102528d4e183c64e1e10606e32b962610000000002070c04c6b068c0000000000000030c600000001a10020618c6291a2637192c4c200000000040e18098c60000000068400058630d08010800000000c6304a51a1d5084419103042c51f3d0dbbb3e2e6c9baecf8b58206251a9c3077226983371a1567478527061e1c7069c38690e44ba146ec086408d05b6de45687138b96261c0b068c4e145a70619d1e14e44d8101d90234f4fb93674c84385ead7ab5edd8b5621fcb2238b874996447c2122711205c36c91222e1189820656245fd9c4b238538606f468814f8f1c376a9d4b56ec533444098400000110000000031a51a31489102c5044e1819e7a71c9b321c29f3b72d43850ecd889feb9b68e10ba673368e10820ed5baf300c92212841a15c9d32ac48b14dcf87a60cd9c6c79b062ec8132345ab57ad5edd8b1661b8aa440f8400000000000003031ac083000000000009c038318000000000138070631894205523558a172958b84281b8daa40f8400000000009c03131ac1a300000000000000c031800000006c0009806318946858dc5481f08000000000138062631800000001b00016018c036000600000000318c0aa468b4c1110a440c10910f4e9c37669d4b762a9622c8c354b1102610000040400000000c6a468c12205ba149428406c811d7c71d1b347cf070d72cd9b10e1c78b654e1026158302291a1812b142ef3bbaa468b3cdcf87110eb43baf300c52222841aac50b0cdcf876409d1e3425a85a60cd9c6a74bdbb162cc4950958316a050cbf6bed227dcc228fb63c184c4af69dc4e3640f8702c1a31589170818a0ed8f066a15e9f3b11a856c19a9d2e22a046408e1b6468b31325581860508d6ad56a55af5ea55b56ec590000000c00000000c6946a4182440b1414207660cf9d666d89938c0c11b362cd7b167fc5e406c3a6363c86108f46bc1824407660de9f3a70ddbb352cdb8f1bcaa63e10f8daf263614a1c2c4f3048d862795184c36cf13c3610aa0608562918706f468b1211e1c3a7e53e94e041c767c5da14cc19b3144cb12254f06a956a55b36ad5bff1790130ed8c4f218433d1af060b14f4f9e336eb5a873c4594361a2788a1b089702058a4e1c31f7879c19301421d396db9fa264ab322cc1b3365ead7ab5ecd8ad69559ae488a1b08910ec58a481033306f0f1c376ad587944c7170bcca640f871b5e4c7c22520c09b6313c9e10d1a2799288c36d713c561128c5a4181138606f46881479e9c766cc870a7ced9b56a33e8cd021c6e7c3d60c78533066599b2f61a1ca264ab022c0c14640991a6458992)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(0,8404995,30,0x14a952ad6ad30b162a5d8b275b10245c22429d983530758302312aa858838c4c91440c51ba951f62f2a9a1859da442819d6b7120c0afce9b3f44cb12255307096acd4b76ecddb288d3130d9446fa78558f4a1c28d128818b3e11895222a644a9671795406c3ee2aa03613eb47a50e258912a146ca9176378d102c3752950aac78d767c48b92a7ab28289c2344c9eac8de370bb3eac78d562458a948c5a2140d307086de0c7021e1d7064e180d6ad587cecf99b362ed9bb122df64668f843868d7d918e1610fad920c2e1d6fb248f0870c15f8f1a25983542cf882376ae2f2680587191e4d0c21a3230e883030a35d8b767d89132f063408d0abc3a7051b7ccedda8d56662f32995871a1e4cac2246a41817cc5e4cac275a1570202230e8830a328c583bb66ecb7984ca270a8102a34ac5e54d1b0e33c8f0d842a8182110a0c8c3836811f8f1a25d8b2afcebb326cfb022f0e18284c802a162d5c60e489d3664852a942954716adaa162a6616102c37528d6a742b3066c43132549918c1d306080addbb76acdd62548b3b2ac483a9379a1d609c2a0409933540c11ad0eb04e150204858f1e260d284c37d11305611965311a261503042b121918207adec265e1bd858a130df3c4c1584323040efb294cbc37d94ac261beca678b08606a81085a316890b3c38d08c4a917e3ce8a167c9ddbb76e35b2b4485a52f9a1b609c2a0409932d40a119d0db04e150204838f1e460c2c2c37d123066115553216161502842d12192840b9dec2a6e1bd858c0b0df3c8c19843250816faa954dc37d54ac161beaa67930860ab02085629589073c38b04c49917e3c60d2a7e7bb9f2f979b4d0c36488995d3cda0561148c133220c3931af67cde5e755430d92226678f3a8198462508d48850e5644affc798330bcc2c2058530608b428219ff4f3056198f30b081614c18279d50f3184602560c542a5fd2f204616644983feaa5e23082a912152ffca5e1b0a30e4c1ffe554bd841062ab42ac08329428953fea9786c2943950bff5652f6108189ab06a8128182844aff97980b0ab060968c562948812345df1efcf9d376955bcb14d02b0b1224c15cbb3564dbb432aa06616244a85083cfdfb743cca6861624498fbe9a1f2b0df4d0f9786fa687d6c288303053c3af1e7c68ca6cea55c5340a170e34a6815846ab1e8c385088c103a2549b92276e4818e4e89162ae55a54dac99aac78bc5540c0f0e34aa819845ad1e943a508342830544995724463912e4e9b7020c903142d5a6162ebba4a810b624cacf772ffe6c6d0c225983625498d9bfd94a04611aac48bbe3de0c3a2295dab2e1ccdac805853060e3e266dac81585608199ccdac8610888303911e35901c2c21f0260e1958f581062a10ac18b722428d04c4ab126e4e992228d90a54295bbb764cb971227564ed9f852870c166041e2844aa1b60a2708a97ff36361611ea0508131e246c1a5858700a8cd2c80b0aa142000000001450001131ab14a44090c942059155319016110ac52b123e18716cc18d2a6eed4ab7ec9963c4c31ac988161460c58f4a1d3060a106b12ae4d99264415bbb76244b2ee452c088182563c50b624c8cf954e3553402c24f031264558304ac50b5a3c4a50e182d40855c081a6dc1920f063c3a61f1f3962c5ab16ae5dbb4a5d59194050f0d3348ca1843858b7d331a3e10f9d320a1e1cefa66930870a44182764df8f1aa04bb167c64f9f2ffa5e40ac3fd333c861040c38dfe979d430c91a2ef8f7225f9f7244eb42a2841b32d0210a54ad5bb6ce5b912467cb9944cfb0561092062810246ddab3b2a262e19996132b0d33ccca7844045a316890a362c4f7cc554f08c1b8ce99e2e1f719d94f0ad12342b40856ec599834a130e144cc15846594cc6898540c10135c27505c384f330561c2ca679b08808b460572246b12a447a30e0d9cb7225f8f461de9506e489d3e65c33c236130b09132a84430e8c18b14e1151b33224fc07d68f0a3540c1312e0c6a14eb40855187664518b0726cf5830885862350ad0215660c8f9d3cdb185f9f3a3540c502550b1422edd45d62f26161153ffc5e54fc3fe33bc7e10a3d1870635c89762da042aecfb93ae4899364c15d9912659a3ff9abcee17e7c99b5a244051b7061d98b2addf247d9330caea890c2b08a762cdad1e7d6890a36e1d18e041968558116810818a56ac5ab1426d297fd94901611ecc1931ae44917c7de1d326d50b783040a681013420f0c1c6c18a16a952a3eb961e993ad6edc8d4e562f32a99871a1e54cc2245a2140fac5e54cc26d91370201250e9030c3294685b76ecc78de5531f0878db62f263610c9438595363633c4f0d843230e1540c10ac5036409f8f7a3448b26fcdbd3275811307ca8421628546552c58e2a909866db522dc9b121660d583040404c49bd3a54899b166dd9b76add9a93635f646389843eb64430b875bec8e2c21c30508c4a9126ac1aa04ac7a818a468a1624f9db365dc3970facdc6c7c2a0607441853f1e08fddbb366c2db39121b0868d7d518e1610f9d520c2e1cefaa48f0870c082ac083158f3e5548d56285d306cc99113367cf9b0bfd9e206c3fed63c461081bfaa3788c208287560d58a1626a3d2b3020dbe3de0c7e7ce9b116adaaabc62f205617a7ced12a2190262449df736d89322ac48fa752ac39b36fa1f48ac23148812946af1e1c28462548f78b29a185891271a34d562678d464d58f0e12106074ea558f2300c562578d1f7cd1be3e15e3c3aa10142220cc4a91644d103047edd5a98bc9a0261c6279343086c62790130c20c0de0c0815e8d6409e9562449bd3e7458aaad7179c550c31a362f2a80f87fc5e550c23f3c5e550c20c382c647954308619a62f2a86109ee2f2a8611a168932b76ad490e44cc10b06040a35895624c8d59ad67cd872fdeb1550c22817b9e2aa18418c4a10385137469596e44d306c4a917e3dd8b764cfd5a936f8f7225e0c0815e8d7a55c917a7ce9b3242a549b366ddb766dca8d82440b0e13c6c1384302858593a43610d655188161c2caa78f086042158a560c99116fcd9f5f6f17954cfc2ac19356285caa153ca2708a954fbc63553c24d58304ac50b3ee4db922e0419123d2870a936b25544c2192851a54255b36654a6b3626cf36a8d87adaf546c27d2870c9420d563c2ab06c8982176850936558117021c1920f063c3a60e3eb162c5a737140c132e64d9f6f6d7178ac2c81130e1422818266f9b52f338462a04a448b7e3de8d7a54e8ab93654b9f776cf178cc2d02150e0c12814265f5b52f338452c08a448d7e3dd8b18ec9bf3a6c4302264851a2e2cf9b60f3184ef5b60f3184d882a4e8b2a76e36d83caa5866ed84ef25847a41894685088c3a2142c1822ad2add8db60f289e197b613bca611e88523160c1250e9060d0a136c70792c3b6383c9e1971a54bdb1c1e3f0a91a244041e8c3a2148c58304549f9b60f2985e953bd6d83c961764dc9d36668116040c1f8d1234c9b365ecf1e40585f9f3766b79b3c9c2fcf9bb76e36544c5c3b631b29e12bae11a82e162548b2204cff5b56f1f85f9f366456d5464058550a169c18f1222c58daca54230a91220cd9a76910a06f36c9a3e191b3cd943e114a4409daf8de1f08bff679b670ad12bc58f9723adaf287c22948812ec5af1e7e471b6761184422148c58336c899960448252a343850562c4d9b766dab7b58ca4561b194cf170d9346ca7843a2060b5c2c48ac3ae161e2e1d70b268f08704cc191262948b7e6c79f68542899834419684023c18f0ebc3072b062962c5cb172d5bb7526d38994050f0d3344ca184383877d33163e10f9d310a1e1cefa668b08706442847a55f8f7a35409167c54f9f37fa5e407c3fe74bc861061438bfe979b430c91636f8f7225f9f7244db2263041d32c8110a952e5dbad66b912467cd9544cfb0661052052810245dba73b2aa41e1999615330d33cccab844025629589062e1c2efac554f08a178cea9e1e1ef19d9570ab122c1b2044edc399830b0b0e144cc19845554cc5858540a100b3c27483c384f330661c2aa679b08804ac50372245b126447a50e15acd7225f8f4a1dd930ae489b3e65c35c256151309132b04450e9428d18e1251b32a14fc07d58f062d40a130ad0a660cdb2044d2876a4528d0b26cdb84cc1b2044da8523e74f3ac617e7cd8b50294095834608b76e162f2a989863f58bc99f847a50e1454f95fe34bc7e110ac50f461c1bd1ae448b64089bd3ee4db92264e95096e54295668ffd66f3785f9f2a75589100c5da146e52aa76fa89f64ac333aa2230ac231e8d3aac79f562418bb46c538106591360459022062c50b16ed5ba94b8c9026149ad94902610a7648d58302312aa44b3062c532044e1cb872ffeb399bc23c38a05366c2ceaa480b08256287ac083248d174c1b912cc9b93a6c411336ddd8856699156241d9b30ffeb36c7c2ac7872275589560c5081755ac6890e175a62aa18450bd33c554308318946870b50215870a1dd4fd677d23e152252840a3558f0e285d306c4a91ab36f8f7831c890af46bd2ae489d326d91364088444976ecd9abe55b644c12b142dc9b12e040f4a1ccd42056ed5b71e1c2c2ca4a1308a7021489163d287660d90226e4d917040ca52a342847831e1d30f8f9c6c19b142c4ab54a952e5c616295b87273a90243c22419b942d307542813126b068862648a40a30edcb34addba766ed544afab8558f461d2051a2418b3e098932232542a5671793406c3de29a03613eac7a30e25891260c5cc916e578b102c36d19306b478b7a7c48d92a7caa8309c22c4c9f2a95e2f0bd3eb478b5a2468c98946a418153070475d0a7021d1b7064c152012830b36ea5bb3362c6ea6809851830e3e46aea6813855835408571ad8ea184405911e34d01c4c21d58f560d50214a442d0a3448b78302312a4cedda576ccb872b6aa01614a1438f919b6aa04e15a1560419c67536861100e4478d54070b087563d685581062910ac18b12341312656428ff9e102308910f061d7428dd2a94edc8baa46b93a245a2140eac87225d0a0ae4e9bb02130708c4a82624cc91214aa5bb376fd2aa34c40b0935a15307560c78d78304b8102dd0a0809e1d7065d1b7040c3e3e70358a14a934b1534a26161977548d7274483942d50a10101312aecd932266c59b365ec59b17cd5d687c2a0507481863f1e10fdbb72e5c4db58941b0868d7d928e2610fad910c1e1d6fb258b0870c101aa042968f3e4d48b5a306d50ad4a911276ccbbe3df9f3b76edcbb6694b8d7d528e1610f9d520c1e1cefaa5930870c0c1312644aad0ab022d1e3069f9f2e7c2a5fecf204616644986fea79b230a326096850e0d68c1b7c7bf3e744d2764e50216e851b1172edf737589522b448f1b769d126c4895ab4a9c5972efa1f50cc229488128c5af1e1c182624c8fb8b2aa1858912b1a34b5a2678b4a5568f0e0a2060b569538f2300a5a2578b1f7cd2be3e15e3c3ac100c1240cc499168552050834f8ca6cf179a4d0c31a362f2680f87fc5e4d0c23f5c5e4d0c214384c627934308615962f2686105de2f26861160e895276e9d290e44ca10a8502062d895624c8d396ce7cb8b37cef14d0c230277ae29a18428a4608383136c5939ae44d50ac49917e3de8d7a54f9da5769ddb98bcaa0161c6479543086c647900b0c40c15a0418341b122569cbbe3dc8906e489d04e853b16ecfbb266cc90a54a5cb976eed9bb325609102c384f2b04e10c1226154ea0d8435954a205870b2a9e5c2182085a316852a446bf3a7d7ddc5e5533f0ad0a5568c1b3284cf309c232655ef19554f0955a1422d1834fb93ae48b8106448f461c1a2daa8d30b086460c593054ecd999319cb85b3cea6361ef6bd31b09f461c323042d68f06b42b42a106dc1824e936045c08706483a14e8d98a542959bb76cd897fd95101611ea850812ec5b30634a9bbb7e5c889170070d1e34c7102c21c00000000082a88031a60e1822d0a294881316448c08830a13304048dad93b27e15a242470c1518707dd31b29e15225183163c6b12aecd99264415dbb2245fab6d89322b428f522dd1b1426c083235a15681083c18f8fbc3af0c1c2942e5c6162dbda8b020d62549cf96b448d85fe752046156241ca04ec98bbe3dd0a3622a5ba7362cceac809853060e3e16aeac819855081594ceac8610490305911e55901c4c21f0260e1958f540852c10b428d722418b08c4ab126e4d992230e90a942a5db76e4cd9b0a17954ee9f851870c0e5021e3044ca1d60c2708c9bff353a2611ea0608131e14ac1a5898700c94d2c8130ac182000000001150001431ad18a44090c8c1039155329026110b462d123e2871ad428b2676dd2a77ea9963c2c32aca881614a1468f461d30606085b126e4e992a4425db76e142b2f6464e9858d870240a1168f1835895233e664ea6809865553404c2570312a4568508b460d563c4a30e181d2044dc081675c1920e853a3662c50b17695b942d50a04c49958b362cdffcd667708f0e3024b97135b29204c21168c1ea810a922c6d50ae44b52a76ed245773aa9202c235c8906ec5aa1408abb26e4e9b1044cdd7b62259aa456890b66cc5ffcd5d1f0ad1e1c89b5a2568518206d3671a14589e658a686118375cb14d0c214523161c1d2044e2c48b6d3f9adf48f85489460818b5a3c38c1b542b126469cbbe3dd0a72241bb16ec9b9226cc9d6855a04210915bb72e5af9975a1508b460d72744b8103d1873348813b74eec78b130aa9302c231c08522468f461da856810ab93a45c10328c98b0609d0a746cc360c51f1f7c70b4b972edd966449cab7711c6b9765655483c39e12a41e122d08152811f164e193850e31f1c7e74fd08d1a6ecf1e40985f9f3b576c65655c257cdad78fc2fcf9d19c6d6102615830e270a103d60c51916664591026a4688b762e5cbbb54ca8661a9954f0f0d534acab843a40a133c2a50cc39e151e1e1cf0aa69708708d42912a883322c506291a219107e75f1c3ec8982323c483b366cd8b16ee54a90a1df54a58f843868d7d528e2610f9d510c1e1cefaa58b0870c0da8508c8115645863028fc7a91a7d9132022dd8a95126d654409843350a119836408ab22cf0a3c18a468864409be3e7089d1372e46851a6cd563c4c852256081a902a3261c184b0c884a10086560cd8b1485529d462548b22642b146c58348913ec2ca92bcaa06614a14af9b3c60f852054818a046459c91201d58f18a4689515525901e19b552616461aa974b230a52a90a044e18287aa93c80f0ff55261187faa9788c3fd54cc4612c113864e1438f19246a91222846461eb066458a3322c881307619109420154851a34d91ded7983e118a440991b6b7d44611090605081c1d8942191005583147a55f16b64de8d7e3cf9dbf76471552c9184448849aa71b2a60d848270a1dac3c01d89362408a40a10350a91e3547102c21c00000000088a28031a60e1b0250e9030508c4991644012b063148813214291221e0c6840a15912442912347d490f065810c81107a55e143af8fbe2c70c8b7429d1b746091a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(0,1073758211,16,0x53a74d1d16155c9d3149bbb3e6a2a5bb6ae20614287864650143c2a0488182a5cc90c2850f08c70205391261d9a7e3cfc8a502050f0885a316897260eb438342b408d83162865856a526a299554090f0f32a048784ea50a342383825c084428d069ffb681e1e11edcf96a53f16d03c3c23db9f7071c9d2ce0d19311a945d9a4060f0d99921848c1e118e04097064c3438d4e8d34885066811a856858a150546cd99f1e95291e2060c1e1f349500f08418e041a2d4aa7f54aba18421a89e36c20661f32a903309affcaa94308818982160419e9c6a51a851afcf9d3056d529f22ed2c69550370d2b206058699e440cc2192840ad0a162ae0e0c72746bb3ee040230ecd195629589563c5d5a3567cba54a27881850787ce29403c2206340868b5291e2ea20661f269574308418a841a89ff9320661ffca664308818d02160429e9c7261c891afcf9d3252b529f12ed2c65650370cad2060586ba2540cc22948812e0c1a32d0e0c6a746b73ed020228dcb1584ac523042d38f4e193850e0cd97ad5e9d56c9c305061cb52ad529546f4dd22140eabc48302bf3aecc9b3ee0c1c34983840c0a1c3a71d147563c5058a96a5dbdc450170de89628586f711345c37d12222e1182b9bd1142c2ac5097020c3b34bc79f794c8e202e118a44b83067fd57445c2f4fad1eb462d12e4c9d38342a60818d8b048e9428d1e4b4b2028785c1832d2c8a01e1a5a5900f099b3aaeb221e1d6f5910f09f3ae0c981aac4aa101558f0829d5d75a5d10f0d48b7b48961e1e6f6910f0891baced221e10a11f8f3e75c1c7021c19311348a01e191134ca01e189a5d00f0f713480784f9da626900f08d1866dd9937c488c1e18913440f0df4448878465f3c488784284707069d3ee0c985625508563c5068577fcd7443c275d9f563d589766432b146cd0b889625492e2c80a1e17060cb8b2280b869716405c266ce6bac88b873bd6445c27cdb832605ad12b042d1e7169d18342c5aa923ad1e30e8db76e6696403c2e0c1a339ccb221e1ce65900f0b93064ddb99a5910b0aa146ad65334b2184d5ab776fa667d6c2a448d563cfb838e4e8a7068c19ce65850b0e732c885873a66582c2646ab12ac7ab146c58509152d4973e5e73a228785c9912f4e9f36f27711345c369c1a566c4b810e0c989e4710170cf22258b8739e4445c26dc1930b44ac103359d7445c2f4cbd3eb461d167110a8e3c6854c10302076e9dbbf69d4499a590130844e145270c8c11a7260ea71e2c199bb3ddcbff96d143089ff36d14308392e04591260d0d7b37fe5d450c227fd5d450c2164b8116449839fdeda2861fef751430c2851000000000000c000318c5420526081b2be3450c208e1aff9bdb470ffcdeea385c1c3463fe6f450c364c09ff5bd6470a70c9422d12146c25629386460818bbe3cedcab7614ce2c805841270c94227069c78d0a71c987274c9b6e7c3962f5a9d36d5d1d276685c78b124acaa04078400000000010001331ac38e0d1810b448c1a3e7cbb9a3ee2c1e138b46091b3ac78a1e1b32676d6203c2b46383420c2d12347858f6a6c891f616330e97c8fad84e0cbeaa5f5b0881aac49876682ab1e2d10a4c101477e3da853a7e9449b3e4f3bac4878449f3b2acaa01e195b5900f0bd3ef4e1d94e043a14606df9b7cad2c861f39be55b0987a706ab1275d9f56285a71e30d270a98226041c303365a956a566e5979174717409c2a5d8b3eb04048ee2048c1e1562c1ad1eb042c0834609386ea5db9769d9b75512bed61563d10a16241c3939d12921e1120dd8b7e3dd0a367d608183423838629dd8952ccae3681386f963710c22c4ac10e0c1c189c78d6e7d304369c187341815bbb76244b33e3ab062d68f1349dc7c0ac52b123f02b1e8852b120c5827068c2c1030354087069b6e7db872cd42b53a5d8992b5ebd3a75eed8b1165deb2238786244d203c37c91221e118195021512f691203c37d71221e114981065a3048dd5d591170eb7ac8918568c5a246a70c1443f1eec59a3b5695abb7ccfac561be999f5b08872246a71e2918b04ecd270c15c9d32d021f360c3b4385a952b36e9db74a850b067ceddbb66ec3977a248e161bdc44d270df44889384606d6f4490b0a70c15508141e2e6ba2287842c4bda4490b0df5d08938452c10313864e143836811f8f1a25d8b3e71bffababa387fd5b5d1c3adf1ae8e117feb9ae8e10636f8faa143bf3e74dd3756e35c8b1c00000000100010331ad123c6a40a322bd1b5429d687024b9b1287da50cc3c5f43ed613832f9a57dac2106a70ae4e894e3c39f5421106542c503badeec8912f0270c9c28fc09c7a20c9c283581060ab0206b912ec58738ecfb93a6cc823516ea5b91a3dd91f6450f0eb9c828784deb7d320b8459f06b47ad120860d3354e85bb16259ffcd5d4709b974fcd6fa4cc324423040c5b936656895a3c60daa14eb73e1db066811a1c2c5e9d2af5e9d2ad765df2bed1386faa57dac2204a6089428d4e3d10a0c09d8b061cfb438d4e9a36c4cb42cd4b956060a116156ad5a952b5292a634d0245c3cc68122e1368c18b13664c8eac8d7430bb3eac78a16cc19b5a246827069c0848313870c10e5b7b656891ae0e1a9f3e3d491d2050c2e1eb28d01708214e041c85d3ac20561eb4b102b09cffab294308814981045a3033b34b448d177c7b3066db9f6e1cb54a96ed4ca1d40c1708cc694d02f0d2b205098699e240ac21918206b47ad183453810e448b08dcfb834e4db70e59c1c3214e97acdb15954d0c2cecdbcb15934309ab58b4b2686134ac523042c4833ad6cddd315954309cb98b8b2a86138b46250834485870bac564d0c2285e2dac807867c7958d2b2036110ac4a508146ab1eac50b07962b26861cb16d6430a3160d304053de8d762df8f3f134c56405c2f46857832a047a7ce1d85962b201e1762c1ba154811a37be2b26861df1595430ef8ac9a1877c56550c29c2833a6eb9f4c113020e18b56b36ea5bb3328750309c2323e32a03098518206b47ad1835c08122da8508e0e1a3b7695db32a86d0289c22a3e31a0305852840aac7ab142dc08123413834723df1ed429d660cdb73e19b876e58bd13254c55ab5eb57672dd513245c32268122e17860e4418b46894e3dd8b7664d9f4e0d2040c1d2c7af1ecd9932e2286143c28810a706843b166cc2d120de993e1968f5a306ccf2458c1708c99671a56408c266cbadac98f86174eb6b1584523040fcbe9756c22e5c2eb7bd62b08a46081bb167dc1a36e0c985a2442d1eb460d98ce64bbe99234f08b5a2441b4e3c6c4189c1a604183b438d02160a76126870a3c5a557fd974c6c27579f34acd8d1e285a40a103468e8a3dd5efcf9dbb2d6897e6cfad3a36d4cbabcfad3a3550830a8d2b362c7b4389060a0a122a5da4506170c8e2030b876913185c3b48b8c2e197b4848c2e170204bb16fc79f7068db83260e6dac830b84ec418342c5ab1e5ffb46ba7845ad137cdbf3e3da1c4830e8d48142060566dd9b73e5c58f2e2289183c28810a702120c0c116851235f8f3ee0e1d3462d3a8d13480c1e10d1b2c5a650c3163e58b4ca1856891e375cb1690c214eb438a8404441810a354ad46b75664bc03c00000002022010331ad1e246a418164bd1ae449d3ed0e3810111061409c1a3066326a516ad9db16901b099b3b3ad2e361ef6bda1b09f563d58a52204b83261a1c4830e8d34902840c8c10b666c1d9b36edc2f368dd4f086860918316e0e1a3076adf4e3c2da752ffc5a4d0c23e7c6978cad2056152204844e146a71e9c323040f18da4d0c28c18b98d023d1af0658107051ab74a182460c5b838e0d183a667cb9776152d902891b0ecea880d878dac406c27047fb4aea185a1c08e8c1a0d1267fb4681385e1839fed1b68615469418101a58c7102c29830404b462d0a76ad2c6340a0b0a910942270c09c9876682b93a645091b55385be747dda4ecd43057c79d76645b3066db9f0f16325bb1e7a3160d68f5a30eb73ed0e5234341056811b066e1cb17ad66cd8af66c4c91d40c2708cc654d01f0cad2040d86b962406c22918206b47ad1834409762da850eecf9a3676cdda566ec78eb4785c658d54f0a50a1e547c03c00000002202001331ad1e1540c10885230e0c689762c13b347cdcc994add7f319634f0a3061cdbd3e09c1a1036e0c6a14e980d75b9f6a74bb438d025132d0b15295aad56d5d2d47a706c7870a4ac9a040b8400000000010001c31b838a8d1810ac48a163e7cdb593ed2c2e134ac509173ac78a1e1b3267756205c2ac5383820c2b122c7838f725c889f6162b0e57c4fad84d0abeca5f5b08816b44987a701ad1e3520c4c082477e3d983367ea42972e7f3bac48b84fad1a24dc6b2680b863756405c2ecfbb346e63810f0618be35932f0df1b8b2187ae6f8d6c261d9a36f4fad18b448d169c78a389c1a604982070c14e96a95aa59b565d43c9a5d0270a97a34faa100a3b481230b8568d0aac7aa10a810b1424d1da56ed5bab66ed9446fb98558f48306890b164eb44648b844857a35f8f7830e9f542050b04e0d18ab6e152b31bad204e1be58da4308d12a843830685271e2db9f3a9c2a6041ce060976ddb850accf8eb428d563c4d47b1f02d18ac48fc0b47a418b44851a11c1c30a840a0d4811a1675b9f6e1cb3306ccd97af5abd9b565d4b8aa40000000010001c031b43890608089c2ad1a3e27da246c33520c0913ed144e189f6941b0d92c4fb5842281821e9c1a9c2a71e0f28da4c9c2a8422060af8df693c2ac7aa108c1aa042c509347695ab162ad9bb6491bee614e3d40c1a242c593ac91922e11215e8d7e3de0c3a704260829d8b460c13b346cf860f76c5875666448b2ede57c4fb584f835a3c3865a146a8182550b150abc27b2f02d183f02d1ea0609969c7ad12146aa1628386660dd9f3621a04a408d1d6870b5ab365d5b96fc79fb11616dac6d0d843076811a1638a842a042c509aa159833a6999b2ec0c146265895224ead1ab56a546f4e7cd91d2e920561ea68d74308214ecd2c1031c89166d3834e3d3860ef4fbd1ae0c1c090e323b76a2650143c2ac48a9b2a230a143c229c0818e44987a71e8d7e3cfff9ae80785d9f5629c98362c203a70e14da9d206142e1eb8a501708839ff5320561ffaa66430880833feafa50c2355894e3c50b6e7dc98369c1876469b066408b053a64bd3a75eb576b35b552243c312a8121e17460d4214ac5894e3de8d7a64e9f4e151020c1d1c7af1ecd993362306143c29020c707043d1a74c2b1215d993e1958f56285caea258a0f08a95671a56408c266cbadaca8f86274eb6b19846250817abe96d6c2366c4eb7bd63308c4a102bd1a7dc1c3ae0c98562442b1eac50b94d654dbe99625708d562441d4e3c5c2149c2a608183b234c8116066e1c3a71a3c7bbfe2b9e16132d4ea51afcfab143c284b363fd9b5d0c2f4f9c3b736c5c5d0c273fdb15d0c275d9f33663cfbb364309185c29020c7020e1f99b38dae361eb6bdc1b09f38b4629109420d0aac789ffad9b5f0bf3e76a48eb6c57330f5b634af8468c7225c0808ecfb838e4e9930885066468d8b0519323da24860f0c4d20307876895183c3b44b8c1e19bb4448c1e170204bd1afc79f7070eb83260d6d9c430784ded3c4307842c2142c2068c923db6d73c40f0bf3e6edcd5625f9d5e34fab362c78cb73d7bf3e3cdd9b572dcdc03c00000002028040c31ab1e24fb81031c1c30666ab12ac79b16d4ea51a1591a44282220c081dba76efcdb713195a404c2ac5044e191827a70d3930253857a34ea71e2c199b375dd9bbd5f2b6ae14a146ab1eac1891671d1a313e6cd8553640c246c3b36920361e36a901b09a10f0c1c95fed2a04e17460d7fb4aea18561c50604040d63faa36d0c223feb98dbc26191a043158a560c48ba8f4e450836f8f6a14edc7937fc5c550c23e7c69b8c6e2066152204824e0c5a71e9c3250817195c550c29428d94c813b16e8558106861cbb522844a146b838e0d189ae44df1ef46b50af4e393074c9b6e7c3c38c8edc79e94685563d58a36dcfd438c8d0b080d9026c19b872c5cad1af4ead7af4eacaea22850f08a68113866409c890af46bf1eec5830e7da1c3ac8d1b2d1a3586f4ed22140eadc48302bf3a6cf88687191a080a9d5b71adcd91b3ad2e66118a442b1426fa65657c2a448d6870d0446085c59b36dcb88c2890f0a81029902352bbdaf68cc26958a522118216246343811e8d3e9c79d4e141d5bb1aecb97d6cdae5615220509be98d95f0a9122ce024a106c3972eecd90c289170a81031a043933adaf70ac27168c52212841a24502762cfa71e9c1859f2ffdb36d7c20c6cd9bb6b22e2e148106270617fdafa57c2345b9137c7bf3e76342abfed9ae1e1767da1c3a9c2bb160dd0a08c811a361eb066c58b99af4e9d7b3624cc531a2309183c219902502840c12f46bf1eec59a6a14edcb1366c6c0885024e18789c69959570a912366c8fa4607840000000228004c031a21409386129c7a51a1440c762dd9a7a74c9f360c3d98d1a258b7776c69959c2a448d36dcf8864686020f583350a65a9d2ed023438d0b156060a57af56ad7b762c439b7ac88e2e19112c8170df24488b845065810642bdc448170df6c888b84626081958a122f36d6443c39deb224615629589169c30310fc7bd1a70dd3a96ed5f344fad8538f142c23d389c303726ccb2047ce850ec8d16a952cddab75e2c183429f376eddbb30e6de89238986f6912c9c37d11224e11419608190af711244c37db4224e118a840a4e18287cda5d10f0e77b4889853864e143ab140d9027e3de8d122cf9a6ffe6dae8e1ff3757470e77caba3846ffae6ba38428bbe3e9830efcf9b3b55e5d8d6a1c70000000010001030c6ac48f168818a86ec5d3066d91a05365c2a1f7122b0f17d0fb984d0abe68df73082169c1b9362538f0e7d608481960d1816db7b72244dc09c30fc09c7a40c166a71e9c283540850cb021e8d722458734f4fb93674c84390eda3b51a3db89f6450f0eb9c428784ee77d31078469f0aac7ab121050b334cd83b70e159ffacdb4709d9b9df49a3e1eb3be92b0c910942051ae4e99562558f142e98336dcf876c199026468b17af5abd9b74eddf13ed0d86f9627dac2113857a3538f84285836409e9c3476e5979361a90000000010001300c6c8d22142012706ac58f872d10a0523ee184e191f7121b0d5246fb9841281421d9a169c1a71e17495c549c2b04240a12f95f715c2b47ac10942ac08346093962a5c87273962243c2241bb16fc78c7a3528508c811a7a70e9b3e183dbb161e59950a1cdbba5f23ee613e1558f0e1958316a05095834644af11dcdc0ac50fc0ac7a814266a71eac48316b068c0e19a857a7ce88a811902386d91a2d72cd979766bf1e7ec4389b672b83610c1d9026458d2c10b020d1825a85a60cd9c6a74bb1325581860508d6ae9abd9b36ecc78f2b024182158a1e163c4fb048d8400000002808001c31a4182158a0aac7837a3448b7a70e9886ec5b3066cfd132118912b56ddaab52bdf1c4f8f86389f185c37c713e5e18e27ca270d91c4fb98520c10242057a3578f3e70e8a16ccdb132c0c11b366c59b12a26d0289c22b18d5407c31b8810361b648d01b08c4a102ab1eac50b1025e8d7a7ce1d376ecdbc6f8df4f0af1e7ce8b952aa758cb1ab8528508e0e08176851b3144cb12256542148c5b3360c386ab52a558d0f6710185c36654451230b845381025c1931656897a646a4182c35bb70b18d940bc31b8814261b688d02b08c52204a51a9c78a16e0c196e7d3860e1421c3b1a1db6e7e8991619b872acc8b306ccd97af56ad7b362549531a2289185c219a0450304097a35f8f14ec59c660cddab12e5c6c0906044e18789c698d94f0a9122e5c4fa850b840000000288001c031a41811386129c7a3160c40a7a35e9c766cc9f3a143d98d1a158bb6f6c698d9c2a448b3adcf8868705040f58333066599b2f61a1ca264ab022c0c1464699166408992)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(0,3221225475,17,0x14a95244dabc76a14a94756e5b91264c506d64430b0b9326335d10c2c2d4a9436e98c46964440b0846a15a942b23b697442c335a852bdd2d2c161ef0a5a0b0941ae4eb83831c897020c9863423ab1ed42986a50abb326c597a6d98c86964480b0887225c98331376d6442c335c8933bcad2c161df09560b0981ad4eb43831a856810a94373a6691382c39cc89c161363938f4e15b952e8c5870742c58991a9d3932c00000000380810131a70a3c6b9126cbd3ab22c8982e1c09c78d722429b8b2f01bc0e4d894e3c6a70a5c187787463408d0a9c3252dd397269cc8d42c7881e1c2ea0f0f0945a1420c7071c9d4e1cb8d1ee448332e8d98542150b5438554a15264aa74e2c70000000000e20044c6ac48f1ad429b2f4e4c7c01558f1aac49b8b6702b1e6f02b36ac7891ad4297062de1d18e04383270c15af4e3c5a732548d1e407870ba43c3c2616891031a1c6a7558b36347b50a0cab62e521aa168818a4c393044c1c31a2c0ab566f4aa2608083862edabd3aa9c2834c08386851a1238d4951a1c2c504071d1438d1e9ab363c22a1c2c50589112c6a8b0e0e1a302a48b1eaad3a3d60e1a3272eb1e185847ccbac1858474e9d75840b0aeb1e2858568d183e65d6382c33ccbac1611e385cf9d758f0f08fb7336bac1e136a8d0e9d3ed5b0000000000c00000c6b4eac3864c2b36a8d2b12a840d18ac7aa1c2c505080c142890a924ab367ac89220785c991cac5899562840f0cad2c80986fa25584c26159b16b44ac10b0e2c1c34ea71e30d0a089c283454ddcbaae4ea70a3dc897260cb6b22805865c8cae5900b08c1ee449954395087460d4e8db5910b0cd7274cdf1ac80586fa23582c2606ab12a840c563d50e546859b15127249f565756444c32dc9b32b449d58716081a305461c9c7a3161138506083c34749d4aa8e0e260839c087064c34ba280786548939deba21e11a30738106158f5625d99373e2697403c331c1c31134ba01e1ba88970f09818a842b123558f543959b14685838a96a4c79ab8ba02e13ae0c089f238ba02e194e0d18ba45cb170c8e2e80b86ea245c5c260daa348818a582168916b4ead1e30e261c342a6080a1438916953bee450330dce2281b8400000000000c000319d38ac4aa10eccba306cd0d189c7a61c2c5270a9822706981070c5cb56a566e56a4f2ccd8adae81e4e1562c2270e3fd717406c32b8d20161ba895c4308a4e0c3ad1eb072c10b020d12d428c0418e1b6a74d17a6da9d24721a590203c221589562859ab4db4b201e18f3b291a590c2302ab1e2d30e3488526080a9446da5900f0cadda590230ab12205ef744b21845271e9870c4e1530434981070618ddcb311e45b3627c7560c5ad1eb071a12b040d181aa046a15b873671a9d2e5ab52ad4aa5cbb2a3cad2e5858701b5a247d9c0ac79b0000000005a30000c6acdab1e2418b86a85a2062930e582068c6a1530708083353ae0e1a2f4db53a48e548931f02d3ab0e054c1068c563c72b12e040b7428d3b8f3a7ca000000000840084cc6b4eac38a04881a302ab1e2e54c931f02d3ae0e051aac7ab12305b8106930e4429304054a5261ce04270a9823a14693020e0c31bbb72243a48e55ed1a5878701bc0acd895c3c759566d589142dc08340e3c3a72b01ac0e0d0836b448b9c287ca9564000000000000c0031ab1e6f02b36ac789166a559c0ac79b16e0d28122110a06987020d1e4c7b2acd8316b448f950eea25883c20c526041960e582020c1b12245954a3ce1e8818214e0d2c1cb040d181aa0438d42b70ed4e972c618992b5e937a54d1496d74490b089542150b146edb6d2e8858634e9f9cadae8e11a3022a1c2938f368c5a70a0e9c5d9a5d10b0cbd9b5d1270aa102550b14987271e353854c10da70618107345eed87b6262875a44e230c54c1c32d0a2550a1d662ce8ca810aa723ad22461ba489d4708a06981362e1960e5a3c39b5a256851821a041a68eb4385abd26f4a9a297224c6c0b4eac38902841a307aa1ce44aa10a858a36ea34e9f2c00000000120012331ad3ab0e09542068c08a870a9736446c0e4eac381062a1ca840d14e449b4e3d18b4e141d3969c7b9129c2a608ec59b4e0c3020e68bd3b976ad7a72e348dac5078701a5820758c0a871a000000000a530000c6a8d2a1c2010a84ac523042d38f5a24187881828d18e4e9bb9762c28d0a94bc06f0393624d2c113c58a4e3c703a68a5dcd985058701ac0a8d085c387d854695081629c89372e5d80000000000003000c6a871ac0a8d2a1c2051b976302a1c6853936a4409462d38f06083c6911ac2a340852c103a5c2be99230b082169c1875a3d6890a3464589165d38d3c723040c5b936b47ad1234607aa14eb60c5da046870b19a54eb57a54ee5db12c8db4461000000000c000000c69c7a61c2440d189c2a6088c5a2140c1070cd4eb4386cd352ed0b3132558182842a31a952ad5af4e5cd9112c922561c06960e14b042304305a71e0dc9b722528d4c183853af2ad8951a1cdc0acd89169c7a7061c532046960e58202ac1a31248d5c448130880b624498d3400000000c808404318fc09c785ef3891130a70a0c3aa1ca810b146960818e44bd1ae4d9d6c18bd5ab6e44a5838660e2e88987ac285d1c23054d4e3d28d0ee0439122dc9b70682b60c5dc9d30702192d52a56aeca6cae2a909861d39aac49b16753831f2a9ba37081ba3029608186930e8a353024a14386491a6c69b29e4881619634840b0c6e34205868963102c26159b342e894f244c2ac58a12b04270608787583960d1937695c5c4c2366af953655ce34b9f870ba85cfc26159b342510304b040b9c287ac1cb068c9a9c7c51a1c3353ad429738123c78f191c69b2644ac0acd9a5870c19582062b123958a16117dbcdb58f0f09b1d6ed4d8d5302c107074ac0b0e0e000000000044880cc6b0e2c1c2020c5624c19566c5b2348850288b46250835a9d1e141c2874f76d6491c363ade9592c2a44883368c3a346c58a89123549b2a55ee34b1d870be858ec26159b342e8896243c2ac58a12b04353a7138f1c9468c0a9379561c4c32ac7881e1952a6cad2c409877c25584c260eac38acd9a562440bba58961308a1fbcd2ac2611d1468c4a14203a6ee5b9126636d6442c36298d6202c2a448833be11ac161302ec589763addc6d6c2e4e9c1ea873912a85883368c0a376ddcadf36d6230b91221c98326d18b44281b234083c3475224594b042c1c3463cc227050f0fb844e07846989221850f0cd9224850f0c4e34287868922143c26159b34256085c3c77b2443078560e1a31a9d0a7254a9ca30891203c2e0c98562559b1f1e6c4d1e407870ba23c3c260eac38acdab12b068f4814608349870417085038f0e3d39552628eb0a5c230981b2387902e1c2e90f1709858346353a71589106d91a1e9870b44282a60888182a9126251a161d3952a6cd0000000030221100c6747cdc07558f13238896461c025a9d4e3c2ac1a21d997460d75bdd12585d1a563c51b172a54d9b2b02b3668ea932a0c0958344271e2e10a4e1418c389872608981070d123a48f3513c9103c28edb23408cab162634a582191a442961c04b070d6a7699b1e301846a15b876c18b962ac6bb7db05d2470ed82ea23876c17491c3834ba2161972f6c17511c3838ba2261c2ea174708c7274e0f54384aa10a858adb3c174709b35b6b82e8e10a136cf05d1c20c107ac18bd7a70e158eb0a52470a9122053b342cdc689170bd4447c2b0e2f1e3462ec2444e0f0e17c889d8458cc224910f0cbc225110f0c4e22707868922443c231c9d3825508746cd617c49238551a162938f0a3ac589d84c89c4611d57cc1d448c2e44ac1a7560e481464ec224440f0a70a3e5dd122787847ac1aa04a40a3150e542dd1b1420d3438101d8b16aaa8c24448170ac1a31c890ae4e9ba7565e0e36891870ba46d1c2307aa1c15c9d722550b368818a10d021c64681076c19b172c66c57b166c59891960e19838da2461db091b4708c9aac7a91a2c30910e851b34d02076858e57b172c4d972e3612b490784246c03800000000101202331ac1c101270c3c1a916a05393627dc29954c2a44ac083440c35366cda71a34ac06960844287024e1958b06e4d8f12d020cba34e078f12c588d0a6cdc0e4d8f522c483583550a1cc811a10303b60cd02343858cb53ad42b52e56818295ea37a95524975744913089582160d1876ebae2e8898634e9fac6eae8e1162812c1c3138f3a946a70616ac39d2960819138ba2261dae8974708c14987271e2d3834c08ea70a18207385edd8776252871b44e230c34c1c32b062560c1d661ce8cb020cab138da2461ba489b4708c0a982362e1950e563c39d562558314219021670db2345abd46f52aa49b224c6c0acdaa348818216287ac1ce44ac10b068c3af234e9f3400000000420042c31ab36a8d09542058a04b070c9736446c0e4daa340852c1cb040c16e449d4e3d28d4e0c2d59a9c7b9129c1a604f469d4e143040e70bd5b56e9d7ab36344eac60b8701c5420758c0b071c0000000022470000c6b0e2a1c2020c88b4625083538f5624287841818b14e4d9db56e1c48d12a4dc0770393a24e2a113c68c4e3c705aa926dce985098701cc0b0e085c387d858716081a31c893b366d80000000000000c00c6b071cc0b0e2a1c2061d9b6302c1c706393aa44094a3538f0a103c6911ac2c381062a103a6c4be9962130841a9c287563d589062c543850e6e77d268f8634f1c942051ae4eab1eac48b141e98336d8317640991a2c66b57a70ec589511e353a1530458307599aac7b50af469d56245083952248953701d563d60d1c266cdc0747cd00000000000000c0c67558f12b06ac1c2063cb3238612361c03b02c1c2138f129468c6a7429c94a26ab1e26e4ae9640f8700fc0ac7893ab0e0c8a344261c942847428d0b372a54b892aa2c382061b349820ea91254d9b2b02b3668e89583444d912b02b36684ac107560d1c30e4a9d2a6cd0000000024270000c67561c566c4888a3461a4c3820b4e3e10a4e141d37762a4498946858db2c81f0c6e36a918701d1f1b8daa3e1c07558f131b8d964610000000018001b00c625a9d4e3c2ac1a30e261c205a2146d91a4c11103041c35cb2f2ccd71b5cf270a9889c32c08203ab163ec4487eed9cae610ec810634b042c08344b50b4c18c3671a9d2f6ec3bb12a22886983ab062432c183acc389d6fa44de10cd42876a5ceab12ac18a1150232042ce1b6468b3132558186050812a152a546d5695595324c7c0acd8316b47ad12345381075c19349872604906054c1c3428e8a3cbb689e48a1615a34d39322563c5102c31b8b081615a746dd446b058462b12a842a1ca8d0b1e28282a50a1cc8f73889a2610000000000ca0050c6755891f6702d1e7702d3aac7890a362ac1a9028c4c395081629c193498106666d9836e1cb84385ab52a95a954b31e546e3420586ea23682c2305d0e1e4898640c542c50f4c384b810d4284660c1370e19a9d38ccd9a2eda942871e3f7bdcb27847aa1ca840516e8d8a952e54ba8e0e2608a060f1c24454951244cdef6963b0ab1e344858fdef234b610ab878c1ce041c953bbdda588c2ac48f8fbdcd2c7e11eb06a8129028c70704261c105d493444b121e112e041c9f744b1e1e11e98704931ecb53a146ab1ea872b12a840b14ccd83355224c993bdddc588c2b448f8fbdce2c7e11ea85a8128818a706840d6a742c78f748b1e2e15a347859529c1a108c5a2140de1d189871c4c101570e19b972cc4c95314a956aed25c6d28985862d596b449d1a6d3851f32abc3b102bc3031508147130e862d304460c386451a5c69719e4881619635040b0c6e34205868963102c26169d383688cf242c2b468c12a84270a10787543950b152f68da5c2c22e5af992e65ce34b9f870ba85cfc26169d382520508a840d9c307aa1ca858a969c7c3161c33336cc197340a3c78f1a146a562649c0b4e995a2469868715084830d0e14112c6972644cc0b4e9c5468c19542052d123968c1abeecceac78b84e8ebb725ccc0a8d0e000000000050a030c6a8d2a1c2052d1260cad3a35a1c483020284ac523042d99b1e141c2854ac598d61a1c08a062a1c24446b11244cdef6963b0a71e3448597def434b6112b878c38a840eb13bbdda584c29c28f97bdcd2c7e11eb06a8129028c54384343810cc693850b224e112a840ebbbe0eac8e13ad0e049726ab93a9c28d1ee44b81064c33366918b140d16f1ac3858778d61c2c31ac78a161992e646e2c405877c23582c26169d386d51a5a2440dba48d60b08c1fbcd1ac1611c1779a3582c21218b148c1820f4a1438fdc89a22e148102db32ecd8b14ea54b952e2c8d22287842a608a060f1c25c191117091a445c2163c595852d22461522440d48307a61c90284b664598b1667c4d22787847aa1c244459226850f0858f744d1e1e11e987240a10cc59224450f0858f74489e1e11e987240a125dd11e5078570e1ee44b81064c59931e4891185c2902051aac7aa1ca84185626d99162999b066a2a59932728c24448170b832616895a747c7972387902e1c2e90f1709836a8d2d3ab44aa163d1031420e261c3620c0a98202a50a523160e2d599325cb000000000c0a0500c66c7cbc06d68f12a85887a65e1839bdd2283e1787168f18746cc992e5ccc0b4e9c36a4ca8302550b109c78d88302c59756644eb4a238701c506042d18e4c9d123599b4e3d18b4e1418a349872608981070d0a3a28f2d13c9142c296eb43810cad1a2634c5421a1c483151a08a870baa7599b1e28282660db876c18b96ad4a947b32e3c59a90604953301c1d3300e707044a000000000500a300c6d0e084c3822d1834789462d10a30ccd83972e5cade33c90b0ccf779630b09c5a30688123cdd8997512469e118e8d9854205261d0c5a6088c18734083478b1e3d9b33264ac06930250287085a3158b12d0e18666c7831ad0206ae1cb350ad4eb132d4b95295ad54b35aa3ab32e1b4ba07938568d049c38feda5d01b0c6e3480986ea23690c2313850eac7aa1ca842a042c4b306282063a70d33365eab6ab512c8716408170885a2568c1a72e3ae2c80b863ced227164308a06b478d4c38e241898104a90a7cb5a246ef1b8b2186e923590c2305a71e9870a4e0d30238982070a18edab309d43b3627c75a146ab1ea871c12a840b141a902660db873a6999b2e5ab54ad4ad5ba9323c6e2e6898701d56247d9c0b479d00000000118b0000c6b4eab1e2428d8ab06a40a3130e54202430e8818b1408338347199b2f55b55a896648931f02b36a8d034c0858a5a3c72d12e040d7830e3d8f3a7cc0000000020402070c6acdaa34a048816281ad1e3654c931f02b36e0d0316b47ad1234538107130e483130209526261ce0427069813c18713040e1431db76a145a89665ee1a58b8701dc0b4e895c3c7595a756891835c0838163c5ab3301cc0e0e083aac48d9c307cc996400000000000030031ad1e7702d3aac7891a72659c0b479d1ae0e28122120c0a987040d1e4c7b2b4e851aac48f9916ea248c5c214626081950e542010a170a1439995d4183618f387a40a1063838a872a102c506a408d3306dc3b3365cb18ad5e942b3665c57ad0e044e1568d1f6262a1cd023c18715081624ed58b265ccc07150e5a30788993301c1d30000000000000030319c543842d18b47891a765a998a8708b9238512361c03b02a1c20e2d3a3620c129c7859955ecae9a40f8700fc0b47891a7443438906261c90284762cd8a7566ac59a9060489a2891b0c4eb4a138701c1d13ad28361c07150e1113ad144e10000000024002700c621a1c4c3822d1834ea71e25385462c533360cd4b94ea2cbaab4e891a6cd270a3eac5973264bc06d51a382168c133264bc06d51a5a2441c5a3078d3b2e64c973000000000606c00031ad3a7151a12206c4186d38f0a2930e862d304460c1070d6acbab32dd6973c9c2a61270ca81080eb468fb10a2f7b6b1b5843b40818e2a10a810b13542b30628e9a666cbddb0f6c4c84a22a60eb42890ca850eb316179be523b84333061d99736b44ad0a30434094810d3475a1c2cc0c146265895211e3c7872d10a055ea4aa956644e1e40b870ba23c5c26158910b469d382991a483130e08c883628c8116b366ed4952b01a1d2b00e7068424181254ac09820e5030432345aa46e30793840000000044022c031884c3920c08c8d322c0958a38b468930d4eb528c4831325458f0a1a5cb976ec46b166644e1e489870ba23c9c25138508b469d3819916503150e10c883a30c811aab56ec68d8389144e1c06b02a342072418137c0a245c31b00e503043408c8d16b11b8a1e2e100000000101080b0c61150e503043234c8b024e18e2d1a14a393ae4c3120c4a9912287c28c9e356be348e1f0b020906144a542059e3551a5e3c754ab56a6f1b8b09877c23584c262c2c10f0c0c387528d0a12c58ef7c298f0a91220cd03051910ae5591a2c2a52b956af8d238bc2c08281861499102678d5e3c758b366c771b8d11876c23688c252a2c08f0a0c387548d1222a54ef7c258f0a50a10ad02861910b664d54a956c5998f000000000c000000319d389c7a61c946a4182440508c4cb030436c23892c2c0814b1be11c496130c48313256c2a10c883a316cc9a15513046441b14ae54b068608587666d997660c913)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(0,24585,18,0x54a952856acd6bd14a06e993e943857875d1a3c1a8dbbdef59bc9613c6ee9f7069e9d3366dd6a286c949101c32c43080e164085ba14f063810240866a15d1e3476f5f5f63ca9e261f6c9de3f085163dc087830f3834f4e996e1db9f666c997315ab57b16fdeb3c12c26cc3e3574cbd3a7ec59af66c4c58304090ed429d7c7cd5bb36f0b21544c2f060b82144bc3a7dd1a30c40b336c4c933c1acdbb75acdbcf0851270fdee784b8408b74284b810dc3867478f9a317eddbbfee6b9e261db39d73f0864923dce5844c225608189c3071e2dd0a6205c18347ae9f334cdb53ad42b3265c8843856ad4ab52ad16f452810ef4fb83066cdab51add913c80985e0c4a0538f161e1061479e9f336eb5a842833c3c7dc1930c813336c8d130a10e9c2f5ab57a75dad4a2940dd32712840afce877468d9f952ad58b366bd913c81185e0c520558f0e24ebb3e71d9936facd9a9644f265e17e3d48150302093aecd9f7065c1c302c44214c8132344cf06b3668a1cdd6d0070decde6d00709e3972b67120303873962401c211d0a640831c7478d0902d42bf3e74ddbb974e3d3a7ee5c7c79e9f3b7bdcde550c31a344f73790330fbc66f21844271e30125021fddb3790c2182fba66f218421eba7de9d386ee5cb752e4679940b130caf2060985488131408789e5d01b0ed2c4f218438618d428416e851e7a7cefbc38ca185cca91ef0ca05e1f78650330fbc68ca18420f18a408b136043a147ae9f7a74e5cf78cdc430bd3a71d1e767cdb20468cd1b779f3f3e7aca16a14ede772a244eb6cde6f0860ba6763cde108ac7bc18085da147ab7b9aa303874ce5541c21134af73be71b08b44281250815f8f6e1c33f3c7ef3c3cf4f9d12e041c3766dd4ac86e5129848386588c181c2c810b74286381025b870c11a857478f9d7071d1b3406f3ea972dfb7bca998635ef3261786fa2178cc224125029030516fc7b70ee040c08f4ebf367cf3838e0d19317adbef71799430bd3ae0c1c3279b9f666d91a265cad4a95ead7ad56b57b3044a5021c3053c7d99b6468eb1324edd9b75add9cef89a2f0bf1e245c214c81067c78f9d356add5b76b3be164bc2fc78a17044857a74f9eab22b420ce8f0a7225e9f3b22b3a3d0830a82242b2056041a6204cd336cc9970872bd6ad5edd8b3633be1547c2fc78882144bd3a70dd9a966c5cb754b0963e15e3c5a8143040908d429d7c71d1b341c31e3f65a9da66cbb102c49b1325581822428d1a356bd5695de9f38752840e16c5aaae6c2910242bc3a78e34b0863250e903055224404aae655ff7b8992b09f747852916a44090b7e3264e1c3489165711e561522c509982020f7831e1e7a7ce9c6408d5e7d55a46db0798530ed858f298443f1e906024a1d2060815f9d3e7af55b51a7914185c21a37b858c8387dc2ca0ac2a45890490304783053810dc3853ef0f3c3a72f3494c815b16e853810dc3843ee8f383868c33365c09927469d7b17bdeb0792c278c5d38ecd3d3a7cd99b166c59ad5e8a1b12c440c0e1640948b7429e0c10240870cd42b408e8f3b3e74e1b3562fdeb15effb63ca9f86358f3279186cae178fc224125029c305762c78710f06340878ddd3ef4e9cb17fb7da653c2e6e4bed9513330fbdb2aa785205083c62902a45893c7ef57bf19e653207c32bc99e3e1522c4c5021227944c6c3b4b13c9e108187876a14f3d3e76b420ce8f0a117ee9f7a74e3204ecd9a3346dd9bde60f309e13cf0e1d3f79f59712bac1e614c3d6163cc6108fc7a8180948b50284097e74f9ebd66b7b82a303877c25541c21d34af70b241b08844281250e15e0c0cd023b1624fbc3cf0e9c3766cdead12898c0e1c258930708474299020cd429f7479e1c3a25d1b3406f3ef707944f0fb83caa786347f707984f0fb858f278440f483012502943a40c1423d3a7cf5fba7de1d3979f3c3879c9d767cddef7bc1f4f0bd3a7dd1e7071d1b3464c13a3450d8b16e44abf9d67980e11e0863408e853a3c6ee9f3472ddb972ae6141e603846021edc3ba14e8f1f7070d39366148b52204813366fc67d1990234d0e04ac18f370e6599b6e7c9b53ad42972b5ebd7b166c56b1670b22688c2f060911085320419e1e3874d5ab156c5ac2c859230bc18284411215e1d387aacbad0833a3c29c897a70ecbace8f420c2a0890ac815b1669881321cfb3364ec58b39e0eae8e1fb5cf0470bc3c7ce9c3562d6783cba587ddb3c12c2f0e9f3c71a58bb736cf0b14c31f3c2f507c21df8f7429206481461e3f9e0eaea61cf0b14230c7cf0bd41f0877e3d20618fcf1f7226a853a2025f6f7f6cf05cfc3133c2c5c4c211e0c74285a70a3c3d60c7bef73c14c3f7b9e0be1fbdcf0470fdee784b84087fbddb3c3086fbdd73c308508f8f1f6f7f5cf05cfc3133c2c5c4c211e0c72245a70c3c3d50af0f3d3e74e1a334cdb3265ec58b35eb57b1673c21449c3f7b9e12e102ec5ba14244070cd023a3c7d9933668e57b962bd8b9ee0a183e1db0914330864f2fdc25847c22578b1e9030418e850862043ba3668f5d387d89332d4eb50ad4b95a0608d7af56ad7b362b5a842833c3c70ddab51ac5913c98f85f8f4a0520c10121061479e9c766ccb2041c29d3ec8d13a346ddaaae6da916242bf3a78fde7cfcf9eaa85c893b79bc69123adb3797c2284ed9d8f2f844271ef06020f5831eb51a7917185c21a37b9dec8387dcefacac2a4409049c3077e3dd8b14fcf1fbcf0f3d3e742b40870dddb9563464a1c2560c14f1fbd19bcaf3ab83852850e12b063d7234912860d84346437ca60e0e15220487481920508fc78c7e78f9d8c9b8da2181c29c287ac783340872f4a762ec087428e3a3cecf9b6408d013366d467d19b873ed0e04640ab063c6599b6468997a75ebd9b15a8a1b172488c181c2c812916a050c10240866a15d1e3476e5c597bca983e1f6f91e33085762df8f1030f3b34f4e990e7cddeb0fbdc5e653c2f4ebb367cc9e64689d9b919f466408d373e1eb063c65a9d6a14bb408d0e1560618112052855a346a55a9568c8b74c45080e1640858a7831c0872240b70ed830508d8f373e74e3336c8d19265e8d36b46a574a1ee9f38942010ae4eba346ccd1b766cb8b6a458812f4e1d3f51acac2a203865898541c21a2873a942846b1affbbc4a8d84fb63c192874a102df891278983c6c364f11e36111085250e182d92aa20385285083de0c7879e9f3a70d81a97f77d6553c2d6e47dd8553330fbbb2aa785409103c62502943853c7ef5bbef2a99e2617984cf2f0d2f267978447513c99f845250215e5531c4c2942871e2dc893cf4f9db5085363c1825fba7de9d397e53b17685360c79c9d767cd99640991a27468dbbc86246bf9ce7980e11e0863810942057225c9d386ee217225a853ae0e3a36680b70ed83363cdcf996e4cb953152a55ab5ec5bfb9cf04709b3178d3d32f8f1fb16abdab13160c10283b60c79e9f336ed5bc2c896130bc182e10614f0f1f7264c3204ccdb2344ce85b56edd5b56f3c21445c3f7b9e14e1022c53912e04370e15c9d3e64c5fb76effd9ae789875ce75cfc215248fb39a21308a58206270a1c78b72259027060c9dbc7cd5336d8f360ccc9970872c58b77ebdfb11269561c4c21227d9c4d9f87ecea888c2ac48b18982066409d0a103c3b50a74dde3ef8f1c3562ddfb15efc49a55471308489ee70b67e1f73a61230ab142c62508147876c184391278ddd3ef4e9cb972a47b134a40e2617428439121db0608d429e7a7cedfba7de9d397dd1e7275d9f36c811a6204cdba8e2edceb3c2c630cbcf0bd82f08b7e3d40a5025b061878fe783adb1873c2c604c32f3c2f60bc22df8f502863f3c7ec896a14e88097ebf59e0d8f85dc8cf0b1b23088783158a562458f0ed831efbdcf0570fdee782d873c21445c3f7b9e0c61f73c2c730fdee78498460842240fdeef9e1843860bf7ba6786108f8f1fafce78363e177233c2c6c8c221e0c5629589163c3b50af0f3d3e74e1bb772a5cb71e69561c4c21e3fd844c1987ec2a88bc2a04881e9838664085ba1431a850876f1c7478fba366afdca972dc79a5547130878fee10b0661f70a612f0a814207a50e1588116e448c6c1823a347ae9c3ee4eb93664c58b76e3c5b4d8f4214103596a760890ac8131022eb873e6191a666d899276efb63cd4e996e7e99b664cb9523568d5ab46e5ab512e80a0e1891206140e1ce9890070884e3c607d338900708414e44bd3e6ce5ba92955311420386888c281c23058a7021c894a1c21f726dc1c300429d32d8f360c5e9d8b35ec5977454811624407a811e9f3a72e5caf62e3caa060f85e6d0308c34bc81846117d44f206611494085795407130a50a1063912203b60c79e9f3bee8e2a8616b1a27ba2a80f87dd1540cc3ef1a2a861103c625021c2d408d831eba7de9d38668ddb8d63250ed83250814f1fbd5dd6d51c1c2942876c18f5c5886349118303843250e15409111e2874a1423f1e31f9e3e765448c943858418538115021c037253811685360c79c9d7070c98371af373f50e363c11b876c18b95af56ad7b762d58cef8961f0bf1e2210614f8f1c376aa5ab172dd334458f8578f16a048c10282360c79e9c726cc870a74fda6c7a99b2f6ec588916d363d085070d65a9d82242b10222a04394cb9b6264ab03045902644d91a217ae55a0458103162c5aab5e8d8b94c86100e192230a070b204ec58a1821c89021c2b408c899b32c0890a346d55a3844a260e18f1309940e1b29893070881e906250e11c890214532044dc9b33408b02060e9fb16ac5aa356246b22288170d3114403840bb16e44870af06320475d9f275ead7cf0851170fdee7853840bb16e44870ae4e9f664c88a106ccd5787681130d083408728d7b962bd8b9f60a183e1d70914330854f2fec26887c22978b1e9028418e448864083b93664ede387e81822c89b2206a8d3a362e217225a853aecf9abc863c6b98487980e118087bb16943857225c9d3ee8d18026ccd8bd19902ae1cf9864689dc6a7681822d083408d0e156c79b066c5ca16)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(0,2105353,29,0x161ed8b166cdc757181424a050c973a747be174b1f08782154810c305d3ad3a64f8a1753270b102981070818a28184dd12542c53f2ef8b3f1ef871e2226e5c9d2eb53e5d6963b0fdcc8eb5843112d5abdf244ea9853026044386645892c0824756a73a7ef244e99853020e9020622a0496744950e14fcbbb26fc7bb165063f3c6c8083e6ac58b56ad28953958f1712258eb640b86526041ec85d205c2a408b0ab87869811f161cf0a097831f9f3c6c95ab4c2956665c9c489a3ada02e1a498107d21750170b1024c2b62e1aa042d495027c587117851e0c7e7cf1bb56ecdb9d091020cac78b12f0a3e2cf063e1c7cf5ebd12122041a6046850b2c183af4e9d091020cd0a322630b568f7d911c3e10e5a106540960c542c73f2efc79f89a58f3a26109091020d12a046c18b4498117067c5873c28f063f3e78d921440459b36efdb757d997244d58a1e2ec3ab75a44efb3bda2f08e7e3c617605191616c8992b6a5881273a756d2889a4309684495020cf0a0c563d50e162883ab75a77d858d118473c1851997645991026c6b77842d2384a332ec8b13adc670b48e12ec0a322cc89908215481164a75b9d5b7ae2693c25a112540833f2e4c7a818a872a162841fb76e44e9d12c85d204c212085520430f1142b4e993e285d409c2c40a6041c2062eac790744950814f0a3e2cf063e1c4c5be3e788899d3a75e952158916be526041ecd0d1d69023090cdd44f230e713a891853020ed8bb22049d9322ac48b1129302582023c285830f19224585329d690242c2c8902037eb7da3ad2184b566f9deeae861a6443866458917764d58f1641e14581048c50ba7df8963ad1c461b2274e23092289c2a6045d3160e1acadd388c3656eb8461b2b75a230d95baa11878b2b748c240914facadd230960c3eca9d388c2ac78b98104ac182075e9d397c98cb022a04225890eac58f196266913a8198465408d0a109ebe4cb13a783840a70a982272e1e5891ea8588933e58f12a85aa100831693627df535beadd6c9c2dc99689d6d7270d713a8138589126b86262c180970ea8110963c4aa16a840e744854ead5abca977d911c46158304884c083862578b0ead3a7cea1be912c86120f0a2608313020e1af0e2ce890a7e5dd937e3dd8b3f2144efeb74f230ab163c4887831f0e7429f1f3c6cd1c7b6eddabd6af4784881069e1db972c4978f1c2ad2b953940c111e3cc9498104be174b170a902202ae181a7877c5870924ce95660508478f529260413785d4c5c2c40900ad8a06ae1cb118dbdef3a3e10f091020d1eb876c18b128f3c3ae0cf8b0e14fcbbf1e7898b9d3a75e94b252604105cbb34f775a4cbc24f075130bc3844ea25e14c0823628c899222e080b502444a4c0978b0efcb960c3c64899725db53291322498302024df975e1c7ae8f7bad1c5e1be274e2f0922e902a604983a62c1978f165020992ad78f172eb5bfb7a1d270932cfcbaf0eb830fbe874e2f0df43ee9786fa1d68bc37d0eae5e1eefa1d2f093245febe874bc25834f0ebc78b1232e566949302081a122054b775a513c2d8b934c093040c5a8b4c2c754230d197858ea89e17e5c7a9160448464589d02248a4b56bc78b5024638202075e9cb24ce8cbc3aa043c5c81211408193165113a615864cb13a603840a40a9838b9025214083265c974b789d4cfc24db174c1c7aa16a04b42050228182262c4c1062a1008316936e65c535bea1d609c2d081689d614270d113a9938581120b87a62c1809408a811390304aa16a840e744854b573bca1d30bc2a040c122df8f7c39d0a3c6af5e8fbdeeb63e1ae4e78b0f1d2da957c4e9c2e1be489d1708c6c51d93164a652de2756170ef244e8b84a13542d40910b8642242930202153044c1c3161d3a5d3b245d12764c48e7429d8b34fcbbf1efcf1b3f3a74ebd59d12357adda848811216fcd9f9942944eac99f8749e274fc25f7d22593c2dcb9f2645307746d3027041d1208e041a2c3c506ad5ab5eb76a12204289bf367ea489513ab9c5e1b2789d5f08fbec88e2f0af1e7c5894c1dd1b4c09c0874282382068b920d112485da58c1c261fb4b0e1309a1e274b18584c3a59130261d2c9981308225f6962c2617448d0a0b5084c1012225b52ad4ab29888170a9122cdb8202094895428b2264909170405de3e25c08354ad52d31890170b1224cdb810427aa1778f9a5c3e11214981010a983a60818b0e7851e0c7878e18b162d5ab4a253e94c8116764c5cb834ba5902e10ab022e0d240bb262d70f1ce488c7225f9f3c6c95ab4c293ea4a810e762c9d3838ba9a02e10ad02360d4ba9a00e102ec5936c5cb147245c897e7cf1bb56df5b644cb2a1ca448b976ee4e848810628c489350304c6841950252245dba7723ef7d258f843b60c3181422a448b644cb4bb7723ef8de98f843ae0c5189126a0609542df161cfcbbf1e7cf5ebd72f5c8e9f7be4887c2155020eb022e0cd8b942cb878c1c7e7d6f3ad9f847f4eb681187a79d6c8c2d8b145c3d70c1cfcf9ebcfbac5e748c2b860e665d9163cecf93bcfbaa5e750c2d8a16563d50e3cecfbb262dc917224d92144045cb97af5f757db1724b852e0c3cb0ebd3a7465919502101ec46a54f7c25887c290291255c9875409409542c4342011f971e29d2c977491346611ea85a812a810814d89240818b3ab1229cbeef6972f0cf0e2df8f2ec89b02224834a72efa9a50bc22df8f2ec89b0224160411629c6fb7c1a5308722d8bb226c812c08d83086440b129762b7d43481985a042d1a9c6be89621f0a40a1cbb2261191624a812e0ce489012b87aa16a840a1c7ca0c912252cb129d690302c2c89025205c91201058918a25ce98be526041c2061ea458996ae97592c8c34bad16461a5d44b230f74ba59184992e2974b23090232408f172d7db94eb499e1616448129024dc910e3d48b1230442440a346917144bb763aa26461dac754230975205c91644098f522c49411295dfb17baba05e1daf7572f0945205c91644c817122d70f58206070951a58a9d5080b0ac1820214644011290a25ae1ea458910b86067c5874698b2b78f3a60584a0418a8402a54a279d4d0c2c48932131650b9e75033090485020c54201068d1a64eb9499eeea679185c89224db176840a2a163c458614f475030ac3a3a8185e1d2e7503308f62045b9125d89322d0a10976f7b9d4cfc2dcb931ea85a81220607093164fb9d3cc0b08f542c20c5420150b97db179c3c6106c503168d5a9488d5a962ea68138688162449970eb87aa162481408b862a10a812e0cf8b0e74485469d59d12141e7d7b64c5cb572164a4c0820c522048ba72d9b92226d8b26e890a0e19f977c59f8f7c38f9ebd72f5c912e122055e8d2ea8403840b2041db17644092c08b830f11429cf938ba8180e102a810768117062eb879074495081450b0c1d2282897ff0ea04611e3083a2421d0a3cec9b922ec5b912ecf9b356ad5bb56e458bf3a1220418bb1224158f131a1065409489116285f89a5949026108d830f665c8a912219102d22c5f89a6362026108b8317624482b1e255087c5873c28f0613242c51ebf7ef4e9d1a2270a1e85ba11b4ce5884c29c28754088ab122d913255082c1011e141829d2f9174f1347e118ac4aa10a810b14d89270e18b3ab72e848e2c694230cc0821e0c28cc8b220249b7a122ca9a5c8c221e0c28cc8b2204d787176e846fb4cda5f08422d8a3220c812f0ed830b644cb12916eb7d5b499f85b872d1a846b2b962130a70a10a32201d91624a812e0ce489312b862a10a858a1c5c7c49d59d121412654b040448512d7ca4c0838f522c488a1218392226c0820e890a0819e147c59e0c7c38f1ab57ad5e9162fc6899c4da0561d33be24308b0a1cbae1ec812c08b833428c89901912fc6895c4da4461decae2230930a1c7b62ed08149812106540960c542c41624385485141875c3c81187ae34408c25bae2c408c23891078505087830f48512e83c296080f5838608a12183c2832c0820e890a90a1e0c10e851e764dd8b34e48b9126de9f397ad5eb57a5dbb93308984cac2c812f0e117066c5ca32204d70c1f1ee468f444c245e1d2fa222f0900a1063628dc9979e1e106540978f172eddc8dbe16449e108a812f0eb83362e509b8203d40c542c416243851fb76ed2b94fa5320459c1011220d2e9640b842af0eb834902e08085c3070f2533ca1e74cc232fcca549d4d02c4c2d0a106e1cb7513ce9785b1624a81045c18bae1eb860e7d320d2ea989e7709254082842d240b820a062a1c20513172d5d367df4f265e1efadd32f096efabd32f08e244df97142df8f3e7ad5bbd7ed5bbd7e224d2c9e213085540978708b83177850b1324e080f783070b14e043d3ef0f1c97215ac948a73a3c4aa262c90a060412f5f8488154a34bab960e102c81046c51913245d7872cb832f3eb8f0e1e305d3a0cef4b7e3ed8b3f7a5cc938ba99e0e102a81370e117065c307aa1639b9f2c5ca3a3c4dd1214e083810e0e1a7245c89726cc19)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(0,4202505,26,0x13a74ebd71d5c59234a1836169134a18361640882f161ecb522f4c957e5e205109021424fcd9d592ae5595664cac185838589002469ef42a999849d0d30605879c2860cc24b2a1a302c2c0910222413d3255f973a90a240abc3bb362c24bb366bd4ef07542f09427529c492258d8400000002808a2003182c2994b0708125deed265e1df088b1b0b2044988126902846a50abf2ebc3913a2ecddb9270914301c205a854810a1522fcebb166dc105025c191060fca9129d58a37fef7b85ac27dc9d22a40b22665910240959b122efbabebd3553b478d8410b4e1cb927850eafbf5655992d1e4040e195b3c8070b1264989002468695aa81f84850e73adb3f0b2264b9e34acfc24088904f4c957850ea72e9c287b366a57e3375723097215e84492240d8400000000c0884403182ce99480708125c68d20461d338881b0b20449881209c2876a5cabb2645e143aac4bb322cdba952edd1a9c61234a612846e957a74cb226c8809049a854f6a71a1b0bd3a548fd548d0d84a3226c88025e1c592b32acd7aa9c287fbdacf1b0fbbd6d0587ef77cebc2493850e55f97764c88212fcebb32ec59b3eb0208952afd9b352aa40a13ef68306c3ee9434161fbdd30a309248142155e1c8893f42edfce75cf0b0a70e5dd932a45d125625d9f36f0a3820f0eb832085b81060e0f181a4589129658948b2690302c290a066448129024023b362c499193275c513ae3d5f293020ea45b93666c2f9498107522dc9b6a44cb42055f9f3a3c4a40a50304b166cb0b2f7c79d40cc2d02157e7ce94744849bb366dbdb6c4995172e747be174b1f0ef7c258f84a877e5c3410aa408b7e3cf9d1375ed779d40c1f0bcea061186179d40cc2243692bcea184231021da856a5da942a76edcb31d3c909848f858810c1df8f762c4b50ad02352e50abf3a7eebd6254ebb3e4dd12364485fbb72fb9b6bdb8726a45896a44b942a3e5aba5e64b230d2f3a59186978c2c8c34bcd16461a5e3cb230d32bc591843b52ec499208d4a3120d4295232408f172edaf94f3499e161644810752049b9223d48b1276e399755f971ea4589693aabf2e3d206481425396ad48916fc797624d8122045ccba7ef7bb29e126fcb8f522c4d38beef8286610f1fddf0947c21d20608c40b50a49a97624d8902254a4b56a448b7e3ce9f9ebe522a773c79016172248a72e1813b26e89071eec5bb3e6cc8c1166dd9913acdb9d12c85d204c3a590902612a11e140d042a9024c88f10f06091676fdf5f2a5ce88f0a270ab020c12213860ee645578506291025bceaaf0a0c4e193850f42428522443c18519926240991732287bc68ca18483c283148813422fba66b9f84244f74ce5130844e183b102d42926a51890624c895165c7c8512e8a9036083d2ae488f522c4887830e99b376cca9162fcf899c28184e162043076a16a042ed0a31264158f182e7ca44bdc54f202c35b6790161cab3c80b0936840a5d5aa78585e1418982270a9cb870c087cebf3e750e34ce1430906a5032c08a40b50a1cbbb263158f1620495232144e95fd679016104ac58f1221e0c3b3e5505141e1418e4491b04040f762ccba246df1f3976ddb7acecd0c9e753430906a50497bf51e7533c4c2f3a99e5e185e7533f0890dbcaf3a9e10ec40b50a107b52ed4a312044a931676cddb32a64a44b1f54c2c2c3430616161ca830b0b0906e4cbdd42a60585f971e983a40a90a040c0860bb93274ea784299e4e1ef7c214f08b6206b8726d4b8f0cd428428e08281820495232d5ce95e5061616104a040c122df8f3a7e44a9d66dddbf3124f09e489858810cdc3b50a10bbc2854991704078b12f063810f0ebe3e7264a9489650a8aee54c2c2c374e6161612e3d307620520572758932ae4491485020604e080b18e04383865d12746cc1eb972e589161d4aa34da972aa408b640991324e4890726c4996965ed1764cf9b754e8b4ca84038548902c8117644c94bafc3aba84612eec9ae0c3dd8b7225d9f3665d3d97f72eb4a6112fc7bb16fcbbb267dc9936c09112162cd9bf1dd6da407c35bad923e195d6c70708124eb49a03e164489875c1958b1f1d3fdbdf20f843077e3dd8b3e24d90bf5efc14205c895e2d7061e1dd9336f4f996a5da916a14aac0820e94197efbabf6edd9664498bb7425c8fb8b1a230887830494644199126de848b2a697230887830a3220cc8935e1c5bd2a64b923a3efd9bb7e8699b8d2184835294c933265ca911f22458532b2690242c2c8902037e8b0a3f699a00e102d42922bf739babe16a54897764d58f1641e14581048c50ba7df89f58e9c4616a54a270a5c386facace230fd6567918627d656e918687d6571118493420d48954c09397289c2870c3feb2a388c2ac78b98104ac1820edf96e449dbedeaa70a1e248fbdad73f0895820638b9e7098560c09f7b3ae7e10df7b3ae7e10b12444a147dceb941c20493420504ac1032695c384c2b06044e193850e5642858304391244bd76f0508172253864e143977a55c913a3dd93762cc9bbc7ce4cb922e3d975d4ca99d3890b0a60c080935e1df971ff5ee9c5e15e3c5fdcba71385f8f762cd9fa32b07080e18f4654aeb09838579f566c5a6044c7866a5e28702d42b420d48957264e892812edbbef6fd9b711d6984c4c343ac1226195d6040708124eb49a026164488046a517066a157872625a912e5478b3b66cddb9f61434c61a049810285488992ad78f172edca44c890226fcbaf0eb830ffafa0e2f0fd7d0617863fd7d0e97868fda5f4178483726d48954c08ba428902840d3c3af1e2c49d3f75ed1a12687584c9c225d8b6a5ca13a7450f343a803844816a15a942f2a902762c990937ebaf0e3da97764c5d91244a9d932917d418485853045c3c302764c4bb167dd12377e5abbedea76eaea1784a13a9050816a142352854baf0eb830f16e449db8d2aa40a123cbfbda14330895e2c7bea1c60f8578f0ff7b2286610df7b2286610b1e5c7a747dc28941c204937265c4af163e695f387c2bc78748192050854a546905081722520648142147a54e9fbb725d39285a85025dd9374487bb16e44942ae4ebb3e6e5abbee4eaf3e3c5b912e4d917040c8cb9728d14346dcb67f6f8260e124bc38f3f7f9add4c1c2e890f767cdb52e4d48b1205a852af5a7d858ea98421f6a5489d2951a59b3050816a14d9db3765c98ed4baf0eb83016a147bb167cdb53a44a94581140918e08383222fc8b77efdba342224fb4b271308608d42922bf72eb4be16649a95224cbaf0ef0a0f1625e0c3b225229ff567921611e983a6081815fa2ec9d9227558f1626fd0bb091025c196042a45e141ef0e8c7448db82178fb832e041c3166c59b765ed8b6c49902a445891076e5f5c3c648912ec5fa2eb49a05e164489c48f2a058e2610e11a856a50a975c1948120e488b5c3c48c512eddca2eb49a046164488448f2a640e2610e11a856a5ca945c1948126e488f522c4cb56a448b5c3c6083a66ed8b0f5859a70b2753408c2b8606a9d4d00b082762c9b52e24a5c88b83350ab02352e31a94624c8952020ecba1758539f7212204b830c6811a850e5ca1520e48b93a26428b8e4e8910b860f764dd8b32e891bbb6edbd676684299a64ea686108b8606a9d4d00b08270208352824bdf8eb83350abc38f6a5da946240895262cec8a776833997e12204b830f6e1da85085ca1526e48b93a265abbee4e8916b878c7041c0832e893a3661f1f7c70f0eb97ae5cb0b27588f564b102e44af16443bf2e407a40c902847a55d9b336672692250c1b0c912060d862754306c2d4a9174488440a1d2040cfc79b974d9f7132a2785910244da46a5bb4a263e127844a243e1df08941f09324902874818253624d8122045f977a547bb3665502542d4091050e9f19327489d6ecd9b1f695b84e1685083d2a44e9fbebefa72e1cebcab57dae770fc29c39768408a40ad0a947a74f99966d58b1e24304b166ccfb345d937a54e9f963d58b126ecd9b77d58f176d4b1024e77d444d2186112540832b1e2cfdb624de9f2af0a1d1376fe99b881986a042ed0a15aede7cece2757430aa041958917fe6eae8611e1cbc4af7eb6d03ccc2ac58f0e19a85a811a972af0a1d92a67cefaba091f0fd9d741384b860e842b12a0658f12ec59f92a588112ec5bb3e4dd12364485fbf7d7d5b72588126e44914e143d061c44cae861644c910a19c4ba46616f9c4ba42614e143c20c1199324de368d2e809874ce25c4c2498814e142270c1d893204550256245977851e951e75cd5ab57da2464cc2902052e504cb93429d2f5a654330fdeb4c83852050808b94abf7b9b8ce12ff7b83ece1fbdcf0670972849893624008ff7b7d92f0d7fbded95f0975e1c7aa056c98b7f3e755f6891f330a408513850cdc9872ff7b5d0e61f6ba14330d5fbdae83f0fded743587dcf0ae8c249b930e5d2064814214fbde2ba30901ff7bdd0fe1563c5892374abd3a7e7af93438ad03c1c242fe75ae783853856254bb93ac481102ec9ba241e5891eec5bb3e6cc8c9d3adf1138d1f857df4e5c39d3366cdbb3f571349e17e5de95224ce89f7889c6b0bd3a64fd95f664d711e4038538502453970efcf9de2b88f230bb3e66589370890f0d1934b9f669d2fb88901b0bc2841e9522fcbbb2675d993e6ee89a3c6c375711e36137f5d134361faeae21b09b3e9cba70a3c3c22419604502462a04a8588397ae59902540819324d992b27465e1c7d113a603868962301c25521448143040245502172048c9766ddc693b089d513c2a810608fcbb52a5099170407aa16a04a81820e9f993a75bb34295f89d5cf1b0a70ed4a9726455027850eab122e4db53f574264e1faba09130fd85741384a312a84291024c4d9a14beee24c6c2bc3bf2e4de9522a813c2875589167c7860965e1d902463820e041cbd3164b934fba13301c24ee61428603852056254a393ac4991023e92a056c98b08e08481231c083ee0e197449d1b3166cd9b16ec5bb93274fdf27531f0a40a1c3047e5ca312a4c83f1ea061f542c45bb16efcc9d3f4c9d404c29c2870c10bbc28c4a9320ac7bc18a840b7c7ce1d1246e5fbb72fd0a773cca68612641a912e50a8f1932c2c614de75740cc25d89362548f8f3a819869eaf3ab9984bb126452064815a15281080c9f6d7c6b8f3299e46179d50f230b12a478c9e3c8c242856f2681f848392224a33b9e7533f0b12a47fb9e74fc2dca975024604ba27933f0a72f386060ea81131ea85883b72e5859569c7937b26163e1174426123e1be884c1f08b12c40877e3d2062ec49914815a1508425c68d577ba5647c255f9748143849c195021ea85a81220a0ca6ce5b9136c59126fcbbd2afc79d3f7efdb5f56844915c279226113632790261b2b84f1308954084310211e0c4e18a3120453856e54393911a355d2e959130957851385081e706540862b12a840b2e3e83090e44d8104483c28f4abc1875f1f3865d12746dd183d26cd8b6a58812640889912d70f1972e4c9f62e53ca6753430936855c912841d120e10eae1ef8f9ebf7eddf8df595ae7e10913eb2b984c2113850e5c9bd2ae489d1f78fbe3c72fdcb17237d7d0a19843c7fafa261f087481421420f4ab92276f1c3eb8f2e1e32e5fbc7ce2e3d0892e1eb860612664d8bf627df52c3eadd409c2d0a94e73adb270b126440970e40ecb1f78f9c134a9b06f450c89195d0070eb22e80384e8c4a113864e3c2df727658f12043dc6a75a1c2a50bc96205c892241d93767ccba3ce891b936ee5b99714b3fa8753270b52a5f9c28609c2c081102502133b2065e387c4d2a0cda51432e76544c1c3acea260e13a3d287481920c0b71c9d9030481097da9d6e7ca97292588172248937041c1c32e8f3a24e8d98540950b542070a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(0,268443657,26,0x13a74ebd5ab4f23460d85204291c2bf369c3979529356ab67dce7886c246e996e4cabf3a5d214481422f0eecd8b115ea34594f091a50cc340c11a39e122866122eccba306d78b109c2952898207a316a2428108d1b752cd9c289d8330a81024c046a50591ba64abf3b1c2a70efcd97644d9100448fca94eacd2b37deb52a5feeda4cbc2dcb9f3a4c8b820a04b83262959b2f6bbad2c81185a140ed4b953a45c1820ec9bb32ac4bb3e6c588597d7d7764c59ba7934998161274ebfde9e60585f9d7664a91764dd8b367e2afaa73cc0b08b6c51b9f2b1c29710983a6080a54abf4ebc588c2c6070a912067922306c217489a2c8c3a450b48e152044f7c6913584cfda61117854097064c240a10a915e1cfd7a1533895308c39c4e984613aac4a70aecc9522e8c26081dd9f36d8a3220c89b62e2c4320448b0c1e1a74e8d1a322af2ab53af6eeb53a64a91282178b3f6edd1a314095cde5c40b0e0f2ea0584a672bc20585a942a45385322df9f2ee8c3220c89ba364810709091028d2a34aaf4edf1a4a38984cba30c88114a14ab62820232262dd1b0ed8bb20449f1f2c307ca954a959b3162d97bdf10bad613e7438482158955204491766c9d832e0c101622b57aed2bb3c9a5130b0b030c4c91766c9904c1039faf5efb3bed4e914e147cf94f2899e16179340f0b0907943c80b0d6f28785844b53ac481110e8c3b329c28f762cd934c103d36766cfb842985844b102d42986a758996240893a74abca97c4248e1616204488762df8f0ed42b408d4eb030c4c9022ec99b3e54a5ba76e970f34b85858957060819222e7af9de5cf0b0cef2678586778f2c2c33c2f1e16162044b53ac4c912b1c28b1f2ea6cf2858584a26089c2b72a2d38f0e4e930d9e5d00b0d9e367900b0996a75a856810a94baf4ed9ce17900b0896205a856a75a942bc66f2e1616254c9121427e4f20785847bb164199176649ba306e5ab9d65655f6830b0b09548512054c1c2281063decc2c2c2a44197e7460916fc7bf367cb82952acd9b2f6bc58a174b1f0af1e1c9bf2e7ebc50bce8d86285e746c32c50bcee10e11890271ef8a12c7c21df8f3ed4a352e54ec10aa409113c531164615224c8b11469d0ac50b99b762cdbb2c6bdf542897843bf1e55f973aa408b1220fd7af75e9d2a7ea54f76cde5f0dd3ed4eb102983b50a10ad6285cc91644d91004e8c3a364a54abf4d9df7b5eaa70a1ccd08ba3a99e5e1d217533f08909137b9d4ccc2313040ec40b50a618906264a9d224c7d7a74abc4e3440c230f1a428198448ce34850230c112158810f5023132e0c102255d93362c44faebebb3a17f27533c2c274c3132c4811766c98b2a3d3074c1013628f8fb62ed89160c7ab56ad1a35f5d448e1f0d1e335ce1f0b030ec599214c8b3266e54c583042f163e5fd9de70f85993373c5af1e7d724189c785a3140b726d48b420dcfa50a54384a346fdfa287dceb081c2240b50a3dd8b7460ddd3ed4e992ad33c1a502c340c04a66da9522c89b22008a172509102bf5efcaaf7e8d082840b50ad02147224cfd9badad85a94726489d2a21d185e2c787376efc6b77e8d082840b912e04186a14afd9bad2f85c986a5489d32117871e2e83a314c89b6c50bb226c8832044af1f2d5ab52a4eaccaa365efddbad2784f9d022c4b810e0c98baf4ebb32ecf9b8b8b498c0e1bf8ce78c0e1762c7bb326da9d02dc3b50ad02373e55d3030ccdb12a449908b3c8a0a1610b150d9b37eb9cf081c2ac58fa3f7a4840e1762dc0820dc99f306efcf9d73c20708f522dd933774f996a744816a45a852a983a60808a17ad5ebcbaeec99b9e2d3045e3c39fbf5ecd7bf2acd713aa1386589d501c2044884e153045e2c7873ae8c3b32c8833224cdd3af85f13e9615e3c3b02046cd9a3f611260e102d429d3175e9d3365a9da06189922c8813af2e551b3f717c43e16a14e90c2f8944b0b02045d181025d994c11d8b5e3c3bb266cf95297efc5b2789d5f084892a448b2789d130b9326048b98202352854eae191c2a70e3e8d1b347389d401c205a856a50e95212a8d0e36ce24b0942b60808762ccba314c8b3266e5aba3668fd7c4583840b50a74afd9df117848fdddf11784c89176e5cafb89e26b0b830204995e2c7cb9e2d38f0f528fdded12984c946441b956645b872746cba30fceb70e55d99a645f8f762d993367cbd4695e2d143eecba80e1ba7da9d522d48812640b50ad4897644ca9464413074c10112bf7ebcaaf7feb1d4cfc3158816a148bb3274a885c31d8b266c7df9f4afbd6113ed1d40cc231c0830d42b52254ebb3241d93166e22e191c28f6c50bd7644db1724983a60978fa60458342440a346bf5edca98b0608324d78b1f2d5dfb76599127228df2a458f878be52c7c2412852b459106e549a902e488c5220c9d122eddba15657fc6cea98441d4e15b9528c883322649af163cb87095eddb9122fd15205c913ab878c132840b325d913644013a30e8d92a54afd7ad5e4716268118443a30eccb12254a2608ec587372d5df7ac1d4d02c6c2ea681626108d42b81061a946e1d8912b21c185221891327448b9f75e9d7665b9566443bb166cb93215e7c8917ea7572c2c2f6a7532c2c2d489526e4c9d746cc0994205974c1d304052efab91b5951646110e8c562824b8b746c92e18b87867c7df163c3a74ead1af568d1ab51cf0511330fb9e0a1985f9d32e8c11644150828dcaa70a11913542dd1b0e5cf82251a336ab4aadf7ae4c9bfb75931f0bb367ce9322d08240ad0a94a556abdd1d58f130bad2c80985c1816e4d993a45a1420dc9b72a9c2b73e5c384597d7db6e4c397a792c998161274edfde9e60585f9d32dca916e4db872e7e4afae63cc0b0877461d9f332c49b542c22a100a346bf4edc988c287070a50a06ba2230ac226af1142b23852810bc6fa44b612bf718443e14815a1528a0488324578b3f6e858ce264c130e713a60984eab129c2996e548b628a840b6e7cbba30c883226e8d8708c81122c307dead5a9524d3aac562048bf3a3d20c48142370edcabb364c84fa74adcbf787da530a608e4e8932c0c1022dcab7261e2d58b6e93120664d73a87938589012c4c93024520c094da916e4cabf3b1c2a70e3e7cc58313046e55b930efc79b542d5080450bc2440891fbf7d7df7b26cd713ab1f85a942220ad37245d933275d1896253854c103ab163cdd366fead9fb089f4f0b02060a0ffa27dd4f0fd13a99f87eee2753c22c7fdbc4ea78439d9727be22693c2e0c081ff771429e112c40b1216c5998f177d22593c2d0a041ff6f1429e10ac40b1215c3b13254893a74a7ce5926cfdc44e9984eb12a0540910313040f65f9d96247ba3041d9922ec5bb266cfdf5f16abdab16789d3c1c2055892264e848e145a70e3e830baf4ef19c481585d8b7226c087274cb3264483a306e95360e8c1b9f39645abf6913a6613ac4c81481420c54205d57e763851f3dd8b7e3cd9120dc9b70e7e7afa77da9d22dc9ab362e3851edc3b73e55b142f3160c54213074c1014244089160d1ab468d5a7dbb6f2899e16179340f0b09092f2879216112c40b12044ca70adca931f4a753b72f8a0c1c2c22520532d0a911841b937e3cf94081cbaa16a8402a54acb361c6d12686129604173365ed6af66285d4c7c3042b10225f8f0e51f973e7589562648932126dd8b36d4b1024c8903e265c89c307cf5f4eeade4cfc24d3970e3e7cc58313040f4d9d7a1ddd5a89e1281d89562408937e5c79f126550b54201068d1afd3677deef2ba98f852852b41d4cf287c3c3a99e3e11122e753307c2315081722c85d4c8c22120c0ac40b912518906254c9d224c7dba74ada4e3440c1308ce348502f0a71f0448562045d810c4ab428408996e4cb87093edafb6ce85fc9d4cf0b09d28c4ab12045b97261cc8f542d508054efb3a155e9d626589520d8a111e4db170cf8f967461d1b7448f56ad1a94bb74985f8dc58ea68615c3021d28dcab12241d1832249872eb87be3ee8d9ebf7edc6bef7eb1d4cfc32588172248993adca845c31b87265c7df9f4afbd6123ee1d40cc231a0428e44b92264eb72a41b930e5e42e192c48f7460dde3ef8f16ad1a356bf6e8c8b2b894130894e14cb72acc8ae18c88131f6e5d1a37cb10e0e14a14090c2f8944b0b020444996e55b935e3cf94081cbdb644ef1f2ce8f3a30e8d92ad4a956bf2e2693409c3f511264e131c44d268617060ca962058992225b956e1cfcfb2f4ebb32dcab322e8c26081dd9f36508132f3d307bc7cb2e18b8f2e1f08906540950b542070a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(0,2415919113,4,0x11e3c58a866b53a463245f1b43cc102c209488562858c6850b249ad4e94ad5a351b2ccd9395f7a7840e134a45996a741126841a91292ad2b362ef1a6850b2e3cb852c103070902563469c927363c5054a452991a242ead58b26cab362e97deae10384d312665b1e0245a106c48a49b2acd8bba65a142a2969d58216891808b2491250c9918586880e17274c312065a952204545ab21c42440a81234c0818b76ecd95d0c098581030689cb36294992206c51b256040708130d08352374cb42c5569d125178b982160c1c34b8f9b3524d993a756f3a78985ed96a44a9a8afb8ade3c4c269a166a44aa90264f4b36a0c2b162843d8b5645afab7440709a5c79c9b14e4c1752200b92266b56a3465747101c2049c8a3bd840e26126a40887260c926841a915c28f352ed0b155e2c71d28247cd9f393cd9d43ce983e17b65a912a6a2beee878c1f09a6e59a912aa40993c7559b9060ba810285899af62a19322c52ee274c070925408d0a172edd2e2274f070925408d0aa5d2c8070d2a62752070aa044951a142c43936c49b930c481102664c992865747101c2d4bb120d4a11022c44142064c9ad4342c81c4c3a4490e261540951a14e4db12648b352ee4c3120d4a0b10c40913254eca948a54eb147b85e302c245481644d59b32c883a3079916344810bae83cc270d741e61586ba0f309c35d07980e1ae83cc130d741e60f8685d43ccc35d0798561a263cc0b0822d85741e661245d89328c48393ac4a910268ccb3720c2b162a74ab4acd8b948add1e2178f0b0915204cb226e8db220c8b1205662d9b61747130b52ed4a1d2a45481566d4991668f2830a0508123e6a79af62d5976bea1d1c1c26971e14e4db9305148b02e4899ad5a8d195d1c407081214347901c4c3c6880e26134e4d907260c926e4da915c28f3528dcb153a5c4c9948a556adf4cba8161a3f4d2840e102d4895644cbb2205171e3518b12042578b5c287ac10386249d3a73e8d5a459f6b7840b0995a75d1b12e8c17542013a246aad593265747101c204448b1e207130f161038984d393621c9832d893420456893ad8bb42a58f2f16287a7bec347130df61c38986fb091c4c37d868e261bec507130df62e38986c4d01c4c364450e261640991a24e4d93726081d337d908e261237d928e261037d930e2612d7d928e2612a284979e2e6085e3c7149c9e73e8d5a5d9f687870b0995a744ba36e8c14542c13a246aad593265747101c2045d093a5e80e26116c40907260cb624dc9915a24eb628dca963c5c54a92864d5abecaba80e1a5ecd2840e104d8916624cbb1205169d3314a91022978b5a247ac10b070c1a1e2c543366c99abebd2d2274f070924c08b3126d4bb12090a0b1eb0708187589923366afb2acd8b5c3878c9b317a9162254a9149d690101c2d0a10fa2758070e913a20385814204959b30685cafac74f0709a522c42e3c98b2604b850e1f3d7dae9e60385488562858f8f3eb4aa1444eb00e131f6913a0e1206892e3c9810b5c296082e98b2e1e3921418767af949812e14b860e1ea45a91066bc75f4edca522130234ac512566c5a61c3cb4d9abec513b079984c2910ac52b362d70e1e31a9d2f5da166a5ca3126c483132444812b3a7c79cfa944f1a58d86cd2ee27971b0b12a408a93225d18746c9aa10a813a2469b163c5c58a91224c94357dc0f341c25189072758952204cc94365c5b624c844eb0303869312643e89d601c3a44e880e160508167479d125408d38962604070aa04c49ba24d4a1a6240a9d22060c5bae4e952287da58341c2c48393ac4a91034ad937041d125408d19566c59814a274a7d293022c2e5d9b316974b201c206c78b204c3a585902612cd4bb52855d12704089d16e8db83268f1883164dd7a74c952286c3cd101c356c9cf341c25ca58e9e20386bceeae78384bd8ea278386c89d3c1c2981136c49a106c5cb143b5e99d73c1c25d8936240cdbae56cf0709b624d8906264a91034ad52bac89e4f0b62e4cf2b365951a84495021628455ab16aca6f5ceb9e561ae75d43f0b12069992666c98a522d48852648816c58b94b36654a9ce8f1a112c52b166cc4a912a54ef617980b0e90bc205858142098b3a247812b3668c0bf6b84f270ab162a54ef6c85e3f09e4c5817b65709f84529162255b624e59b14a45a910048dd325569d123e44a8f1644aa3474bec404c2c8913685085f64268985a9d6a5089a30a4c955204baf1e2c4d2ad4a3b78bf5912e0e162440932ed0a9028a85ae3c6a1125c3c52605304262c3a7c79539f4856e8d98347931605150d5a8dd893214b489d281c24285113ac0384c7da44e838481aa4c49b12065b1e6c493022c748818326eb53a648a1b144ac1a0e130c48353ac4c910349b93a841b124c08b15151654e7d66cba36628510bcc0584c7ba42f058485874619102444d1e4c58159566e41814a4cad3a55481125c5d5b3264d8b2e297ba4ac0384b3126e891a5628d9862405812374c955a756891e90a2c10b070c1b2a54aa54acd975df10bcd613ca409112ecd93b065c18213a6ceb3166c50bce9184e9522a40ab36a4cba309cb9e12bc68f9b3acc59b142f3a5e13a548a902e8da932a0c1e1356b5d13c59186cdd6c4f3b84ea93225d1b7460f154e5c7a428b068c242c41aa54a956ab5acc5ab142f3a8613a344b102ccdb132e8c271e788b72a5ead6b316ac50bcea784e8d12c40ba36c4cb030788cd9db44f26861b3b6b13cee13ac4c91746dd183c3538f2e906342a50990350890a4c093164c383869d3a62f8ca810b10287cd9f1e6bda30ba7162e1b547b85d5c5c2c8b1024a8d0a7261c9b26a442902e48996a54e9716266bd93254517040c2a142c4489322d46fa2758070e913a20385814205892e3ca812b36a8d18162944ba5d2c80708b726dc107068c46fac74f070ae3c59502542c5080321442e9e40b86db126e4daa340550b1421c982266b499325450a3be961026126e0d12315082a142c4196a452812cd4bb52854ec89529156fb03ce0b0946441d1e64589023529138b6c8990240a8d9b61758270db0ba48985a142074ac12365e9d4a55091026a8d5b4c0914706884a456bd85e602c3a42f08161605087b342c05859102c78902a36c9b82068ab93ae48a9026559b1662ddab76aad744e78986ba275cfc2d8b142f5d109e4e14a04a9226e48b93a60cc6540af1634b8f4b36ac58ab213c9170d1b213c8170b83040cd1b213c9130b42843db213c4c35a8c6f6c84f0b0822649a106a5da16296d909e2616a50e992b048dd7a754994a550910346cd1b6c85d4f0b52e4ceab36554998245481171ad4b36a0c2a34b8f16540950b142048f1d3e32f8c8a74aaf47485e3c2c2452812ac89b62ec88083cc8d129326acec9e60386774f301c274bd8ab44ec1e6612ee4e9862408aa34acd994a540aa10ac48a042cb0f9f1e4cd7b215b93662350d1d59007090a1444eb00e131f6913a0e1204ac3120e4c11546971e2ca810a327529503191546ec8990240a8d5a3a5b0ba2e12074cc12355e9d5265091025a322ad468b226428510bcc0584c7ba42f0584851644d9103464f120545b93a840b353ad48a5025635a566e418546971e2ca810a125c5d6b52a558b4e28fda4cc0584ab226e48995624d9864405822578d165c7970a1eb040e4850651a346ad59d22449eefb0b130b9362c518982072d1eb461d2f5e348911a4aa1609c1a14c09189820724185da16284c819933a7498ca810b14b4e8f983960c113a7468d3a4c8f617980b0e90bc2058581421d610bcc61604092b366151a17ed90bc7e1546950b1078b02143e449f6fb21370af1e2c54c103a7498d1e34ea1442f3016131ee90bc16120a8d3624781172c90a0b14b042d1eb070c9d21c98982072d1eb461d32468ceab463b78ded90ae16164481132ed0b1028a458e5a3d4885a3169d33048894a052951b264c9a346d5a73df113ace13aa811214ecd93b069c18213674db51a7450bce9184f1624a812b36a8d39309cb9d14bc70f9d36d469d142f3a5e13c5892a04e4daa34a0c1d155aadb0ba59186d5d6c2f3b84f2a3429c9b7260e964e5c7a428b070c222c419a3468d5ad56d46ad142f3a8613c3853204ccdb234e4c271e749372c5eb55b51ab450bcea784f0e14c813936c8d30307494e9bac2ea6861b5b6b0bcee13cc8d12726dc983a3938f2e906342c5099033048894a052954a343cc9abe6d77b56bcf0ba78b85881726c991325a4a8a33a679646126e4db834e0818a6ce122044951a26acd8a32d48a50254ec72e2d3871f397d1a3a4f0a07e1a3a4f0a67e1566c9928e5ea1620554998245481169c38fa8c2122044a0a1024484f5eac58f4c1cb4f5eac58f4a1caa830284889b3e6d77b21c985220c97ad5eb51d2285e770b2344243930a44193c940b5224c9352e5692a350892a1028e8b135971e8e5d70a1e981260e98b0e9f3a7577d21d185420d17ab5eac9b2285e770aa342283930c48193a98136244c8b62e58f0a175569d8e5c7d79126fb27897c29810b15304471e5d3161d5569d82444a502943a52a352144830305)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(0,1107296385,28,0x4d9b36ed5aa961711245c2a65bc5060508270418442048bf365d2cc99569cb8cdcb2e0ca810a26fcd974244708420c0ce991a9517113c917091a357033365c9a1220510324a8d02506040aad5eae10a248b85081224c94ba3048a1020d4d18534699216105b389144e10000000010100232c66a8612289c2e8d18da68dc270d1346c1384c2a3408921064d091034b6b1c5d2c30f0212205983540899254694181029f9b2e39a1068592060850fbc993225494e0d260459c100c3940a10a654a99c389130a60c0873834e08281421281086264ca35a948e1240b869383460106872ce248142c381c48a161312384902e1db0909170980c6d91a057f785f245c27d99b06489d3970b18d33c2c20a16d8c878d84346d9e7058719236cfc21991a044a94adf18ce0b0efb632478430224ecd1f364d08303195025c185352ed0b3522d080e10d02142b32eccbf4de4270e2440b082852b03220689260418c372c4da912ed0a042abcf8e9939e4ab5528e10b8923848c6e2a99f8637dc553c27c0000000044022c031b73e5f08e170fc38470bee613eccb91265531670409027068c24281825dbf4de50a90b0068dc3840b0a60c082383449c1030dcb136a45a942e5579f1c2265d98942155e7c729100559b560d58a163c485889624ca932a70e2040b8544a522c4929ac3889c405c249091420d48b12b878ab069c1820213022c383010b166d54936adb5f2d70a1c4e637fe3757130934c593025628729102ef9b7e7cb8f0c8419112064c99aa28b1a96a1468902858412b066e14a4c3833204cc1922c4dc1a22e0818830e152b9c408170b830403575913c5130c4ea278b84332205a377bac28984b7774430b87bdee885c25831f665c92a34acd9322a812b06a870a1e2c429992175494e0d104c593020d6ed4ab6374917082244e8c2ea248b848b8206959b5e7d5831e621c2a498b06a299c48a26140e245130d071228984c176458842712289848d4ab1388122e1da8889170982f142e122e160608904c58312546959b26a812b06ac78a1c2e8b0a3561f0e2040b86344e2030b8432a1c2999b64685b204cc19764589927060843872e5c2e9e48b85f9f363e7db09e48b847aa1c2811386c61711205c2e0c10050a154e21708170b030425323498716666d9970c4914eb638450b08f4c38354645991024089c39d6a285d705c3dc50b82e13e4959b54694180cac7aa1c4d502142e08322204cd932d451a155997244dc1030848835f565bf36841917e5cfc2872eab32ecc89b264aaff63a78985f9f2e8488354695025c1870a1122648856fa8dd604c38c6e880e160448135e7d59b24a8d185c195021c294548489306050a5261c1a68c8102c2983022459c1a7040c428d4e9d2eae78985f9f2e463708101c3d531880e1311b8b10261c298d613098665c8b2204cb12b5753138461254aea62486c34faba98e2c24db172c49c10301959b54695025438508a3569b7b6c8d1624acdbf3e5c8232684883163ead1a74dbc3ff4757130b60c2d9022cfcf9b244264bfed74f270bf3e3e7cb7e6cfff6ba79385f9f1e2874b977cdbf3e3e830c5d717430cb7e3cfb336c8d322cc811220a0c0a1132142a92991a20493160d0a9262c1a3757384c3346e9c2612db4713abe14c58312a5531be3384c3b637c71610c409372c7d51a566d58f143a18252205932e841a12224085091224c99367dfa70aa2071030b85c1821430186440b128d33850b0d464409262c09d9a26ac19b520550a1626bd6a98b8810361706190220489caa1a3881e46120e0c1a51429ffd3691184dc10000000031200120c60e34cb201c28c181838d31900e102ac19b26e0d127040c43854302b36c8d186440913560d481122d3022cb850f6a4440e0cd4b859a926af99069c294d1e40c2617061916344a34cf102c31b8790261c06191a2498b0262409ab36d4b91560d48110ac50b952ac70f204c2e0c1a110a9d36a44bc19128000000000003294319a31638910261a9c6881309ac0e0d1810c48118d54c4070b122a4401838cb1880e102cc89726acd92560c5a604b85262c384861f4e8d7a858803833d4af8679c4881614c1950a043840fbf3d7429563891c461c062c710388c2e0c1010ecd124c593020cac50e36ce14a95dda99e3616458d0895230186440d5b6389918400000000003000031b834634c6db13c2404262c3835b1a620586646e267918703234604261c199166440112562959b1e2c4c99b254509562471026199638813096c098b061ce0d127040c2304ac508566c78b9ea57db642793847081f7d59b563c589064da914a05a970a11e9f2b1662598a26c6a50e5b679028385f9f6644d938922050f0c4e9e40b8701f666c9a1220db1724a8d3420595025c187aa162a5cbb5d3c8170bf3e6c7c3a149a16211a5cf0000000000004722c67cddaea678b8701fadd6cf170bf3e6c7b62e5a2512185c2d8b2e1e1a36324430b843322c4092a344d50214841a916848891c044058b366cc9162943aab9e4880e17e7cbe0e9e4898701f665c8938922440f0d5665c9a1220dd1b24a811a5c1958b143a851abb3ab9e0e17e7d9832e4c94bafabab9e4612efcf9b5f5e977c3499f84d468923ca1b08600000000b0108010c6883028d85d11e3610ca811a24fcd937e5cfc28763a91e261c07d99b546999726495025c1870a420c8a91620789034a856aa5c8828d2142e8471240a1e1420558b063c488b1214c3976ba99e4e1c07ed7573c9c2fcf971ee8d93424508302a858934ca1cb97d589100e16644d8f9763ada4761c07d997376d8ea47e100000000000c0000c6fcd9fdb5b6c4b0971e848890364490a1e1b2248e230c4ea47918701f666d9971e844816644193542d51a1028748996151a1c2a7285d6d931c4611e2474e5f5e5da99e48b86144f245c24702122044bf364df973e881aa163d51a543850804492060ad0b34201264d8b36644a15f6c4f206c38c67900e1440c1137a7da9724d0b2e141870f522da91684008910d42b40855e182875e55ab56a548932552877db9f666d70f16cc1b1024c538349810e0cc09167020831a97e5c27164440b082854b02a1068526041978e16b448f666db9f660cb33244e95299c591130a60c08b5a932d68f134a168e1a5958700f6e7d30e0c5ab46e2c20584b46e2e6978637dc34bc27c00000000462c00031af3e3d3160ca8702bf7d10bee613eac789162999b660c9b834c09381041281085c8858912648937e0fb7c4e1b841b5225d50216b878abf7e5507449c1035d50e364e17468543a37b881c161daf7173b0a62c48802a9ee37b876120dcb13560d58a166da912eb47891d52852bf4afeee2c40587adee716c2296891e987330608d936a5c8dfbfef4e36461f7aa5c2308bb428dad123db1724e0d1670404064a042a4f6570d130fb2b868986570f244c32a0caf65715130cae34205876c25704c248bab36e081a4c588ab06085dd44ae098450ff6c95c1308e13ed92b8261101a2814a1425d3e54c45ab12ad2a54a44c54385581069818044294b97325ae1e39488142599b862d18304c4813ac49b162e1888191224ccbf0e1757c868b84313b449502560cdcf3ea8d2f1e3858a314545183578710205c2cc917064ec1a14e0c1062a21b889a40b865b8a2240b856448142c32388902e10cccb966648daa343d50e050b88902e1074b88902e1162a952b582240a161660cdcb9782c88a161c2e91117086665cd8f9d842b222e1665c7a20c0d50e542c5022ce0d5024609a8a54ad56e2470817086665d98336a858226d0b302560d0a6060811112e1c397328a6712285850389142c341c48a161305da162109c48a161234aac8e2048b876a24245c260bc90b848b8581822413160d45910664510624a8d0e9d3e8490b888b848fbc48e0b8482830a8d22247c32a1c20d93042a8d1ab7e5fb0be2878635f0be70b847220c0851f666da166648b902704883997efaebe45ce170b62c195835628d979e7c729102d68f132244c97565d177ef57b66e13ee0d10664cd9742441c68546ad2c0ccd9a2e4d0910755b17a044934205adbbea36d80b0e31b610385811208c193b448daa340979f5c187dfa5d5f4c66e1276892a04ac19b9e7d51a5e3c58e14625cb5146538348c1137040c21223c1cb975ffa5b5cfc25eac2a643c607086fe98cf070826648bd78575321e3610d1b6b1e161a648db3f08654681166649890665c893ab0e9c6c29711230d030c08164418902a54b7a63582c3bdd4c91e10c5813b34cc931204c8bf2e7e1c2aaccbb322489ae0ca812f3e38d8fab478a5c5c8c2d0b3830425db8d4c911e3610ca871a8d7532443610cbc71f1eccdb3248c1132e8488315245889732acb874dbfbb5eb9d84fb62c88312050a96d8c8b8d848362c1a36d7382c3346d9c1612db491b6be14c5832a340a952c6f8ce0b0ed8df2478431004ecd372c7d992266cb8e14b47a106a45a122a44090216ad5a54a941972da449102c342248816131738d224e1c2ea11270980c3d50e54205771b48858550a16265cb971b8d08161a258c40b098ba58dc6b0e17512c784c061ea87291024543160599b34cc18226c76c255d1c205993245c8d1635a922a53a4aa10b448f542d50e3429983045ebfb83ee238599b3f40c3306ccb92264528148182b42cd0804897ebdfa54a538d1e40d85c18112e0c8000000000000e244c662a71a202c2e0c08231aa9840e16244089834303810604a302cc8831d31508543853b1668141db195507081660d991246c98fa54a85299220cbc03d99b462c1e32c610385183022550a1ce041a3009a9127589170d7ebc1bf4ab485149c1a302110a0c09992562cd835a2528126d488f6a5c2dd3ed0b3420d02152912254a93e74ce29708170c902e0c08142ebd5bf0e148c0a8d18542050b660cdb102449cb917d949c461102e5cbfe26d70f0b3266c1c8a5070118d340b070b1220400000000c40480831b3228c083837d31a00e102cc8ab066c9aa34615081628bd7644db17249810e20b44960cb4785aa92ab7a9065c2a4d2e80c261706150e342a35cb102c31b8ba0261c06151a149870252205b336b4789660d88120cc913a54b4717404c2e0c1a210a5cb5a247c1a14308942610000000000ca0050c668c68e2050987271a404c26b03834608291026334b101c2a4481834cb1880e102ac48f16ccd8a660c9a604d89261c588862f2e4cf9838403835d8b786bac8881614c199120458817bf5db42a523018a5c590230b8302083b342930e4c083332458dab854a977aae58d84d10914b01a0000000000000c00c6e0d10314b5d2ca4bc24151a105b5bec5cbc298b0e0d3aa46e2e8178702a34608262c1950e5420133242999b2e4c8c8917e8b1b6e0d10234694e99640e1308ec0987062c8c13324e0d106644997566cc0a9d3afd94c4b8786ca625c6c3434b29890c2419912ccc9135468bab36195021530708062d6894a0568f0a122c4913244b8757fd97181c2d8b17a54b0332e58d3324c4811266eab7a18c4ba036120cc9136c58ba1220ebb797fed1b6be136a8d134448ba62c88182522c52d1e384a89f752790361ba93c8070a206087cbb2988d23083540970f1d2458a5224406032144f96ee5d2a4d0b105409992665c19336a8d0e9d4c840c2e1540834902a870b14216895a3c2d76f4293aa5225ad1e25983542d508042999b3554291a3b4ab880e1660d28502ccdd60ccc892265da16684023c3051e9f7a54e8dab56add4b36a54974e32f1cd833204485bf3659083624c80f42240ce9f36885c245c320c2b0684089162ab548d2ae7173cac3270015625103162991a04c0c10252a54aee66960b0b2246810b9375b41e4e113269dce248958400000000400840cb19aa184912b0ba346303234c0c10ba68dc470d1346c2384c2a34c88022484181562458a2d599926e589bf363d6085839206087cb910b166c49b2a54aa151916256081a506010895746a980e1a7529b62e59890244559b864d18304a440b9c2970e1e1848193266c1874e9d75913c50b0c8da278b8433234c88168deeeb0a1612dedd20c2e1f77ba4170960cecd1f3648154bf0a358f142c209992375cf9662409b52e46fd17103c8170b8304235d21e30b84323044da912f4e8f0e2040b85c18205e9fb0be2878636f0beb0b84b220c089352e47def77c5c2dcb933eacd838d3832a04ac18a583878b10a614861230b8614395519106458d1324b878e0c8a75a612285847d4ac71648a16140e2450b0d071228584c1b6469a912ec899098e2450b096bf4ed8c9142c24da912eacdaf3e3c712953fd90c245c27ed90c245c23cd54ad22048a1616a44bd3a72388122e1da890917098365e485c245c2c0c11646991324413165c3c706057fd85f245c27d59b824558f077e87dc245c27d59b906158f560c50b9f6b87922e11f3a7fb23830b8687b242e0b848fbc48e0b8487b242e0b841823e1ad716b8d0b84d2b36ac18f16b072814a0c0813364af972a5d38deeeb2a7e12c883127e5cda32684882071a37bbdcb1f85b972c0a706147d60e112254aa88ae923302c2199122d0c9b82068142455268d82c2c3346db016136c8d16c63542070e31ae10384bb22cc0890864c92f3e097061c62346ba358c0b0d3a6d4b9124acdc3265814e0cb870a849a14aa64546070d323840d85c1862408b22669b1724583228d1b84040e18d6542070d319610387aa63081c26cb98a6358b0b0c6e2c405870a63582c260db52e4591a6440b12ba9923070dd4c918d869923582c37532465e1a648dc230e175324784c1b64689352e59890221a193051a706540852c1c229d3b72a348c0619102cb830e8d4c911e3610cb0708351bdba4886c21978e3e491825628bab368c9a1220c58fa74e9c3a8ed91a6e7db062cee5c6eb1a1b270a8103910614fc79f6469916200891b2f42a50df1a15270a810619026e5cb12a2409d3a74e7c2a9b6322e36120d8b06a98c6b9c16121346e1c161a268ce0b0986440b54db19235f0904c583021d5254ac6f8ce0b0ed8df2478430e04ecd106e58f92563cd9785425546458d18a240943044e853566e8932120c2b1e2948816841a122240859b3654a95069d36912440b0d089220584c5ce34893870ba8449c260317645991025dc6d121616448991a74e9c6e34205868963102c262e96371ac385d44b1e13018bb22cc4811250c981566cd2b06085a9ba894f27081562c50f13254ce948a556a2c8835225d9136458d12560c10f9fed0fb84e1566cfc830ac1ab1e285894a052060ab072c1010add8a966c9911ae923305c28c18214bc70b1f568d38d1a9c8b9c285876a245c5c229f8f36c8d0e0449a16211a48cc245c324648a161a248c91708a1d0c5826e589a1065d091131a34ea08908323570911142c2841b22645b17243e6d0ba43c50b0a10646e90f141c374889e2e122c89b62e88192546950b1ea048a04d081658384440c042cd8b36ad58d62522db08da0b09217434792161c2ea0f27092542c53f3669083045da1622d08240cb070f0225608481421f8b366d8a149893232a35396b9e4840e17e7cd97a75b6a9e4e1c07cdecd2e79384000000001010083b19fadb5cf270bf3e6cb83644c12e0c3a9f78c6d03849ab36ac18bba83cc270ae1cac58aaf4e1cac0b830e04e852b166d0833ed4bb1264491a8c9a57174878d84d020cb072814a45881e240c6a11ac51a72108906059135428d352e0893522b040e88182b42cd08340855e182916a25a8c2ac6950e9b6ba028385f9f5624d8b8902850f0c4eae80b8701f566c5a1120d70f14c8d2c10399026c18bb2264a9d3d5d5d0170bf3e6cbc3912960e111a9d70000000000470022c67cdeaeae58b8701fcdd6d7170bf3e6cbae1e3a230a185c2b87068d4c910c2e10ca870814c8d0b640892106c49a11244b0120162d5ab224cdfee74f070ab06fcf8f162a854b10a1d0eae8898701f566d58f162990234d8316252a54ae236900b0b2246810b9f75b41e4e11f3e9c6c05a25d2286c2d8b0600000000b0801010c6c8b220c0a35d444b8d843322ca811a24acd9f563c58a214199262409a10624b91032a44e9a3c4828d4183684b2280a1e14205993065c890b1418c3a73f01fb5d5d13f0bf3e3cbba362d089420c0b22644d2a874e9f5a2050384d979f4f01b0000000000000c00c6fcd973f4f5d2eb4ac25d59b1e474b6840ac2848890327489640ac313aba0561c07d59b2eac7a1220558906c898b64688122d264d8614a68d6402c2588d66f1ae8160e1c045f9b7e3cf976458943264151a460c08b9f62d53a21449170a1024591324acd905469583173478904292060ab072c10122c49b2270a5c387cf5f2aeb633ccc28c182173850f9f2a150a94f01b6a5cb31264716902c1c3c6280c0e16458db226c489024ea8718c4d2184821228c992566c19aa8c318d5401c38c6ba00e12ec899262448262c8c18216b852e1e384cf5f752790361a633c8070a30609489173850f58384060341857a6ee9ca94b0708640958a563c18b36c8d16ad8c880c2e1640835102c8b132441a916a5c2cf5f2253a95429b52e45583644d910044959b35342899374a7880e1560d28502acdce0cac48a163d60e582023d3e55e187850eca952a74888b42bc28616891f22a54a17efc1c00e334b081c28c1816a14db7265e0dcd2caa387017566d193074cb1840e1460c0ad0a3ee9f2255e1d6448b3820f0a188b7e0dfa4d2e80c16170608500000000000e20044c663271a402c2e0c102deed9ae3616458935285c8bb26ac19bba7caad3aa40ad0ab47890c6810b893eadd2af4e9fab16ad4a956ea57406c34c6ba00e1440c13126d893d3e5cb3c30408813b7efc1ba994d07081560cd97ba7de9d2b160df566ee9f90608ab06b4e95520448b9c3c34997550910694a81a956a558d69c591405c2cc99ba164450b0d10ac88b841d11ac28585183266151a644815d22230b86e9112c5c32388a02e1ba89111709836a8d22060afb336dcfb3064db120d4e15d4c8b8d84346daeb058699236d7c21951a054afa63582c37dd4c91e10c09d9a3e6e3360cc8112420d893025cb11217e0df566c1b5225ee9f4a04a8b5a7568f5a242c5ab56c4f972e946c059106040dd12664cd9f8d1a5ae89e10385f9f37734ba27e1000000000402040ec67eb6d744fc2fcf9b0795d1840e1460c9826c48b4e0c3e3266c5832a042cd46dae9171b0866859812624c84f970e350da25058701a6841b122d75122e3616c58302664cda1067d68f522c4972206346b1265d04244181542d91234d08165a3d6890510305b11934fba7d50b9c3d11205102866858d342055e1d7860a0a5839608581068c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
end Cert26
namespace Cert26
def data : List Entry := b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p51 p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71)
end Cert26
namespace Cert26
open Q6TwoAxis.Pair26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = (Zero.labels26) ∧
    (Zero.labels26).all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ (Zero.labels26)) :
    d < 2^32 ∧ h < 2^32 ∧ d &&& h = 0 ∧ ∃ i code, result d h i code := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp tables.2 _ lab)
  rw [←tables.1] at lab
  obtain ⟨⟨d',h',i,code⟩,mem,r⟩ := List.mem_map.mp lab
  change (d',h') = (d,h) at r
  cases r
  exact ⟨a,b,c,i,code,List.all_eq_true.mp ok _ mem⟩
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 28) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 28 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.Graph u (physical x G r) (present (physical x G r)) := by
  constructor
  · exact hu
  · intro i j e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x i 0 = x j 0 := by cases r <;> simpa using b
    exact hx.1 (funext fun k => Fin.cases t (fun l => congrFun h l) k)
  · intro i; unfold physical site; split <;> omega
  · intro z; simp [present]
  · intro i j
    unfold physical
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,adj u x hx]
    cases r <;> simp [Ne]

theorem massPair (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) (a : N) :
    let v := present (physical x G r)
    mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) := by
  let w := physical x G r
  let v := present w
  have g := graph u x hu hx G hG r
  have cnt (z : Nat) : (∑ i, if w i = z then (1:ℤ) else 0) = if v z then 1 else 0 := by
    by_cases hv : v z
    · obtain ⟨i,rfl⟩ := (g.occurs _).mp hv
      unfold w; simp only [if_pos hv,g.inj.eq_iff,Fintype.sum_ite_eq']
    · have ne (i) : w i ≠ z := fun h => hv ((g.occurs _).mpr ⟨i,h⟩)
      simp [ne,hv]
  change mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0)
  rw [←cnt,←cnt,←Finset.sum_add_distrib]
  unfold mass push
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : q x i = G a ↔ G.symm (q x i) = a := by rw [Equiv.symm_apply_eq]
  simp only [eq]
  exact (by decide +kernel : ∀ a b : N, ∀ c : Bool, (if b=a then (1:ℤ) else 0) =
    (if site b c = a.val then 1 else 0) + (if site b c = a.val+32 then 1 else 0)) a (G.symm (q x i)) (x i 0 ^^ r)

theorem bitBound (d i : Nat) (hd : d < 2^32) (hi : 32 ≤ i) : d.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))

theorem layers (d : Nat) (hd : d < 2^32) (v : Nat → Bool)
    (both : ∀ i : N, d.testBit i.val → v i.val = true ∧ v (i.val+32) = true) :
    ∀ z, (d ||| (d <<< 32)).testBit z → v z := by
  intro z h
  rw [Nat.testBit_or,Nat.testBit_shiftLeft] at h
  by_cases l : z < 32
  · exact (both ⟨z,l⟩ (by simpa [Nat.not_le.mpr l] using h)).1
  rw [bitBound _ _ hd (by omega)] at h
  have e : d.testBit (z-32) = true := by simpa [Nat.le_of_not_gt l] using h
  have r : z-32 < 32 := by by_contra! a; rw [bitBound _ _ hd a] at e; contradiction
  simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using (both ⟨z-32,r⟩ e).2
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem reject (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ Zero.labels26) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, occupancy D H i = mass x (G i)) : ∃ r, Cert26.Supported (present (physical x G r)) := by
  obtain ⟨d,h,dis,i,code,yes⟩ := Cert26.get D H lab
  let S := (2^32-1) ^^^ (D ||| H)
  let U := (2^32-1) ^^^ H
  obtain ⟨hit,proof⟩ := Bool.and_eq_true_iff.mp yes
  change S.testBit i = true at hit
  have short : i < 32 := by
    by_contra! e
    unfold S at hit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,bitBound _ _ d e,bitBound _ _ h e] at hit
    simp [Nat.not_lt.mpr e] at hit
  have mono (a : N) (ha : S.testBit a.val) : mass x (G a) = 1 := by
    rw [←hm,occupancy]
    simp only [S,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt] at ha
    cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at ha ⊢
  have m := mono ⟨i,short⟩ hit
  have occ1 : occ x (G ⟨i,short⟩) = 1 := by have := columnTypes u x hx (G ⟨i,short⟩); omega
  unfold occ at occ1
  split at occ1
  case isFalse => contradiction
  next ex =>
    obtain ⟨j,hj⟩ := ex
    let r := x j 0
    let v := present (physical x G r)
    have g := graph u x hu hx G hG r
    have both (a : N) := massPair u x hu hx G hG r a
    have one : Cert26.oriented v S := by
      intro n hn sn
      have t : mass x (G ⟨n,hn⟩) = (if v n then 1 else 0) + (if v (n+32) then 1 else 0) := both ⟨n,hn⟩
      rw [mono ⟨n,hn⟩ sn] at t
      cases c : v n <;> cases b : v (n+32) <;> simp [c,b] at t ⊢
    have ha : v i := (g.occurs i).mpr ⟨j,by simp [physical,hj,r,site]⟩
    have hb : v (i+32) = false := by
      rcases one i short hit with t|t
      · exact t.2
      · simp [ha] at t
    have fit : Cert26.Fits v (D ||| (D <<< 32)) (U ||| (U <<< 32)) := by
      constructor
      · apply layers D d
        intro a da
        have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [occupancy,if_pos da] at t
        split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega
      · have alive (a : N) (hv : v a.val = true ∨ v (a.val+32) = true) : U.testBit a.val := by
          have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
            (hm a).trans (both a)
          have no := congrArg (fun z : Nat => z.testBit a.val) dis
          simp only [Nat.testBit_and,Nat.zero_testBit] at no
          simp only [U,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
          unfold occupancy at t
          cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at no t ⊢
          rcases hv with hv|hv <;> rw [if_pos hv] at t <;> split_ifs at t <;> omega
        intro z hz
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases l : z < 32
        · exact Bool.or_eq_true_iff.mpr (.inl (alive ⟨z,l⟩ (.inl hz)))
        have b := g.bd z hz
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),alive ⟨z-32,by omega⟩ (.inr ?_)⟩))
        simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using hz
    refine ⟨r,Classical.byContradiction fun no => ?_⟩
    have zero := Cert26.sound v S g.bd one g.degree (g.reject no) 28 _ _ code
      (Cert26.up fit g.bd i (i+32) ha hb)
    exact Nat.zero_ne_one (zero.symm.trans (eq_of_beq proof))

end Q6TwoAxis.Pair26
end
namespace Cert26
def act (t i : Nat) : Nat := (t >>> (6*i)) % 64
def CheckMap (t m a : Nat) : Bool := (List.range 64).all fun i =>
  let j := act t i
  (a.testBit j == m.testBit i) &&
    (((adj i).map (act t)).all fun b => (adj j).contains b)

def InvMap (t r : Nat) : Bool :=
  (List.range 64).all fun i => act r (act t i) == i
structure Move (f : Nat → Nat) (m a : Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : ∀ i j, i < 64 → j < 64 → f i = f j → i = j
  adj' : ∀ i j, i < 64 → j < 64 → (f j ∈ adj (f i) ↔ j ∈ adj i)
  bit : ∀ i, i < 64 → a.testBit (f i) = m.testBit i

theorem forward {t m a : Nat} (ok : CheckMap t m a) (i j : Nat) (h : i < 64) (e : j ∈ adj i) :
    act t j ∈ adj (act t i) := by
  have s := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr h))
  exact List.contains_iff_mem.mp (List.all_eq_true.mp s.2 _ (List.mem_map_of_mem e))

theorem moveOf {t r m a : Nat} (ok : CheckMap t m a) (rev : CheckMap r a m) (inv : InvMap t r) :
    Move (act t) m a := by
  have b (i) : act t i < 64 := Nat.mod_lt _ (by decide)
  have v (i) (h : i < 64) : act r (act t i) = i :=
    beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr h))
  refine ⟨b,fun i j hi hj e => (v i hi).symm.trans ((congrArg (act r) e).trans (v j hj)),?_,?_⟩
  · intro i j hi hj
    refine ⟨fun e => ?_,forward ok i j hi⟩
    simpa only [v i hi,v j hj] using forward rev _ _ (b i) e
  · intro i hi
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
end Cert26
namespace Cert26
def tips (m : Nat) := (bits m).filter fun i => deg m i == 1
def donors : List Nat := [6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075, 9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555, 11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619]
def route (p : Nat × Nat × Nat × Nat) : Bool :=
  let (m,a,t,r) := p
  if a = 0 then (tips m).length < 4
  else donors.contains a && CheckMap t m a && CheckMap r a m && InvMap t r
def rm0 : List (Nat × Nat × Nat × Nat) := [(259489400913009600,13946279653250748555,0xaabebbbaffbf8a3cb39a7db7a29e39b2df3d821c31925d3528b69b38f79f08349318759720961930d71d001411105515,0xe39a29f3db2dc31821d35925ebbaabfbfbafcb38a3db79a761920971d30d41100151510569b28b79f38f493083597187),(262853906493220800,13946279653250748555,0xaabbafebbfbf8a39a7cb3db7a29b2de39f3d821925c31d3528b38f69b79f08318749359720930d61971d001105411515,0xe39a29ebbaabc31821cb38a3f3db2dfbfbafd35925db79a761920969b28b41100149308371d30d79f38f515105597187),(277083785976584640,13946279653250748555,0x55414445004075c34c6582485d61c64d20c27de3ce6da2cad74964c70860f7cb6ce78a68df69e6cf28e2ffebeeefaaea,0x1c65d60c24d23ce7de2ca6da14455404045034c75c2486589e6df68e2cf2beeffeaeaefa964d74860c70b6cf7ca68e78),(277153055209118400,13946279653250748555,0x51541110500171d61930d20959749318708379f69b38f28bd35c31925821f3de39b2da29db7cb39a78a3fbfebbbafaab,0x18759710551538f79f30d71d08349300141128b69b2096199a7db7925d35baffbfb2df3d8a3cb3821c31aabebba29e39),(280448291556795840,13946279653250748555,0x55445014404075c65834c2485d64d21c60c27de6da3ce2cad74c70964860f7ce78b6ca68df6cf29e68e2ffeefabeeaea,0x1c65d61445543ce7de34c75c0c24d20404502ca6da2486589e6df6964d74beeffeb6cf7c8e2cf2860c70aeaefaa68e78),(280517560789329600,13946279653250748555,0x51510541100171d30d61920959718749308379f38f69b28bd35925c31821f3db2de39a29db79a7cb38a3fbfbafebbaab,0x18759708349338f79f28b69b10551500141130d71d2096199a7db78a3cb3baffbfaabebb925d35821c31b2df3da29e39),(412329284553088050,9917834937763153035,0x30834910014171875951055138a3cb1821c379a7db5925d3b28b69920961f38f79d30d71baabeb9a29e3fbaffbdb2df3,0x14755710651604345300241234f75f30e71e24b65b20a61a967d77926d36863c73822c32b6ff7fb2ef3ea6be7ba2ae3a),(424385429548844850,9917834937763153035,0x30834910014138a3cb1821c371875951055179a7db5925d3b28b69920961baabeb9a29e3f38f79d30d71fbaffbdb2df3,0x14734f10630e04324b00220a55775f51671e45365b41261a967b6f926b2e863a6b822a2ad77f7fd36f3ec73e7bc32e3a),(565314144881318340,13946323616000159883,0x8aacba828c389aedbe92cd3c8ebcfb869c799efdff96dd7d08a49a00841818e59e10c51c0cb4db0494591cf5df14d55d,0x934830b3ca38975871b7da799b68b2bbeaba9f78f3bffafb11401031c21815505135d25919609239e29a1d70d33df2db),(565452683346385860,13946279653250748555,0xd35f3ddb7fbf925b2d9a7bafc31e39cb3ebb821a298a3aab51571d59779f10530d18738f41161949369b00120908328b,0xe39f3da29b2debbfbfaabbafc31d35821925cb3db78a39a761971d20930d69b79f28b38f411515001105493597083187),(568678650461529540,13946323616000159883,0x55d5df14d1cf51c59e10c18e4594db0490cb41849a00808ad7ddff96d9efd3cdbe92c9aec79cfb8698ebc38cba8288aa,0x7147963043867557d73453c76106922002826516d32412c3f34fb6b24ba6f75ff7b65be7e30eb2a20aa2e71ef3a61ae3),(568817188926597060,13946279653250748555,0xd35f3ddb7fbfc31e39cb3ebb925b2d9a7baf821a298a3aab51571d59779f41161949369b10530d18738f00120908328b,0xe39f3dc31d35ebbfbfcb3db7a29b2d821925aabbaf8a39a761971d41151569b79f49359720930d00110528b38f083187)]
set_option maxHeartbeats 20000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm12 : List (Nat × Nat × Nat × Nat) := [(664810277019459090,11640447621437640843,0x7553456512417d73c76d32c3714304610200796386692282f75b65e71a61ff7be7ef3ae3f34b24e30a20fb6ba6eb2aa2,0x5c77cf4c36cb58678e48268a54574d44164950470c400608de7fefce3eebda6faeca2eaad65f6dc61e69d24f2cc20e28),(664812336489831600,13946279653250748555,0xaabebb8a3cb3baffbf9a7db7a29e39821c31b2df3d925d3528b69b08349338f79f18759720961900141130d71d105515,0xd35925f3db2dc31821e39a29db79a7fbfbafcb38a3ebbaab51510571d30d41100161920959718779f38f49308369b28b),(664812338603760690,9917834937763153035,0xebeaaee3ca2ccb68a6c34824effaefe7da6dcf78e7c7586569e28e61c20c4960864140046df2cf65d24d4d70c7455045,0xbbeababffafb9b68b29f78f3b3ca38b7da7993483097587139e29a3df2db1960921d70d331c21835d259114010155051),(700841099140668600,13946323616000159883,0x8a18e00810c0cb1cf04914d49a59e41851c4db5df45955d8aa9ae82892c8eb9ef86996dcbadbec38d3ccfbdffc79d7d,0x10c00818e08a14d0491cf0cb51c41859e49a55d4595df4db92c8289ae8aa96d8699ef8ebd3cc38dbecbad7dc79dffcfb),(711913355142415890,11640447621437640843,0x7553456512417143046102007d73c76d32c3796386692282f75b65e71a61f34b24e30a20ff7be7ef3ae3fb6ba6eb2aa2,0x3c77d72c36d3386796282692345755241651304714200610be7ff7ae3ef3ba6fb6aa2eb2b65f75a61e71b24f34a20e30),(712476167656752690,9917834937763153035,0xebeaaee3ca2ceffaefe7da6dcb68a6c34824cf78e7c7586569e28e61c20c6df2cf65d24d4960864140044d70c7455045,0xdbecbadffcfb9ae8aa9ef8ebd3cc38d7dc7992c82896d86959e49a5df4db18e08a1cf0cb51c41855d45910c00814d049),(735726713296268400,13946279653250748555,0xaabbaf8a39a7ebbfbfcb3db7a29b2d821925e39f3dc31d3528b38f08318769b79f49359720930d00110561971d411515,0xd35925db79a7c31821cb38a3f3db2dfbfbafe39a29ebbaab51510559718741100149308371d30d79f38f61920969b28b),(771755475947105400,13946323616000159883,0x7557d76516d33453c72412c3714796610692304386200282f75ff7e71ef3b65be7a61ae3f34fb6e30eb2b24ba6a20aa2,0x74d7cf6496cb70c78e60868a5455c74414c3504586400482f6dfefe69eebf2cfaee28eaad65de7c61ce3d24da6c20ca2),(835950118722477000,13946323616000159883,0xaa2eb2a20e30ae3ef3a61e71ba6fb6b24f34be7ff7b65f752826922006102c36d32416513867963047143c77d7345755,0x96d869d7dc7992c828d3cc389ef8ebdffcfb9ae8aadbecba14d04955d45910c00851c4181cf0cb5df4db18e08a59e49a),(839314624302688200,13946323616000159883,0x7557d73453c76516d32412c3714796304386610692200282f75ff7b65be7e71ef3a61ae3f34fb6b24ba6e30eb2a20aa2,0x74d7cf5455c770c78e5045866496cb4414c360868a400482f6dfefd65de7f2cfaed24da6e69eebc61ce3e28eaac20ca2),(853613773018585800,13946323616000159883,0x7557d73453c77147963043866516d32412c3610692200282f75ff7b65be7f34fb6b24ba6e71ef3a61ae3e30eb2a20aa2,0x7557d73453c77147963043866516d32412c3610692200282f75ff7b65be7f34fb6b24ba6e71ef3a61ae3e30eb2a20aa2),(853683042251119560,13946279653250748555,0xd74f7cdf6ffec70e78cf2efa964b6c9e6bee860a688e2aea55475c5d67de4506584d26da14434c1c63ce0402480c22ca,0xe78f7cc70d74efaffecf2df6a68b6c860964aeabee8e29e665875c4505546da7de4d25d624834c0401442ca3ce0c21c6)]
set_option maxHeartbeats 20000000 in
theorem okrm12 : rm12.all route := by decide +kernel
def rm24 : List (Nat × Nat × Nat × Nat) := [(856978278598797000,13946323616000159883,0xaa2eb2a20e30ba6fb6b24f34ae3ef3a61e71be7ff7b65f752826922006103867963047142c36d32416513c77d7345755,0x975871b7da79934830b3ca389f78f3bffafb9b68b2bbeaba15505135d25911401031c2181d70d33df2db19609239e29a),(857047547831330760,13946279653250748555,0xd74f7cdf6ffe964b6c9e6beec70e78cf2efa860a688e2aea55475c5d67de14434c1c63ce4506584d26da0402480c22ca,0xe78f7ca68b6cefaffeaeabeec70d74860964cf2df68e29e665875c24834c6da7de2ca3ce4505540401444d25d60c21c6),(952620637548420240,13946279653250748555,0x55414475c34c4500406582485d61c67de3ce4d20c26da2cad74964f7cb6cc70860e78a68df69e6ffebeecf28e2efaaea,0x2ca6da0c24d23ce7de1c65d624865804045034c75c144554aeaefa8e2cf2beeffe9e6df6a68e78860c70b6cf7c964d74),(952690937573104800,13946279653250748555,0x51541171d61910500130d20959749379f69b18708338f28bd35c31f3de39925821b2da29db7cb3fbfebb9a78a3bafaab,0x28b69b20961938f79f30d71d083493001411187597105515aabebba29e39baffbfb2df3d8a3cb3821c319a7db7925d35),(952690939687033890,9917834937763153035,0xebecb6effcf7aae8a6aef8e7e3cc34e7dc75a2c824a6d86569e4966df4d728e0862cf0c761c41465d45520c00424d045,0xebeaaeeffaefe3ca2ce7da6dcb68a6cf78e7c34824c7586569e28e6df2cf61c20c65d24d4960864d70c7414004455045),(952759178127416850,9917834937763153035,0x5d35511c31417db7593cb34959251018210079a71838a308df3d719e3961ffbf79bebb69db2d309a2920fbaf38baab28,0x5c75455865047cf74d78e70c4c34414824006cb64968a608de7d65da6d24feff6dfaef2cce3c61ca2c20eebe69eaae28),(953253855280585770,11640447621437640843,0x7557d77147963453c73043866516d36106922412c3200282f75ff7f34fb6b65be7b24ba6e71ef3e30eb2a61ae3a20aa2,0x7597db3493cb71879a30838a5515d31411c3510592100182f79ffbb69bebf38fbab28baad71df39619e3d30db29209a2),(953324155305270330,9917834937763153035,0x5d37db59279a5517595107181c33cb18238a141349100308df3ffbdb2fbad71f79d30f389e3beb9a2baa961b69920b28,0x7595517185107db5d379a5923491413081003cb1c338a182f79d71f38d30ffbdf3fbadb2b69961b28920beb9e3baa9a2),(970635018873838740,13946323616000159883,0x8aacba9aedbe828c3892cd3c8ebcfb9efdff869c7996dd7d08a49a18e59e00841810c51c0cb4db1cf5df04945914d55d,0xa38830b3c934a79871b7d975aba8b2bbe9b6afb8f3bff9f721801031c11425905135d15529a09239e1962db0d33df1d7),(970775618923207860,13946279653250748555,0xd35f3d925b2ddb7fbf9a7bafc31e39821a29cb3ebb8a3aab51571d10530d59779f18738f41161900120949369b08328b,0xd35f3d925b2ddb7fbf9a7bafc31e39821a29cb3ebb8a3aab51571d10530d59779f18738f41161900120949369b08328b),(970775621037136950,9917834937763153035,0x8658e7c75cf78248a6c34cb6a6daefe7deffa2caaee3cebe0450c74554d700408641449624d2cf65d6df20c28e61c69e,0xa20aa2a61ae3e30eb2e71ef3b24ba6b65be7f34fb6f75ff72002822412c36106926516d33043863453c77147967557d7),(982691114443917090,9917834937763153035,0xebecb6effcf7e3cc34e7dc75aae8a6aef8e7a2c824a6d86569e4966df4d761c41465d45528e0862cf0c720c00424d045,0xebecb6effcf7e3cc34e7dc75aae8a6aef8e7a2c824a6d86569e4966df4d761c41465d45528e0862cf0c720c00424d045)]
set_option maxHeartbeats 20000000 in
theorem okrm24 : rm24.all route := by decide +kernel
def rm36 : List (Nat × Nat × Nat × Nat) := [(982693279107433770,11640447621437640843,0xdbed3cdffd7d9ae92c9ef96dcbac38cfbc798aa8288eb86959e51c5df55d18e10c1cf14d49a4184db45908a0080cb049,0xebee3caaea2ceffe7daefa6dcb6c348a6824cf7c758e786569e61c28e20c6df65d2cf24d4964140860044d74550c7045),(988719700223941800,13946323616000159883,0x7557d77147963453c73043866516d36106922412c3200282f75ff7f34fb6b65be7b24ba6e71ef3e30eb2a61ae3a20aa2,0x7597db3493cb71879a30838a5515d31411c3510592100182f79ffbb69bebf38fbab28baad71df39619e3d30db29209a2),(988790000248626360,13946279653250748555,0xd74f7cc70e78df6ffecf2efa964b6c860a689e6bee8e2aea55475c4506585d67de4d26da14434c0402481c63ce0c22ca,0xd74f7cc70e78df6ffecf2efa964b6c860a689e6bee8e2aea55475c4506585d67de4d26da14434c0402481c63ce0c22ca),(1000142631715391250,9917834937763153035,0x5d35511c31415925101821007db7593cb34979a71838a308df3d719e3961db2d309a2920ffbf79bebb69fbaf38baab28,0x3c73453863047d77557967142c32412822006d3651692610be7b65ba6b24ff7f75fb6f34ae3a61aa2a20ef3e71eb2e30),(1000707608893244730,9917834937763153035,0x5d37db59279a1c33cb18238a551759510718141349100308df3ffbdb2fba9e3beb9a2baad71f79d30f38961b69920b28,0x7593497183087db3cb79a38a5511415101005d31c3592182f79b69f38b28ffbbebfbabaad71961d30920df39e3db29a2),(1000775795794020150,9917834937763153035,0x8658e7c75cf7a6daefe7deff8248a6c34cb6a2caaee3cebe0450c74554d724d2cf65d6df00408641449620c28e61c69e,0xc20ca2c61ce3e28eaae69eebd24da6d65de7f2cfaef6dfef4004824414c360868a6496cb5045865455c770c78e74d7cf),(1023535014354857040,13946279653250748555,0x55445075c65814404034c2485d64d27de6da1c60c23ce2cad74c70f7ce78964860b6ca68df6cf2ffeefa9e68e2beeaea,0x2ca6da2486583ce7de34c75c0c24d20404501c65d6144554aeaefaa68e78beeffeb6cf7c8e2cf2860c709e6df6964d74),(1023605314379541600,13946279653250748555,0x51510571d30d41100161920959718779f38f49308369b28bd35925f3db2dc31821e39a29db79a7fbfbafcb38a3ebbaab,0x28b69b08349338f79f18759720961900141130d71d105515aabebb8a3cb3baffbf9a7db7a29e39821c31b2df3d925d35),(1041549395680275540,13946323616000159883,0x55d5df51c59e14d1cf10c18e4594db41849a0490cb00808ad7ddffd3cdbe96d9ef92c9aec79cfbc38cba8698eb8288aa,0x71879a30838a7597db3493cb5105921001825515d31411c3f38fbab28baaf79ffbb69bebd30db29209a2d71df39619e3),(1041689995729644660,13946279653250748555,0xd35f3dc31e39db7fbfcb3ebb925b2d821a299a7baf8a3aab51571d41161959779f49369b10530d00120918738f08328b,0xd35f3dc31e39db7fbfcb3ebb925b2d821a299a7baf8a3aab51571d41161959779f49369b10530d00120918738f08328b),(1059634077030378600,13946323616000159883,0xaa2eb2ba6fb6a20e30b24f34ae3ef3be7ff7a61e71b65f752826923867962006103047142c36d33c77d7241651345755,0xa79871b7d975a38830b3c934afb8f3bff9f7aba8b2bbe9b625905135d15521801031c1142db0d33df1d729a09239e196),(1059704377055063160,13946279653250748555,0xd74f7c964b6cdf6ffe9e6beec70e78860a68cf2efa8e2aea55475c14434c5d67de1c63ce4506580402484d26da0c22ca,0xd74f7c964b6cdf6ffe9e6beec70e78860a68cf2efa8e2aea55475c14434c5d67de1c63ce4506580402484d26da0c22ca)]
set_option maxHeartbeats 20000000 in
theorem okrm36 : rm36.all route := by decide +kernel
def rm48 : List (Nat × Nat × Nat × Nat) := [(1430005221595519440,13946323616000159883,0x55d14d5df1cf51c10c59e18e4590494db0cb41800849a08ad7d96ddff9efd3c92cdbe9aec79869cfb8ebc38828cba8aa,0x6927962823866d37d72c33c7610714200304651755241345eb2fb6aa2ba6ef3ff7ae3be7e30f34a20b24e71f75a61b65),(1430143760060586960,13946279653250748555,0x28b08320900138f18730d10569b49361941179f59771d515aab8a3a29821baf9a7b2d925ebbcb3e39c31fbfdb7f3dd35,0x18708338f28b10500130d20959749379f69b51541171d6199a78a3bafaab925821b2da29db7cb3fbfebbd35c31f3de39),(1433369727175730640,13946323616000159883,0x8aa828cbac389ae92cdbed3c8eb869cfbc799ef96ddffd7d08a00849a41818e10c59e51c0cb0494db4591cf14d5df55d,0x8b2830abaa388f3871afba799b6934bbeb3c9f7975bffb7d09201029a2180d30512db25919611439e31c1d71553df35d),(1433508265640798160,13946279653250748555,0x28b08320900169b49361941138f18730d10579f59771d515aab8a3a29821ebbcb3e39c31baf9a7b2d925fbfdb7f3dd35,0x18708359749310500151541138f28b79f69b30d20971d6199a78a3db7cb3925821d35c31bafaabfbfebbb2da29f3de39),(2105541042375204240,13946323616000159883,0xf75e71ff7ef3f34e30fb6eb2b65a61be7ae3b24a20ba6aa27556517d76d37146107966923452413c72c3304200386282,0xef3ff7e71f75eb2fb6e30f34ae3be7a61b65aa2ba6a20b246d37d76517556927966107142c33c7241345282386200304),(2105681642424573360,13946279653250748555,0x28b08338f18720900130d10569b49379f59761941171d515aab8a3baf9a7a29821b2d925ebbcb3fbfdb7e39c31f3dd35,0x28b08338f18720900130d10569b49379f59761941171d515aab8a3baf9a7a29821b2d925ebbcb3fbfdb7e39c31f3dd35),(2153345473625032624,6416268772469163147,0x4d74554964140c70450860046df65d69e61c2cf24d28e20ccf7c75cb6c348e78658a6824effe7debee3caefa6daaea2c,0x38a3083cb34979a7187db7591821001c31415925105d3551baab28bebb69fbaf38ffbf799a29209e3961db2d30df3d71),(2167274603383884600,0,0x0,0x0),(2176455419181641040,13946323616000159883,0x8aa8289ae92ccbac38dbed3c8eb8699ef96dcfbc79dffd7d08a00818e10c49a41859e51c0cb0491cf14d4db4595df55d,0x8b28309b69348f38719f7975abaa38bbeb3cafba79bffb7d0920101961140d30511d715529a21839e31c2db2593df35d),(2176596019231010160,13946279653250748555,0x28b08369b49320900161941138f18779f59730d10571d515aab8a3ebbcb3a29821e39c31baf9a7fbfdb7b2d925f3dd35,0x28b08369b49320900161941138f18779f59730d10571d515aab8a3ebbcb3a29821e39c31baf9a7fbfdb7b2d925f3dd35),(2220895344851258224,6416268772469163147,0x4d74550c70454964140860046df65d2cf24d69e61c28e20ccf7c758e7865cb6c348a6824effe7daefa6debee3caaea2c,0x3863043c73457967147d77552822002c32416926106d3651ba6b24be7b65fb6f34ff7f75aa2a20ae3a61eb2e30ef3e71),(2390788497067881990,11640447621437640843,0xdbe9aecba8aad3c92cc38828dff9efcfb8ebd7d96dc7986959e18e49a08a51c10c4180085df1cf4db0cb55d14d459049,0xbbe9b6aba8b2bff9f7afb8f3b3c934a38830b7d975a7987139e19629a0923df1d72db0d331c11421801035d155259051)]
set_option maxHeartbeats 20000000 in
theorem okrm48 : rm48.all route := by decide +kernel
def rm60 : List (Nat × Nat × Nat × Nat) := [(2390790659617469580,13946279653250748555,0xaab8a3ebbcb3baf9a7fbfdb7a29821e39c31b2d925f3dd3528b08369b49338f18779f59720900161941130d10571d515,0xcb38a3ebbaabc31821e39a29db79a7fbfbafd35925f3db2d49308369b28b41100161920959718779f38f51510571d30d),(2390790661731398670,9917834937763153035,0xebee3caaea2ccb6c348a6824effe7daefa6dcf7c758e786569e61c28e20c4964140860046df65d2cf24d4d74550c7045,0xbbeb3cbffb7d9b69349f7975abaa38afba798b28308f387139e31c3df35d1961141d715529a2182db2590920100d3051),(2426819319189091500,13946323616000159883,0x8a00818e10c0cb0491cf14d49a41859e51c4db4595df55d8aa8289ae92c8eb8699ef96dcbac38dbed3ccfbc79dffd7d,0x8a00818e10c0cb0491cf14d49a41859e51c4db4595df55d8aa8289ae92c8eb8699ef96dcbac38dbed3ccfbc79dffd7d),(2434527069610627590,11640447621437640843,0xdbe9aecba8aadff9efcfb8ebd3c92cc38828d7d96dc7986959e18e49a08a5df1cf4db0cb51c10c41800855d14d459049,0xdbe9aecba8aadff9efcfb8ebd3c92cc38828d7d96dc7986959e18e49a08a5df1cf4db0cb51c10c41800855d14d459049),(2435089985204179470,9917834937763153035,0xebee3caaea2ceffe7daefa6dcb6c348a6824cf7c758e786569e61c28e20c6df65d2cf24d4964140860044d74550c7045,0xdbed3cdffd7d9ae92c9ef96dcbac38cfbc798aa8288eb86959e51c5df55d18e10c1cf14d49a4184db45908a0080cb049),(2458340530843695180,13946279653250748555,0xaab8a3baf9a7ebbcb3fbfdb7a29821b2d925e39c31f3dd3528b08338f18769b49379f59720900130d10561941171d515,0xcb38a3db79a7c31821d35925ebbaabfbfbafe39a29f3db2d49308359718741100151510569b28b79f38f61920971d30d),(2494369190415317100,13946323616000159883,0x7556517d76d33452413c72c3714610796692304200386282f75e71ff7ef3b65a61be7ae3f34e30fb6eb2b24a20ba6aa2,0x6cb7cf64974d68a78e60870c4c35c7441545482586400504eebfefe69f6deaafaee28f2cce3de7c61d65ca2da6c20d24),(2565332272150879200,13946323616000159883,0x7553457d73c76512416d32c3714304796386610200692282f75b65ff7be7e71a61ef3ae3f34b24fb6ba6e30a20eb2aa2,0x6cb7cf4c35c768a78e48258664974d44154560870c400504eebfefce3de7eaafaeca2da6e69f6dc61d65e28f2cc20d24),(2568696777731090400,13946323616000159883,0xaa2a20eb2e30ae3a61ef3e71ba6b24fb6f34be7b65ff7f752822006926102c32416d36513863047967143c73457d7755,0x8eb869cfbc798aa828cbac389ef96ddffd7d9ae92cdbed3c0cb0494db45908a00849a4181cf14d5df55d18e10c59e51c),(2582995926446988000,13946323616000159883,0xaa2a20eb2e30ba6b24fb6f34ae3a61ef3e71be7b65ff7f752822006926103863047967142c32416d36513c73457d7755,0x8f3871afba798b2830abaa389f7975bffb7d9b6934bbeb3c0d30512db25909201029a2181d71553df35d19611439e31c),(2583065195679521760,13946279653250748555,0x2ca0c22480406da4d26584503ce1c634c1447de5d675c554aea8e2a68860efacf2e78c70bee9e6b6c964ffedf6f7cd74,0x1c60c25d64d21440405544503ce2ca7de6da34c24875c6589e68e2df6cf2964860d74c70beeaeaffeefab6ca68f7ce78),(2586360432027199200,13946323616000159883,0x7553457d73c77143047963866512416d32c3610200692282f75b65ff7be7f34b24fb6ba6e71a61ef3ae3e30a20eb2aa2,0x6d37d72c33c7692796282386651755241345610714200304ef3ff7ae3be7eb2fb6aa2ba6e71f75a61b65e30f34a20b24)]
set_option maxHeartbeats 20000000 in
theorem okrm60 : rm60.all route := by decide +kernel
def rm72 : List (Nat × Nat × Nat × Nat) := [(2586429701259732960,13946279653250748555,0x2ca0c22480403ce1c634c1446da4d26584507de5d675c554aea8e2a68860bee9e6b6c964efacf2e78c70ffedf6f7cd74,0x1c60c23ce2ca14404034c2485d64d27de6da55445075c6589e68e2beeaea964860b6ca68df6cf2ffeefad74c70f7ce78),(2967249212763420300,13946323616000159883,0x7556513452417d76d33c72c3714610304200796692386282f75e71b65a61ff7ef3be7ae3f34e30b24a20fb6eb2ba6aa2,0x5c77cf54574d58678e50470c4c36cb44164948268a400608de7fefd65f6dda6faed24f2cce3eebc61e69ca2eaac20e28),(2970653146143399600,13946323616000159883,0x7553456512417d73c76d32c3714304610200796386692282f75b65e71a61ff7be7ef3ae3f34b24e30a20fb6ba6eb2aa2,0x5c77cf4c36cb58678e48268a54574d44164950470c400608de7fefce3eebda6faeca2eaad65f6dc61e69d24f2cc20e28),(3010987785306165900,13946323616000159883,0xd7d96dc79869dff9efcfb8ebd3c92cc38828dbe9aecba8aa55d14d4590495df1cf4db0cb51c10c41800859e18e49a08a,0xda6faeca2eaade7fefce3eebd24f2cc20e28d65f6dc61e6958678e48268a5c77cf4c36cb50470c40060854574d441649),(3017756224266356400,13946323616000159883,0xd7dc7996d869dffcfb9ef8ebd3cc3892c828dbecba9ae8aa55d45914d0495df4db1cf0cb51c41810c00859e49a18e08a,0xda6faed24f2cde7fefd65f6dca2eaac20e28ce3eebc61e6958678e50470c5c77cf54574d48268a4006084c36cb441649),(3034799083989645900,13946323616000159883,0x8a0080cb04918e10c1cf14d49a4184db45959e51c5df55d8aa8288eb8699ae92c9ef96dcbac38cfbc79dbed3cdffd7d,0x8600428e20c0c70452cf24d49641469e61c4d74556df65d8a6824aaea2c8e7865aefa6dcb6c34ebee3ccf7c75effe7d),(3041567522949836400,13946323616000159883,0xaa2a20ae3a61eb2e30ef3e71ba6b24be7b65fb6f34ff7f752822002c32416926106d36513863043c73457967147d7755,0x8e7865cf7c758a6824cb6c34aefa6deffe7daaea2cebee3c0c70454d74550860044964142cf24d6df65d28e20c69e61c),(3081902162112602700,13946323616000159883,0x8a0080cb04949a4184db45918e10c1cf14d59e51c5df55d8aa8288eb869cbac38cfbc799ae92c9ef96ddbed3cdffd7d,0x860044964140c70454d745528e20c69e61c2cf24d6df65d8a6824cb6c348e7865cf7c75aaea2cebee3caefa6deffe7d),(3085306095492582000,13946323616000159883,0xaa2a20ae3a61ba6b24be7b65eb2e30ef3e71fb6f34ff7f752822002c32413863043c73456926106d36517967147d7755,0x8e7865aefa6d8a6824aaea2ccf7c75effe7dcb6c34ebee3c0c70452cf24d08600428e20c4d74556df65d49641469e61c),(3213643583737747500,13946323616000159883,0xd7d96ddff9efc79869cfb8ebd3c92cdbe9aec38828cba8aa55d14d5df1cf4590494db0cb51c10c59e18e41800849a08a,0xeaafaeca2da6eebfefce3de7e28f2cc20d24e69f6dc61d6568a78e4825866cb7cf4c35c760870c40050464974d441545),(3217008089317958700,13946323616000159883,0x8a00849a4180cb0494db45918e10c59e51c1cf14d5df55d8aa828cbac388eb869cfbc799ae92cdbed3c9ef96ddffd7d,0x8a00849a4180cb0494db45918e10c59e51c1cf14d5df55d8aa828cbac388eb869cfbc799ae92cdbed3c9ef96ddffd7d),(3258463510900218930,9917834937763153035,0x30871838a79a3497593cb7db1005101825921415511c35d3b28f38baafbab69f79bebffb920d309a2db2961d719e3df3,0x45955d41851c04914d00810c4db5df49a59e0cb1cf08a18ec79d7dc38d3c86996d82892ccfbdffcbadbe8eb9ef8aa9ae)]
set_option maxHeartbeats 20000000 in
theorem okrm72 : rm72.all route := by decide +kernel
def rm84 : List (Nat × Nat × Nat × Nat) := [(3258531747226672800,13946323616000159883,0xaa2a20ba6b24eb2e30fb6f34ae3a61be7b65ef3e71ff7f752822003863046926107967142c32413c73456d36517d7755,0x8f38719f79758b28309b6934afba79bffb7dabaa38bbeb3c0d30511d71550920101961142db2593df35d29a21839e31c),(3258602047251357360,13946279653250748555,0x2ca0c26da4d22480406584503ce1c67de5d634c14475c554aea8e2efacf2a68860e78c70bee9e6ffedf6b6c964f7cd74,0x2ca0c26da4d22480406584503ce1c67de5d634c14475c554aea8e2efacf2a68860e78c70bee9e6ffedf6b6c964f7cd74),(3270519655895975730,9917834937763153035,0x30871838a79a1005101825923497593cb7db1415511c35d3b28f38baafba920d309a2db2b69f79bebffb961d719e3df3,0x25935d21831c0511550101142db3df29a39e0d31d7092196a79b7da38b3c871975830934afbbffababbe8f39f78b29b6),(3270590007460267830,11640447621437640843,0x869c7996dd7d8ebcfb9efdff828c3892cd3c8aacba9aedbe04945914d55d0cb4db1cf5df00841810c51c08a49a18e59e,0xc20e28d24f2cc61e69d65f6dca2eaada6faece3eebde7fef40060850470c44164954574d48268a58678e4c36cb5c77cf),(3276408074336181300,0,0x0,0x0),(3276477892225637430,11640447621437640843,0x869c7996dd7d828c3892cd3c8ebcfb9efdff8aacba9aedbe04945914d55d00841810c51c0cb4db1cf5df08a49a18e59e,0xa20e30b24f34a61e71b65f75aa2eb2ba6fb6ae3ef3be7ff72006103047142416513457552826923867962c36d33c77d7),(3287971171053520800,13946323616000159883,0xaa2a20ba6b24ae3a61be7b65eb2e30fb6f34ef3e71ff7f752822003863042c32413c73456926107967146d36517d7755,0x8eb8699ef96d8aa8289ae92ccfbc79dffd7dcbac38dbed3c0cb0491cf14d08a00818e10c4db4595df55d49a41859e51c),(3305985500839331760,13946279653250748555,0x2ca0c26da4d23ce1c67de5d624804065845034c14475c554aea8e2efacf2bee9e6ffedf6a68860e78c70b6c964f7cd74,0x4d20c26da2ca4500406582485d61c67de3ce55414475c34ccf28e2efaaeac70860e78a68df69e6ffebeed74964f7cb6c),(3329446124033109600,13946323616000159883,0xd7dc79dffcfbd3cc38dbecba96d8699ef8eb92c8289ae8aa55d4595df4db51c41859e49a14d0491cf0cb10c00818e08a,0xeb2fb6e30f34ef3ff7e71f75aa2ba6a20b24ae3be7a61b656927966107146d37d76517552823862003042c33c7241345),(3329516424057794160,13946279653250748555,0x2ca0c23ce1c624804034c1446da4d27de5d665845075c554aea8e2bee9e6a68860b6c964efacf2ffedf6e78c70f7cd74,0x2ca0c23ce1c624804034c1446da4d27de5d665845075c554aea8e2bee9e6a68860b6c964efacf2ffedf6e78c70f7cd74),(3355521042279746400,13946323616000159883,0xd7dc79dffcfb96d8699ef8ebd3cc38dbecba92c8289ae8aa55d4595df4db14d0491cf0cb51c41859e49a10c00818e08a,0xeaafaee28f2ceebfefe69f6dca2da6c20d24ce3de7c61d6568a78e60870c6cb7cf64974d4825864005044c35c7441545),(3373535372065557360,13946279653250748555,0x2ca0c23ce1c66da4d27de5d624804034c14465845075c554aea8e2bee9e6efacf2ffedf6a68860b6c964e78c70f7cd74,0x4d20c25d61c64500405541446da2ca7de3ce65824875c34ccf28e2df69e6c70860d74964efaaeaffebeee78a68f7cb6c)]
set_option maxHeartbeats 20000000 in
theorem okrm84 : rm84.all route := by decide +kernel
def rm96 : List (Nat × Nat × Nat × Nat) := [(3543289985850651780,13946279653250748555,0x55475c14434c4506580402485d67de1c63ce4d26da0c22cad74f7c964b6cc70e78860a68df6ffe9e6beecf2efa8e2aea,0x34c75c1445543ce7de1c65d62486580404502ca6da0c24d2b6cf7c964d74beeffe9e6df6a68e78860c70aeaefa8e2cf2),(3543360337414943880,13946279653250748555,0x51571d41161910530d00120959779f49369b18738f08328bd35f3dc31e39925b2d821a29db7fbfcb3ebb9a7baf8a3aab,0x30d71d20961938f79f28b69b105515001411187597083493b2df3da29e39baffbfaabebb925d35821c319a7db78a3cb3),(3561304315636462740,13946323616000159883,0x8aa9aecbadbe82892cc38d3c8eb9efcfbdff86996dc79d7d08a18e49a59e00810c41851c0cb1cf4db5df04914d45955d,0xa38830aba8b2a79871afb8f3b3c934bbe9b6b7d975bff9f721801029a0922590512db0d331c11439e19635d1553df1d7),(3561445018765046940,13946279653250748555,0xd35925f3db2ddb79a7fbfbafc31821e39a29cb38a3ebbaab51510571d30d59718779f38f41100161920949308369b28b,0xcb3ebb8a3aabdb7fbf9a7bafc31e39821a29d35f3d925b2d49369b08328b59779f18738f41161900120951571d10530d),(3579388996986565800,13946323616000159883,0xd7ddffd3cdbec79cfbc38cba96d9ef92c9ae8698eb8288aa55d5df51c59e4594db41849a14d1cf10c18e0490cb00808a,0xf38fbad30db2f79ffbd71df3b28baa9209a2b69beb9619e371879a5105927597db5515d330838a1001823493cb1411c3),(3579459348550857900,13946279653250748555,0xd74c70f7ce78df6cf2ffeefa964860b6ca689e68e2beeaea55445075c6585d64d27de6da14404034c2481c60c23ce2ca,0xcf2efac70e78df6ffed74f7c8e2aea860a689e6bee964b6c4d26da4506585d67de55475c0c22ca0402481c63ce14434c),(3610839857076877380,13946279653250748555,0x55475c45065814434c0402485d67de4d26da1c63ce0c22cad74f7cc70e78964b6c860a68df6ffecf2efa9e6bee8e2aea,0x34c75c2486583ce7de2ca6da1445540404501c65d60c24d2b6cf7ca68e78beeffeaeaefa964d74860c709e6df68e2cf2),(3610910208641169480,13946279653250748555,0x51571d10530d41161900120959779f18738f49369b08328bd35f3d925b2dc31e39821a29db7fbf9a7bafcb3ebb8a3aab,0x30d71d10551538f79f18759720961900141128b69b083493b2df3d925d35baffbf9a7db7a29e39821c31aabebb8a3cb3),(3628854186862688340,13946323616000159883,0xf75ff7f34fb6e71ef3e30eb2b65be7b24ba6a61ae3a20aa27557d77147966516d36106923453c73043862412c3200282,0xf79ffbd71df3f38fbad30db2b69beb9619e3b28baa9209a27597db5515d371879a5105923493cb1411c330838a100182),(3628994889991272540,13946279653250748555,0xd35c31f3de39db7cb3fbfebb925821b2da299a78a3bafaab51541171d61959749379f69b10500130d20918708338f28b,0xcb3ebbc31e39db7fbfd35f3d8a3aab821a299a7baf925b2d49369b41161959779f51571d08328b00120918738f10530d),(3646938868212791400,13946323616000159883,0xaa2ba6eb2fb6a20b24e30f34ae3be7ef3ff7a61b65e71f752823866927962003046107142c33c76d37d7241345651755,0xa79871afb8f3a38830aba8b2b7d975bff9f7b3c934bbe9b62590512db0d321801029a09235d1553df1d731c11439e196),(3647009219777083500,13946279653250748555,0xd74964f7cb6cdf69e6ffebeec70860e78a68cf28e2efaaea55414475c34c5d61c67de3ce4500406582484d20c26da2ca,0xcf2efa8e2aeadf6ffe9e6beec70e78860a68d74f7c964b6c4d26da0c22ca5d67de1c63ce45065804024855475c14434c)]
set_option maxHeartbeats 20000000 in
theorem okrm96 : rm96.all route := by decide +kernel
def rm108 : List (Nat × Nat × Nat × Nat) := [(3831519262423627140,13946323616000159883,0xf75ff7e71ef3f34fb6e30eb2b65be7a61ae3b24ba6a20aa27557d76516d37147966106923453c72412c3304386200282,0xf75ff7e71ef3f34fb6e30eb2b65be7a61ae3b24ba6a20aa27557d76516d37147966106923453c72412c3304386200282),(3831659965552211340,13946279653250748555,0x28b38f08318720930d00110569b79f49359761971d411515aabbaf8a39a7a29b2d821925ebbfbfcb3db7e39f3dc31d35,0x30d10538f18720900128b08371d51579f59761941169b493b2d925baf9a7a29821aab8a3f3dd35fbfdb7e39c31ebbcb3),(3875959291172459404,6416268772469163147,0x4d74964554140c70860450046df69e65d61c2cf28e24d20ccf7cb6c75c348e78a6865824effebee7de3caefaaea6da2c,0x38c2883cd2c979c6987dd6d91840801c50c15944905d54d1bacaa8bedae9fbceb8ffdef99a48a09e58e1db4cb0df5cf1),(3893252823432307500,0,0x0,0x0),(3899069133649852740,13946323616000159883,0x8aa9ae82892ccbadbec38d3c8eb9ef86996dcfbdffc79d7d08a18e00810c49a59e41851c0cb1cf04914d4db5df45955d,0x9348309b68b29758719f78f3b3ca38bbeabab7da79bffafb1140101960921550511d70d331c21839e29a35d2593df2db),(3899209836778436940,13946279653250748555,0x28b69b08349320961900141138f79f18759730d71d105515aabebb8a3cb3a29e39821c31baffbf9a7db7b2df3d925d35,0x30d10571d51520900161941138f18779f59728b08369b493b2d925f3dd35a29821e39c31baf9a7fbfdb7aab8a3ebbcb3),(3946873667978896204,6416268772469163147,0x4d70c74550454960864140046df2cf65d24d69e28e61c20ccf78e7c75865cb68a6c34824effaefe7da6debeaaee3ca2c,0x3862823c72c37966927d76d3304200345241714610755651ba6aa2be7ae3fb6eb2ff7ef3b24a20b65a61f34e30f75e71),(4078334660451948600,13946323616000159883,0x8a49a0084180cb4db04945918e59e10c51c1cf5df14d55d8aacba828c388ebcfb869c799aedbe92cd3c9efdff96dd7d,0x10c00851c41814d04955d45918e08a59e49a1cf0cb5df4db92c828d3cc3896d869d7dc799ae8aadbecba9ef8ebdffcfb),(4081699166032159800,13946323616000159883,0xd7ddff96d9efc79cfb8698ebd3cdbe92c9aec38cba8288aa55d5df14d1cf4594db0490cb51c59e10c18e41849a00808a,0xf2cfaed24da6f6dfefd65de7e28eaac20ca2e69eebc61ce370c78e50458674d7cf5455c760868a4004826496cb4414c3),(4119818890560894600,13946323616000159883,0xaa2ba6a20b24eb2fb6e30f34ae3be7a61b65ef3ff7e71f752823862003046927966107142c33c72413456d37d7651755,0x9758719f78f39348309b68b2b7da79bffafbb3ca38bbeaba1550511d70d311401019609235d2593df2db31c21839e29a),(4119889242125186700,13946279653250748555,0x2ca6da0c24d22486580404503ce7de1c65d634c75c144554aeaefa8e2cf2a68e78860c70beeffe9e6df6b6cf7c964d74,0x34c14475c5542480406584503ce1c67de5d62ca0c26da4d2b6c964f7cd74a68860e78c70bee9e6ffedf6aea8e2efacf2),(4137695217670403100,0,0x0,0x0)]
set_option maxHeartbeats 20000000 in
theorem okrm108 : rm108.all route := by decide +kernel
def rm120 : List (Nat × Nat × Nat × Nat) := [(4145893808807531400,13946323616000159883,0xaa2ba6a20b24ae3be7a61b65eb2fb6e30f34ef3ff7e71f752823862003042c33c72413456927966107146d37d7651755,0x96d8699ef8eb92c8289ae8aad7dc79dffcfbd3cc38dbecba14d0491cf0cb10c00818e08a55d4595df4db51c41859e49a),(4163908190132949900,13946279653250748555,0x2ca6da0c24d23ce7de1c65d624865804045034c75c144554aeaefa8e2cf2beeffe9e6df6a68e78860c70b6cf7c964d74,0x55414475c34c4500406582485d61c67de3ce4d20c26da2cad74964f7cb6cc70860e78a68df69e6ffebeecf28e2efaaea),(4187368761787120200,13946323616000159883,0xd7ddffc79cfbd3cdbec38cba96d9ef8698eb92c9ae8288aa55d5df4594db51c59e41849a14d1cf0490cb10c18e00808a,0xf34fb6e30eb2f75ff7e71ef3b24ba6a20aa2b65be7a61ae37147966106927557d76516d33043862002823453c72412c3),(4187439113351412300,13946279653250748555,0x2ca3ce0c21c624834c0401446da7de4d25d665875c450554aeabee8e29e6a68b6c860964efaffecf2df6e78f7cc70d74,0x34c1443ce1c62480402ca0c275c5547de5d66584506da4d2b6c964bee9e6a68860aea8e2f7cd74ffedf6e78c70efacf2),(4216808185613968200,13946323616000159883,0xd7ddffc79cfb96d9ef8698ebd3cdbec38cba92c9ae8288aa55d5df4594db14d1cf0490cb51c59e41849a10c18e00808a,0xf2cfaee28eaaf6dfefe69eebd24da6c20ca2d65de7c61ce370c78e60868a74d7cf6496cb5045864004825455c74414c3),(4234822566939386700,13946279653250748555,0x2ca3ce0c21c66da7de4d25d624834c04014465875c450554aeabee8e29e6efaffecf2df6a68b6c860964e78f7cc70d74,0x5541445d61c64500404d20c275c34c7de3ce6582486da2cad74964df69e6c70860cf28e2f7cb6cffebeee78a68efaaea),(4348832097975507004,6416268772469163147,0x4d74960c70864554140450046df69e2cf28e65d61c24d20ccf7cb68e78a6c75c34865824effebeaefaaee7de3ca6da2c,0x38c1843cd1c579c5947dd5d52880802c90c16984906d94d1bac9a4bed9e5fbcdb4ffddf5aa88a0ae98e1eb8cb0ef9cf1),(4352196603555718204,6416268772469163147,0x4d70c74960864550454140046df2cf69e28e65d24d61c20ccf78e7cb68a6c75865c34824effaefebeaaee7da6de3ca2c,0x38a1823cb1c379a5927db5d3308100349141718510759551baa9a2beb9e3fbadb2ffbdf3b28920b69961f38d30f79d71),(4366565019356682300,13946279653250748555,0x2ca6da3ce7de0c24d21c65d624865834c75c040450144554aeaefabeeffe8e2cf29e6df6a68e78b6cf7c860c70964d74,0x65824875c34c4500405541446da2ca7de3ce4d20c25d61c6e78a68f7cb6cc70860d74964efaaeaffebeecf28e2df69e6),(4369929524936893500,13946279653250748555,0x2ca3ce6da7de0c21c64d25d624834c65875c040144450554aeabeeefaffe8e29e6cf2df6a68b6ce78f7c860964c70d74,0x6582486da2ca4500404d20c275c34c7de3ce5541445d61c6e78a68efaaeac70860cf28e2f7cb6cffebeed74964df69e6),(6240342241297373640,13878737616029143179,0x5c77cf4c36cb58678e48268a54574d44164950470c400608de7fefce3eebda6faeca2eaad65f6dc61e69d24f2cc20e28,0x7553456512417d73c76d32c3714304610200796386692282f75b65e71a61ff7be7ef3ae3f34b24e30a20fb6ba6eb2aa2),(6240342859772664120,13878737616029143179,0x9f7bff8f3afb9b6bbe8b2aba975b7d871a79934b3c830a381d73df0d32db19639e09229a15535d05125911431c010218,0xf34b24e30a20fb6ba6eb2aa2f75b65e71a61ff7be7ef3ae37143046102007963866922827553456512417d73c76d32c3)]
set_option maxHeartbeats 20000000 in
theorem okrm120 : rm120.all route := by decide +kernel
def rm132 : List (Nat × Nat × Nat × Nat) := [(6243706643798369760,13878737616029143179,0x5c74c37cf6cb58648278e68a54544174d64950440070c608de7ce3fefeebda6ca2faeeaad65c61f6de69d24c20f2ce28,0x6d32c36512417d73c7755345692282610200796386714304ef3ae3e71a61ff7be7f75b65eb2aa2e30a20fb6ba6f34b24),(6243707416892482860,13878737616029143179,0x9f78f3bffafb9b68b2bbeaba975871b7da79934830b3ca381d70d33df2db19609239e29a15505135d25911401031c218,0xeb2aa2e30a20fb6ba6f34b24ef3ae3e71a61ff7be7f75b656922826102007963867143046d32c36512417d73c7755345),(6443001132105407640,13878737616029143179,0xeaaca2faeda6eebce3fefde7e28c20f2cd24e69c61f6dd6568a48278e5866cb4c37cf5c760840070c50464944174d545,0xcfb8ebdff9efc79869d7d96dcba8aadbe9aec38828d3c92c4db0cb5df1cf45904955d14d49a08a59e18e41800851c10c),(6443011027710055320,13878737616029143179,0x29a09239e1962db0d33df1d721801031c11425905135d155aba8b2bbe9b6afb8f3bff9f7a38830b3c934a79871b7d975,0x49a08a59e18e41800851c10c4db0cb5df1cf45904955d14dcba8aadbe9aec38828d3c92ccfb8ebdff9efc79869d7d96d),(6513913344248327760,13878737616029143179,0x5c74c35864827cf6cb78e68a54544150440074d64970c608de7ce3da6ca2fefeebfaeeaad65c61d24c20f6de69f2ce28,0x5d31c35511417db3cb75934959218251010079a38a718308df39e3d71961ffbbebf79b69db29a2d30920fbabaaf38b28),(6513926486848250460,13878737616029143179,0x9f78f39b68b2bffafbbbeaba975871934830b7da79b3ca381d70d31960923df2db39e29a15505111401035d25931c218,0xdb29a2d30920fbabaaf38b28df39e3d71961ffbbebf79b6959218251010079a38a7183085d31c35511417db3cb759349),(7307665820540548260,13878737616029143179,0xeaafaeca2da6eebfefce3de7e28f2cc20d24e69f6dc61d6568a78e4825866cb7cf4c35c760870c40050464974d441545,0xd7d96ddff9efc79869cfb8ebd3c92cdbe9aec38828cba8aa55d14d5df1cf4590494db0cb51c10c59e18e41800849a08a),(7307715298563786660,13878737616029143179,0x29a39e0921962db3df0d31d721831c01011425935d051155ababbe8b29b6afbbff8f39f7a38b3c830934a79b7d871975,0x51c10c59e18e41800849a08a55d14d5df1cf4590494db0cbd3c92cdbe9aec38828cba8aad7d96ddff9efc79869cfb8eb),(7375213630182472260,13878737616029143179,0xeaafaeeebfefca2da6ce3de7e28f2ce69f6dc20d24c61d6568a78e6cb7cf4825864c35c760870c64974d400504441545,0xe7da6deffaefc75865cf78e7e3ca2cebeaaec34824cb68a665d24d6df2cf4550454d70c761c20c69e28e414004496086),(7375266200582163060,13878737616029143179,0x29a39e2db3df0921960d31d721831c25935d010114051155ababbeafbbff8b29b68f39f7a38b3ca79b7d830934871975,0x61c20c69e28e41400449608665d24d6df2cf4550454d70c7e3ca2cebeaaec34824cb68a6e7da6deffaefc75865cf78e7),(9338676980459395650,0,0x0,0x0),(9342041486039606850,0,0x0,0x0)]
set_option maxHeartbeats 20000000 in
theorem okrm132 : rm132.all route := by decide +kernel
def rm144 : List (Nat × Nat × Nat × Nat) := [(9553177276488371040,11640447621437640843,0xaa2eb2ba6fb6ae3ef3be7ff7a20e30b24f34a61e71b65f752826923867962c36d33c77d7200610304714241651345755,0xc79869d7d96dc38828d3c92ccfb8ebdff9efcba8aadbe9ae45904955d14d41800851c10c4db0cb5df1cf49a08a59e18e),(9562429666833951840,11640447621437640843,0xaa2eb2ba6fb6a20e30b24f34ae3ef3be7ff7a61e71b65f752826923867962006103047142c36d33c77d7241651345755,0xa79871b7d975a38830b3c934afb8f3bff9f7aba8b2bbe9b625905135d15521801031c1142db0d33df1d729a09239e196),(9562499966858636400,9917834937763153035,0xb28baaf38fba9209a2d30db2b69bebf79ffb9619e3d71df330838a71879a1001825105923493cb7597db1411c35515d3,0xa79afba38aba8718f38308b2b7dbffb3cbbe9759f79349b62592db21829a0510d301009235d3df31c39e1551d7114196),(9571191606274182000,9917834937763153035,0xb28baaf38fbab69bebf79ffb9209a2d30db29619e3d71df330838a71879a3493cb7597db1001825105921411c35515d3,0xc79cfbc38cba8698eb8288aad7ddffd3cdbe96d9ef92c9ae4594db41849a0490cb00808a55d5df51c59e14d1cf10c18e),(9770601431666497984,6416268772469163147,0x841808a49a0494590cb4db10c51c18e59e14d55d1cf5df828c388aacba869c798ebcfb92cd3c9aedbe96dd7d9efdff,0x810c41851c04914d45955d08a18e49a59e0cb1cf4db5df82892cc38d3c86996dc79d7d8aa9aecbadbe8eb9efcfbdff),(9770739970131565504,13953571614366942347,0x38c18479c5942880806984903cd1c57dd5d52c90c16d94d1bac9a4fbcdb4aa88a0eb8cb0bed9e5ffddf5ae98e1ef9cf1,0x2db29a0d30922592180510103df39e1d719635d31c155114afbaba8f38b2a79a38871830bffbbe9f79b6b7db3c975934),(9814983020909309040,9917834937763153035,0x4524d00420c45565d41461c0c72cf08628e4d76df49669e865a6d824a2cc75e7dc34e3c8e7aef8a6aaecf7effcb6ebe,0x1005101415511825921c35d330871834975938a79a3cb7db920d30961d719a2db29e3df3b28f38b69f79baafbabebffb),(9859282344382089840,9917834937763153035,0x4524d00420c0c72cf08628e45565d41461c4d76df49669e865a6d824a2c8e7aef8a6aaec75e7dc34e3ccf7effcb6ebe,0x10030814134918238a1c33cb51071855175959279a5d37db920b28961b699a2baa9e3bebd30f38d71f79db2fbadf3ffb),(9905706328079703184,6416268772469163147,0x841804945908a49a0cb4db10c51c14d55d18e59e1cf5df828c38869c798aacba8ebcfb92cd3c96dd7d9aedbe9efdff,0x420c41461c04524d45565d08628e49669e0c72cf4d76df824a2cc34e3c865a6dc75e7d8a6aaecb6ebe8e7aefcf7eff),(9905846928129072304,13953571614366942347,0x38c18428808079c5946984903cd1c52c90c17dd5d56d94d1bac9a4aa88a0fbcdb4eb8cb0bed9e5ae98e1ffddf5ef9cf1,0x1d71960d30921551140510103df39e2db29a35d31c2592189f79b68f38b2975934871830bffbbeafbabab7db3ca79a38),(10102861621992582240,9917834937763153035,0x454550c74d724d65d2cf6df00441408649620c61c28e69e865c758e7cf7a6de7daefeff824c348a6cb6a2ce3caaeebe,0x40050444154560870c64974d4825864c35c768a78e6cb7cfc20d24c61d65e28f2ce69f6dca2da6ce3de7eaafaeeebfef),(10102929860432965200,9917834937763153035,0xdf3db2ffbfba9e39a2bebbaad71d30f79f38961920b69b285d35927db79a1c31823cb38a551510759718141100349308,0xef9ae9eb8aa8ffdbedfbcbaccf18e1cb08a0df59e5db49a46d92c96982887dd3cd79c38c4d10c14900805d51c5594184)]
set_option maxHeartbeats 20000000 in
theorem okrm144 : rm144.all route := by decide +kernel
def rm156 : List (Nat × Nat × Nat × Nat) := [(10103494837610818680,9917834937763153035,0xdf39e3d71961db29a2d30920ffbbebf79b69fbabaaf38b285d31c35511415921825101007db3cb75934979a38a718308,0xbe7ae3ba6aa2ff7ef3fb6eb2b65a61b24a20f75e71f34e303c72c33862827d76d3796692345241304200755651714610),(10120944241758383700,11640447621437640843,0x59e5df51c55d18e1cf10c14d49a4db41845908a0cb008049dbedffd3cd7d9ae9ef92c96dcbacfbc38c798aa8eb828869,0x71e61a30e20a75f65b34f24b516412106002557453147043f3ee3ab2ea2af7fe7bb6fa6bd36c32926822d77c73967863),(10120946303342685300,9917834937763153035,0x69e6df4964d761c65d41445528e2cf0860c720c24d004045ebeeffcb6cf7e3ce7dc34c75aaeaef8a68e7a2ca6d824865,0x71e51675f55761a41265b45330e10634f14720a00224b043f3ed36f7fd77e3ac32e7bc73b2e926b6f967a2a822a6b863),(10129497291169254240,9917834937763153035,0x454550c74d700441408649624d65d2cf6df20c61c28e69e865c758e7cf7824c348a6cb6a6de7daefeffa2ce3caaeebe,0x2003042413456107146517552823862c33c76927966d37d7a20b24a61b65e30f34e71f75aa2ba6ae3be7eb2fb6ef3ff7),(10146948808440728400,9917834937763153035,0xdf3db2ffbfbad71d30f79f389e39a2bebbaa961920b69b285d35927db79a5515107597181c31823cb38a141100349308,0xef9cf1eb8cb0ffddf5fbcdb4ae98e1aa88a0bed9e5bac9a46d94d16984907dd5d579c5942c90c12880803cd1c538c184),(10147019160005020500,11640447621437640843,0xf75f34ff7fb6b65b24be7ba6e71e30ef3eb2a61a20ae3aa27557147d77963453043c73866516106d36922412002c3282,0xef9ffdae9bedeb8fbcaa8baccf1df58e19e5cb0db48a09a46d97dd2c93cd69879c28838c4d15d50c11c5490594080184),(10147513785618581880,9917834937763153035,0xdf39e3d71961ffbbebf79b69db29a2d30920fbabaaf38b285d31c35511417db3cb75934959218251010079a38a718308,0xde7ce3da6ca2fefeebfaeeaad65c61d24c20f6de69f2ce285c74c35864827cf6cb78e68a54544150440074d64970c608),(10147581972519357300,9917834937763153035,0x69e6df4964d728e2cf0860c761c65d41445520c24d004045ebeeffcb6cf7aaeaef8a68e7e3ce7dc34c75a2ca6d824865,0x71e30e75f34f61a20a65b24b516106557147412002453043f3eb2ef7fb6fe3aa2ae7ba6bd36926d77967c32822c73863),(10638657065500517824,6416268772469163147,0x808a41849a0490cb4594db10c18e51c59e14d1cf55d5df8288aac38cba8698ebc79cfb92c9aed3cdbe96d9efd7ddff,0x808a41849a0490cb4594db10c18e51c59e14d1cf55d5df8288aac38cba8698ebc79cfb92c9aed3cdbe96d9efd7ddff),(10638795603965585344,13953571614366942347,0x38c79c1845942886980804903cd7dd1c55d52c96d90c14d1bacfbc9a4db4aa8eb88a0cb0bedffd9e5df5ae9ef98e1cf1,0x35d31c1551142592180510103df39e1d71962db29a0d3092b7db3c975934a79a38871830bffbbe9f79b6afbaba8f38b2),(11041845128519171160,11640446539105882251,0x59718749308379f38f69b28b51510541100171d30d619209db79a7cb38a3fbfbafebbaabd35925c31821f3db2de39a29,0x59718749308379f38f69b28b51510541100171d30d619209db79a7cb38a3fbfbafebbaabd35925c31821f3db2de39a29),(11102929596497672280,13878729919447748747,0xababbe8b29b6afbbff8f39f7a38b3c830934a79b7d87197529a39e0921962db3df0d31d721831c01011425935d051155,0xd3c92cdbe9aec38828cba8aad7d96ddff9efc79869cfb8eb51c10c59e18e41800849a08a55d14d5df1cf4590494db0cb)]
set_option maxHeartbeats 20000000 in
theorem okrm156 : rm156.all route := by decide +kernel
def rm168 : List (Nat × Nat × Nat × Nat) := [(11111527810719263824,6416268772469163147,0x808a0490cb41849a4594db10c18e14d1cf51c59e55d5df8288aa8698ebc38cbac79cfb92c9ae96d9efd3cdbed7ddff,0x40864144960450c74554d720c28e61c69e24d2cf65d6df8248a6c34cb68658e7c75cf7a2caaee3cebea6daefe7deff),(11111655320773671000,13882094425029526667,0x6927962823866107142003046d37d72c33c7651755241345eb2fb6aa2ba6e30f34a20b24ef3ff7ae3be7e71f75a61b65,0x35d1553df1d731c11439e1962590512db0d321801029a092b7d975bff9f7b3c934bbe9b6a79871afb8f3a38830aba8b2),(11111668410768632944,13953571614366942347,0x38c79c2886981845940804903cd7dd2c96d91c55d50c14d1bacfbcaa8eb89a4db48a0cb0bedffdae9ef99e5df58e1cf1,0x35d31c2592181551140510103df39e2db29a1d71960d3092b7db3ca79a38975934871830bffbbeafbaba9f79b68f38b2),(11111670713936456280,13878729919447748747,0x68a78e48258660870c4005046cb7cf4c35c764974d441545eaafaeca2da6e28f2cc20d24eebfefce3de7e69f6dc61d65,0x35d1553df1d72590512db0d331c11439e19621801029a092b7d975bff9f7a79871afb8f3b3c934bbe9b6a38830aba8b2),(11537596838456735820,9917834937763153035,0x4500424d20c45541465d61c0c70862cf28e4d74966df69e865824a6da2cc75c34e7de3c8e78a6aefaaecf7cb6effebe,0x804900c14d11845941c55d52886982c96d938c79c3cd7dd8a0cb08e1cf19a4db49e5df5aa8eb8ae9ef9bacfbcbedffd),(11585260667509727820,9917834937763153035,0x4500424d20c0c70862cf28e45541465d61c4d74966df69e865824a6da2c8e78a6aefaaec75c34e7de3ccf7cb6effebe,0x802880c12c918438c1c53cd4906984d16d959479c5d57dd8a0aa88e1ae99a4bac9e5bedcb0eb8cf1ef9db4fbcdf5ffd),(11631684548128126084,6416268772469163147,0x804941845908a0cb49a4db10c14d51c55d18e1cf59e5df828869c38c798aa8ebcbacfb92c96dd3cd7d9ae9efdbedff,0x220a41261a04324b45365b10630e51671e14734f55775f822a2ac32e3a863a6bc73e7b926b2ed36f3e967b6fd77f7f),(11631825251256710284,13953571614366942347,0x38c28818408079c6985944903cd2c91c50c17dd6d95d54d1bacaa89a48a0fbceb8db4cb0bedae99e58e1ffdef9df5cf1,0x1d71961551140d30920510103df39e35d31c2db29a2592189f79b69759348f38b2871830bffbbeb7db3cafbabaa79a38),(11906536205233372260,11640446539105882251,0x59749318708379f69b38f28b51541110500171d61930d209db7cb39a78a3fbfebbbafaabd35c31925821f3de39b2da29,0x59718751510579f38f71d30d49308341100169b28b619209db79a7d35925fbfbaff3db2dcb38a3c31821ebbaabe39a29),(11967633867351403620,13878729919447748747,0xaba8b2bbe9b6afb8f3bff9f7a38830b3c934a79871b7d97529a09239e1962db0d33df1d721801031c11425905135d155,0xcba8aadbe9aec38828d3c92ccfb8ebdff9efc79869d7d96d49a08a59e18e41800851c10c4db0cb5df1cf45904955d14d),(11969450396933666884,6416268772469163147,0x804908a0cb41845949a4db10c14d18e1cf51c55d59e5df8288698aa8ebc38c79cbacfb92c96d9ae9efd3cd7ddbedff,0x210641251604314745355720a30e61a71e24b34f65b75f822926c32d36863967c73d77a2ab2ee3af3ea6bb6fe7bf7f),(11969591100062251084,13953571614366942347,0x38c28879c6981840805944903cd2c97dd6d91c50c15d54d1bacaa8fbceb89a48a0db4cb0bedae9ffdef99e58e1df5cf1,0x2db29a2592180d30920510103df39e35d31c1d7196155114afbabaa79a388f38b2871830bffbbeb7db3c9f79b6975934)]
set_option maxHeartbeats 20000000 in
theorem okrm168 : rm168.all route := by decide +kernel
def rm180 : List (Nat × Nat × Nat × Nat) := [(11969604192187919460,13882094425029526667,0x6922827963866102007143046d32c37d73c7651241755345eb2aa2fb6ba6e30a20f34b24ef3ae3ff7be7e71a61f75b65,0x2db0d33df1d729a09239e19625905135d15521801031c114afb8f3bff9f7aba8b2bbe9b6a79871b7d975a38830b3c934),(11969606391211174500,13878729919447748747,0x68a48278e58660840070c5046cb4c37cf5c764944174d545eaaca2faeda6e28c20f2cd24eebce3fefde7e69c61f6dd65,0x2db0d33df1d725905135d15529a09239e19621801031c114afb8f3bff9f7a79871b7d975aba8b2bbe9b6a38830b3c934),(12113318864841136170,0,0x0,0x0),(12113916853137619020,11640447621437640843,0xaa2ae3a20a61eb2ef3e30e71ba6be7b24b65fb6ff7f34f752822c32002416926d36106513863c73043457967d7714755,0x967863d77c73926822d36c32b6fa6bf7fe7bb2ea2af3ee3a14704355745310600251641234f24b75f65b30e20a71e61a),(12116683370421347370,0,0x0,0x0),(12120685292097809520,11640447621437640843,0xaa2a20ae3a61eb2e30ef3e71ba6b24be7b65fb6f34ff7f752822002c32416926106d36513863043c73457967147d7755,0x8e7865cf7c758a6824cb6c34aefa6deffe7daaea2cebee3c0c70454d74550860044964142cf24d6df65d28e20c69e61c),(12125692622668358220,11640447621437640843,0x490080cb08a4594184db49a14d10c1cf18e55d51c5df59e8698288eb8aac79c38cfbcba96d92c9ef9aed7dd3cdffdbe,0x801844905940c11c54d15d528838c69879c2c93cd6d97dd8a09a4cb0db48e19e5cf1df5aa8baceb8fbcae9bedef9ffd),(12129096556048337520,11640447621437640843,0x490cb00808a4594db41849a14d1cf10c18e55d5df51c59e8698eb8288aac79cfbc38cba96d9ef92c9aed7ddffd3cdbe,0x1001825105921411c35515d330838a71879a3493cb7597db9209a2d30db29619e3d71df3b28baaf38fbab69bebf79ffb),(12202825537691228880,11640448600690184331,0xaba8b2afb8f3a38830a79871bbe9b6bff9f7b3c934b7d97529a0922db0d321801025905139e1963df1d731c11435d155,0xaae8a6ebecb6a2c824e3cc34aef8e7effcf7a6d865e7dc7528e08669e49620c00461c4142cf0c76df4d724d04565d455),(12202826207706126900,11640448600690184331,0x68a6cb4824c378e7cf5865c760864940044170c74d504545eaaeebca2ce3faefefda6de7e28e69c20c61f2cf6dd24d65,0x55714775f34f45304365b24b51610671e30e41200261a20ad77967f7fb6fc73863e7ba6bd36926f3eb2ec32822e3aa2a),(12206190094811047620,11640448600690184331,0xabaafb8b28f3a38a79830871bbebff9b69f7b3cb7d93497529a2db0920d321825901005139e3df1961d731c35d114155,0xb2e926f3ed36a2a822e3ac32b6f967f7fd77a6b863e7bc7330e10671e51620a00261a41234f14775f55724b04365b453),(12206190816365553180,11640448600690184331,0x68a4826cb4c378e5867cf5c760840064944170c50474d545eaaca2eebce3faeda6fefde7e28c20e69c61f2cd24f6dd65,0x4d70c76df2cf45504565d24d49608669e28e41400461c20ccf78e7effaefc75865e7da6dcb68a6ebeaaec34824e3ca2c)]
set_option maxHeartbeats 20000000 in
theorem okrm180 : rm180.all route := by decide +kernel
def rm192 : List (Nat × Nat × Nat × Nat) := [(12408634193205767280,9917834937763153035,0xb28920b69961baa9a2beb9e3f38d30f79d71fbadb2ffbdf330810034914138a1823cb1c371851075955179a5927db5d3,0x8e7aef8a6aae865a6d824a2ccf7effcb6ebec75e7dc34e3c0c72cf08628e04524d00420c4d76df49669e45565d41461c),(12417325832621312880,9917834937763153035,0xb28920b69961f38d30f79d71baa9a2beb9e3fbadb2ffbdf330810034914171851075955138a1823cb1c379a5927db5d3,0x8e7cf78a6cb6865c75824c34aefeffaaeebea6de7da2ce3c0c74d70864960454550044142cf6df28e69e24d65d20c61c),(14318090127258889440,15099456244289684619,0x38f79f18759728b69b08349330d71d105515209619001411baffbf9a7db7aabebb8a3cb3b2df3d925d35a29e39821c31,0x71d30d51510561920941100179f38f59718769b28b493083f3db2dd35925e39a29c31821fbfbafdb79a7ebbaabcb38a3),(14382283052047343040,15099456244289684619,0x3ce7de2ca6da1c65d60c24d234c75c248658144554040450beeffeaeaefa9e6df68e2cf2b6cf7ca68e78964d74860c70,0x75c34c6582485541444500407de3ce6da2ca5d61c64d20c2f7cb6ce78a68d74964c70860ffebeeefaaeadf69e6cf28e2),(14517392071629151440,15099456244289684619,0x3ce7de1c65d62ca6da0c24d234c75c144554248658040450beeffe9e6df6aeaefa8e2cf2b6cf7c964d74a68e78860c70,0x75c34c5541446582484500407de3ce5d61c66da2ca4d20c2f7cb6cd74964e78a68c70860ffebeedf69e6efaaeacf28e2),(14517392071629184144,13946281851738181771,0x8aacba9aedbe828c3892cd3c8ebcfb9efdff869c7996dd7d08a49a18e59e00841810c51c0cb4db1cf5df04945914d55d,0xa38830b3c934a79871b7d975aba8b2bbe9b6afb8f3bff9f721801031c11425905135d15529a09239e1962db0d33df1d7),(14655858037648731840,15099456244289684619,0x38f79f28b69b18759708349330d71d209619105515001411baffbfaabebb9a7db78a3cb3b2df3da29e39925d35821c31,0x71d30d61920951510541100179f38f69b28b597187493083f3db2de39a29d35925c31821fbfbafebbaabdb79a7cb38a3),(15176012765012900040,15099456244289684619,0xcf28e2efaaeadf69e6ffebeec70860e78a68d74964f7cb6c4d20c26da2ca5d61c67de3ce45004065824855414475c34c,0xcf28e2efaaeadf69e6ffebeec70860e78a68d74964f7cb6c4d20c26da2ca5d61c67de3ce45004065824855414475c34c),(15250325491741832640,15099456244289684619,0x3ce2ca7de6da1c60c25d64d234c24875c658144040554450beeaeaffeefa9e68e2df6cf2b6ca68f7ce78964860d74c70,0x6da2ca6582484d20c24500407de3ce75c34c5d61c6554144efaaeae78a68cf28e2c70860ffebeef7cb6cdf69e6d74964),(15648886602608098440,15099456244289684619,0xcf28e2df69e6efaaeaffebeec70860d74964e78a68f7cb6c4d20c25d61c66da2ca7de3ce45004055414465824875c34c,0xcf28e2df69e6efaaeaffebeec70860d74964e78a68f7cb6c4d20c25d61c66da2ca7de3ce45004055414465824875c34c),(15723196236960578640,15099456244289684619,0xcb3db78a39a7ebbfbfaabbafc31d35821925e39f3da29b2d49359708318769b79f28b38f41151500110561971d20930d,0xd35925db79a7f3db2dfbfbafc31821cb38a3e39a29ebbaab51510559718771d30d79f38f41100149308361920969b28b),(16243370291677574340,15099456244289684619,0xcb38a3ebbaabdb79a7fbfbafc31821e39a29d35925f3db2d49308369b28b59718779f38f41100161920951510571d30d,0xcb38a3ebbaabdb79a7fbfbafc31821e39a29d35925f3db2d49308369b28b59718779f38f41100161920951510571d30d)]
set_option maxHeartbeats 20000000 in
theorem okrm192 : rm192.all route := by decide +kernel
def rm204 : List (Nat × Nat × Nat × Nat) := [(16243370291677607044,13946281851738181771,0x8aa9aecbadbe82892cc38d3c8eb9efcfbdff86996dc79d7d08a18e49a59e00810c41851c0cb1cf4db5df04914d45955d,0xa38830aba8b2a79871afb8f3b3c934bbe9b6b7d975bff9f721801029a0922590512db0d331c11439e19635d1553df1d7),(16381849400297077440,15099456244289684619,0x38f28b79f69b18708359749330d20971d619105001515411bafaabfbfebb9a78a3db7cb3b2da29f3de39925821d35c31,0x69b28b61920949308341100179f38f71d30d597187515105ebbaabe39a29cb38a3c31821fbfbaff3db2ddb79a7d35925),(16516955327502433440,15099456244289684619,0xcf2df68e29e6efaffeaeabeec70d74860964e78f7ca68b6c4d25d60c21c66da7de2ca3ce45055404014465875c24834c,0xd74964df69e6f7cb6cffebeec70860cf28e2e78a68efaaea5541445d61c675c34c7de3ce4500404d20c26582486da2ca),(16581132017314511940,15099456244289684619,0xcb38a3db79a7ebbaabfbfbafc31821d35925e39a29f3db2d49308359718769b28b79f38f41100151510561920971d30d,0xcb38a3db79a7ebbaabfbfbafc31821d35925e39a29f3db2d49308359718769b28b79f38f41100151510561920971d30d)]
set_option maxHeartbeats 20000000 in
theorem okrm204 : rm204.all route := by decide +kernel
def mapped : List (Nat × Nat × Nat × Nat) := rm0 ++ rm12 ++ rm24 ++ rm36 ++ rm48 ++ rm60 ++ rm72 ++ rm84 ++ rm96 ++ rm108 ++ rm120 ++ rm132 ++ rm144 ++ rm156 ++ rm168 ++ rm180 ++ rm192 ++ rm204
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR okrm0 okrm12) okrm24) okrm36) okrm48) okrm60) okrm72) okrm84) okrm96) okrm108) okrm120) okrm132) okrm144) okrm156) okrm168) okrm180) okrm192) okrm204)
set_option maxRecDepth 5000 in
theorem routeEq : mapped.map Prod.fst = archive := by decide +kernel

theorem toDonor (m : Nat) (h : saved m) (count : 4 ≤ (tips m).length) :
    ∃ a ∈ donors, ∃ f, Move f m a := by
  unfold saved at h
  rw [←routeEq] at h
  obtain ⟨⟨b,a,t,r⟩,u,rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp routeAll _ u
  change 4 ≤ (tips b).length at count
  unfold route at p
  dsimp only at p
  split at p
  · exact False.elim (Nat.not_lt_of_ge count (of_decide_eq_true p))
  · simp only [Bool.and_eq_true] at p
    exact ⟨a,List.contains_iff_mem.mp p.1.1.1,_,moveOf p.1.1.2 p.1.2 p.2⟩
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j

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

def ends : List (Fin 28) := [0,13,14,27]
theorem fourTips (z : X) (hz : ordered 13 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (hm : ∀ a, m.testBit (f a) = true ↔ ∃ i, z i = a)
    (bound : ∀ a, m.testBit a → ∃ i, f (z i) = a) :
    4 ≤ (tips m).length := by
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  have sub : ends.map (f ∘ z) ⊆ tips m := by
    intro x h
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have hit (j) : m.testBit (f (z j)) := (hm _).mpr ⟨j,rfl⟩
    have ex : ∃ j, ∀ k, seq 13 i k ↔ k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨1,by intro k; unfold seq; omega⟩
      · exact ⟨12,by intro k; unfold seq; omega⟩
      · exact ⟨15,by intro k; unfold seq; omega⟩
      · exact ⟨26,by intro k; unfold seq; omega⟩
    obtain ⟨j,hj⟩ := ex
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩,?_⟩
    have one : (Cert26.adj (f (z i))).filter m.testBit = [f (z j)] := by
      have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
      have mem : f (z j) ∈ (Cert26.adj (f (z i))).filter m.testBit :=
        List.mem_filter.mpr ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr ((hj _).mpr rfl)),hit j⟩
      have sub : (Cert26.adj (f (z i))).filter m.testBit ⊆ [f (z j)] := by
        intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        obtain ⟨k,rfl⟩ := bound x b
        rw [(hj k).mp ((hz.2 _ _).mp ((hf.link _ _).mp a))]
        simp
      have le := ((n ⟨_,hf.bd (z i)⟩).filter m.testBit).length_le_of_subset sub
      revert mem le
      generalize List.filter _ _ = l
      cases l with
      | nil => simp
      | cons a l =>
        intro h b
        have : l = [] := by simpa using b
        subst l; simp at h; rw [h]
    change (deg m (f (z i)) == 1) = true
    rw [deg,one]; rfl
  exact nd.length_le_of_subset sub

theorem classify13 (z : X) (hz : ordered 13 z) (branch : (∃ a, flips 13 z a = 0)) :
    ∃ a ∈ donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b := by
  obtain ⟨p,hx,lo,hi,least⟩ := rotateMin 13 z (by decide) hz
  let x : X := fun i j => z i (p j)
  have cv : ∃ D H, (D,H) ∈ Zero.labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
    obtain ⟨a,ha⟩ := branch
    obtain ⟨j,hj⟩ := p.surjective a
    have le : count 13 x ≤ flips 13 x j := least j
    have eq : flips 13 x j = flips 13 z a := by simp only [flips,x,hj]
    change 0 ≤ count 13 x at lo
    exact ⟨0, Zero.coverZero x hx (by omega)⟩
  obtain ⟨D,H,lab,G,hG,hm⟩ := cv
  obtain ⟨r,m,s,e⟩ := reject 13 x rfl hx D H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have occ (i) : m.testBit i = true ↔ ∃ j, t (z j) = i := by
    have u : m.testBit i = true ↔ present (physical x G r) i := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    rfl
  have hit (b) : m.testBit (t b) = true ↔ ∃ j, z j = b := by simp only [occ,ht.inj.eq_iff]
  obtain ⟨a,ha,f,h⟩ := toDonor m s (fourTips z hz t ht m hit (fun i => (occ i).mp))
  exact ⟨a,ha,f ∘ t,⟨fun _ => h.bd _,fun {i j} e => ht.inj (h.inj _ _ (ht.bd i) (ht.bd j) e),
    fun i j => (h.adj' _ _ (ht.bd i) (ht.bd j)).trans (ht.link i j)⟩,
    fun b => by simp only [Function.comp_apply,h.bit _ (ht.bd b),hit]⟩
end Q6TwoAxis.Pair26
end
open Q6TwoAxis.Pair26
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj links branch
  obtain ⟨a,u,f,e,t⟩ := classify13 z ⟨inj,links⟩ branch
  exact ⟨a,u,f,e.bd,e.inj,e.link,t⟩
