import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 26) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) = 1 := by
    have h : i.val ≠ u := by omega
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    simp only [e,Fintype.sum_ite_eq]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  decide
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 26, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 26, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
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

    have row (j : Fin 26) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 26) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 26) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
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

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 26) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 26, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 26, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 27 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 27, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 5 + count u x := by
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

theorem charge (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    tone (q x 0) + tone (q x 26) = -2 * ∑ v, hole x v * tone v := by
  have alt (i : Fin 26) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) := by
    have ne : i.val ≠ u := by omega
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
  have b := finS (fun i : Fin 27 => tone (q x i))
  have c := finE (fun i : Fin 27 => tone (q x i))
  rw [show Fin.last 26 = 26 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 26) _ => alt i)
  rw [Finset.sum_add_distrib,← sumL] at d
  have e : 2 * (∑ i : Fin 27, tone (q x i)) =
      2 * (∑ i : Fin 26, if crossed x i then tone (q x i.castSucc) else 0) +
      tone (q x 0) + tone (q x 26) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem massNear (n : Nat) (x : X) (hn : n = 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 26, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 26) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 27 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 27) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : n = 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : n = 27) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 26, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 26) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : n = 27) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 27) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 27) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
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
      5 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    -1 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 1 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q3 := l (q x 26)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 5 + count u x ∧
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
open scoped Classical
theorem countPositive (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 26) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 26, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 26 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 26) : x ⟨n,by omega⟩ 0 = x 0 0 := by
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

  have same (i j : Fin 27) : x i 0 = x j 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  have deg (v : W) : A (mass x) v ≤ 2 + 8 * hole x v := by
    by_cases hv : ∃ i, q x i = v
    · obtain ⟨i,rfl⟩ := hv
      have localEdge (j : Fin 27) : edge (q x i) (q x j) ↔ seq u i j := by
        rw [adj u x hx]; simp [same i j]
      have hv : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
      unfold mass hole
      rw [adjPush,hv]
      simp only [localEdge, degree u hu]
      unfold last
      split_ifs <;> omega
    · have ht : A (mass x) v ≤ A (fun _ => 1) v + A (fun _ => 1) v := by
        unfold A
        rw [← Finset.sum_add_distrib]
        apply monotoneZ
        intro w
        have ty := columnTypes u x hx w
        split
        · change mass x w ≤ (1:ℤ) + 1
          omega
        · omega
      rw [five] at ht
      unfold hole occ
      rw [if_neg hv]
      omega
  have totalA : (∑ v, A (mass x) v) = 135 := by
    unfold mass
    simp only [adjPush]
    rw [Finset.sum_comm]
    have sym (v w : W) : edge v w ↔ edge w v := by
      constructor <;> rintro ⟨a,d,e⟩ <;> exact ⟨a,Ne.symm d,fun b ne => (e b ne).symm⟩
    have each (i : Fin 27) : (∑ v, if edge v (q x i) then (1:ℤ) else 0) = 5 := by
      simp_rw [fun v => sym v (q x i)]
      exact five _
    simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide
  have hsum := monotoneZ _ _ deg
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [totalA,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    ← sumL 8 (hole x),(total u x hx).2] at hsum
  omega

theorem rotateMin (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
:     ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  refine ⟨p,hy,countPositive u y hu hy,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 5 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 5 + k)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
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

end Q6TwoAxis.Pair26.Wide
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem neighbor (x : X) (hx : ordered 27 x) (v : W) (d : doubl x v = 1) :
    ∃ w, edge v w ∧ hole x w = 0 := by
  obtain ⟨j,a,b⟩ := stepOfDouble 27 x rfl hx v d
  have key (i t z : Fin 27) (gi : q x i = v) (gz : q x z = v)
      (s : seq 27 i t) (n : ¬(t = z ∨ seq 27 t z)) : edge v (q x t) := by
    rcases (adj 27 x hx i t).mp s with ⟨_,e⟩|⟨_,eq⟩
    · exact gi ▸ e
    exact False.elim (n (atMostTwo 27 x hx t z (eq.symm.trans (gi.trans gz.symm))))
  have hole0 (i : Fin 27) : hole x (q x i) = 0 := by
    unfold hole occ
    rw [if_pos (show ∃ k, q x k = q x i from ⟨i,rfl⟩)]; decide
  by_cases h : j.val = 0
  · exact ⟨_,key j.succ 2 j.castSucc b a (by unfold seq; simp [h]) (by simp [seq,h,Fin.ext_iff]),hole0 _⟩
  let t : Fin 27 := ⟨j.val-1,by omega⟩
  exact ⟨_,key j.castSucc t j.succ a b (by unfold seq; dsimp [t]; omega)
    (by simp [seq,t,Fin.ext_iff]; omega),hole0 _⟩

theorem four (x : X) (hx : ordered 27 x) (v : W) (d : doubl x v = 1) :
    A (hole x) v ≤ 4 := by
  obtain ⟨w,e,h⟩ := neighbor x hx v d
  by_contra! bad
  have t := five v
  unfold A at bad t
  have r := sharpZ (fun y => if edge v y then hole x y else 0) (fun y => if edge v y then 1 else 0)
    (by intro i; have := columnTypes 27 x hx i; unfold hole; split <;> omega)
    (by rw [t];omega)
  have q := r w
  simp [e,h] at q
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
namespace Q6TwoAxis.Pair26
open Area
def charts (k : ℤ) : List Nat := if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else charts4
def perColor (k : ℤ) : ℤ := if k = 1 then 3 else if k ≤ 3 then 4 else 5
theorem atChart (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Wide.Shape (count u x) D (fun i => hole x (E i)) ∧
      (∀ c, score (fun i => hole x (E i)) (side c) ≤ perColor (count u x)) ∧
      ∀ i : N, D.testBit i.val → score (fun i => hole x (E i)) (neighbors i) ≤ 4 := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  refine ⟨hw,?_,?_⟩
  · intro c
    rw [side,score_filter]
    have t := ch (color (E 0) ^^ c)
    rw [← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simp only [beq_iff_eq,same] at t ⊢
    unfold perColor
    split_ifs at * <;> omega
  · intro i h
    rw [neighbors,score_filter]
    change stencil (fun j => hole x (E j)) i ≤ 4
    rw [stencil_transport E hE (hole x) i]
    exact four x (hu ▸ hx) _ ((db i).mp h)
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area

def sites (d : Nat) := (List.finRange 32).filter fun i => d.testBit i.val
def eligible (d : Nat) (c : Bool) (l : List N) : Bool :=
  (sites d).all fun i =>
    if parity i == c then !(l.contains i)
    else
      let num := ((neighbors i).filter fun j => l.contains j).length
      3 ≤ num && num ≤ 4
def pool (d : Nat) (c : Bool) (r : Nat) := (picks r (side c)).filter (eligible d c)
def options (d r s : Nat) := (pool d false r).flatMap fun l => (pool d true s).map (l ++ ·)
def menu (d : Nat) (k : ℤ) :=
  if k=1 then options d 3 3 else if k=2 then options d 3 4 ++ options d 4 3 else
  if k=3 then options d 4 4 else options d 4 5 ++ options d 5 4

theorem fromPort (d : Nat) (c : Bool) (f : N → ℤ) (k : ℤ) (hw : Wide.Shape k d f)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    eligible d c (takeH f (side c)) := by
  apply List.all_eq_true.mpr
  intro i h
  have port := (List.mem_filter.mp h).2
  obtain ⟨a,b⟩ := hw.port _ port
  dsimp
  split
  · simp [takeH,a]
  next ne =>
    have diff : ∀ i : N, ∀ j ∈ neighbors i, parity j ≠ parity i := by decide +kernel
    have eq : (neighbors i).filter (fun j => (takeH f (side c)).contains j) = takeH f (neighbors i) := by
      apply List.filter_congr
      intro j hj
      have p := diff i j hj
      have same : parity j = c := by
        cases z : parity i <;> cases y : parity j <;> cases c <;> simp_all only [z,y,ne_eq,beq_self_eq_true,not_true_eq_false,Bool.false_eq_true,not_false_eq_true]
      apply Bool.eq_iff_iff.mpr
      simp [takeH,side,same]
    rw [eq]
    have q := take_len f hw.bit (neighbors i)
    have t := hi _ port
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    ∃ l ∈ menu d k, ∀ i, i ∈ l ↔ f i = 1 := by
  let a := takeH f (side false)
  let b := takeH f (side true)
  have r (c) := take_len f hw.bit (side c)
  have tot : score f (side false) + score f (side true) = 5 + k := by
    rw [side,side,score_filter,score_filter,← Finset.sum_add_distrib,←hw.total]
    have e (i : N) : (if (parity i == false) = true then f i else 0) +
        (if (parity i == true) = true then f i else 0) = f i := by cases parity i <;> simp
    simp only [e]
    have all : (List.finRange 32).toFinset = Finset.univ := by ext; simp
    rw [score,←List.sum_toFinset _ (List.nodup_finRange 32),all]
  have t := cap false
  have u := cap true
  have la : (a.length : ℤ) = score f (side false) := r _
  have lb : (b.length : ℤ) = score f (side true) := r _
  have ok : a ++ b ∈ options d a.length b.length :=
    List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨selected f _,fromPort d false f k hw hi⟩,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨selected f _,fromPort d true f k hw hi⟩,rfl⟩⟩
  refine ⟨a ++ b,?_,fun i => ?_⟩
  · unfold menu
    unfold perColor at t u
    have h : (k=1 ∧ a.length=3 ∧ b.length=3) ∨
        (k=2 ∧ ((a.length=3 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=3))) ∨
        (k=3 ∧ a.length=4 ∧ b.length=4) ∨
        (k=4 ∧ ((a.length=4 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=4))) := by split_ifs at * <;> omega
    rcases h with ⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩ <;>
      rw [i,j] at ok <;> simp [ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Stabilizer
def rowM (ids ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some t => ids.contains (bitmap t l)

def certified (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Prop :=
  ts.all (fun t => decide (Rule d t)) ∧
  (menu d k).length = refs.length ∧
  ((menu d k).zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Decidable (certified d k ids ts refs) := by
  unfold certified
  infer_instance

theorem resolve (d : Nat) (k : ℤ) (ids ts refs : List Nat) (cert : certified d k ids ts refs)
    (l : List N) (hl : l ∈ menu d k) :
    ∃ H ∈ ids, ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, d.testBit i.val = d.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨auth,len,good⟩ := cert
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((menu d k).zip refs).length := by
    simpa only [List.length_zip,←len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change rowM ids ts (menu d k)[i] refs[i] = true at h
  unfold rowM at h
  split at h
  next => contradiction
  next t ht =>
    obtain ⟨G,look,iso,port⟩ := Stabilizer.sound d t (of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)))
    refine ⟨_,List.contains_iff_mem.mp h,G.symm,?_,?_,Stabilizer.image t G look _⟩
    · intro a b
      simpa only [G.apply_symm_apply] using iso (G.symm a) (G.symm b)
    · intro a
      simpa only [G.apply_symm_apply] using port (G.symm a)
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
namespace Cert26
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 27 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 27
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 27 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 27) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 27) :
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
  · let f := fun n : Nat => w ⟨n%27,by omega⟩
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
    x ∈ [w 0,w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 27).val = 0 := rfl
  have h26 : (26:Fin 27).val = 26 := rfl
  let a : Fin 27 := ⟨i.val-1,by omega⟩
  let b : Fin 27 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp [one] at le

def root (u : Nat) (i : Fin 27) : Fin 27 :=
  if i.val ≤ u then 0 else ⟨(u+1)%27,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 27) :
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
      ((bits m).filter a.testBit).length < 27 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  obtain ⟨x,hx,vx⟩ := List.any_eq_true.mp j
  obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp hx).2)
  have sub : (List.finRange 27).map w ⊆ (bits m).filter a.testBit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound j),fit.2 _ (g.inside _)⟩,?_⟩
    have e : root u j = root u i := by
      unfold root
      have := g.hu
      split_ifs <;> first | rfl | omega
    rw [g.fixed m fit a div,e,← g.fixed m fit a div i,vx]
  have le := ((List.nodup_finRange 27).map g.inj).length_le_of_subset sub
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
  · exact few 3 1 [w 0,w 26]
      (by simp) (fun x hx p => g.tipBound x hx (Nat.le_antisymm p (g.degree x hx).1)) yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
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

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 27) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 27 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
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

theorem massPair (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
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
namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26
namespace Cert26
def b0 : List Entry := [(1,126,27,0x102448915944e15362b289c2b072d3a7069a9f5944e17668fd854b071cbee8f3b3e686b93ae4899192c7ab16284d1a74b46d8c2dcfd43858b95ab8b0ae12b56f7eeb184f3f3e5d8553c37bfc58c279b9f2e54ed5d3157095ada64b612cf0f1d384eb36a3a64b612a5e9132ce8f38386aab5a5a62ae12c5e8932ae4eb838e0d1960518126044c10a142866923858d8cd2470b42cd4e9c2a6abe692385d9a3f619342c72fba3cecf9a2ae4eb91264a532ecc99223265cab1b630af3f30e0e1e366d2c1b846cdbdfbac613cfcf8f60d2f0defe96309e5e7c78d3b36ca4dc23675951d8473c3c74e0b9cba4d951d8468f942c73a3ce0e1a9ab655949b8470f922c6b93ae0e38346540c50294093080808),(1,366,18,0x40a142a31a9573491c25dc9d7068e393664b32a95b3491c25dd1e7064e3a36698491c36edd4b23845ba147dd1e746cd5fb74aa96116facae17479c1c34e449f7275c9b337da9da66db9f8e3db872e58ad4a9558591c2f0f393274e32345aa566154b0bc3ae8d1e38e2defa3184f9c6468b31325599b665c9982362e50b1736d54c2d4a9d746cc917428f1abdb309613d7975eb92ea389c224eaf1a7dd1b1f285ba1439d1e34628d0a356f5edac4b08e3ef0f3336e0d177874c98275f3491c25eba7af766b848f876247c279c9812675447c2f4cbc3c7578b666d78e5e34f8f0eccb9322d0a9cb972f5e714584cec2c267616132b0af163dc897a34539364dc913238fd1d7047091644cd1d6c5da1530d8f34385920c2812254a972c536b8aa6617a35e9f3a6ccb62e7991a644cb15a9568d5b5c66661b53f8ce9c22d70f1439c897a7cdb63cc8d3d1a74c972cd6b3c3c76cd9b39da4e13625e8d3bc62ae17a74c97a6d74595c2f0f3d3274ddabd6b3715c3a66de17a64eae1e287373e6db1e2ec8d162b52cd9c6d270897a34ed13255916267181860446302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,65898,22,0x1021526ca964cac33d387563dd9f362ee30b0984c3e38b860e3d3e7cfb27130ac183470b6e7e38f6e1db952e4db5cd161309cb97ae53d56470913adcaba36dc99f3177ed16c27f8d16c2f0c1d5836a153832e58b0984e5c9f3db873eb06ae1e6161c18a858e2f727cfb97525e15a24e8d746c5be3f3878c7461f1c7c38f1a9972edca4c2656170c26561726cc912661f1a3ed8b9ebd7275e9d62b0af16bc3bf2e7c798354954f67aa656122ecd9f4e1ee78ac2bcf8f164ebdfcae4f08f746c9ba30f8f9a6c5cf1d1b72e38b4e4d99b76fec98c24cfd3cb14f0937245c8932e8daa1668c1da576ba70eb879d7c7c9b62ef8d1e1cd0ab43890614152a55ab4c1c2617171c9d3232c384c2b061c306ee5c70c2426138b130b058985c895e34793726cc9d317e7ac1a9c39b5c3c63e3ed8bbe387870bab5d3d75911f0be3c7c78723734584c37df595c3a30b617a64e9f746c618b972dd395c685e1e34bb08f1644c9d7c7dd1b7c3863a307aa1c2b3a54e8f7aef1a5b85e189a24eb72ab069c5e7c38f1632e5870984e5cb97edc75e1c58f9751c5e116fc7b72a7ceac1ae8d98587060e6c78bb2266af6911584e5cb221309cb972f388982b0c4c17845b912e4d993e7570f5834c2c383072a88a130dd1158460bb913026130f8e2e1839b173d738d22c271d187478d0ab972f5e716a2612c31309e126e488a726cc8e3f3abd3d513b091746cfb22639d0a3475b176854c363cd0e2418509048951b2c595330cf4e1d68f7a7ce8db4c2c16130f8d2e1438f4f9f3ea9c2c2a850b1c35b9f8e3db876e4cb956d6b2582c26ad5eb5573591c245e1d6e54db7267cc5bfb25b09fe325b0ba306d50ba44cd0ab552c161356a7cf6e1cfaa16b8798546852c1a38bda9f6a7dd49b85589787469b16f8fce1e29e187c69f0e3c7065ab4e2d536130b0937245c897274d996c5de1c307a9d3c910b0e4885878c82c2e4c196a75a1c2a44dceca40b08ccaa0b08e6c78bd2266ad5abce2e5e918330c8c1b846ae1e7c6393ae4499542c75e993ab58ac2fcbab163c69fbb77eb18c234fcdb293708d7224caa1639e1d6855e0c386cc4c997ebdc50f8578b0e3c6be3ef0eb42af0c1cba4330bc38327aa169c3ae1ef8fbe38b860e6c5cf53b74f5c91c245b953ed8f179994866119458916856c1938e8c3a3c6e913543950b3428a44956addaa8c2a66170c2a6617274c912a61f1c3ed8b9ebd6a75e9d6330af1abc3bf2e7c798395164f6b9aa66122f4e9f4e1ee78cc2bcf8f1a56bdfd2e5708f7874abc30f8f9c6c5cf1b176ad38b8e4e99bb77ed18c254fd5d31570957245c8932f0eac1a70c1ba96eba70eb879b7c7cab62ef8e1e1c32d5abd79c5c918530c8c2b84ab92231c9d3238fceaf57344ec245e1d3ed0a8e7830e1836d8f362e51913646910a2480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,574,8,0x14285062a248e1af3223e10ed83362e58cd865673491c26cd342c71957aeca8961e194b09c0eecd9f3571b1e6870b196a75a972b61a59d544709d38c8b1a695ebb2a25878654c2683bd3a7ce5a6c7991a2c66cb53ac4c95666d99726509119d3a74a989a83628d89165e1c6d04cf243615e7d3975e343b62c49e14382e6504cf283615e7d3975e2c3b62c51d121ae0e1a3c3c35aa5429508f5ed73331858993655f1f1e449b62f183b60c51f1c2c7ae5e5d7ad5731d84daf167db171f183b60c58a54a9423d7b6c4cb3364df1f1e44ab62f183b60c599345123b0bca258544d2c2fcd9f1ea243e10fb289610db289612f82896122549b62c50f4dbb6aed95ab879b2bc244abf2ebc3af166df1e3e3e85ab26c8bc28f0f1d706660d384a5dbb972ddb527879b6ac2449bf2ebc3945e34ebe3c7c7d0b964e917449d1e36e0cca16e0e1a1ca06281461010),(1,66094,8,0x11224c993a72695c1036134f0c2f161db163c3d6ce7878ea6aee1a3617a74fb42ad8bb63c5addbb064d4b36bcfa72ebc5871ea0c0a1a72634b8b570f3d794346c2a1a3e10eb879e7a7da973a546dae2a2309ab4cad5eab8aa9612af0e9f665d9917064d9324e0d18b5b2446124f8d3c3078e5aaf534461a771a9d2261a1c2b4899a6c49b174c1db1e2d72d5abcc9f712c35a89617a54eb322eccb32e4cfb62c48d9c5c7951a506170f542c50e281a34e891a75ac9a1f0e4a0f869e488f878c87c265a9d2254dd226f8f9a6c49b177870f16283c3da956ad327921b0d978759917850e3b324db16246c59eb9228361ca46b0b62458a54a94e9dce72470b93275f1f3644ab62f489b6245a4506c2d8b143d66ecee2daf0bb163df1e3e6e74d1ef0f1db06560d38683449f1a3d471785b1e2e585a76975b9f6a74acc70f85b1e2c5c3dc5c7a69d1e52d4fb9548a614c58a07942cd2e3cb8786583561c1ca0c281431004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,828,1,0x50a141928903853481c2c240e1c520709936554481c37b6481c279b9f2accd97277aa501c23acbc3ae0c9c7429d1b7478d5e9980708eaaf0eb42a729ba36c899a6c19b1e6c5cb18284a850a549a56bb5a7506c2dc3863ef0eb132ccd977878e312a4cd52716aedaad82b0bb1628fb32e6de1e7874e3132c4a93a7758511c373960cc3cb0661e6a6308e1a31d8b7428a9fb275c9937758511c373550cc3aa8661d665308e1a31b876c19c9b327ea9d6a54be4c298589962549ce9d7ee1d746db177c7c78c7429b067c38f5d9d77eb0dc2347bc197871f7065e1d6855e1e3868b1828cabd7af6d22c7c2bc78bad9a8961cd21f0e690d873a92c239d8b742831c7461a9d28e8f1b0ec4c9f2b6efe6ba5858953a66a54a15a7486c2dc3866264c353a70ae6a2585a95287e86d9a584a3a307a99b2e6a854aac248e1aff728e13ee8f1ab26dc993a72de6c2584ddbb6aea58bc33963615e1c30f94385ba147dd1e746cd313254c57ae9e74c50f8578b143e30e0e7efdc7183ec61746cd313260fb53ad0e156c19b1e2942de6c25858491c36b348ac39a4561ce64b08e1629b877274c9c6e54fcecea9b08e7428d360c61b1ea66db142e5aa57695ece0fa985e1e31aa8961d541f0eaa0d875b14c239e8d783031a7861e1e3a1ce1f2962db8b56eae0fb184a72c15879b18c239e8d7831e143a2c53e3c70f986468b3132ccdb12accb932445010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,66108,28,0x40912262d9cf0f1d5579834ac37ed9a50385891265ccbc3a7979f566c5cebc997873f6f2acac2bc59fa44cb3a2419c19746dd1e343c6dfbfcb00e1b245c993a6ed5bb73568d7a74c9364fa45e148b070b3225c9fcf9787e48bc2dc9972c2c94d5a36b60ac2e4c9d9ab46f2c0386c913aec9bb322cd9fbd5ab9cac2bc5bf36bc3973f7e5ab166eb98ac2bc59f9e62b0df9e6630db3cd8578d32745cf3158558b37f4f3613e5e3072cb830f9ab46bc3af8fae1e7add6b75b29c6c2dc3ae1e18997744af163ea85b832e8dba3c6870a3122c2ab4e6dda6522b0926254fb12645e1d3d7a7df9ef1a561d0d2b09678503bb265c6bc3a79d9f563cd8b333af26acf8e361746c9597d91b099a3aa236122f4c9da39a236122eccbf3a6db956e4cb873f7e7df9f7e7d1cf2470916e55b126e4c6bb327459b0e5e7be58d85d9b17f3e3e1aca1f0bb166c3fd38d85b872e7cb06bd7e5ab166efcd5a34ecb562cd972d66b64ac266b30ac2b469db36b26613334eaf1a2e5ab166cf8fad5935f7875d1b0e5df1f9c3c33c28e893e2c78d5ab16af32764cfcfae62b0bb167e3072c48c9b9f5a7fd30f84397bc58faa1669706583570f5c7870abd7ab564d3ab3a242938f0e19c192e7cd55ab76f38346676938d8434ed289f08a7e6e3861edc3b7267c897a854b5fad5ab5a64cc99b96ac5ba366892e1418bd5ab77ed1fc2e4d99225ea15bc68b1fada5b3612cb832e143d60d1cf0a3c3cf0e98180674e9d7af5a96ac59b3e5adf15b9878b6bc2f469d3f60ccb36a859a0c3c54e956a75a4881b0b62c4833f3e6c58f9c99e1c6c36921c6c24a6ad1afce9b3ef143619ef1a3611a2e6ad1afcebf367cb879f7eb287c37e7d868f8469d166c3b62ef8f960d6eddbb4e78859c2478b59c3c5b0e122f0a3d2af469d244cc8b96ac59bb2e78859c244cbf3afcd9f1e2acd9e21470db84b230aa142de142644ece9dc103610c3dd0a3760cbe3ef8b1a3d36fcfbf3ce2c8c2a850b361cbd1b21470917a55e993f3e7d45918550a161de147c59f1a7c7cf1d7976fdee2c7309a2ed0b15b1c230d95b98452f16bc39f296aef161184c9b5c29f1a7c7cf5b61186d4b542cd8ae2db309ab5c5b66134fcdbd327edb08c2b853e34f8f9e3a3e60d1d3a74a9c9aeaf1abcf87bb50abe3e59e140c2c7bc3a7a6ddb576d595a587eb2bc25892f0e55f975e2cdbe3c7c7daa346d7361d879b6cc23d99724f4f95276489b7878ecc1a39c195029c1a313a7da9566144bc2ec991766459b7c68fbc3a7ad4ab576d716a58493b2665f9f362cf59bbc5b5e1762df1e3e6ec193534e8f583540a58394181880088)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,1086,17,0x40a142c58b2d288e16a54ee6923859933765e1d746cf1a38d2e5765719512c2a048c746cd1f3cc49b52ed4e95512470d7aefa89617da5309a5121f0a891186b512c2a45895e347be1cf063e347839f666c9a8923859932f5d97bc2584d1f624da972b5de9faa5da953a70cd8b1735511c2d4a9d32c899a635ebcc88f843bd3a7ccda666d91a26d0a9c6c19b1e6c5cb142536e2889b856ddb371f9e36d4b9f1e54a0d9b324bdb952874eb185d1a24d4b963cd4a155e7c58e1f52a5ca16ed1b746893d3e79a972c575511c2d4a941a76cdb9b26d2489786f2c8978512c6c2bc3867a55e14665cb1324bc70b1ef469f7878ecd5b7acacdc2bc59feac3709e983878da19a48e1664c93c28f0f1d36e0d1c9b716dbb96e950dc2c4a935e38f1f7069c9b922c7941ae4eb8386540c5024c089122c58ad66eddad5b64e1ad9dc3610c2d60e5a3d8932e546be3e6de1d3da64d617c78b1a396a9dc75c34be17c7df163c71c9d2ec4a9a726d89332c0a3024304b03080410),(1,66606,12,0x102cd9b3624b1b9532751c2e89163cd4a352e55d93767c5de9d7ae48a2385a95285833b167e7d289785d9316fcf9e583968f1a6a4c49ec5d937a54fdd68d86f7175b84d167e7c7865839e1e16f0a2c1a7089d3772e5d9b7326617e6d70e1e7e7d2c9b867d268f843bb26fcbbb346cfc68d7523e16c5d79f0e5a7061f245ac1c34f14a952e449f387ae1cd8b867a7cf162ad2fdaea9847ce914330868e9c3cf9142f08b4c1c30eb56b4a6134fcd8f3fe3aa61f14330be1c7db126c18f5ac9a5309a6c4aa916c19b1e2e5a9d7a77aff18db8479a6c7891637449bd3ed4bb52254a4f922d60e7a7d68f1a766deb57ad715a58493b26fcb96762cd9f88f0a4e0c787de7a7de1e3b60d2c1cb069c32a0c281222b56ad52332b9631792c2d48993ae8c3a3669b936e7c3dd9b76e50c2585d1a30644b70e7e7cc90f85b930efcf9d583570f1c563489f7593726f8d196e54fdd69386ee975b84a997e7c7895835e1d0ef0c2c1c7091e2f72e5e9d6ac6617e5d68d1e7e7ccb1d867cc717845b726fcdb72a5cfc9936cc5e1726d79f16666891f183ac1a38e98b162e489f347ad1ae4d897c7ce9934e2fdcf31847cda183308996ac5cf9981f087522c48dab730ae12afcb8f3fe3cc61f18330bd1a7dc917224ed5c58570957246d127225c9d36669dba776fe995d8479572748992f489be3ee8dba2468c4f8c1d60d7c7d70f1c7aadd9d76ae93a3848b726fcd996e1c7be3c7cbce90f0c4d123de1e3b50aac1ab071c2c90a240c80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,1338,24,0x40a142952634f5442c25dc9b334d8442c2d0e39326da972b5e9d7b8c22661189871f6c79a9d6871c9936553076c5c316354a3d75930b0a898585e1c7c38f3088585c99367c7cc385843de9d5ed4ec2385c99367c7bc187130e6c793070d69b1e666db876c18b96695b5502c3aa88e170643177878e47af926161766cf8f9870b087af9349e1766cfa61cd8f260e1b5c82c2d83172c6ab52acc289e1746de1c3c68338bbbe4c613e69a1c2cd4eb132d4b9526508d4ad42a56eb34b0b3265ca917830f1cbdd30a613d7975ead64e7612ebc39f78747cc1af060e7878e14a1468d3e98570b93ad0e1b32d8b9528c6a55b76e944bc22dc896e1cfb63c5dc9d38e4d998f5eddba552f0b9122dc9d339b08e17264d9f1e9e6587c3d4c3e13c3e30e0f6db9fa66db872e56bcc88f843dec266308e6870ab63cd8b9422c8996ad5af5e6946e3ea1d86750cc2bc68f18dc3b53a65a912a38fd1cf0470917064e3a365d91328e8f322c69106240a152a55aa56c554f0ce98d85b876e7ceba3678ab838e0c97344e953a34f49d5c3a4e3619fa4e7619dd330d3397856891a305c71e39b9f3ad8f3838dc39b2ae0c9735567df9f7aad939d85e0c3a71d99766859b6c787373f1c7b70e5f1553c2dcb95265981460443302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,66618,12,0x102c48b172e5dbeb478d58d3d50cc25548b5a3c6be1cf8b1f287965ad1986d309c36985e116f8f9e724474d1eb469db9767d6ad70b0cc385843bb265dd127c597061ca45ad1e35d9f3ce4e9b3424cb8bb658309c376cd0fb186860cc2f871e225568f1a24fdebeeb06615a3478e932558b5a3c6b06138568d127eb5cc198570e0de64c612d70a3a2478edead5af5d9d85f0d69d8530942a9838d5c3c706764df9d2e7e9e4c23848ddc98330ccc05853061c76eb72afce9f2f489967449d1e366a6dd592578b1c7c7dfbfd306e17468f1b96ac5b069986f3071b853062c3ba60dc279c91764dd9a762cd9fbb7efbcc1985d1a5c38f1bbf73c661ba7330b70e5a7065c38f6359986b6d8c37b2c6bc259d12343bfc6bc27b1a4cc2bc70ba24dc91365cadebd9346616448b1a8d7306617c69f972d3831ead8330bb34fcf1b5e1d78b5e38f8f1b76ee341984a9fbefee50fa9871a1fc254a179f4183e1ba8330860f6f1a18c24df165c19f1a1c78fad1ea458d7245c9b13255da6178478b96ac5ad1ef4f8d7245c9b7224e993122c59b5a270bc3cb469db3754bb167efceada270a22419d8b3f3ebb1d33470b52854bbe2cec9ba242df1f3cb072d1e348a9b4c270df9e7123e14c183bb265c72b1eecf8b787968d3a6cd5f9f7e7df9f30e1619921f092764c3977c59706766871e166e7da7da2709a7c7875a7da2f09ab518c2c7c21d1067c5893e34f871e175984e1b559c4e1441893b34f8f0e762cd9fbb7e5ab166efdd6998570e3d2d58b365cadb59386d5ad1984d5d69984f2f0ebc70b96ac59b3e3e7cf4f57d507c2513160d6f87dac2f8f1abcecd3f3c6db936e58b87ba54fa916b072d1e36fbc3ce4dbd3f347ad1a74c89ad591120d56add62dc99fbf6b4cd1c2c89923ee4db834e4499225ea152cf0a3c3cf0e98380acd9b3624b1b95f4751c258f3528d4b95764dd9f177a75e62f4abb26fcb960cec59f9f4a25e1764dd1216fcf9e583968f1a6a4cf62ec9bd2a7ef5ee34b709634fcf8f785160e78785ac1a7089d3772e5d9b7326617e6d70e1e7e7d2c9b8695291b8493b26fcbbb346cfc684d89169c187c916b070d287a7cf577a1754978492e0c79d9a362c74b562e7deb555448ec2d83147245d932459d9a1cfcf3b166e5ab16fcd977a54fdbb7c5ad61b4f330ae1c7899ab692f08bacf330dee2daf09a1dfdb5e13d7bfb69c279d9a764c5b9226ed716b584d3f3cfcd9f1f3e48b5839e9f5a3c69d9b7ad5ae2b4b0f15a585d937e5cb12762cd9f8d0b8b99c3d7176136d8b927c7cb4e0c787de7a7de1e3b60d2c1cb069c32a0c281280108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,66858,12,0x1022468c9da2870f854307c376fe2a0f85a916e4cd991a79b9f6a74adf50e1f0b72a7de1d5835e1e385eb5ebb5afdebb61c183268db72648aac1af0e9c5e7cbae3c3c38e9d796465e1c69f1f69c5abcc2c1616140b0b72a5dc91764cfb93a6cc98c960b0e4d05872382c394e161ca60b0871ff641613e6cbd2266af5a714dfdb5e2c7b93a44c988e9c3d7bb73a60cc260c955e35f9d5e1c79b644cfb62ec8d121d18c1c2c21e3a70eb87be3e39b176c48f4e8d7eef060f84caf1a7eeddbd60d191adcf970e3eeddb56aaf19a3848b226d8b923760d1f32b068e7861a157875e1e3858a5ead7b891ac2f0c1a2872a48a1984a56a93ee9c6c34b8b9ac3c5cae1cee47091b064d9a6e4c38da4dc9be347de187874a977850e4e1e7ab569e4530cf9b3c84e1b53c8d6134f0c0b12f0e9f5834e174c1d70f28b8f0e9f3e7d37d32f093bd69f616c2f0a187665e9d38ecd3b266ea5ca9985e9d2ad8a3e387aa5563ece8e13245e9d38dcab628dc9b63c5c59f1b74e661bf39e6615a34e9cba7330dd3ad86e9e4c250e1f9c7a3971e983a61c591120c0a146ad193d4bac9d487c38a43e16a44cba3669b933adcf952e1d60d5c3cf2c383ae5cbd7a75ab1985f975a3479f34e2f556123b0bf1edc9977245c897a54fb93666ddb60e2f0af1e2cfd3bf6eda4bc22c7cb562df8f6e54f977245c8932c89ba366960d1c60ec64f7183e1ab72a3e12a36d307c2b469db8c1f0af1afce9f1e1e3a70eb87be3e39b173d193ce6c78bd5d2d1f09dbba5a961e34b70bc3069b933adcfb63c5c787a85560d5838e1648509240c80104)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,66872,19,0x1020d6ad59a28485878502c265e187830e469f5ce1611e39b876e7ca9e2e5324c2c39561613748d169f3e7d6a8dca97696289e16e5ca949872b5568b0e146e5569d2eb8f0c3e98b0e1b5ce9e18e5c7cf9eceb4c7c26db973e359cb369cb8f4c5930e0e199d1b366de49858729d3c219a9434dcf9d6e58c370e56d5abbda65e17e3cfe29978719d3c2dc38f6e7ca9e7274c7792784d291a64bd1b36ac2a99387fd09c25ea167851e8d3878eb86154f0e8c058749d8c219b872f50b5f7879e1d2870c3b3eac7957669d99362c4d6adaa81616a54b948f264d7c930b0bb367d8953236b842c22724c2c3272582c3922161c960b0e4f0585a1c6a74a153cbc70d5625d99767cd8b1f30e1610f6ad30885872602c3a641616c50e393a65b9f3c6199b6e1db952f48d1693265cf767cdd7ca73f0e53a785d9b3f48d261c5a3971ec4a991aae74cbc31cb8f935ebcfbd95d3e13c3d30e2a59d9f665c6bb34ecc9b16a67cfb21270c2f93867849c25d71e5a7461f4c5874f0938478db4e2d5b8581b0be2cf871f7875e147830f1c319429e1ca787097a458d579e98716767d997563dd9a362ed650b584d3930e4d99135ab34af6acc2a23844bb326df1a3ef0ebc30f061c9326cd970f0e187668d8b1b0bca61de15309fb35c24e185e1f0ab1eecf8be328709a36f0c3c18704b53ac4c95287a7df57ac25e11354a1d666c5b73e9c7b72a5d3164c38386237ab56837a8da696287617830e186e1ccb72a7d99b12cc897283a356af1ebdb5544f0b1226578b7e75f1c7e6cf8f2a520d9b745b953e62dcfbb8cef61c6c9f09c2bfdb3e13ab860f52345d568f8e146e55f9d7e3cf99666c4b3225c7564ef9e507c37fa787c26de1d2af0c3c18724d648f844af1abc5bf367edd730f84daf16bcf8e1e52ddb8375e2c7c33163e11dfdaf615e387b9307548d6e5449966445b336dcf970e7991a6459106240a159b365c30303874601c259e147830e499f5ce0e11e35d8b767cd1d366314c1c38ce0e12f44a999f3e7d9b0ecd1b716309e1766cd189872cd970b0e18766971e36b4e8c3ea4c8e1b5ce9e18e5c7cf9ece74cbc25dd9b3e399c72eacd8f526548d16259d5ab5e93b347ef6e98f85f8f3f9263e1cab4f0bb163dd9f34d8f261c58e94c554f0d2ad8a60e1c6b4f0897461d9f3cec59a29be29e12d44c95374ab55a8d26361ff81b09bb065e187c38e1d3cd1a513c3c280e1e2b53089762cdd8337de1d7878c1c28dcfa71e69b956e58b870d1a347ab5eadbc544f0bd3865f9b3abc6af167db1e29a62ae1b0e0c3438d8f14a264a8fbf6eaded319f09c3a647b73eccdb72ad8a363c5d91a2c393d5ab5e32f1c7ef4eb4c1f08c5e34fcc98f86b987c2bc59b5e3579f1cd8f323458e94c551f0c6935923e112bc6af1638a6f88f84b5132547c6ad56a5bc6c4b0997c69e0c3874f34bbad8a613b306df7875e1e1870a373eccd8e6e55b962e1d357c621b0959e21b0971d55a55af1289e18944b0bb346de993ef0f3c30f061d38531895c38c40e1c624f0e35c584de310f871886c2bc70f52345892944c95bf7ea59db18b0997861e0c39ac4a612878eb336dcfa71edca970f571895c255b146c5cb062576cd98576955716306e17830e14762cb3b347d9970ccc91b30364d9b72edd76984f0b224597877e79e9c7e5cf8f3462156af49d9a3e52bcfbd956ee1cacaf09c35fdd5e13cb460f4c383da70f4e187669f9e7e3cf96665c333246c6d956f5d60bc37f574bc25de1e34f0a3c187234e58d8432f1cbc3bf2e7ebd339784baf0ebcf8d1e62bd78579d2c7c34963e11bfdcee15e347b6287930e766831666483b32eecf9b167589962550892280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,32830,8,0x14285062a248e1ae9db060ed8b96b776db8d2385f1e3ea061c5235c9d5028d2916e4d89335d9574e9223e17d21f0bb3664307347ee363cd0e166a75a972b5da574ea223e17d41f0bd3a64307387ed363cc8d16b2d4eb1325599b665c99424465c95b2ac60dc330e0ea141444dc2d4a9422e89383868e8d954284d5a35c9d28e0e1272447383464dab9b32a60bc23a8504912f0b326488bc2870ed2697846ce747a50e3535c9d9235c1a326c5a818a05281261010),(1,33070,24,0x40a142a54acc98552c2f0eb336c4c937468f32cd2470b832e8f1a664cb9538e18491c36dfbec2385e953a7d99726c248e1664cddbe981309b7c7df0e7831b067874f1c636dfbec2385e9c3adcb9f2ae8f3226e8d9ab9518552c2d8bb12654f5f7f9be961664cb9fbed8bbe3e78e5c7479c1c34e44b93ae4d992c488cebd5973a1448d0e9cf30561746855270c984d2c3b309612f83096123d30961364cc92ad4aa4cec35287616a548be3ee8d932ee853a246871eaf5ee55bafb09e16c49f1a726cc917c38f4e5d330761fa63b09a143bc613c2fcdbe34d893e1c78e9f269c3ceb9acc7613a39b1e2ed0a969d5ab5dbb6247617068c9f9835e1d6854b921cf0f342c7120c4818a048912a567878e54a78aa9e1271db872e56d556b1db872e55e1d36f0f3834e0c9c2cc093022303302880210),(1,98350,8,0x44893262db3aa26e122f4cbc30f4a9d953b8346c2f0eb62c78d2932a0c2916a05091a7263450e370adb8a0c093d7a7506c35f1507c24da910e79e9f6a5ce951b6b8a8ec26ad5a6565e1d664499b706540924e0d18b4cad4e90d876487c21cdbe3f58b9324f8d3c3078e5aaa73b09a6c49b174c1db1e2d72d5a657acb322eccb32e7c9b62c48d9c5c7951a5061409542c50e281a5c99566cde9cc5e95764c31ffdb470ff93d86916277cbba24fcf9e227561c34b070d956a25a658a896166449b62c48a2e0c7961c583475de293708de2d330f16d58477fc5b84f5eff8a709e58386b92275d9f764ec1c3464dabb366c5a7878e5b51784d58aa92f09a587069d236a948bc2ec9929235d9a326c5a830a05281231004),(1,98602,6,0x102e5cb9325427448d5cc1585d1a1436a57ace1d1a7a6491f2b1cba60e98b0e3c74c57aba4e8e1ab5f49d1c2f4c9f3a4c8a61c5ab693a586b57d271b0be1c7cf132550b158e5e14e95295d94912f0f058f8599726f8f911360cba362dd183478956a54ab7173987fe2ec276c19746db9f2e4dd18347a248ac3c44e617460d4491585d1a3c485262c987073890a241812d5ab52a6447850e5cc1985e1c182e957ace1e1c7664a1f271cba60e98b0e3c6cc57a794e8e1a75f29d1c2ecc9f36548a61c5ab653a986b57ca71b0be1c7cf152948b138e5e24e99316d9511370f068f85a972af8f911360cbc3a35e183878a56a952b7173587fe2ec26ec197875b9f2e55e18387a450cc3c48d617860e48a1985e1c3c506262c9870734889221480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,33084,20,0x102850a345c30aa585e1d39658513c2f0e1d746cd596a7599b2e549b25134b0e29a584ab4bcfa89613ef0f3c3a72f6d8a584f373ed4e952f7ba481c279d9f7225997364da5e7efa89616e4cbbd3a7caba3ce0e3a3668cb8bd7a67d8c3330961764cd9f1c66abc3ad0a9ca6e8db226693876c19b1e6c5cb182576cdd5af060d3071a57b1abea61d54470bb266cd1f7879e1839635614c262c50b3ae68e136c899234f0f3c3070b552e76cd9bae1f614c325f60dc235d0a762cb3a24e8f1a3f4b3c12c249a16386d8936a5cc353a56bd7ae9e9d07260db6241839f2d4b3512c24a852bbabea613ed8f3838e4d9a30d8916aa74bb126c4a9942248818346cd1b166b7f92785d9f3cd4b9d34d0e342c54d93b54ad5a9629d8b7275d9f3c4cddca79349e126e4d9da7c649e1274e8ffc5785d8b767da9d2a5dd93367ac1c3546d5d767dc9d3748d136855a1c2c6581860484b02280090),(1,98364,11,0x4082ae4b144d2f0a269786c5489784d2c387541858386151b6b348bc249d9a7260cc9b4b7934bc27540c30ecd332435d99266e4cc9b6ad2489785e48bc3c685e12cccb9324f0a3d3e79c9b7a54e9c32b6cd8b11370bd2a70dd269785c9b7a54c9d1aa8d2830a872818288cc9d3acd1d2d1b0d42c55e143b6ad4292385993246f8aa1c26889e0c72d58b2a3b0ddb6cab09d7c7cf1c3728d0e5265418503148d5028488912243061586f5ed1f2b0e939585b872e7de1da854b3c28f0f1ca74edc97cd2f0ea89785a953a34fdeecc2f09f7071895325c8d6b8b1b086a4589ba3ce893a366af38bd3305e1766cf998c1cb56d265b0e93cd84bbc3b50ac60e59e145834e2e3cb832a3438c0c152244cb765c5bb584f0bec2786d612c2dcb177a55e14247de1e38749ab36a8d0e1462ed9b58330e96ab85e143860acd3a31499424548d1280401)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(1,98604,29,0x4093064abb56ada489785e957a70fd7ae9c3b60cd8a169973bd4bc2507776978463d387d997625499e2532d30bc23150eb070d393029c9b1644ca9a346cdac13874b49c2d0a1c316a64e1b5d270daa9385a14396b04e1304bfb49c25dd9a5629d9f364cadb0938488bb932e51b5d530db33b84b5aa2785f977c58f93ae9c3b52ed0b3d3e54f0e4818a51b557fe2dc25de143d60d3d3e4de9538e4db930e48999a304c192c5134bc35d1347c21d997767cd93b971c3069785d1b3479a977a7cc3d38d4a15a8c6babb2c225e13029d9b3e9c3ea8978599b2e4cb5ead5d5e97178456992d85992364d3872cd4b9e7a7caac1c9032428b0e0c1773544dc3aa86e1b99266e16c48f162754b94b952ba70f6b8d72c269b122e592065838f242831c9b7a7de9c7261e9532468d1b971c5ba982f0ba142dd1b3478c5eae9c3a40c79a166a5ca3d3e4de9c2ac6e42c2384c590a384e6b0a384a13b9cc2c6130f4e3528548dca36ee4ee2b2b08ae2c530be2c392063c69e9f26e4da91651c987a71e957244cad1824684991224cb3abaa619d41b0eaa0f8439faa5da95237ac1a7a7de95335ecfdacf848bd327d3076c5da152cf0f0e0cf0c143926d2c1c3658301c2f0e18376ba661b312a5ae9986d44cc2ec9bf2e7eda8bc2b850e7878b0636f0c1c754330bc3852254acf0f1cb76985e17a70fd7b4c1f0a61c1d65b399853071cfcf3d387cd966a5d8930cd4a15222ed301c3c5a0e17860e2860385e1c298da0e12b52d50cc252dd834f4fbc2871c9b624dc986254899193224499668daea986d9ddc2983b62e5ad4b562c53b34fcb9f275ef718db84d136a5da167a7ca9bb4e4dd834f4fbd2a6509178787067860a1c9a304c48931a4ea1b853076c5db1e2d658341c261e996a44a8eb3aa86e1d67370ea68f843b63c5aa977a7c8bc30f4cbd2a70a06b2e2cb060386a601c23982c1c22dd127429d1e3669e1c3152254bd66bd264489ffc6b84b9b34f4fbc3c5960e0cf0c1c6962ceaa2386932244cd9ad5853098aa5cb3c3852254b75ef5c60f84f261c1cdbd3ec49b52e5833d38d4a152351a52a03875a54c244b3d3e51e95922de9c3232244a36eccc68c289e16c5cb0e30f4e1f9939e1e38d2b50ec2d8f362e5acacec2f0f3d3ef0c1c1d2c51b2732dd6da986b9dbc298396c6b530e359d85b1e2c4da979628dbd3e39e9c2a5032916848a932b46091a80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(1,16777278,17,0x102cdbb76d5d4d1786a2c8c36d45e1195525e11a7a50e1ea851a262e5c9976edd4d54470947a55f9726f4e1a7e7940c5e3850d1eae6d2697846a818a870a9d6aa68bc26865bb57a64e9d11b0867a54e16244d51a503052f0efcbbf3cbc72f1a3c59f3b265ad9f39f9e3fcd86e11c7540c1576ed8e1b86c348c36566e1147a60e5830e159d298dcaf3a7446c218b145870abb266865cadc3709c503052f0efcbbf3cbc71f9dff24613d5b6561bdcd95e1386bfe6bc27855c754470b52a53fe6cc279787987072d18fcf9d1e358dfbb5d7871a3e9669238493b347e8739a3849352876835294c9353a5cad2b54274ebb70ebc38307dde6a9b09d7c707360c51d9f3cccb96766999227356f349b84e8d503158f543951a142cdcb973665bb6befd77c58f50aa519922e1cd312a4de9f3876964dc36eddea1ad2a6128e891e7a70d312a4de9f3a36dcdb56ef5cd70530b12a519972c4c93d387578d3eb8f2a343940c1e2a964bc2ae6a81828ecda592f0a8143292c8c36d25e1195525e11d7a65ba14bc961af4cc3e10ed83332e5989524f0a13387951a503150e155ebde7a72d9a2cfcf2f1c4d7877e5de953e747c91a2e6cb5aa060a1b36edd94befd77c58f506a529922e1cd2c1c718932aa050c9549a461bcb0e0ca542bd269186bd330f8438c6c19a1c2ad8b942ce891e764cd526918560c1d5d26e1503050d1f366dda59d296124ecd15764c62b143e48d174994a9736e6782584a2c383178d1e3bacd2c22bacd2c278b532e49d9a764dd8b3ee4e9b333a74e9531357ae7923616264a934e5c3be3ef8b1cb6997877c59f1c3f779b2bc271f9f36b4ea93234d4cba997877c59f1a3f6f9b6ac269f9f3a7159b526548d1618f0f97379b0dc236c9d7264ddbb76ea689c2f8f1a267f9ac9c26efdbbaf8e1a3d5e9dba9f6b0be3c68915ab76c7dcc2f8f1c28c4a93b554ed6134fcf175e1cfb93ae4d99bb30e2f3eb4ea932347cde6a2f0d93676daf3eacd8f9469499523458e503140a1222b56ad4aa269f3efeab8d84ee6b8d84d8d169c7877c7df0e396d3370ef873e387eee998d85f0e38fcf9b6265a9d2a6aa5d4cdc3be1cf8d1fb7ae43617c38d3f3e75899666ce312a4c31e2f4ebd5e56470bf3ce4c9d3f774595c373454cc2f870c7c68f1f9322449e745b0f9ce984f2b1ef4f8d18285d91276a1c6264a9bb76eddfbaf8e1e91235c9ac3ae46617870f0c5438539127459a3366dddb6fb48e17c78d0d1626d64fb584d4a5531618595854891a3058a7c39f1c7c68f19b5ae4d6134fcf1db594ed6134fcf3f3a3db873f76ec8bb234cdcc3a665617468f0a5838e0c1ae4499d73470b93276e699b984e3f3cfce9f3776a1c6265b9f6a74a97ab6f2593c36b24cac2f870a7c70f1f91279c96c3d739613cac7bb3e2c559126cedb6e7d99b2f48d3132c4a932cc0a302480410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(1,16777518,18,0x102854a95ab5764f8d1fbee2a9617c68fdbbf39e361b600000000e85c00018eda89c225d0a161de8d1e69e9f3ac4cb3364eba60ef8f8e483031e659b8961cd2470dfb79d4961742858f7c38cbe3e78d5336d4eb3265ce15af3223e10f1ebce9cb245615912b0aca9585e9d32facae1b56470bd32755895e345ba366850c552470aa90986daa9198578d1631f1c32fcebe34fcd9e9964b0fd32d84d6732d84daf1abc5be3c38f8f4f32c3e19921f0cca8f866447c36ea987c2e850b7a70c9d359cc3e137bcc3e13e787c61c1cadbb77f5cd1c2d4a9d32698d4cdc470bd3a70cb72a7db1ea66cbd5a97edda5912b0ccb238473d1a285bd327edceaf30e2610ef468f7831f0e32f8f9e3876dc7b7677549c226f3d38fcf1d5e3578e163eb873ec4c95646999b665c9dc9cf2757d27730959dc470cee158591a26f46bd2a7c51d6c5d3071e7120c6c7930e0c588ce9d1a77491585d1a141c79ead7ae6aa1d85f8f6a54e9fbb638761b27730af0e3cfd1a3ad8761d6c4b0d93af875b26c21cd0f666de9f324ea913b306b42a70bb2bf5de487c21c7c74e1ebdb5534b0b1226570a5e2caaf1afceaf0e3cff4f2587a48ec2fc79fb42999137b3c961d944b0b72a7d991666cb93976edcbbf6d44e15a34eed53387cdaac2759912e24c931f285be3ee8dba146aeb42b306be3ef0ebe3470f0e9d72bc7af6a674ac3326561c262b091322978b6469f9b26bc68f3f1839d6855b171cd8f34385920c4818a048912a544d59abc3a7af6ca8d85e1d3cdcfa71edc9970f5afb8a8d85b876e4cfde9f2859a7a7ceae14b06ae1e5d71e1c70ad5a6d6f5eae9838e3979b54cc352a6615c285a60ef46ae1ef4c8e7a70f9d6c7991a3655b17644cb3022303302880210),(1,16843050,2,0x44891a32c9de183e13d7bc307c2d8b9e5e7d69d1e343968cd2b78a0f84f5ef141f0ae1e79b9f6a74b950f6aa682c26ad5e8f5eeb2a9985d000b80000000003191acc270893255f9d5e3578b1e9d78f0e7cdb62ec89b2344a3a70ed8bbe3eb87be34d891e2d7ad5e8f3eed2a1b85d0b80000000000031b92224cb72afce8d6e4cba76e5c39f36b87aa1688916546971e143a34e8d3aeac60f85b973f7ef5fcab6f0e55d384cad12dc99b542cd175e7c68f0ed0aa22428b568d5aea870f8578f3f7ef5fcea6f0e78d584cb522c899b5e2cd0f6e7ca970e88512bb76d5aabf668e122c899b6c5c95a9bf564e112a859b5c3d1121578d193ed0a96583473c3cf0e9c2832d5a9549f449d32978dc2ac48d7874794ad531795c2cc8957874bbc2830e3b32ecf93895d6546aaa266176648957e746be38fc79f9f95d3e11eecf936c5d30718d8a16174a24f98d16a869385d991255f9d1af8e3f2e7ebed54f84bbb3e2d70f4c1ca135c313161c78dce991264eaf1cbd7bf5d54cdc200000000b87400018c8e5593844bb324cdaf16553970ef8fbc3a3c6947c58e1eacd286619d7ab48d0d853872e7c79c2952a569f1c7cf9f5345e1a4d2f0800000002e001d0063cea4709112eccb7266c58d4e3c3be3ef0e972a72450cc2f0e143d4ebceca76b08f7c78f9bca76b0b63c5e9134c1cb0c973eb553b584bbe3c7cdd53b58571e1f285a60e98b0e34889221419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(1,16777532,20,0x40a1468b2a75dd9f36e6dcf9d94b08f6e1d48d3ea4589cd44b0debf9d49617429d8b1e38e3a3cecf9b6a74b9a3256ad7a2d1e9c327cedfbfe289e17870f1db2caa9e1336544d2c37ab3ea2786d513c23c30e35e289e13cf4e3d1a25e993a7ebdfbfd243e17468f1dbfd2a9617468f5ebd7ab49aea270895e3570a5e2c30e386bfe92c2e8d1ec52070bb34f46bb16e44993a3c3aa903855512c37ab3eaa586b552c23c30e39d2a9613c26f3d38fcf1d762dd9a7664f9b2b45a39bb3e7654c23db873ea46a916275512c37afeb62985e0c7a3478e34f0f3d3e74e19b37f6c59c278cb53adcf95666cb93a34e8dfbd32a9611cecd1fbd7abc60e38d3d3e74c9b6870ad5a37ef4ca278473d387ef5eaf1838e38ecf9b3276f5e8fbcc9e1de6570bf3a6d78d5e2c7c60e7c734385591a26d83363cd8b962576ed9bab674e5489a561764dd123549a561766858a0cf0f2c1c32bd794a853b34cc9132cbc3af1cfcf3f2ebc58f3e6ce0dafaa88e1695b5c14c249e1e384cfd7af7eddf7af0e1e5e3458fe751f0c9d5d530f3ad984e7fceb84f2d18bc70de75770af1a2c7b3246c393a7ae08e1256b2693c26b5513c2f0e3e347adeb817875c0ac3ae13611cd830a16c8d363c489c9e75530bd38379d51c2ec98b7e3df9e367cb552e76bd7af4f0987c2d83363c4a9678258493b34ec5b93a6c39f2d4b0512c24a96ad33875cd4c37eeeb9d38468f762ce3b3e6db0634d8f36245aa9d2ec4999b35eeb4385a9678258495db949f68dc2698561f9f3708e14d2c66158c2b08a9cc1b0865e1d78e1eec59acf0330e784d847360c486527c69b123c35a1c2c7cdb126d4bb53ac4c954224881834e8d1a74af5d9f3ea987c36546e15c303071dfd6f61b2bab08e5a307ba1434f3438ec5bb3e69a9d3664a97675ab57af771553c267ce53c2e4c9d0ed0e15a2aa64e1762da1c7669f9d2aecc9f0c78dd1beca89e1bb7ede4ca784d29163c69c3cca64e19f2df653c2ca65617c68f0a1c37b653c22e7653c23db873f6b2693c26b5513c2f0e1eb59349e134fcf1f3b76f5d94a854c1cf061c3cecd0d762dd9f7274d99bd76ecf8d8d93e15a307470c3db87522c6993cd0e373ed4e952e4e8d16755c9d3779b9f6c78bb43948d1926d0a9660484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(1,16843052,28,0x40891264e5b3eca868d855346c255f9736848a9327d48b12f0eb62c7935eaf7ebe2a8d8589126bc59b2af0e9e5e7d3970f3afcee0d857873f7abd22669e9f3ad890a6855b176c78b0f1b7efdfbcba83619babaa617264487d6c5308d346ea916a54e97ad5ebbee0d85e9d2a4df707c3354487c2a263e1e541f09b7a649a12225e957a34e87253b83619d41b0b52af469d9ae286e11b45e99aa45e8d3adc9b72a1cb9fbd7e3a70e5ea9c6c37ebd7935d44e112ecc936a44aaf1a743c74e1cb9b942cd4ea0d867706c2f4e958e5d7875e3578b3eb850f9b7f6b0dc25c6bc3af8fae1e7abd7b56bec8ac2ec5ae1e28dd234d89133e983b42ad8bb63c587062912a26acd6bd95471b0bf1e6d0896264fb12645e1d3d7a7df9f49a361522459b1af0e9e6e7d38f2e1cacebf3efcf9f7ef51ce9470916e4cd3d326c5ad12dca8d3a1cbcf9efb83617a7468b7dc1f09850f86a9858f879307c26de99422488b7a55e8d3a1e7286c33983619dc1b0bd3a345b70e5cf8abd7efda79986da8cc2ac53b322e6895a34e9b8e9c397353b83619cc1b0ad1a76ab8a9984ac97a666893abc5af1a1e3a70e5cf8fab7f4b95c23cabc3af8fb62e78b56a95afcee0d85b873f7a7ca1669e9f3a48a979f3ed5afaa4b0bb26d8b923728d0b3e983965c2960d5c3d71e1c1a35ebc9a73e38d864506c2dca97152183615e353971e1cd1f0d3a34ebe6143e15e2d78d3f76fddae92b09936bc5ad1235b9f2e2838fbf5647ccc375f64cc32950a7669d8b36c49991f23e6e19e41b0af0e3c6b624844913ed8b866854b5f9b76acf7d9530d26449d9a36dc9b72c1d48b2e66b48fab843469e41b0866e1db932ed0b15424449f8d5aedfbd771a9ac38d49612465b936a44d1b5e2ca975e7c3ddb5564d7624cca112457877e5cdde34bc59f6854b2e14b830f583473c3cf0e94180674e793af567e5cfe93b985307a854b0a3a3c34e8d5a75648a130ba344853f3e5c38f9d3e7cf70d1f0d77a54ed8e1b868eb623848bd32f4a9d2e1c68b555ba48ac24a6b8695846bf3a5eb5a24fcb9b16f8d1f155ebd7ada38ae193a5a4e112f4cbd1a749132a1e3a70e5eae8e2b84abf3afcb9f1e1aad5af5e61c4c2983072644ece9da14261143db062ef8d542af8f963d366d8e1386fd8e1385c99362ec709c2f4cbd2a7e7cf987130a60c1df1a16f8b3e3e7849d796382615c19f167c7cf58e0986b474c1cb86d2c73096ada58e612cfcbbd2a7eb7f60984bae0cf8b3e3e78e8f983474e9d1a7579a5123e1562c4af1a7eeaab172b0e561585d1226e8d9a5e2c6bf3e5c5071ef0e9e9b76b593b9857872ef8f1f1f5a0d1d6c3b0eb6d9847b936f4f9913548977878ecc1a39a154819a16293a7d68d367ddab0a23e16e4c8997e6c5896e543977c58fbc3a7ab46ad76b32d123f0e952585d0a16e8d9a24dc9957e7cb877874f55bba4ee616e1df1e3e5e4c193a5ab61d74b7097726de9f32445cd12f0f1da854b0f583520658392141880084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(1,134217790,24,0x1029d1a55644892b2f2c617857065c3cfae3c385deffceb09e7a7c68c14e449d7070b3834669569122b263091b09858d8538f161d70e0c304ba1479c1c7064d5dd3157099bd734c8cc394cb61d329f0861c30d4fff49b08ebe3db063d234c4cc2f468c7224c9d6e7db87a870b152ecead4acf0f1c7584f0e992784e370edcfd2345aa658a784b383864ed69d31b0b70e1a8996e58a9726c0a3024c0890972654da1428b4bca267616c19b173ed8f16277bff3ac279e9f2a509392275c1c1ce0d19953a8509c994446c2a263614e5c9876c5831422e891e7071c193576ca4dc266f5cb2a530d531d86caa7c218b14355ffb26c25af975c18f50b29530bd2a51c91327579f5e1e61c1c347ab9b3273c3c71d60bc36545e138bc3af3f28d0e995525e11ce0e193b3a72c6c2bc386926578e1a3c5a818a05281280808),(1,134218030,4,0x50a142a54accba552c2f0e937468f53664cb953952e30aa585d1a3d9b08e17264eb86469899274d9932e5674e9d79574c1587aa4ac2655895e1c59f787560d1e286593098560c1d3a75eea72b0a60ed8b9f1e2920c4c38331d3347095a65d9137064d4eb429e0c7c39b067468f1c2c609119d3a74698fa83a30e891a5e7c6d0e922b0ba3449e18381e650e982b0ba3461b121ad0e1614787d6b97975ead71f9d2e7c7ba1468c12a14ab52a1ad4a616a548937c7cbba1468c58b96286b52985a952264eba146ba612c2e8d18247a6ddad5aecdae7270af1624c925e1cbbe3c7c7d6a0f0c55225de1e3ad0acc1a723d7b972bb37584f0ccc278591a3249d611c2e4c9126bc5985e34ebe3c7c7dca0d89552275b1e2f183b42ad0e161c906240c51010),(1,134218042,24,0x40a142952acd18513c2c4cb53a55e1c3cd35511c2e0cbc3af0f1c6a54b93356af38bd7267d8c2b878c3ee4e99441870a9d3a72cbd5b0661ae9330995a2550b5e1cfad3a3478c15334161542874e9cb2f3ed1985b173eb4e8d1e3110a4c3831a614470b0a27849ddd540b09d7c7dd0a7c38d38baf8f9aa53abcc3858438f7429f0e7c7cd312665a9d2ad8bb60c7aece9c8850698386da9d35c8998347220c29c1a32f063c3ad0abc3c70b14233a74a9dd30661787060b1e7af565d7ac7cec364e7615e1cb9f787660d1ef06143953a614c252b549bff56611f306be3ef0e952ef063c2870f47af5e67d8c3f4cfe138e1e997a70e955e3578b7c78f8fa0d8a5322d8f17644e3072c3a756ad468e752985c1c3256991644cb941ce8f322c6910a4418902850a9567478d52677af55d274f0a60eb87b83274e0e6e7db1e6e54b93b97165e7d6330d16e4cbbd2a7d68f1ab870c3ae0cba3ce0e1a2cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(1,134283562,30,0x1021428d1ba287c2d8b876c50b468ed8b964fd243e16c58b875c3d70c1d68c3a344854a950ae4ee271b0d7afa38ae1ff8d309d5e349954e5c3d832f8f8f38e8c362c48d0ba54ae56e271b0cf9f6386e1ff8b309d6e5458d4e3c3d832f8f9738e8c13351245617468952aef8f9a675ee3099584c3e38f8d1fb9a309e16264c5438548936c5db124c1cb0a852a7be3e695cfb8c245e130f8e3e347ee58c17854993130e0d122d70f24b85260e98b0e485120c0c122448d1962750c1f0dda4c1f0995a24aad3abcf8f1ad8b876c48b468ed8b964ed14307c3771507c265a911ad4eb73e55b162e1d70f5c2873c385065a953223c287163860c2f0a912646bc38305c4a531a386144f0b12264aae1e349bc385170c4c1d3161c6264e8933868dc365a511c33b4361ada270af161da972a45b161360cbc3af8fbc3070a0f1b52a70d2b86cb4613867d4d17845ad1e35f1f1246c197874abc3072450cc2f0e14aef8fb62f489a60ed8a3e385864f7c7d70f942d3074c5871a444910a0c80202),(1,134218044,21,0x40a142851655d5512c2f4e9f7479c1c34655513c2c289e1c544f0993b7df553c27de1e7874e136144b0dd6e7c9e6a2586f6d8a984f373e4ccd1bd7aecc1a38d373e4ef326e4cfb83465e0c7878e353a5ef38bcfb0ae17a74f991d46747aff553613e3e3071ce8519644cd360cd8f3438d8b963048a59bb75c3ec2b85fbec2985f60dc2fb0661185978e1e5293e2ce891e347c6d0cd54b0e99ab84b12a59e096124d0b143862850e734b0f39b1879d33c270b1824d4a1da0d4a5324d4e97624d89942248818345ab3b1a2a9e138c8d3030c8b123b76ce8aa7858123072b4f9f5a74c6c21873d3836f8f3d62f4f7a36f8f3c7191a606091d6e1db9f6e58b936b72e52c554f09370698123c634655c2e0c1cd19570dcbb727a916dc3ad1e31b9370698121adcf9e3150e162f7165cb4c270d46178570a16f4f9e9a3c70c7a35c987a70e99b3459936a5cedcb8b2eda5c29f1a3eb878e799330fac9984fd6b5534ce134b85175c1872916b478d187a9b326d4b9d32c0c3438c09342c504d6b9a66e61a5c699e13478e353a5ee5cb1734c8cc231f0e7c7cd1e6a5ced43859899606189360498142280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(1,134283564,1,0x1122468c9e7363c5d65e50c1f0dda4c1f0995a24a9e5e7d69d1b7df307c2bc69f7875a157878e5ebb767574958452f16656891ad0abc3a71b9f6c78b8f0e5a32769794307c3771507c265a911a79b9f6a74adf7d41f0b72a7de1d5835e1e385eb5ebb76b678a5849372665a912ab06bc3a7179f2eb8f0f0f75fbea1985b952e7efbaa1985a952f1d387d54330b52a5cf9dbefeebea1b8548932dc3b72a5cfdfd54070d522d4a978e9c3eaa0386a912ef4cbd2a7d6893a36eddbafaa6616244caf16bc3b72e54fdeb6a3309a936a86617a54caf0efcbaf167e6893b7eed99d9070996a4578b5a257872a5d79f5a746ae143e3a70ed8bbe3eb879ebb76d7dc3f8570f1560d3c3064fb42ab06bc3af0f1c2c38a0c991264e5b65e18424549912f0eb62c7935eaf5d54c6c2c48935e2cabc3a7979f4e5c3cebf3be3615e1cfdeaf4899a7a7ceb62429a156c5db1e2c3c694393d64f9f36eaa60f85b972a848a93226a3e60f85b972cf4abc28f0f1d167ce079f496361172d54f30a1b09a50d85e9d38f943e16e5cb5c50d85f163c7cd0a5749a5e1a4c2f0d258d8692c7c3496561e292f0bc3069b956c50b967a7de1e3876499142c3cf9f66eaa60f85b972afea372af0a372c5de1e3860fa122a4cad3a1d48b123565ebe7983614e1cb964cf983614e5c3d57d5330958e9c39791f330b62e50b1fb8c1b0da6c49f1a2cf0c4e14f0a1eb4c1b0da603864dae99867306c2bc3bf2e7f4b4cc254591e2d330992cf0c3c29344bc3c74e5ebd7247ccc2d8b942c7eedd49984ccab8c1b0be2c6978b3f3851ebd7e3a70e5cb269df1b0c72e597873f66ea59c265e189c29e143c7169d5a2468f1912634b8b6ed87061f1a5c2948b3ea4ca1222570f3d7abd75131f0930eb879e7a7de996a45a973a546cd9b45d513c2fa89e13fabaa619d41b0b70e7cb93bed4bbd3e567a916f4fbd2a65e18424449dbf63e6e13f7f5b14c2d4a977a7ce8d9b76ed58e9c3973e66ece48d857875e2cfe35ab863a70e5e893522cc9542444dae2a6b09a7860edeaa71b0af0e6979f1ab850f9b7f6b0dc25c6bc3af8fae1e78e5c9972fbec2985e997a54fd7bd5e913345579f1e6069daf69fda7860eae1e2af1a3ed0a9c6c493076c5db1e2c52a5eaa45309a295aa56bf3be3616e1cfde9f2859a7a7ce922a5efbf9b6647d9c265e1842444973ef0e945834e5f7f3df30bc22e5ab16b448dab2d58b42248bd2af0a2c1a70e9fb554ed6134d8936285d3072cb852e3cb878c1c19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(1,134283576,7,0x40850a3279cd8f179d7952f167ef2c5e34fd9b4c1f0ad1a778cc7c246c1938e8c32266867450f85d1a3d7af55ff4cf09d38d8a372b4c8b22669b9f6c78b8f2c9eb5e64dc99fbcd1b953f6649c68f8560c1a778ac7c226c1938e8c2a1668a7490f85d1a3d9cc3e16e4db9f6c78b179b26b5efecaf09c2f5cc3e1feb9b0972cb8f2f3e64eae18bc6cb12bc58f1c4854a573964e9f29f1a3ef0e9e383148d122e7aa9f38c286c26943617a74e3e50f85b972d5be5615a7448ca450e3616e5c9ba30f8e3a24f8b1e3e686cd593679858384c2c6c3a185e12cf0a3d2a45e187a64fbc3c74e0ca4d2f0d25838692c7c3ad25e12f4963e16a5ca913b24c8d9f75f547c2dcb95a2ce24c7c2489cc5831e9c2b45b936e54b9d3ea4ca122a4689162af56bd7ab4a88a1b08a5e2d78d2870d123f5ebe298d85891265655650d8452f16bc6bf3a7cf5ebf7a14a9d6985e19a2462f1a2c95679586bb3c9d4f0b132449d46850a8b96ac589bad3308cb2b2b0af16b44ad1836bd46850ab2264851a3a7252a935be56198b063d3874c9a962452f16bc69f8532e5d5958578b5a24eaf3e374b8ac2f8d1c6c5270c14d891e2c9cb8fbf59fd67d41f0bea0f85e953850e923f0a52458f845dfaf5f14c7c2c48932a75f1c7c7cd2e184970a3d7afde853d5d4e9786a48bc2dc9954245499122e62c183494f98b060d542c51a3a72932a39be961a8d0a3d3874c9aa64493726dca9f8552e6d9a585b936a44eb73e576b12c2f8d1cac5170c24b851e2f0af57bd7ebe3627858912ab862f1a74e135e2cd125c2979f5c793971e98b0e0c067279d3ab2860f85e1c293183e19f466447c245b956e4d51a1635b9f2c311123c5c54e9d5ab2860f85e1c284bf78cc35a57ef198578d1776cad1236c1934f0c127850e5f3afcf9798c1f0ca98c1f0af1a2df1a7874e4c60f85f1c3ffcc1616c49b9f2e5861ead5ab7ef298697ef2985b952777fe2cc236c1934f0c3c1870a5f3afcf9e2f32c3e198a1f0c193766787c2b2a3e16850e312657f987c274c915e35589173143e15e2cfe530f84d1ea39cc8e122dcab726dcf972c8890a1e9eb4c70f8510a2530e161973123e199e1f09c68f8560c39fcc3e13a344cc58f845d530f84d12a53ec987c2b860d26a85aa348890aa8d0a372afcebe387cf17935cc4e112bc5af3ebc68f8c5874e9d295d2b4c185e17870c13122eb2860f85e1c293e7ab78c2f0d4d1785e1838a4cad3a2458d5951a146e546bf3af8e1f2e6861ead5a53eb4f0c1c5e7c5d7aecde513c39349e17860e3132d4e912655a4c583178d2afcebe387cd143c9cb8f4449316442930e0c80082)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(1,1073741886,24,0x40a74e8d57274cd29122b1848d854b6a93855246c2dc3ad1e7d69d1a3aeffe7384ebb3e2c30c70704ba14e0c9ad1b630e98ab85c9d33a64ae1ff4cb09d7064d370edcfd43858a9b2f56ad49122b1448d854ba993853246c2dc3ab1e7d59b163adffd7384dbd3e3430a70684bc18e0c9cc9d630e58a785c9b33a649e1ff4cb09b7064e370edcfd23458e97b32645993d62c617a7069d14ecd0b378aa9e1ad8ce3616e1c317d32c70961344c9526c0a3024c0890972e4cd7274ccaa14272888d858b689b851346c2bc3b52e7da9d2a5aeffe7384ebb3e4c31470708ba24e0c9ab1b630d949b85c9d336546e1fecab09d7064d2f0ebcfcc383869b1f366cca14272488d858ba8978512c6c2bc3b32e7d99b265adffd7384dbd3e5431270688bc28e0c9ca9d630d549785c9b336545e1fecab09b7064e2f0ebcfca3438e8fa4d2f0cea671b0af0e187d95538474932345a818a05281280808),(1,1073742126,24,0x102850635993092386baa92385e9d3e9061c746cd06612470dbb6fa25e17d5470d4c2385e9c3abc6af0e3e50e742859f34c248e17468d96612470dbcd2470b72c7da9d354cd972b52ab8b76df611c2b222619d8470865e1d78e1e2de8d7830f9c3ac8d16ad52fbee2b84fdbbf5ed800000001a97000063b6a2708974285a61c1c7bd1a69e9f3a9061c0ce2defa3184f9c6468b15665d99b2752ae692384bb83472dd291786dcd64b2a9616e5cb240cbc70c3e3e48d1772a4baa92f08b74292062c31c1c3456ab32ec4a937225c9d726cc92233a64ebae28566a5c8ba2469a162aaa85269585c8922e893a366a4a9122ccb8b3ab08e16a548ba366bca4ac3245995a24e8a1a3e956a5418511c377bd54c27ccd53accdb52a4499734e19309a5876612c25f0612c247a612c26c9995d2d8389c351c4e1b2a3b08d7245c9d3225d1b942c7ba1468947af76bcceb187c993c2e489926bc5bf367578d3e3e84cc2386eeb64d84699aa748b6245e3076854b0eab5b0491c35ebe0f8f843b3367c9922346eeb62384691a4caeed625846c6dac4b08e6e1cfb336cc89324e0d192ed0abc3ad0b1c48312062812244a951ad2c554f0ddc551b0ac1c35b9f364dc1a2e55e1d7064e54a6b2a9e127398361a73e7d53ab87caa7c27651a5c2868b3639b9f8e3db876e4cb95aad69e8dab85b9f7068db7265cabc3ae0c9c2cc093022303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(1,1073807658,22,0x1021428d73a604c2634b04c2727c79f76dd29178474e80000000000031b930e488932fcd9d6e55b933e5c5ae1eb06ac383072758a1f0ccb0f8470fb7d6696136dcfb72adc9970f72e4630a1f0cf4edcb9f1775a6611e9e7d258f8568916dcf975a3c6879f2e6247c2243ae1ea85ac1a38e8cb3c688e12360c9c746d9137460d46af1ebddb78a65611d003a0000000000c6e4c11aca2708932fcd9d5e3578b3e3d91a26393cc5572bb226bcf9d7460d2f1636ecce8f8579f3abc6af16387876c5da15687120c282894e950a557b95e62f1a7dd1b3150e156c5d913344858fb932e4f9ee1834bc2fb0b61a2dc997e584709112f4aba36e891a7a64f8bba72b0dd4cf845c72eb448f3a34c55af56bcfba74708f7a35e993e749919fa593e11b1c797a854e0a4c3920c4c1d2140c122448d6bc602c2632a82c26a7c79f6eed2a1b84d4b80000000000031b930e488932fce9b6e4db953e5c6ae1ea85aa342872758c1f0ccb0f8470fbbe6aa613adcfb726dca970f6ad4630a1f0cf4edcb9f1b7565611e9e7d268f855891adcf97563c5879f366247c2243ae1eb06aa1638d8ab3c648e12360c9a7875a157860e46af1ebdbbb8aa66135002e0000000000c6e4c11acc2708932fce9b5e2d78d3e3da1c2a393ca596abb42abcf9b7860e2f1a2edccd8f8579f36bc5af1a387876c5d913646910a2430a4e9912657b55e52f167de1d3148d136c5da15385068fb52ad4f9ee1834bc2fb0b61a2dca97e584709112ec9bc3af0a1c7664f8dba7330dd4cf846c72eac48f362cc53af4ebcfba74708f762dd993e6ca919f9553e1171c797a44cd0c4c3910a4c1d1120c80202),(1,1073742140,20,0x40a1428d1654f6481c25dd1b354d8481c2e8d1b6871b172d6edcba7b289616c58b8f3ea46b93ae0e3a146948b726c4992b45a55d94070977874e55614070bc387591a6c5cb5db736aeca2585b162e3cfbc18e0d1c5235c9d522dc9b12658512c2c2a961c554b0997831e1d3966cb0a2785e1c3a271513c2e0e197429d1b351acdfdb19f08f32d4eb336dcf8e6e1eb062ee31613c3d62c6136d8319687191a6c5cb152660958b342c59d73470b3266cd127830e9cbbab0a613b756ddb36226e1b14370d8c1b85d9a2ccc9135e1df9736bc59f1f3073c1835e1d3862950a54eeddd695308d3ee4eb8385dc9b3460b57cd44b097ae9ebcb98a1f08ace61f09b5e3578b3e3e30e0ed83362e589312666cd9bb75c527d8370b0b1b85858cc2327606c21978e5e1c7ba14ec5967448d0d3f4b3c12c249a16386da97624cc353ac4c95422488183468d9b0cf24c9c2ec5bb3e6cd352e75a1c6858a93a34e953bb727cfe261f0ed5358570a0c383ad1e306bb3ed4eb438ec59b345da162aceab93a6ed5aad42b0f159584e393aecf8a762cde4d2785d9b345ed5acab2b08a762cdd234599e2aa785c9d7668dddb98b29e19edc3a9166d68f1835b9f6a74bb438d0b15266581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(1,1073807660,12,0x1022468d69c5af18070b922e449b32632a8ec395466197954de1caaa70995a7579f36b448d1f489ca166a3ddbb77154cc2c48995e2cf95f2d3309daf765d7a55070b1224cd992ab4eaf3ebc5ad12347b62e4a3ddbb76950dc2a44996e4cf8df355309d9f769cf92a448b36646b53adcfb726d48956c48bae1e28b0e8cb13a860f85b952f76950cc34980e16244a995e7d69d5e2c7a750c1f0b72a5d68f1234b2768a183e1bb8a83e13235a9d6e7db936a44acca0f85b952c5eef969984eaf3ebc5ae14bc68f1c1ecd942444cd8d1aef060f85b973ed0a960f6ad328dc243e10eccbbb3e4eed75e1db17764cfb42a5b8aa9c22cd925c2870f8d1a52a15245b42a583ac1c3655ab4caab62ed0a96aaccbd12a4c91b1caa7f050f843ae1e3852916848a91a26c1a32f0ebc3070a269f3e7be58d86bbe68d85e9d2aec99ba671b0979264fa9122c6dd38d84796972a5c9b8f330bb3e66ac8a0d872ba4c2d89162972a0e1b2db0661b9b570bc2870c3132c49912ab4eaf3e3539736687ab9f34c2c7c2fcb9d7665d937668fd258386d52c1784c5549784d674978495258f8599726464991a6d65dbb7526613256eb4cc2753975e7ce2f1a3c5ac9f3eebe61786cb56e5de14306cada61786d307c2fcbbb346de183a7d4991775a6611e725ca9f668bea8f85b972aec9ba246169d3e68da932a45ad1e3509113718561553e5dc50386e34ac37185617a70e917665d18764dd123773e561bab2b09b52650915a7449f343564d9f7185e1b8c2b0bb346de993ef0c3c2874e5d48386ea4bc37526e1ba92b0dd499878ba9c271d12764dd9f3474dd2c1586ea4bc2e8d9a30464991b3ee7ccc375a6613a7d59b5265091523448b9c3c507972e7cfa8d6d547c275b972b4e4487c24a4247c2ecc93da4530b72b9c896124dc9972898b1f0f65c5dbafb0ae1aa7630b70e5dd937448a9f346169d58714991a6d09112ae6cfa56aa60bc261d99275245e12498b07af5185e17a70ad458f843bf2eec9bb327ced54978469bb366da8cc36ada92c33eda92c298b07767c9bc2848e1d36e2ed4c2b85e142af0e9c30a4ca122a468994685ae1eb850e0c06b5665460d1e154b0f16a58568d7a7dc9b3b60e5b8d52a9611cdc39fa954b08b7429c9d726dc1c3064495cd2470dc8cc248e1b79d49611665b9f0f9d49611ce8518d334b09c6a74ad33644d41a352af16a586c1a7260eac1a70cc69f6ceae19a747b73eb0e2c1a39b872accd896644997253a7cf8f3e8b1a51370a912f4e9922dc9b72a7cbac383458a93064dab4c185e1d0f2f0beb178749cbc25cfd42a71c9d3049a58bc35345e1a8c2f0b838619132469b5d3ad84bdc915878b8cc360e3a306ae58ac2ccbb2344c90abba1e661a870ab93aecfbb266cc9117774b4cc256ae96c3848d42a7269d1306e5dab765ce8958452f16e4db7267cb99937579f172f4b8ac22a9595c3a533e12ebcf8b726d8933254c2d3a4561c5a2468f93064d531786e393a6ea998c26251a9b3df58bc3acc5e12ef4a9f726ceae1e28c91173e3cfbb466851c245b937e6ceb72a7cb8bbba5b3612b34e8f12b06ac383a6587c3458cc88f86edb32384edd587169d5a2468f32dcf916e4db952f187072c90a240c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(1,36894,19,0x40a142834af5df511c2a248e17d4470bc3c68ebf7d44b0be3479e9d321cf9cb4d8f32345acb53ac4c9528ccdb32e488d9a146cd06144b0def376309f2d70f3c3850eb32e55d1a246e5ab174ad50614470ddf376309f2b70ebc3850f332e59992372d58ba17aef9ce584eb32e59d9f28e8f3b16cc91b7070d1196ac5d0a176f79d6384f332e55d9f28e4ebb1649c9136e0e38346540a5024c089122c58b3938d61ad672ac9c3fe576154385be3e74bb12a79814232d58b36729166448d55675581424e4d9db16b1719c36b1acac3fe36e152345bd3e78eb22cc0a1296ac59b399629e16449d9b345e8956244c8a1356ad5a959e1e3994e2e16e1db9fa468b053a5eb56ad8ce3616e1c3373e78be996384b51325581460498113080410),(1,102414,30,0x408d12344b5e283e17870c577c7e913356ab287c35ee507c2f8e1fcae1f093166f2b87c269418502455da6d48d7267d28d6a75a1c2ad89362e143942c9a25ca0d86e506c370e361dae1b0972af0ebc3070a54a95ae486c3c5c3617060d124a34e15ba41b0944e5c2878974e361a96aabc3a61f1a396a52ba77225e172648e57178499b16a0498a775f1f6a75f1c234899a4a34a876c5c2b624d8a169c283448919a2870f85a972b6995a48e1f0b32e6c9927c69e1838d1e507c3259507c2d48993ed4ea51ad4b95b766b505c3c563e16a5cad749b846997874dbe3e71409542d4185468507af76bdfcb14f0b5226c98d6a74acc70f86d5730f8550b36a0c0a0ed8bbe3ef8d3624f8e162816a44a96ad329d21b0b8aa587fc52c27689966443b32e4cd92b7767346c2943a81234db832f0e987c7ca857c68e348b5d4346c2f4e9f9d41b0971b694487c24aa507c26bc507c262ecaa1b846b53adcf970f228361bb771914c264fa51a1da916a75a970a56d32b5b24361d944b0ed8a5859917874a8736f8fd62e4c93e34f0c1c296a254af94e9e19db630d16244cd5397845a8126c9be3ed8b950a983986c49f1a7c71b142cb85061c225489522b46f0b1f0a40a1de1c294f260bc34dc9132d8a177c7df1ca44cb3a24e8d891660d464f70e261b941f0d5917223e1bb29a3e11b7143e17c68fb936644917875e183974a3e12a50bd6a95ae48ac2e8d124a34e174a552140a1ec48b14ee393a46913746cc897448d5cc1585d1a31a5c5617c68e474e1db1768552056c49a1c285854a912a4569cb1b0d3b912f0b932472b8bc24c397cae2f09648512057449d1b122cc1a9c283489129c3071785c9b335995648e2f0b3365c9927c59e14382eb56f143b0f8c1d86eca71b846992b70eba365df1f4814a3a24f8b3e3868c09accab5bb757fc52c276895322ea3e38dca9f664599b2e4dd1a251e2adf14370bc3876b5cac2df2ad7c24dd123559a5617e75f1a3f2cdd870f0e18526559b54685891b756ddc6537099123693224f8d37267da916a75a1c2a5d3cca0f86eca68f846bc3af8fbe34f0c1c9a51f0952e1d2052961c4cc0986be933184a85b794cc6127d4cc6136d8917f266309432f8f987c723077c68b0a9122a57955993091785d9b26485be347e5389d82f0b936645db9d8270d16244c93aa72f08b746df1f7448d172b2abd59d8270e939785c9b333ca6e11a55e1d2ef8f8b7c68e1812902a60e90a262cb85061c80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(1,102426,26,0x1021424d28b206c366d2c6c276f3b3ee8f3b266d499523448b0f72f5c68a1c461b543b0897a65a917a35a856a5ca9d3e53870ec3c1c361e0e230f0d1d878acec26f8a8ec22c4f0a1d87870ec2d4e954e5c2872960c9cb72eef16a5878c6dc24dc919a14ea91a24cabb353a5e13aa46a932245ba36f8fbe387875ce347309c6c51b1e2d2d58b746dc195024c06251a146b69e9be88f8787c7c2648856e5cfba36c89ba3c58907b9728361bd72e7dac34eead1c245d9936fb49e1766c99d6c5cfb62458a59e2eaf09bb064e4e3c1950e502550b506050891214ca3890b0dbb6d1c4e17c78f93ace270ba3c6d3164c1c30e1b4edd3628961619d12f0866e59a946e1da856a74a973e4724cbc3916161c9a2f0e571784f65517847062348b13bd3abe53b1874ca7c271b148e14ba60e18b2ead3ae7612e983a62c1873a3cecfbb266c5d3cb14f0937245c9b333970e7479d1b645991344189093126449bcb6e3ea1b8727cdc258a057a74fba3ce0e3a3664c0da75a24e1b74eb56a2384a655a384b466e1db962a5dc9d3ee4c19235b2babc27a916272cd89441950e542d1121480402),(1,8392734,24,0x1025d9b49225e1576ecda7e78e9f1e4c911172e4ca7766d5da0f0a1c3ccc911b57a83c2871991257cf1d26bc3af3e3868fa146cd1a179d9fb879e1c2854e93254ad52a175d9fb875e1c2858f13a6cc992222cdcbb3655debd3a72c6c2bc3862cbc69ff2a2f09e94387913a2e8509726eddbd2a26e16a15d932c5578e3fff9ce17e7ce8d1f9d48e1764c59422e893a3c6dc1c352ed5a5776ecd9cb170af0e14aaf1c7fca4bc27648d1e48f0ba1425cabd76f4d9923b0b60c15d932c5578d3fff9d617e7cf0e1f9d2961764c59424e48b93a6dc1c7068ca814a0488a6cc9d1a5a30ae1d185b0f9a3184f1da870b1591264d9aaeb09e1bd5b2593c25873c3c702e2c2785e9c2aecf9d1aac78b152a55aacf309e1bb571553c2546bc3a70364c2785f1c2cecf9e1cac78b4ca270ab1628493374d993ad728e992d84a9da44cb3a3c6dc1c354d993ab729698ab84b1ea24cab93a6dc1c7068cb028c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(1,8392974,17,0x40a141c3092386ddbb2fb8c61612470bec25858489c2bc68f7c38abe2c784b092386d3ec2385844ac2bc70f7a345167a55e1e3a7c593612470b3266ce54ad52fbee2b84fdeb72858e7a7cea40a5431cb79d48e116c89967429d1e746cd54ab52fbee2d84fddb72458d7c7cf240c5829cb79d296116c4995b8e8f383869c897275c9b3260952a55a878a2785d1b7870c1e344e3c58d76edfa6cc99bb7fec96136f8d3c3078e19b7fea8e1374a48e1d694b0eb4a985e9c7260d13726ccad127579f5e2c70d1e9eeddbb35c247c3b123e13cbc5b936e4c095e38f9c33aa23e1d521f0cbd4a1f0eb30f8473a3c2b5a47c22cd3936e44b93064ededa51f09e5e7d78b5e3868f0e4aeddbb71fdea5f370b912bc5af0e6978e1ee4d98a14bc613c24dc9b7c68c3624f871e3e34cd8d5847098a1635cd1c2c89b936d8f1a24e4c193ad0e16b176560dc31aeaf3e387c50e34c5265736cd2c27b3c12c260d53364989332d0e353ad0b1548192052812244a951e5d7c7cf6ae2d86d4f9c6170cfff5a70ad122c38dbe3df0e7c7cd9ee35cb09a3bc38b61b5c66e61624df1f7274d9eb068c9c2d72cbcb34b4cdcc25b8cdcc26849e36c499c6a758992ac0c3024182b02880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(1,8458254,11,0x1015d9b16bf2c8c2fcf9e38766cd9f5162e1a8e2f0ff51784f071d3aa38bc239f9e3e14ed2697867527178477f49784f4ea4e2f08e7e78f9d1a6275459185d183d2871a9b4964617260ec91aecd19371624d8b12cdebd79a1c2c6af9e377b1ba9c279e9c32d48af3e50a9d5e383078d3a344b576edd6870a99be74dddcadab09d7c70d3624bcf942c783c74e1c35538b857871c1635338d8432f0ebcfc932bc70d1f66cd8b37a6ea88b85a950af469f9ffd28e17a55e141afcf9e2270e9b9b367d2f978692c5c2f4abd3879d9b3e14ec91a66cda891a344b4d89142cbcf870b246ce0c78cab363d50e506151a156ad58b5766ced921b0b62c182be1c7e7ff52585f16785073f3e7491c3c6e74e9f53e5e1a8b1b0be2cf8e1d766cf863d2871ab5662458b12cb52250aaf3e1c34a1d3429d34acd8f5235418526540a122244892e1834bc36de9f3ab6ed56113709148192873e94aa42816f5e6163b0a60c59e95785073c3cf4f9d3672cdf7d82f0bd387dd1e5438eba366acdbbd7aae4b2385d1222bc3967a55e145a14e2a1ce8f1a5e7ceab363c6cd9b3df2cac2c165617870f1fa93305e12d7de9f7878e0ec582f0bd3855c9148512060a76934bc37e960bc2f0e1e7a7ce8d9b76ece50b857873e7236939584b250e56fae3cbcf8e48512060b6d9d57584f0bc38531b53c2149512a4ef3d38bc73f3c7dc913b7aea4ac27979f5e3868f9b7faa4dc2786b93aecfab1e6ef5ea7de4fe172748d226e89163ee0e2a1ce8f3a3668c981522538b56df1f3cbaf566123b09248153073e98b24281aedd615370a50a55e141af0ebe3e7958f367075d7cb2709fbf3ea2c9c238f3e5938582c9c2f0e3e1c78f9dbefdf60bc2f8e3e1c78fdff182f0bc3879f60bc3e305e13cf4e3d2a7d6853a36edd9d3be4e15e1d2050cf8f1c5e38fdb758270cebda5a4e12c90a06396d44e11dfda4e13c4e75b393857870cbc73f3c7e6853b7eed5d2557095785168538bc71e5e7d69d1a3e75fe6a3b09d1ce8f3b3eac79b356a55abefb05e17c70fddb776895267179f1e4871ebb769f78bf85d1e254499f2ae0e1a724548d7275c9b3262c5b716e87d8c343ec617878e93387cc59b166fce7d1270bd2a902867a34fcf9f2a23e10ef8b3c28f4aad0a35f1f3c44e1dbefe756a1f5b0967449214481431d3ee8f185438d5ab16afcd7d22b0be2c903057c38fcf9f3243e10ef4abc28f8b2e0c39e9f3a48e1ebefe6d5a1f570957245214481829e3ee4e989f3dfcdedf1f0a40c14f539d712140ce8f127a55c917a71c983b6c9873ea871a5234cab36ac78a1280404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(1,8392986,20,0x40a142938b54aeda616470a20c28fb42af0e9336f0f1c2cc695b7d8470be3c7da1c2cd4e95972d4db4d1270ca99384aaf0eb42af1c7d69d1a3c4d499786a693c35309e17870f0f94385d6c964f096441950e747950b144e956bd530a61bf5288e1bb54f2e14c1da851a547bc3a7073b3eec586279b08e1bbce4c613aecfbb164eeb1764cfb42af0e9c2ce8f3a146cd52b54ad30a2785e1c3c585312a4eecba54370dda5f530ba3c7c78a922c6d29b4ca6e11ad4296624cab83869c897275c9b32608ceb4c287615d7ad495227348ec2ec9b922e44995e1d78d787578b367c79c303a74a8cfad7fb3d84dbc307179f0e2c7d8b16a853664c8be3ef0e9b32736614c2f0e181c7a72eb76e5d47138578d12657873e3e50b1d436cd1c33a35bdb3530be387f6ceac22c38fdb3ab08e3245d183d3b3a8ec239d1e36c899a9d6975ace63b0b2266e3071e607363cc8d164429106240a142a569b1e2d499a650d86f70e27867d9ad3270891ad0a9d38b878e767dd8b7479d99364ee59a393a9e1767c99bbd4d993766cfcf9ef469f4c1d50b5c3c7193ad0ab438d8f1634c0c3022283302480110),(1,8458266,24,0x40912a538b56df1f3cbad22241aeddd183b0d2615370e93b1842934c1d1120cf8b3c28546bc3af8f9e563cd9c1c2e5a9b72978e3eb4e8d1f4d8db7d12f0b089385a449c2f8f1c5e3978d1fca24e17a34e9f2a459e4d278724c2c39265e1cae4f08fcaa4f08e0c7a916224e72eb6bcf8f1c883322ce8f3226485ca52ba7d67ce270f271384e94764cfa60e98b06ad8270ddae5270ad0a54e2d3abcf8f1a3a75fe6a3b09d1cac7bb3e2dd1e7448d9a956ad4abef9c5e13f76ddda2549be2c7179f1e8830e3c4948d172e55fbb8be4e12abc69fbb4d99374497061af8f9e1c3eedda7de2fe17478951267caa91a2dc1c34e48b93ae4d99135af369d7ad56b158558b367c794385a352acf30a617870a130ee2fdcf31847bec1585f60bc343ec61122ee60ac3367605c2157875e35589163cff8c2d86e147224ef4c1587a798c2ecf8b7245c897274d99d185b0d5d16470e4b27849b93644cbe3f50abc3af0a1c2c7adcbb56e87d8c2f8e393af8b1f3c24cc9a182708992b6aa871b87a50dc27a6345c318396293fdc4dc27d2872ae488572746b91264dd6b55ccb61365971e1ea858ead3addba793eb6172748b83864fd226e8daa163cb3a3ca871a4449106140a14295295a471785838bc3a1c5e138d8a260e5b648bc2d8b1e9ae4ec91a64ddabd7aec5a8d0a158e153073ae0c9c5e34b2f3e6d71e1e385cb5766cdebd9a25e1644cb2f1a7ea74bc2bc6af3e388ba3ce0e1d1e2dd1b7064d1250243281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(1,8458506,26,0x102142953a7cfd8b1b0ba367c69ebd7a2e938d84aaf1aecd9f3974e3613c3c5d4ab16ab1bf6d78b1eccd937a648bd3e34e9cb972f3ec1d864a912bc58f746de997a34f9d31c68e61d1c570dfb7a553e1163de9f3ae8db83260e15a9727cfdaa9708b1a75f1f5c3caba30f8e1e1d2a76c58f85d1b3d7b6b9ec3c6d76138e8c3a367979f5e3478b4c383ce957b49dcc316dbd3234ed42a722cefab8749dac3a4ec617a64c1da870aaf1a7ef699cf84e3b3e6d913163db1e4c393072c90a240a18942ad499dc98d86e4c7c21e70f74608ba364d70e3d562d5b8c2c8e17264c4fba75b08f7a7ce1d1a46e68b2b86f4fba75b08f7a34f9d3150e159ef8fce1ee8c3e387930e4c1cb242890286b76ee5c8a9f8287c2bc70f0e9033d1a902bd2a50ed83864fc69d1af5bb064e2f3e1c796b9c44e613890a240a1950e171ab464f7add8327179f1e9028728a858eb9c44e613890a0664589ba3ce8dba30485048912346a8e0b0d4a0585f1c3c383c6caa0b08e9d3ade5505845ff90584dbe3e3df1c3d54c1611c1e9132c502d6bd7a7458bece3612af4e8d8e162cd52e344e17060c897a74aaf1abc5a70a1c79f3852a44a93e38f9e946a71e1e7f175b847bd1af0c1d7c7ca8538d36506c3b283e1dae5308f0fb48a610be6ca6130578d9ac3c6ca61b3778d8dc3b668e1e36cb0931235a852254dd832f0ebe3ef0c1c287a7458916f653b58677dac394ec617664daf1661e9d3ed0e1528363851f1329c5c33df1f8e3cabe3815b143d489a60e5a5cfad2ea389c351c4e1766468928ec9be3c7cdc58916a9d4c354ed61aa7370d754f8449b7a74e2f3e54a0d8e1571e1f285a60e98b0e0d1a2468951c3e1b79d47617478daf3ebc68f942d9130a1ca0e6459106251a246893a7be3e7add3591170b52a4578d7c78fe55ad85d1e363d50ba44c287285950e44191121480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(1,8458520,27,0x40a3060d1b52b3389c39a44e1ce6270963c391062575d9fb070d4fac9170d648f851060eecd1f963d112156a7ce98e1f08e44183ab1eecf92766958a173ee5c9f4b3512c249f161c79d9a2974e1f4a1d68f522c6b93a542b93024cb1839a24e1cd1270dacd847098cea4709a1aac7ab142c4c993673611c3a668e1386128716373851c225a946a742958326d4d563c53b342ed52cd6470e6895873991c23b3a51c22cf1644185719a384d5cd337309c6a512872a35c9d0ae4c39126699223060d1533ecb8f582709c7668c1f4a1d68f5a746ddb49170cfb6a2708e0e76ccfa983b0b8a98570bc2870f0e30943ad3a3558f767dd9a5628595b56a54fb6b2708f9f31c3e10eb478d64591061c78956993867d698f851064a5438d963d11214e4ebb3eecd3930ec59912164c1936ad38bba30161d27630a50e1aa166a50abc3a70f18bd3d1347c3aa23e13a94aa20c1cf2a1cac78a767c68576685a9b5cb04e1313f2247c21f2ac9c23dd9fa458d474e1d106963c542893867cf7ce2709c485867849c219f163d5c24e11439a947668fa50e5569d5a3c28db4e2d72c13879611c3ce8c617850aab1e34f3b3f64e9c30ecd2b142c4da8326eda9f7565611f3e6347c21d70f1c8831e38ecfb93ac4a8d0a29c987669d8b7224cb32444982a50a152b35b6561aca1b0d650f850850e7e58f562c4de767ec1c762cccfb33eb7cdc345e953a3508512ecc9f4c1d70f542c73a3c5833a3028d51cd5070d9612070ba3460ecab30a566913867d7393847a60e5b395bc2f4fbd3835d1e1c18eba3069b48ac2e8d0a9b0a7cfcd23b0bf3cecd1f1d9ca3e10e18eab1ea46ab142c4d993673612c2e8d186a51287167528d4224295950a54be334b0dc6c50b5838b8f3b3e3c7067460d6691585d1a159d296176685d5cf157095727548d4215c98522c499254a142a5664e689587394ac2567fd99b84fa60eb878e1b7a6e749b846ab1e71d9f543859db8e4ed838c4abb16650897478b064215d18146a992230a152553ed3099584c3b327d3075c3d71e1d65c596132b0cfa584f08d4c1d58f1cecfbc3c74e187665589165accfad31f087963dd9f42144ba30eccbb1668506b2e2cd592eb0961d1d63096767c5de9fa52c6116943ad1e59e9f1a174c58c255e147878e9c7468c4a852af599f6d64e11f3e5387c21d68f1a74e3b3ee8f322c3833a3069556513863d71158434a50f8438d963c73a342a5429f352387c3b243e13c98b1d0eecf861cac7a91aecd2b142d085132954fc692b08dc6b2b08fc6b2b089767e8951c29d8b7668c92850a4aa5b49b34ac369834ac26171e3e983963ab878eb33eeacac23e7ca68f843ae1e39d1e767ceba30686d2bb34d286c36a960dc26171e1d29a3e10e3558f3aecf96766858a0cc4aa10a844b132cc9112680101),(1,8421406,24,0x1029b32755ad6d1657096ada2cae12d1e44854c2b0ae1c30529916aa4e118ac50b72644a51a1c33a3478295acdaae8b2b84ac791224ad1a3055ab138568d12987070a18b5f7e7cf393274db028c093022425ab17356ceb0e3708e9d61c6e11d1e850512370b62c50931a1aa26e128cc91372648a52a1c33a347828d9cba6d871b846c7a1428b52a5096a89d85a952298b070a1875f7e7cf393274da818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(1,8421646,17,0x10285070c248e1b76dfbec2585f163cfb08e17a55e1e3a7c593612470b3266ce54cd8470b2265ab4eb2a3b08e4830331d3347095644cb1c7429d1e746cd54cd84b0b12656acdb293708d48302b2d334b096624ca9cb8e8f383869c897275c9b3260945bb716b91260cd8d5847098d69370b912e4c193b19a169838e0d9b7235929b8471e68586b53ad0e154831387481920528122448f12a5c6a74ad4b5c64b61356a70a7c68f261c5acd9ced2709b624c4a51ad4eb13254e3030c090c0e182b02880210),(1,8421658,28,0x102850a1366a248b85a9572644859d3910a0d3070d7831e1e7874c14220a142b5714361d2e2b0963d5b8d16c25b8b86c2f8b1eb064d52ab4744cac24ceb02350ab83259c1a314acd1e131b0933ac08b42b60c9a6859818295b4b16c25a933a5c589e1346c9b022d0b30305260d5c3171e1c28320044204e9d41e187851e1d187975ab5429b32645e147874d98ad433a8ec2c89917860a322c6960d196ed5471785e0c302ffb0ec341e18785065f3a6df1f7c59f1a3c3910a4418159b3654c2ab6922e10bfe84e17a7ea162a1958a17556857a5568c1a24e9baba62ae12b552daff81709bb5ff02e13dff02e136283bd3e15e8d7a54ed8346581160618144008812),(1,8487178,6,0x408b366ccb90ae4ec2585d1a304970a3c98b0ed27270bd3350b1c1274aca852a76d38d85b163c6890bab56a5cb93b05617468c362478b593a385e993844ecf28d8749e5c258a8ab90b6b27c24970a3d30e262c386c2953a56c58f85d1b1678d1299366d54491f0b932474947c25449d3952c947c2722951a293164c383a428906240a122479911a4eb5c6ca6134f0c3c3a78e252a513161a1c2d4ad6aa448fc5c6614a343852af0ebe3e69e183c72d3ca1985e1c3d7af3ae1f6b0bc3aeccbb26ec59b3ef0c1cb94330bc3878d148b122daca73309a6c79a1c2a506c70a9839619122c48b6aa9d4c26971e5870a941a323854c1d3161c889221480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(1,8487192,27,0x1024c18326d675a3845719a384d53256aedaff8af09e3829d9a6649d9f275b39d6c259a948e19287a6498932ae4e8d0ae4c1132a60d689386d56c1384c6559384d33244c8ddbb6564e13856747a30a24e12294a870d6564e11c7d68c5a7428d835922e1b52ab389c39d64e1c6b270933c3910625c564e13456e7165784e2d1835c9d0ae4c39226658a13060c9639ce8e14a1da9d2b4c95ab5fb05e13c62f5d8dfe53e12c94395be74f2a1c8830a767dd9a664898db56a96688b86effc6784e15ff3a708d2c8832a1c79c9d767c53930ecd5324ec99922168c1a36ad7ec2784f18bd7637f54f847250e36f9d3cc8b220c48a85767dd9a26c6d66c2384c6752384d15a64ad72c13879611c2e2d7fcb184f1c2a36c9d767cc3b34cc913236a0d1bb6bfe33c278e150aa46b93aecf927261d9a764dc9132ac509160a542852acd3664c8f19a585d933366e362960e3b3e66991644cb3a3c3833a3048d49acd070d960a070ba3460ed6d95873acdc30a9675b7873ad1c2f4a9f7478b063ae8c1aa64a12aacd2b0ae183acff59586cacdc2b860e7479d9f3ae8c1a0cc4ab3244c8d9a31acae7c2b460e8e192872675295424428da54a17159586e2e183ac1c0c59d1e767dd18355a4561746896359585d9a274b8cebc2e4c1aa649893226454a850a559a39d6de1ceb270bd1a7cadeff8af09c6459d9f26778cebc2ec9994245d1e1c19085746091a96284c2852b348bc366cfec1784ebb3e61d99664498eb2e8c3b334c8bb2668906b2e2cdefec6308ea2ec9bd2af469f7851e0c7878e9c7468c52b37bfe33c27150e7478ebb3ee8c1aa64aedaff963098be78ebb3ec4abb34cc91342148d2ce94b092764dd9a322a142a3299673a5853076c78b0eb39a4361bdff19e1385bfceac239d1e767ceba3068acabb7a2ff8cf84aa60e5af9e3aecf8e76689920ca46a10a848a932ac5091680101),(1,536903710,27,0x10244896ac58a134a9d19122adebc6142e19962b0ae0c35d8b3e3afbf3e7828c70705391266f5f3cdcfd43854b96ad5afbf3e78bd5c554f095bdfe9961397cf373edca972d231acac2ec58a7224c93915a9d1e74cb0952f489967479c1c12e8538326981460498113042850a0c94491c35f37d2c27dd1e2a6b3491c3633491c2d0a9c333aa98ec239d0a34d83363c58a532ecc992232a4d8c1b8661c1a3a74e98c1a5e11b42875c97849117850e063d51c5e1a982f0d951784e1e1c2e85065397360c39b1e2d2af7fe7584f3b3eccb8e762c9947070939226684ee6a3b08e7479c1c22e8938326940c50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(1,536969230,12,0x102d5ab4cace2ca584cb322ccb9388d8a360cd8b962478dd9b2c64ce89192870a7ae2888d85a44dc2d89350ad4b9629722361cae470967448f06587160e1b5225e11656b56ad9288e1affe43e10ed4295767cf140cccbd22cec5b3244c89b96ac5d7af5d3c4bcd8f144c3837168f878b4cc2987064a342872a5ae5ebdff15611c58a5f3c5dd9f764dd8b3760e1934a0c2814a0488ad5ab32ab8aa9612acc8b3364e43a30e853a366891e2f56ab18b3a44a522c49eb8c22561591370ba24e44b93668c5c895872b91c269b123c2961c58386cc88f84399b56ad64c2386dff917845b91265b9f3c605333748d370ecc913225e3a70f6eddb5722f3a3c6150e15a5a5e1d2d330aa1c2948d122cc9ab97af7fa4d8471a317cf1b6e7db936e1cbd43854b2428903240a80404),(1,536903962,18,0x10274e8d5283c3073c50cc2f0e140f2a850f18330bc38608b628c898b6c5d91a2c30f56ad62d7f61d85f1f36f061cf18530bc3862c577c7d913942ccba36e8c3e3868f148f5ebccf9d85f1e3e559130ac8d460e5a851a146d5ba922f08b3cc28961b123b0bc1871c8937528761747a50b7071d1b34d8b196a14c1528c6a6732384b6b9a384a19a16e5b912673a8bc22cc3528d4295a66c8dab5436614c2f0e146644f18646999b64589971c885220c0aad5a91a1568dfd8e617c7d70c1c785078e9c3863946d5ab9a66e6138d831b14c8d363c659132c14bd9b36214b562c55a95a58e615c3071e88a270ab16283542c72b56b9a66e6138e85170cc8b3a3cc899a126ee5c590b1b8cc22b1b8cc2186c25c297061c30f71a6384e512664ab030c0a302280110),(1,536969242,12,0x40912254ab5e305e17870f38b5cb0761441893c3c71c99362c74a9cc185e1acf0a1cc9a2f096444833061785e1c3cb148d7070ccebd4ffe72c25cb3b3f648bb26889067479c99362eb56f143b0942531c1616448b56acd3c9d4c2983952e511124c58329b6a2708b5835c19395ae147449f165c19e1c3c38d18135ab46ad7286617870a072e7ad5e6d7b47d6c3a30b61ad62b0bb16e44b92265b876e4cd9fa854bbc2870c58b56244b562c49936f0a1cb98330bc3860f53b74f27d1c245b956e1df1e3e5e43a312c4ba3c6d50ba44cd16ad6ad49935ccc615870699962550b3660b2e3ca8d0e4449106140a142956971e1d295d9cd12f091764dd1e7664d8bb8d2f3f7d44b0bb266f6512c2dc9973e55b1628b06ac38b8f0e34a0c1250243281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(1,536903964,28,0x102850a13a72450d85d1a6c58506657ac7d2c363e961666cb9f276547617428d5931d85b062d3068e7831e1e30509018305e5ae0b874b5cc254f4d18f28f163984ce963984acc1c7968c1b468e8aa786b568e19b873c5c9b024e0d542c55c1931468f0ca786d5a9629d8b3c6c9b02560d342c65a156060a090a8009081368507860a32af5e5487c2543c9cd74b0e6fa584fb12a67348bc22f348cc2f871ea66cb9a9366a312af0a1816c4cb3364c950a16edbe91784f8bab9aa9612b4cb9b92add0a16e8db8326aab12accb93304a2d04ed83362e49e180ed0a94a0f0c3c28f871e2c316d0a0f0c14655d2347c21f348dc25cd59a8c4abc28f0f18626599b264a850bcfa46e1cd2370973f6e934bc22dd1b7064d55625599726609508e9c3b60cd8b927861a152941e187850f16583860d4225085035ab564d06d5c50d8457fc0d85f1fb064d094e143da5c29f1a1c18f17b56aad7ff4cb0930b7cbbe3e6cf71a6584d542a5981260618144004811),(1,536969244,24,0x40912153059584c2cac379f2cac27ce5c59584f1970c18561bd7b460ac2f0a163e35e1e397bab8ac279d9f764dc91326c5de717a67d8c333ec619982b0bb16e489b6e55b932e7e307325a4c9ad16d985c216307a854b3c282ccac1a717065c78749b326dbe69784fe4697849a10a3488bbd932661a77b27ccc27cb91a44cb3838664c9ad94cce1ca65b0dbca67f09f2e469132cb830d7070caa1639d127479d1b3430555a355a486142b0de8ac286e11adc39f1d9289e17449d1b3429e0c7878e45c984f0f393184db63d48d362435b066e1cb14265e64898c144e1b78b09e1b78bec613e4898b60a270ab166f4615c2f0a1eb78d64e126a85ba36e8f1a1c28e5ac19874b55c2f0a1c191dacaa8d865615c2d0e16281addb6e7c9f35cb84d97522e2871a5655bc6b2b093153165ad1986ddaf9984f92c6d33093f2d3309eae83308a1c31c1c34a45b936a4699424508512060c193255f269784d8b1b2d58b726dc1a324540c50282a81280088)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(1,536969496,18,0x1021468d1e2d55b71848dc2e8d18664d61c18844911b72f5c7460d373e32a1c6e4cab628d8f172c38526af5f1546c2c48932b3a4361ab3a8361298ce3612accdb3224cb8eaad6be8fab85b1e3ec49912ad8bb628583424eca35b7d21f09f746d50b747871aab9a43e1b79963e1422550e16d8f1aa66db9f22dcab6285aac6696283e15121f0f0a0f85d1834b8f0c38ccdb73e38a372cdcab3224cb8a9ab251858d845c460d8451c95265de767ec1c7460d9934ad95e767c9d491785d93346c5ae3cb850e1956ab4d944b0eca0d876512c3b58a61dad5308c666cd0e6e7c9d63c70b949551f0b2b78ca961339ca9613669b9f6e4cb9542444d5ab2a46e1664d089225da4aa1b865506c2b070c38522951b565547c255b146c5cb060f66cb8a2db09616551a142c9438b4a34ad592c28961bd6307616c18716767c5d8c1b846bc3cf0614938b0961c58570b42859d9f16946a50e559972671d1a36621468cca4561c592b093ad22b0e35958499ba592f0d7a674b097767dd93362ee57eb1630936c5df1f30f8e3628b861e72e8dba3068b0e155e7486c38ceae16c50b15c67170d12a4e3970d0953291587164ac24eb48ac38d6561266c752c97869487c39d29612eecfbb266c5b9746dd18342aad7aeca89e1766cf936c58a272e192950f0a346b29370d5a67670cec1585d1a305ebe34a9849b62e5161c5c786161c2abe34cf849c72e19295922d2871a6509142242819d3a34a58f9e307c2f185e15a2429f1b5ad5f7e7cd977861e14382e5db59c183e15a146d838644aba8c2f0d458f856851a245ba36c89ba30683ca8f5d668617856891b50e150a9e6307c33163e15a246850ed8bb226d8a0b6468b1e19160c18b1f3449c36f8ceac2e4c322c68ce7517845d336d4a33265ca9112364c1932f3445c35f4ce6c2d4a162b4cbb3266cc911b6922e15d5ac9cec25ec50ec252c98ec258f4c38b460d13055e7517859933646da85c36547615a30689946858583053e730f859932e444c983265e73238599336652952236d989c364c7615a30689aa63b0d531786daa6c354c7615a306893d28d0b0b18b071c885220c80082),(1,1610612766,24,0x1029d3a34a448abe74561ffceb0bb3e2c28c70705391259c1a334a448ade724e1ffce70bb3e2c30c70704ba14e0c9a9f3e7c890ac509ffcd308c1c345b70f7c7b73f50e162a6cbd5ab52b4e30b853870ce0d3832712cf9f9262e1ff21709b1c2f29c5c23db9f1b48d370e58297c554f0d64d3e7e298d87fc46c26c68bc671b08f6e7c7066e1db962f44c9526c0a3024c0890972e4caa1426f9d2587ff3ac2ecf930a51c1c24e488e7068ccaa142779ca387ff39c2ecf930c51c1c22e8938326abd7af428332447ff2cc250b1526bc3df2ebcfcc383869b1f366cc9d38c2e14e1c33834e0c9c4b5ebd458b87fa85c26cb13aa7170975e7caca34bc38e0a3e934bc339357af496361fe91b09b2a4e99c6c25d79f2c197875e387c932345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(1,1610613018,20,0x102850a54a9b1e58470b438e85157264db1d54470b838e4d996c19a952e68b56af49a4eaea268e1766cfa70a3de0c7064e261c8851a0e1a3eab0b842ccb0f866582c332c9e1ea65b09bca65b09a143e30e0f5dfcf762cdda94ec59b7da4f0bb366879f4c3910a4c1c316a4d35511c2e0c9c351e2ffaa387fd69c2e44991a3db9f6e1db062d542b3365eb52aefb49e13f2b49e10f26bbb3f1438db225d8b368851a0ce3cc98c269a1c2cd42b132d4b9526608ce8d3a557aeb284a60f85a8522f0c1c5e34f95644cd2caf6a833226d91a26bcfbc307178d16b286aa1985a9522f0c1cda5530c52a353852e3038fb16ac50512470d7ce64b0872b4cbb32644c9b39e30a615d624761b143b0c7b0e170852a4f6b0ec25ec98ec21e60d1ef061c312edd797b544e112bc6975e1cf8fa15288e1af9d53610e5699722e8c1b644e50b343add3b58308e1c292f0b91264c11175e3d0a3e74c616870c986a442959d2abcefe63308c562578d2abcf8b1f1870736c89b62ec8d164429106240a142a5499d9ad327089762dd9937b349e1b3b564e112ec5bb326f6c46c2dc3952e4cd536756c6299585d8b3366b4c9c225d8b7664d0536d0e136c5da152cc0c3022283302480110),(1,1610678552,1,0x11e3cb9f3ebcfb1f3709f2694aae183868aa75ebcfd1f5709f6c50b251a5495f7e7e7d74a546bb3eecc9b262d09142242864f366d59551f0951884889ab29a3e142248c52a3434dab2e4cf9efdf287c2ecd1b3eb830e322a9d1a592f0d7767cd99257df9fb2e1e1c30ecd3b3eecc9b262ca0c4a550914a350890a1e5cb8f3e7db9f63e6e13e4d4995c3070d0d3e9d57d44b0946e55b9624dc99fa36db9f26a4cc52a343a1228428914ae6cdb34b25e132310910b66934bc284291926468a9b663cf8b3df2c6c2dcb1f2ab850e0d4e8db6e7ca92aad1e1c28dcb373edca930e6062932848a91a84289170a942a53e7cfb8f0e2e1834f8e9eecfaa1cac48bab3ffce5c235b9f22dcaa61c9c2877461b143428b06650b6cd2c219d0a350bacd2c2e8d362829b062d4c892850a7cfa4ecd372c7c752b3ff4c616e7cc167669d9956245d5a5feca616e7dd8b3451b966e553850e2833324cc893365e9d38f5ebdbafa3eae13e2d8996c50b150d2eddbafc3ece13ee8c1a6254c8aaf6d8992abcfaf1a2c3a1128429124cead5b38b29e132510890b671553c284289a264a92ab663c5af5df4c6c2bc71f6c48b0d0d2e4db5e7c68a9ab1e1c18bc72f3ebc68b0e60a3132844b12a84291270a542955ebd7b8f0e362854f96aeecfb22ccc8939b5ffae5c25579f4c584af1a9c287746170c3448706550aeacac219d12350baacac2e8d2e18497061d2c48a850934aaeecfb22668b57af5f4c55c2d8a162acc8935e7c74d95fdc6615e7dd93343178e5e353850e4832b14ac48b370a3428d6eddbb8f0e3a3064f9abefcf9bb6dcfb336c8d33224e6dbfe99f099566d79f0abc6aa34ac48b6c5170c2c4870a4d0ae9c6c229b122d0b69c6c2d8b2e184970a1d1c286850addb8cdcb2f1c7cd5f7e7cdc6abfeca615e7ca0e6e59b9566449cd8dfdc6615e7db932c3178e5e3558916485270c9c2872e3d002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(1,142639126,24,0x102ab5ada2cae12d4d993ada2cae12d1d3870c0cf052b59b53664eae8b2b84ac74e1c2830c5afd3664eaccf153308c7a34ad699e2c66118f87168e9c3860a0cfbc3878eb028c093022426ad9d61c6e11d2d58b9d61c6e11d1d3870c0cf051b3974b562e6d871b846c74e1c2830c3afcb562e6d4f14370947a546cea9e2876128f8b0e8e9c3860a0cfbc3878ea818a05281280808),(1,142639378,16,0x42850a926a5594361462c987356af68b15858143862e5cb963308c31a34b617060e5cb9a3308c6061a1c286ae7571585d1a31a5c5617c68e4e18d8a1e2d4ab5ce2c6b09c6060a1ab572c9d6c271814315ce1e1542cd470a983965c3171e1c28303b972fdca96163d1af87360c6591a2d6163d1af873a14c8b1a7a64a8c3e78ed5ab46cda48b8568d12c8d322c4d2ffc0b85e9f0f60d3d1a6429db38b2ae133654ffa1385e9f1625e8d7a64ed42c54e3030c0a302249002),(1,142704912,3,0x10274e8d2ab2c68a183e14a14a8d7870a23266918b0f2ad2c70c185e15224c8d7870c23268c38b59fe46617c7c6d226f8e1a2c30f56ad4ad3470c289e16244c957870c23168c39369fd4a617c7caca16f8e1a287a658ec369c7f33185f1f3261f1c7c68f460e5872224885220c0a6cd8b26aac68a183e14c18b0e7870a23266518b0f26cac70c185e15428d0e7870c23268c38b59fe26617a7c75126f4e192a30ed5ab46cb470c289e16448d167870c23168c39369fd2a617a7cb4916f4e192876554dc365c7f2b185e9f3461e9c7a64ec50e546a122844a10a80101),(9,758,24,0x40872e83324cc89b274995aa6d8b9e9d5247611cac79b2c4a7537449d1b3d28738386919316a062814229ca556ed4b5c3cf383866ae2a9584ab32e6c70aad2dd0a746cf522ce0e1a605118b26c09302280410),(9,2678,26,0x10285087429ce9d7ac3b327eda8fc36d48e17664fbc3ab069c1e3250e7479d0a36a248e16c59a952e503b3264494ea13a650a751e6e1e6a3f09deea370bf3a7d997461c9ba36e0c911a3ca3a247a50e5031c1c5028c0891221d3a74ee56d325b09638c0a271ee8f1b225e9ba36c08920f5b2b8ac2b871eb3962ce132ccdb3225e916461d9122630553ad5aa658ab864799638463a1475c19666db9f2a78bd22c8c393604581470718123080410),(9,524918,20,0x10285062a248e1512470dab4e248e1727558b36a060a39735511c276ffdc2384ff1aa384e9c34d8f362e58cb2512470d9be9221e1dd247087762dd0a3ee8f1b39736512c27affbc2584ff1b2584f1c326ae363cd0e166a75a972a488c3972e54e7478d5db5d6f0b9327578d5e7c71b4e5c7879d3275a64d8b12bb439a91c244eb832e891a566d79f3c347ae8f5287616c58b9eb577cb6ac27579f3cacdaf1a3e51a1c8c38b9d6ac48ec24873c3ce0d1c503140a3022448b169e1e39632c54c344a99ad672c59c265e1d2ed0abc3c729163430530308043024c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(9,2918,27,0x10e050a1418491c2e4cba3460911a74ebd7b8c5c993a7db1e6870b32b8e8c3a3cd0e1a6858a92233568da3548b52a768cd5a36a9d22d0a9ca33568d7e748b72a7d38f2e9061409129d360488d4a8dcb15beee7f0d9b846d2d9b4b0927c58719a94e7f0d9b846b13244abe2ce893e1c69e183d7ad5e77c5ade15834cb022dca96243af64dad859122dc5ade158347583269e187878e9ca8dcb372a7d38f2e329b024c089440108078f42bd7c56570b42858ad66d698182859f9e7668fa0084199266447b32e8c393),(9,525158,26,0x102b548952b62aa186cf1919878c9bc3c655611635d0a3646c197c7de1d2e55f0e18e0c1c3d5eb57ab671654c265f9b3af8e1f3c1e1b7ef25f0bb367c5cb973f25d4c3c64be1383acbf3aecc9f7478d8a4e3d18b0e5ecd9ad5f2c5bc28c5877e7cf352e75a1c3744c9560458182948b5489538c55c3c636e17a35e1e3b44c95604461c64598146060910a142831bb72ef689b84f9e726c6b93a66b5f975308e1b66459f746dd0a6a74f352ed0b1562e0cb42a7120c2250c50a162e5c512470b62c79c9b6a54e9963c248e132d0b342a7120c22525ce9d42a5ea98470db327cb5b5238560d7064e11485060f747a50e461c5ba36e85182480804),(9,590438,14,0x10224b87325ddbf699127861f1a6858f15b4e230bc30f0f1d36bcfa72e7178d0e3d747daa3b0b62c5cf5a9969e1e386159b5e347ca348c38b872ee4cb0b5b50dc2f4abd3e74c8d3d6992470f85b172c4a7d8d9b846be3e78e1b996af56e3786dadbc2753972cbcf9b5c78e2f1a3d51a50603aa1628a4b877171e9a7438fb56a7c77e5cf9b461d70f3d28d0b5871418583540a1822448872e64d6d82b0b93274e2d60d2b0b932746ba346e65fad6ac2612cf0a1d4e5d79f5c78e2f1a3c3c7bf3edad617370bd2af0e1d3234f5a6491c2616c50b12997b06e11af8e1e3e5d59b5469187563c59815225c3957269d5c78d071f1e7ddb9699127e6df1a6e58f15b4e2f0bf36fcf1d3e5ee2e3d34e8f461c598b9727c3974305617468d873f6d0c61546859d30b8f2e1e2961c485160d1880404),(9,4342,11,0x14e9c0a766db1b2d4e955028d18a1ad28e16a54a32b4d8f165029c1a3124699b0c6835285540a34a0c293224b88604091191368b1a1439491c2e8d1230d4a152341c987244c9da34a26e12324c8d404158f10ac52b126d193),(9,6262,18,0x40874e9d06d2470b1b0e248e17479a1638d4e953536bd7bad0e162acac52e2584e363c59d9a3e3e48d7275c893251b491c2e8d393260d91a1414491c2d8b352a508b29cb87363c5a8db62dca9f746c8b8326940a5024c271e5c3d08f42cdaa544b0b62c7940a7071c1a32a04b336507a30eccb98664498891229c3a6d944e1b155c54ac255c9d3865d1a369c7872f62ab32f44ab3366591a26284b028c08a010c0c10),(9,528502,18,0x40a142c31b166cb892385d1e562cdb52ed0b281424e353a54d32b16ad3892385c9d562cdb62ed0aa81228e363c5a5cb746c5554918550a172dc9b502948b1268c91292d9479cb87363c5ed50b765f9d3f4a48e1a554b0b93a55c1c3245b176c50f2b363cb59b2c6a491c352c8e16a5cb3a3ce0e352854e91746dc19348c38b502940930224488762cba366aad596e4da71e5ced12a658110ec0a2b16284a010c0c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(9,4582,19,0x4b972d4da79384f289c36944e1eed2709a5c7871f9a74cdbb8a270af1c7efdba1962ce1706289520cc91a6644baaeee2b09a5e38f995a7468f1426855ab654cb90a270e521384d0a5a3c689af9632612cecfbb3464eb03052b62b2b84b59c64270896061a162944c95665d00420cc933226d18b),(9,69862,27,0x4381254cab0c144e1302ab487461d0a3d48b3b3e68689955643930e449da255d9f14ecd19092eca8302ad59973568d1e75d9f34a0c281426acbb55f2c56c39632612858f283029c893b44abb3eecd19401043324cc8b32e4e459b492246124466ad1b3ea6cec23a96cdc234ecd5a3672e1cfcf1d3e627599f49a4611a75d183d2873b3e6a6da9f49c4611c79c983b246bb3eecd19563d00410ac52b128c98b),(9,6502,27,0x10e053a7528d5a9c38de16c78e1d6e7d91a325aa38dab85df0e3785d1e34771715c2f4e9938dcfb72c558184e3cbb0284a9d4a8e368e1d5b4709de1c6f0d834e4e9938dcf96a553871bc271a9d6e7cd3132dcb15606138f2ec0a302444850a1469d1a0c9d1a3065a162e54a12a14a9b1a0e4c196854b9629412444c2e8d3932618dd9b4a48e168593971e7248d7225c9d7260cb2b15dd9f32d0e3a3069a166a5ca942445010081e3d0af5f1595c2d0a162b56cb56050c157e75d9a7664fa0084199266447b32e8c393),(9,528742,10,0x43972d4b651386856c891f0e46938726c9c2fcf9d6044b94a45883a24e8f3a30686d0ab57190ac396326134c0920085ca512a41c917261c9d3224ddbbf3970e3c6955e777ef5ad958578d7225e9538e4c1d325971e1d7e856a45883a24e8c1d7478d1b552ed289c2264a912eccbf3a6d78d3538f2f1c7d3971e1e3cf5b6e7aa1c68ec93236cd9b2c5a9560408987e78ecd9fdd27611cfcf1d9236d9a327d589566cba30eac78b),(9,71782,18,0x43a74d8b69238645488f86a6d1c372a711c271f9d3e8020f943843a14e8f3a3068ac89b5ebdfa5b4b0ba3478b1565729712c270b3f3cecd1f40107c91a21c897261c9d3244db2bf7973a1438ddbbf4d7491c2d4a917460e99746cf1abf7ef3b71b4b0b93064e5c9cb873a1471d1834d8a372a74db63c5995363da48e132468b122eccbf3a6ea3e3958a3f3ae8d9e6e54d372c7d38f2e1e3d7b36ebb22c68ed13256cd9b33568d1261f9e3b56bd5b5e778e130f4e142cfcf1da256d9a327d991666c7a30eccb93),(9,594022,15,0x439166cb1b352d751c3bda8e13e5adb834f4f9ca94b08e1aa94709a2cbcfbd3835a976a50e953046d5549184d5a656aa52aa5869552c2e4e912ad8bb62879c1c2c49c1a3124699566d00410ac52b122e04b97736561bdbdc5612c7eb522ce891a9c79ddebdc38de1e2d6f0af1a74e165c78caf3ea8d0e36a0c0a976b64e1bbbda4e12a7ead12ae48999a75dddbbc38de1e2e6f0af1c78e155a74d2f3ea4c8d36a0c281424448932154b746cd185e3868a532a5c87260daf3e3ad289c37d71e5e7c70a9a74ccabeb4ece3cbcf8a5e3868940202272e8c587),(9,16777462,11,0x53a7029b1b2d4e956569b1e2d552461aa92f0d549f87baa9c27c78c9438d4d563d40c54685491a66db1b75248e16e58fb53ad4a1534a05293224b88604091191366cf9cfcf1fa4caa48ec3d549613c5961c2528d0e3a328b1a51370f34a384e952324c8d404158f10ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(9,16779382,23,0x10e855a95a4485d0270e2ba184c8a12f063f3e78e5bcb143099a469b9f2c76cd9532355c9c3aa84e17a70f8a5a3d68c1a744b9d716709db56b6c4ac27857796384d093369b1ea468b14b3671409c2d4a1d1344cb72c5599b402083324cc893814e9d1ab23a6cac2e8d0a7225f9f3a65ddfbd3aa6cec239d0a3875d1e357f6c55c27a45edb13309e7a7063d1ae449d32dcfb72c54db0284a9d2ad5244f6d7470c87224c8d787463e1c71d0a7e7cf1abbab68e13b356ddd293709c1835c897274cb73e5aebbad76468d93844ba1470f1a1ad4eb132dcfb72c54db028c091121428d0a746fd63cd4e9936dcfb62c50a92a5429b1bed8f393a64db73ed4a942cc66eb4a384ec91b3540c727548d1266fb2bee8f1a36d4eb73edcb35285491140404271e8c987),(9,16777702,27,0x10e855ab5eb3f3c7dd6d6c3be4b613f93ade17e7cf658ad87ccb1c279d9f32d0e523458e94c55430d679b570ef8ab84fe2f3785f9f3b962ae1f32c709d767cd1e6871a162944c95665d00420cc933224e6cd9f39f9e3f536761a9d6f0bc387afa8ec2fcf1fa74eaa52c3552be1c6aa70956051004205c93922ecf99946871d193a752d9b86979bc2f0e1dbe9370bf3a7e9d3aa9470d54af872aa9c259814401081722e893b3e68f0cbeaa708e92646ab1eac52b128c98b),(9,16779622,23,0x43a1532590c36f2c50c265b9f3d48d16b3654eab93875509c2f4e1f5a3d68c1a24edab5b62561147bbcb1c268cda6c7a91a2c52cdbcb14309a6e7da943b44cb72c5599b401083324cc893814e253a946ad49f4b6761a5b2b08a722591a1cd8f3d1a70e996e7cb54bedaa9617468f4f7729d0a3439e1e7a65e8d3a71b9f6e58a9b18c0a12894ea54bb764b912646eada385c993a71b9f2d76a56774b66e1a9b270897428d2c1c78e0d6a758996e7db962a6c63028c091121428d0a746fd63cd4e9936dcfb42c50a92a5429b1bad0e393a64db73ed0a942cc6a5fbee4e9b6c79b9f2dae08e12866fb2bee8f1a36d4eb73edcb35285491140402271e8c987),(9,17301862,27,0x43812e5aaace8f522ce891a9b2624caed0b1c2944ab92264eaf1ab862f3e393971e294cb6ca270d6c891f0e4513872389c39484e11838bb02251d1ea459d12342aeb8d9386eb42a50e2d18b4eaf3e3c6d5ab2e7e251385d9a6e58faac4d2b0e32158460ecb15f0bb3e6b2c4ac348d161a2938f2ec091472768957244c89212e5aaa142b64b1584b3a3c9061422e891a9b2683691585d1a24e48993abcfaf1ab860e4e5c78a5342851652e73a3cbc70f7428d342c5520c284b9449c2446d0a136ae2a9384aa72e3eaec91b85b164e3cbb2b8e8f1a6859a1c2a35c9d4830a127244c8940402078f3e7cd7e74f8e9f39f9e3f49c6e18152a554b785b9f2c56aa64c25161c20b020c94687493234bab1eac52b128c38b),(9,536871158,11,0x53a7029d0aad4a94b6cad363c58cce747a50e7064d2818a05281260b8860409119142850b0cad363c58cce747a50e7664d1424466ad1aa0618563d01010ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(9,536873078,16,0x122448526144e1b4c270da513878b49c268e2e3c3a68f32aa7c787de4561666d912265cfd3a7c944e17264d91a6e8db022491930e6ac58b94f1699c2ecdd22c4d8126044a2e3c68cac383968f1a30509a756a56b766d2a7c385093e79c1a7064e5ab796256132dcf8aa468b33365dad9c5527089666e8996e58b95605118726c09302261008),(9,536873318,23,0x10e854b56add47070c983d48d373e5aceb8b384cb03052cd4b6dcfb834718143144cb72c5599b401083324cc893814e253a946a70e3785b1e6469b9f3864b5477c36ae135c62ae132dcf9c6e58a9b6060630284a253a95356d1c3c6ade1b068cb73e70b54775bfe1bc278d373e718996e58a9b606063028c09112146850a7468327468c1936dcfb42c48a15a152feb9a384db63cdcf962554a50a15195f746dd1e3470c373edcb126a50a9140402271e8c987),(9,537395558,26,0x102b548952b62aa186df192f8518717ff19613646c197c7cb957c386383070f57ad5e648a198463e1cf8e1f3c1f5c97c32e5cbd72270eb96384c897478d8a4e3d18b0e5ecd9cb1270ab1625a1c3744c9560458182948b5489538c55c255811187191660518182442850a0c65eb4a3845b912e4d99ad2ebf9dd584fa30f2870b746dd0a3cd4bb42c558b832d0a9c48308943142858b92f6a92c22dd0a746db163c675491c2d0b342a7120c22525ce9d418d4c2386da91c2b069c2bdd54e13245589485060f747a50e461c5ba36e85182480804),(9,4790,27,0x10e74e4d4db176c49b142c18f40914d812604581430429328d5247616c783162528d20202072b1eac50ba15ab4855597061ce8d0a6060a1e94aa35aca82b0985c7830e1548d1640208332ecc933228c593),(9,6710,24,0x40874e9d36d2470b932e8d1b244675531d847270c9c7970f1e3a6a142d6550d84d363c508da666db1e6468916b56999b24b8f4a343830fa0cc933225d18726a0508a75ab564d6b2a86c26999b5c2970f1c78317ab962ae12b6ade58b387ccb1c2e0e1d32dcf9e666db952f48d16605118726c09302280410),(9,528950,15,0x10e048b55936550d84706a4598147064d3024c0898216ad32b51db176c18f16304a3c69d41b146c48f162e9b2a86c2d10361bddd43613ee0e186c51b1e245834a1c6901010acdab142eb5680cab4b746dd0a3c68430205094a972a75074610107448f1a362202aa4c891a214285062922561bfbcc8e13ee8d9a3371a9d6870ab63c508925061010102a30e2c9cba70c8c587),(9,70310,18,0x43a74d8ae9238624c889842360cd8a16336d959b8e248e138e8f1834dcb1f657d748bc2cae96174607ba147ae76e2584e76ca585d187c70f1f357db1e6e7cb196a75a942a5c8b295220464c182181d3a648ec23a75491d847363cd8bb62819004105a74874625081ce8f3b3e6958f5628d8b972eddbab35e8d3b44a993f7eb26ac90a045c3831f747991634ccb8f14ccda316cc893)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(9,594470,15,0x10ed5ab4ca3b62ed83162460f5fbf36f4ea4d89062cbc70d3a5e347a4d89172d5e75c6c25e93624583478d232a97c2e893e3861008085df165c1871eb376740eed730a4281033810f8f1c3134eaf1b6ccaf1c7cd2b36ac50bad5ab3296e8dba14689143d7efcdbd3a93a2428d2f1c34e9b952e93a246cd5badb2b09ba4e891a152e240ca66f0b62421f1c291821b7c6970a1c7aadd9d037b5cc2a0c0814d023e3c70a4d3abc6d72abc71f2c9cba70c8c587),(9,131766,24,0x102b56ac9a42e18b852e1e383173d4e1c8a72a73a3c6a35ae72ab0b8326971e0c38b8c562958f166e52a8d6b258ac2ccb9b5c7830e1548d23164cb3028c09109d3a726a0d8a3624d8b960c3cf4b872e852ace8f1a8d6b9caac2e0c9a5c7831628cc90f665c99ba4ca35aa923b0ab1e6db1e0c5894a348c98b1ca06281480808),(9,133686,23,0x43814285a9c99b160d2872818e0cb8386940a305045ab4aad475c3d7063c39814302ab48911a3ae1e3860a6060a26caa1b0c8acc0a185c3171e14383522c6900820ccdb3244e74e80aa753746dd123c688281030552ad4a45690b861e14698184020a1080ca52a1468448915971e18298184021814204a3161c9c7a70c8c987),(9,262838,24,0x40874e4539539d1e357af5ca9d5f0f3a5584a9d7064b1a99e5f0c62cb833a347ae3f3afcf1fa3a36ae1d2f5709f7879c1a7874ab83270717563c62b146c5cb976ecdbb93568d18e8f1f3ae0e1a557170c5c79c1c1ce0d191e2aab5e715709da264ab32e6d18b26c0a3022421cb974254e7478d5ebd72a754c3cef5612a75c192c6a6794c318b2e0ce8d1eb8fcebf3c7e8d8dab877b15c27de1e7069e1d2ae0c9c1cccb941ecc89b273a9cea76edb83269f9f2e788ab363ed5bbea2f0af1ef8e1f3d7afa8ec27e6ad1b536c617264ef57d584f9ea36548e122e0c9c563cdca343919316a06281480808),(9,264758,24,0x40874e9d1aae4e99acefac5bc265d1a3cdcb15aafceb72a7d386369c7970f55ac78f8aa361d3157096c554f0bf367f4c55c27030f3b44c95ab52dbdb97d68f191ff74fc2f870f6c18f0d34dcf96b77a3c80000000000004440c66943611a2833f1e39b967878fb834f061ca97a3e2f1f87fc66c2387b60c79c1a6e7cb383864ed9b77a462f1987cc6ac23863a1479c1c34dcb373e768992accd97461c9b028c0890873a74e4d42a5ce4f1b0bf3e758992b7de1d7c7ce333645b146c5cb1e0c3e3c7b542f5c7e74fd1b2a1b0b42c55c19385199136b8f061f6a86d52985b167870a1e666d9912f28d0e273a7270c3e9d3a9b470b9326c8d531d853864e3cbca34391930ea05281880808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(9,786998,15,0x10e048912acac5a34eb832e0e1ab565d68cc2b469d7065c1c34b8f2f3e3981160506182169d50a15348e1eea6b099a9a230bc18f8f9c2250f1a9d39350a9739446c2e4cbf3e74adf7875f1f3845b176c50b1e0ca0618b56adc7bbfdb5613abc6975c19c1c32a061e3128d2f3e3901010acdab142e04a552165cb8c2b09e5a746d69962b096acf0a3e2cf8f9e3832b4cb1584b3a3c60d0aad2170c5c28f462cbcf8e213a54e9742c50bb69e661000000004e320000c6000000009ce400018cb0d2ae4e9132f0e147e7cd9e34a0c0c9d42858b1735511c2d4abf3e75d1b326afd6d9585d1a3761444ac3bb25612abc6bf3665f1a7c58fbc3a708943ca0628302ab56af2eedb32984ed931185e187874e2f1a6ca945c3170a3d18b2f3e39010109c3272e8c587),(9,852518,12,0x1025c39712e5dbb768c69563000000000000018cd1622b070d3254f4d5a34edc7e79f9d5e34fce787960e5834e144e18da72e1c7c68f6959b946878e4d3e7476c5cf1fb553436134acd8f2d6971e946970f1c1918716a0c2814223c38f22e5dbb768c69570200000000000018cd1622b070d3254f4d5a34edc7e79f9d5e34fce787960e5834e18562959b2e2c7ca97593978c5878e553e74b746cf1fad32c5612c9cb8f355971e8c5970f1c2918b0e90a240c80404),(9,1049270,27,0x439d3a726a6d8bb6245830c3d22048a6c09302230818a4ca35aa923b0a81861b1e0c5894a34808081cac7ab142e84a9159d1e3148b1aad5932e1c18f2a8d92c5615c7830ea468b0a40208332ecc933228c593),(9,1051190,23,0x43813a72a9d4dd1b7449d183c6850cad4a9c87429d1836f8f9a3d224539922b0ba346d71e14c088c60609462c3884e9ca050ca4ca52a14689462c39010109c3271e1e85ab38b2861326ad2ab51d7065c3d70c3c38559bddeb9616e54fc8742ae0c7e7cf3838769167064d18666d00820cc933228c393),(9,1573430,15,0x10e440916accd5a34eb838e0c9a6049811304065ab4cad476c5db063c5940c304a750a11a7476c5cf162249418189b2a86c33aa686c2a0c0c6c789160d2871a404042b36ac50bad5a53296e8d9a404042a6480808746854b99b4b0ba346d70a5e7c71e252a74aa13a5ba367891a5061010182202a9962b0b22468850a13a648ac2e8d1e2249418404140c102a30e2c9cba70c8c587),(9,1049510,27,0x10e74e9c9a0536c5db1220592040c30f52a56a9c4b5e553613031f1c4011b062ef8f9e2c419408c983042d4ed6d52585b163cc0c176045004204a51a1cac52b1e2e8564d5a5ae14b87ae1878706956a5e532d857061ef8f9e1cab258ac332c5615c1970f7c7cf0e1548d1640108332ecc933228c593),(9,1114790,27,0x10e74e9c9a0536c49b175060416481031e1922048bb7ccc617664ff96cd84eac1ab0e188c59206083224d996aa48ec24a93224f8b1ea6ca9b62e5893922f4abb3e64e1dbea3708d0d6ad32bfe549613ad8bbe3e5891e506161c188024a342072b1eac50bad593489955a957874e184831008092d70f5c2970c1c18f4a956a5c45c190045c307be3e7870855023260c1075a899143615c3831e5061004503040aa468b3324cc8b32e8c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(9,1051430,19,0x478f5d7d7bed6fb33644f5e9942872c1f8589930450106c4821e7a7168c3a54696ad7a859ed81b0d17a54e1db664c3322c8833366895a542bbc96c2ecd9ab4a853336c8d122c9abb5a5daa36134cc92020c4c912a90604b4a853624f8d167e75f9b3c7ed5a666c94a34b852e18b8f0e1e1a85ab5695445c317061c28f188c9a55fef21b09f5c3d70c5c7850e0d48b1a401199b20cc933225d187),(9,1573670,15,0x10ed5ab4ca0476c5db0608598102460f468d3a3cea1e655613031f1c6c48bbe3e78b202012026a4c8916213abf750d84fd538d84bdfa1e6556130f8e1d6c49b177c7cb1e4831010081a50e34ac52b362eb56651a22e1839004212dd0a746dd183448f44812a93224695526448d0abf6ccb615e34daf3eb8f0e203254e9794cb617448dbe3e78d2a9962b0ccb1585d12746df1f3c6852021187042c9cba70c8c587),(9,1116710,23,0x10e74e9caa0537449d1b746021a502051e190225ab5699362c48f1b506161c946940a182244c709866284c331c2617478d0a3176eb72a7ec48bd7db3613eb8f0a35e5b361307560d58706462c804041c9c7a70c1ed5ab4aa0475c3d70608b860e50205183d1a3568f2170a402170c1ef8f9e1c12cd981232286c37fbd72c2dca9f5c3c73a3c2920c09954361502940c4011c1c1060ef796384c86a458d3324cc8b3368c393),(9,1638950,15,0x10ed5ab4ca3b62ed83162460f48811e45fbbe776e18d49b122cb070d327a6ad1a7672f1cfcf1f9cb073c3c70c17481820c8c9a94eaa41b08c6c789160c8024a1c20d2b36ac50bad5994b746dd0a7460d123d1204b956971e1d4a75532d8473a3c48d1b5029418103252a9962b0ccb1585d1e24685461c804042c9cba70c8c587),(9,536871606,23,0x438142850aad4a942446753a7399362ce8d1e244559b1f499466c18b12946872818a051811229d360488ab362a9b024c0898402080b972e85ab769f9e3e62cb9336eb3028e8f1f7064c522c6900820cc933223c533368c593),(9,536873526,23,0x10e859ad52d564cb871e14e0d1c0d6db9fa468b56c551b0866e58ab02861cdac592b08a7068c19666d00820cc933224e74e80aa753746dd123c688281030552a759814224203294a851a11224565c7860a60610086051811204a3161c9c7a70c8c987),(9,537395766,24,0x409d3a7268741b126c5159b16593870c787c3972eb56adfcc9612478a272ebcf9b8c593861e1e3cf8f49912a0d8a36245831f2eb46dab4ca3ae0cd8b96247959b5e7c7ca348c38b1ca06281422b56ac9a1c85c3170a5c3c58e4e1c3173d2a55a911d706461d70f18f8e1e1c2d5438c983071d1ed476c18f2b365d187563c58aa468b3024c08b02880410),(9,537461286,12,0x102d5ab4ca23628d83362e5891b3d2e1cd8d3a2526c48a2c38793972c9c32c1c3438f8c9a94ea9a1b0ab363db1e245834a1c8c38b34a0c281422b56acca43a30e853a36689173d1e1cd953a4527448c2c387959b34ac52c1c3458f94aa94e9962b0a72e3dd1e24685461c8c5872c90a240c80404),(9,1073742518,24,0x40a75b2996c25ab26972d70f14ccd8e2f2954beb22b09b5c3d70c1c2a91a2c19814462c9b024c0890872e5d06649991363c9ceaa63b08e9c9a9d36c5c92b36587d265429f552584db62e45b142c4a51a1c1919316a06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(9,1073744438,16,0x12242aa74e9c3ad32c5612cc0a270c9c7872e6c8c64c1a916461c9d3746d811644c91a8f4e9b0224a953acc0a11354e648ac2e8d1b6051811245e316464c3ae0cb878e14329d5ad8acae12c56ad4b7323c80000000000004440c62830e7a35f8f7830fb83472db73f48d16a96b2c4ac229b9f2ce0e383464ed9b75b2c46c219c1c34dcf9da265b962accd97605118726c09302261008),(9,1074266678,24,0x40970e5cead5a648ec248a462c39386369cb871f3a726b5412446c29223615521b0b93a64ab62e45b142532a346c343ca86c252a446c244eaf3e35c1c7064d2b365830f8ebaa386c341b146c48b062f6995bbb6d49613abc6b83864b12566d79f1f28d0e461c5a818a0508ab561b79f32eb619f92e6e1c972f0ff92f84dae14306861dfe4be11f48d168f6936450d84b4c0e76000000000000c61c6c0000000000018cb383272f60dc2f4e3d323570c1c2b25c6c348b38386833f36fc79f172e5d6ca65b0964e18d8a462d38f0e5ced6ad0d348c4b1b0e2c0d874c46c270de350d84d0cc571b0bea8d871606c2f4e1d3eacdaa342b19c6c23c70b4e1cb86d32c7096a264ab024c08b02880410),(9,1074332198,15,0x10e440911eedd94b07383470cc6babcfac383aeb73f50e162b34eddbb1a551a570200000000000018c911345960e325569d5e7d61c1a5d2063090a04191a25a506251a183ad44b4c9b16245140c309aa686c312ea86c231b14245a50e341900410acdab142e240892eedd94b07583470cc6babcfac383aed73ed0e162b34eddbb1a551a563000000000000018c911345960e325569d5e7d61c1a6d40a5060a08192a4564852316183ab48acc9d1a246120c28aa658ac322e98ac231d18246a30e2c29008089cba70c8c587),(9,5302,11,0x14e9c0a766db1b2d4e95346285289185a9528ca9491c36db9f2ae0e362859c1a3124699b0c68352854d2830a4c892e218102446048a6c0930226084da2c6850e52470ba3448c3528548d07261c9132768d289b848c9323501010ac7ab126d193),(9,7222,23,0x438149950a0a248e16a54a119cb873a3c60d129d41b146c48f461cdcf96114eb302846b53e9b4b0ba34fcf9b3cc0a3022c0c129d4e9c86d1270b93224db72ac0a303045b123d187373e59008209c3271e1e859b5962d613466b564d7ea7988d84abc3876a3e38dcabe347d70f1c783302862d5bb557ccb1c2e0e1d6050f193148d372adcf96666d00820cc933228c393),(9,529462,15,0x43b366cb181423dc88d86fae3cbcf8e0cd4b926a50415604089d3102455ab52d7996384f3834c09167070e97a2558146044c10a1429648c34a44618ed83362ed8f162248a5ebcbc71fa1d529612577cee9c27ee1d2879c1a7070c491a8080832acdab122eb56acca050969224e1bfdda9613e6669db2b4ea932344ba364443a30698102450f40a14285fbcc66711c2e4e996854e1bde6470d72a7db1e245088891566ad1a777d26c256c343948d3024504a0104204b92eef3838e8f1a5e7c6d0a1d4c9612451c917071c9d7068c9b502446532d858124021814206230e2c9c3272e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(9,70822,21,0x43a74e9b25d2470d9b2fa48e17478c2b1e24fdfbecae96174615891e7ae76e2584e5c7461f1c3c7cc9abed8f373e5893528d4e912f669d9a7d3696174689186a51f9f2e766ad1b4ebdf6d2470ba3478b32dd2470967669e8d3e49a946a5ce919ab46d3918d246110e4c177245e8d3aecd3b3e6558f5624d8b972eddbdf1570e4fb586b6f93587cdf2c261f1c2879992233568d3a6ab966e5cfd16244c8f135ab56c641b0a40818f14df2c7096664a8996645997368c593),(9,594982,7,0x12e5cf773db38dc375f1c3cbafa72e1ac54c9b530944011d127c5843e38e8c1e3a38d0d5376ee2a93877449c245b972a714181155891ddf370ee68f877b8dc3bde6e11c18f572c5672e1c9c33f3cdcb3122dca971aa67da713847283022ad668902069cb876f229852040c58a3122f4e3d2a35f9e7e5ce9fab56ecf818ae6e168582291034e4e5c39f9e6e58f944e18bd12ae48b930e4e993626b56acca5dbbf3568d3a6635c91387bb92c26500808bc73e387dd1812e8d9a2450f5fbf7af5291c3646110d9e4e15a344c8b021c8932e8c12386a25b31d8578d291820e3a6edd2b77e5cd5a3449d3248d3bb9b3f0dcd9b846dd5b7844ff73784e99a4e891a3712de533785b1236f8d3e38523041c7aaddbb5606ee2385c181044cb408f8f1c292df9b9a25f9e3abc6d72abc71f2c9cba70c3d18b),(9,1049782,19,0x12e5c053231b49c232eb838e4e98a2558913322cdb98bc71f7071c1a32b4eb024c08985a30690a14199222a0c2020a06081e2685592a644fafce44e12c3b9609c2f4e3b347d68f30b460d1321c987224c9d938aa4e11344c95665d00820cc933226d18b),(9,1051702,30,0x43a74e9c06d2470f54a585c893368c3a342181036488878f1d340cae1b090a142e3c6c37523611accd915024c20202270c6c48b2e1c187a30e4e1dba76efd3aad4a913ae8c1a2465dd2a721c894021818224366d2c2d8b5a3048cd3a1224296d1270d8000000005c003200c6b071c6e58aad3a35c9912310082045d127460d1ba74f5491c2c08372a4493f36fceb72c7d3864e3c3d0b366ca99f6e3e448d8433e2c6873f3eb47ad1834e89312245ac5a4309a1232648bbde26e17e3cfb93a246ddf3bc709fb87463834e0e18a254ca0104199b6649991461c997),(9,1573942,15,0x438122459b58dc6615c38f3024e0e3834658111860859a142d328ed83362e58f774b387ba5ac3dd2461eeda708cef8a709c3c76d9f34488c91a66cd9631ebdfb911b0ae1c78b4c7a7178e5e34f866a5ca9d233665e8fff94e12eb831e706979f1ce0e1d9234ca8186101010acdab122e04890a6fdb59384dda6138578e3f34e995a34609ad94cb612cc09302260850a0cab4bb761f1c3f7ee3e387dc9d5234ca81825d1b3c6a6491c2c77991c254d4bbf3369617468f6f32d85f9e3ee4e9b98f2670fc2f8f9e38e4ea91aa0609331871624465c99cedd1a3cbc72f3e366d2d9b8579f1ae4eb838e0d1936a06281261010109c3272e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(9,1050022,29,0x43a74e9d56a54b92222e5cb53431b49c241c989a31c9132b46891e8c59387469d1a76581824802152e418c0a762fba3cecf9ae704709824d4b842b4eab52a5d81240108119b3e9d3a14ae961a663b0b60cd8f16401083b3448bb92239c9819246bb3e65589563c5d0ad5934faf8aa3612a35f9f5c3d70c1c78364dad865e4d938449ec9b3f0e4da186264dad87ac9bc27832d18616891a3f7c96c2fcf1fcb1430b930ecf99a468b2008419976649991462c99b),(9,1115302,17,0x10e9d3b76d8d9b2fa48e17478c372cac7896a74a9a3f6efecba585b163d55a953a6a4488137544cc3aa48e17069e1e38bc70fd694708d481820c31ad28e11136ec07dc470ae92385b163c9032c1c10e39303158f523548812c9a652c322f3e9178578f1c31c1c31dd296111db4961726148813dec9613c69b962b55a953a7cc922ec66adb289a061611370ac381140830306d3af7db491c2e8d1e2d266d87a71d9a50606087a34f926a5ce959b21c9892206b93aecf99563d589362e5cbb76eb595331f1c5a306a81061f0e7e74f522c68fdfb5de4d6134e4c1f727589532cc9332e3c4a316ccd93),(9,1051942,22,0x43a74e0536332a8e199b470ef32384f9d2b4cc261a661f0d331f869996c2fcf1f1e3248d7225c9d7260c9b8c3930608c0811250224ea73eedda7c6ade136f8d303064e0daa748b6247afeb31d84ed3baf8e553a45b123c38610a3acc8e122808046e5538f6e7d3862e1e3c7816b2593c2b1e361bd936b617064e2e183aab52afcebb327cdb022632b86c2b871ea469912214285fb983f0e571f84d1eb5934b6134e1f1c7c68f1faf6bbb98c2f8e1eb669c9d3ec4a99666cc11bd42f3ee31868bd2a77b7dcc2f4e99386199b3ec8d3322d8f12483130e404020f0d42d5bcb1430c68f1170c1e38c196c18f523480210664599b6e7d9922e8c393),(9,1574182,30,0x10e3c781429509f3df0e3ec7644dc2d4e9592a44991a45d1b346120c089a7cc7c70fecb8d876bc6c27c6ae183900421589362c5c30b972d4bbb162cb648f85b246c21981222f8b3e1c8021c21d364e130fcebf2e7e864d93872247c39123617c3833f2efce9fa45900420e8c3a24686d0ab3eef18b786c1a3835f9f2e802512a41c917261c9d3224da3161e1d9b36ecb1af1f2b91c219f0e2cd4b956041d122268c1d8f1a350a149e261ba93f08c72748986c490102c10bdd49f843479b13fa44c210eae185d7061d24699566d589176efdb97431b49c24268c5a35c91726049a3a65dc48119b3ccc3752de15a2569d1a5970e20328507244c74da58494cd898570c1c808043342b522c41d127460d1b4e5d386462c3d9b30d4af1a1d58b12623c3eeea70ab122c34b9959944401083e3449f163975a4e1182578d4e1918b0f1d7065e1c7197e6df977e74f8f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(9,1117222,27,0x10e04890a69f2893848ce3891308e4e3d3862e35c9912629d3af5993a3478fb1995470ccda3877991c27ce9590e44b9306630e2c488ce9f76ebe918bcae172444ba3069b962a6642d1370c1d587069ebd77ff26c274f2c3918b2c1a3a75f31d8473f3cdcb1f4e3cba40c30244a74ebdf6c78b4ed921b0b62c7a6de92385c993b3c6a62c38f92229c7a72e1acd9634ddb692386fdada38568d1e59d1e34da48e144c1f0c88998432270f86f911c21873a3c69e9c7e3de8d3e49a972a748d39b4ebdda5c5b0dd49f8560e3c70b46a564b0bb34fcf165e38f924e187b93a466cfa74a4761a663b096ffca709e24e48ac3839f9f3a9c7a70c5e48d32a04a83031004101e3c7af5f2c55c25691a2d55a957e75d993ecc933223c3332e8c393),(9,1639462,8,0x47871e6cf9b3ecd321784ca830b8f3f367d61c3a3862da4d1b0e549b85b126c78b1da641b0ac1c324991b367cc99ab87615061e9538acdbf3c38f9d523540c5264497161a5cb897264cb962be2dab8726d1c245d122af8f9a4c58f0d1c76fcf71b3b0bb7c68f0e3af26387138473122f4abd1a75c6c6c2f873e34f8b3f3a78f9c9ae4ea91a653970ca0c281824da3161e1d9b312cb19931e8d397d71e5e7c7352e548865030c1d891a35f8f6ada5ac26961c2e7579f2cb8f0e506064c9936fd33af85e952ebcf9d38b8f0ea641b0ae1ca0c0c0d24699566d58917125c6acb8f0e936569d1b76ef1bab84e15c6d3f0e36cd847512ae489dbf76ea55c25561c3cb072d3a371656c3bac8e122bc72f1aecd572afcf3f3a7cc9636a04a830313864e5d18b0e3d004),(9,536872118,24,0x40872e83324cc89b274e9d3b76ee316a54a1f7479c1c34cae3628e0e363c59c1a325c9119ab46ab1e6d19316a062812229d6975a5dbb6e0d197e7c79e12ccd97b72ed5bcb14f0b72e7dc1c3c24cd56a559973748d16605118b26c09302280410),(9,536874038,23,0x438149950a0a248e16a54a119d3247611ce8f18344a7506c51b123d18716114eb302846b48a763a6d2c2fcf9c7468d8c3cc0a3022c0c129d3a9d3ff59b09b6e55814606088c6e7db123d1871640208270c9c787a166d62d3384d19ad59348526923611b528957071c1a322570f5c3071e0cc0a18b56adc7ff2c708f6c19b95707181432dcf9e3148d16666d00820cc933228c393),(9,537396278,8,0x50a1418a8923863eb323843b60c5aa9732ca3a4307863a6aebcf8e562478b0d5a5cb512470db7c7ce4ce2d4b09c5234ccca2585f1c1ca060f12e8d9e972f9491c2e4c9b129c786462c39ab162e47bd5cfc61c1db0650246363c68cb43859a972a509119b0e4cba133a6d2c2bcfda3c39c1c24e0d39226cc87b2c665b9d692446c2483464c19f167e5de143c7dc1a396ee5f6a5ca47a0e8935285d7063ce0e1a5e7c7152332f47a5e5f0ff4cd84b175c18f2f3e39c1c7068cab368c38b1eb61cb9dd366e17468f1b5e7d3974e1978e0f66944dc24559b926578e461c58f1aa06281261010),(9,536874278,20,0x40871e83324cc8972749956a6e8d9e9d3247611c9c797344a7536c49b173d18716464c3a41890304a719357c551b095b38b236132ccd971c1ad476c19b173d48d16606118726c09302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(9,537396518,17,0x102850635194ba524708b7224b3936e0d1c32c248e1612470dcbcb2a8e16e5cfccc23847240c30b56712470a418196551c30e3b888986d44fc2b068cd264708e562478b6e7cbe9323843e8aa385b174c1c31638e8f3a366a5b28f1e948fc34cc9611cd8f373e3cbd2aa585b170c5aa5c8f1fbb69c23db9f2e9030c7478b38386918792345b936e44992a60947635b5491c24b5991c258ca3161ea978f5ab32b12e5cc0000000044040000c6bcf8d992270af1abcf8e1e2518b746ccba3068f120ed4bb42cd0e1548312062812244a952c5234c4c952d52b26acb8f0e4e1cb95b56a3cf462c3ce1e6df1f6c5d70e3d48d1638c0c0c0cc0a2008c0910),(9,537461798,12,0x1021cb892e4c6b4f330ef69984fdad9f878dedc27ec1a7878e16ad6ccde1e2d9b09a2cb8f2f3eb0e0e331af7fe5d84f165e7d61c583869b4e5ca270c3c3c79f727c79141b0b62c5cf945c7961c1c1acdb4b384cab363ecc7a4d1b0ac1c1958f3724c8d461c5a830a0488871e3c8931ad3ccc3dda6613fa5a7e1ef4b709f7069e1e385ab5b33187bb66c268b2e3cbcfac3838cc6bdff97613c5979f587160e1aacd982eac48f17265c8932ef7fe5d84f2f3e6cc98587160e1e367db3138474d1f3a7cbadbcc3e12cfcb9b3e7961c583968f1a2518b0e90a240c80404),(9,37046,8,0x50a10e8329d4f6a92c25dd1b3c9834a1ca851aa76aa448c2ecc9a6c7958a5624db62e58a0b664c91197458dba912f09aa4c95491c3ca48e13b9a48e12f8248e12858950a6d4b947448d1b2a46932a522f0dd767dc9d37246b83858938346519316a05281261010),(9,38966,24,0x1021d3a74db491c2e8d39326c911a4ca8d4923848b8326894ea0d8a36247a30e2c9c3170f1d352a921b0929468750a16b2a9ac2ccdb83269b1e2846d3336d8f323448b06a0cc933225d18726a052812229d6ad5935aaa71b09a666d70a1c78317ab962ae12b6add5ff2c709d32dcf9e666db952f48d16605118726c09302280410),(9,561206,24,0x1025d9b49225e12446832a1463b60cd8b956c78a1624c6eddb4c9c491c2d0a1625419127c59f977850f1f38b46d0e52470926a5da943a5489b9c9af5458d85d9b3e58359f2a2f09d746cf4a1ce0e1abb77ba4bc2ecd9f2b6d25e1726cec91ae0e38346518716a052812221d6ac9c31794aa3260c3855234583d6ad59348b554e36134acd895c2871e0c5ed48b4acd893d66d658b387ccb1c2768957070f19566d5891548d16461c5b024c08b02880410),(9,39206,20,0x1021c7a0cc933225c9d2655a9ba367a8d0a6e8d982baa48e16a548d0d52470b52a45d183c5cd12a2c66447c3acc8e12f1873438648b42a591930e90304a719357c641b0959e41b0971c1ad476c19b173d48d16606118726c09302280210),(9,561446,18,0x10285065512444c2c6b3892385a9d2e543383271d1e34c58491c32ea444c37ea7d1c27db170d2870b7429d1b7478d15974a4261a584b0d2e2584e363c1ae3a3ce0e1a461d68d16e44b936e4e992c44c32ad197247078550b143a86a923848cb7429d1b3179b9f6870aa3161cbcb8c8c3ca1c2dd0a746dd183c6a3cc90f86f6f30f84f9a8c383b62ed0ab438d8f164818a048952cd4b3666bd1a25e9f3670ed13256e3cab8b8ae12ad8b9d38d8f323459811606032008c0a10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(9,626726,26,0x1023448d5aa50ec2a853e38787140e9b2a86c2a850ead5a5cbba41b0e55498471b50604ce543851e462ca272e1c308ad5ab466f7725cdc235a9d2af8fbe383a56531d84748cae2b0e53138665d4c345a912a65f1f7c7073a3625d18148c5873c5ca56875a448ba71b0e554f84718566c4ce543851e169c39748503201012916810e5cb9d7ab4890d84a1fb8f26f0e3785e9f1a76c1938d8a164e5c32ea923b0a62c1873a3c6d418121e326a95fea86c27ce5440d86a2c6c2e8db83860ad4d0d8559b50604b62ed8a363c5834a1c8c38b872dd1b50243a830a858a110e4489d7ab4e90d84b9cbefe6f6fb185e9c1a76d993ed8b96485032ea923b0a62c1873a3c6159b1321d18562559b142e44a5d21d183c9830e1322f2450986f2450f852289c3c2456132d0a973e50e4c509866287c2d8bb43850b4c91d863161d7245614c5930e0ce8f3a3625d18148c5874020212),(9,1052854,27,0x10e8489322ab93b44a98322a548ace8f18a458d56ac9970e0c79546c962b0ae3c18752345850940208332ecc933224e44e9c9a9b62ed89160c7a9328d5247616c783162528d0e404042b1eac52b128c98b),(9,1054774,23,0x10e74e5542c4f9afce9f923540932454184040453746dd127460d0a3d4a956a721d0a4021d1836f8f9e34419409923b0aa1420d48a722648ac2e8d0a36c08894021818204a3161c9c3271e1e859b3654c7b54144e115912361a458d065a3c69d1262d6281586d2af312b0b83838f1815de58e13544a99402083336cc933228c393),(9,1053094,27,0x10e856ac9a5ae14b878e3c1a55a9794cb615c187be3e7872ac962b0ccb15857065c3df1f3c38552345900420ccbb324cc8939d39352d921b09240402536c5db122c18f52a56a9d531d85b062ef8f9e2c4194048e130a60c10b53b5b549616c590043cc0c176044812946872b14ac4ab1e8c98b),(9,1055014,10,0x43a74e9b2553245614c187167468db020488aa9d4dd1b7448f1abf7db38ac35a658ec259d123474dd2d922b092a6e8dba246a9ccd9584db624f8d163d766dd70e270be3c70499d6f3b0bf3c75b959e35b963e3938f4e18b878f1d55c79587bb8ac2ecd9f9c78d2e1c3c350b5695475c3d7061c78c46ca41b086a458d2008ccd9066499912e8c393),(9,1577254,10,0x10e5cb52d944e1a15ab272e1a91620e893a3ce8c1a1b42acf9f89c6e16cd2b0ba347868e5589c5617e7873b347d0044e18bd12a41c917261c9d3224daaacdafeeb1584fba36e8c322048b4bad72c5612ce89097461d1b3c6ab5fbf6ccb615e34ec6086cb2e3cbcf8e4e5d3861e1e3c79f7d71e1d3d6eb49b85e957e78ec93236d5a64c08362c48c2e3ca8d0e3eac4ab365c3230eac78b),(9,8392886,30,0x10244886aa5d89f89a56172746bb3ec48996648dae1e3a5e57158570e1f48b3a36c891a26ac58a134eb2696b87ae143834a55197061c2a91a2c8c5b0284d8126044c10a14283287b5496116e851a6c58a3326488cba4ca84e992470d332584cab363e30e6c188b62858953746dd12348c98b50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(9,8394806,30,0x40a14284365b549617428d362c1d993284888891215538c983522c8c393746dd12351e6287c34dd1b7448d462c8c9875c1970f1c284a01042052a14a3d0b4ccd911e8c3b60c58a13650e6487c3426491c34cc9613245b141f187076c18b508db549611d583362cccd946645187264a850b2e8ddc3a508ba252873832e0e1a5029409114e44ab4a6ab52bcb64e13b55a957e74f8d7264d8e12aa3ae0cb878e156724c9c225c19746cd230e4d81460498114020818),(9,8917046,18,0x40a142c586366cb892385d1e562cdb42ca05096a74a9c34cac5ab4e248e16855c9d562cda81228e363c5a5cb746c5554918550a172dc9b502948b1268c91292d9479d5247611cd8f06b542dd97e74fddee94b09f9235c9d7070c916c19b143cacd8f2d66cd489786f7752384f8f9439d1e7070e91746dc19348c38b502940930224488762cba366aacb9ab468f726ced12a658110ec0a2b16284a010c0c10),(9,8395046,22,0x40890ea55716430e480d85f0e3d92c9e1b592c561146de1e7064c1d39962ae12b6999b60618952348d32244e9d3b4a855cc9c5b09cb9fe4de13af8fbe3878d54b4a85583471895326d818233950a6469b1e60449271e98723261c353b51ad475c3c50e6c18f5234d0e30308c3936045a156048a10a1421d0991130cc389866584c2c242617468f6930984e0f2a6230e4c183b326449438f42851bd7bb998c27c7363cc8d333664c12a1ab08e1bb25c891a66a9d30cc9111e4e8eb323848a3261da1c68552062880804),(9,8917286,18,0x40a1418b0923865cea91130d53a3851870c3e50e16e853a3ce8d9a2b2e6b2b54a42616c18f16eeaa709a56291871f2468b7225c9b7274c9130caf469d3af4b48a270af1a24fba36e8c0a462c7873942c5c512470b52a74cea92385a153846a48ec2e85181d2f6a92c22dd0a746dd183c6ac5e9984b08e317285522765ce94385ba14e8d9834d0ab438d8f164818a048952a35b365b549c2ac5897a7cd9da264a9cb8f2d5a54e141e14c1c72b1628d9d38d8f323459811606032008c0a10),(9,8460326,10,0x40555af56656af3e91585e1d3e6199b2648e1498e2b0c39962b0da9982b0e331584cb3226199b244c7c60e5af5eacc9f48ac2ccd93247d70f4c1ce242898b068f3143e10eb87ae0c78748b0a6cbcace89240cd0b147478ddf9ce144e1485035162472709c3ae44e12948b33224c73a246edcf461c9ba36f0a3e1c79e957a7d68f3a34e53a772ff0fb984f9c7479c9d2446fdfb8f2b0ae1c3cf5f9ab468fcb14f0ba247a8957244ea30f6cf93a6e893922ec99b32269d6ac90a06a4589ba24e8dba3c60d04b366cb1890ec3b7a7ce5ce1c4709c747950e349c7870cd4a15664c89b3b36e52e1584e5d49584f5ce297309c5c7870fb56adb2a522b0be1c59f8f7a70fe34b3859912648f53650e252915869992c23b8a52c271b1e294a45614c39b1e0c1cb12b5fe34e13ccc93b3e4dc913676e4de2ea708f3d738a54c37bbe29c2ecd9f2c529f1953849ba24e8d9e3b60e2a1c6a48d32a04a008a0c08),(9,16781494,27,0x10e856ad5934b5c3d70a1c18a1e94aa34bca82b0895c3d71e0c38552345900820ccbb324cc893913a726a0d8a36245831ea55244612528d0e404042b1eac52b128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(9,16783414,23,0x43a1654d98f6d7246c348b1a4d7923611cdcb1fc50270b528dcf950cb479d1a26d2ab51d70f5c18f0e15de58e13544a99666d00820cc933224e74e554dd1b7448d4f9afce9fa34a26e12324c8d40414091078552a759814228041080ca648ec2a851a114eb7532585d1a3c6d8146045008204a3161c9c7a70c8c987),(9,17305654,15,0x10eb56acca04b746dd0a10698102450f4a953a5cba143cca6c2f8e142225d1236f8f9e348080880aa932246884b99b2b0ef31584fdd31584f6532d85d127478d1b5025010102a30e2c9c3272e1e459b2c68474481b0d4891847066a5c9352854e91b54a4461255524613524699404042b36ac52b128c38b),(9,16781734,27,0x43a15ab564d2d70a5c3c71e0c52255c55430950d56d799158455c3cd0e1d6854a52345900420ccbb324cc8939d39350a94193a3448a914851010094db176c49b142c18f52a56a9c46c190046c50bbe3e78b1065023260c10b53895243616c5831760450046050812946872b14ac4ab1e8c98b),(9,16847014,29,0x43972e5cd5a347a810284d7ab7ad5ebf94cb615c19a041e3851cb8f0e1ea468a16ad5ae3c3850f6f96384b5132565d6e77cb0967e79d9a12fc7bb327d9926645997364e9d3634d7491c3126444c211b066c78b12aa51c8932d4a912f227d4d918651a1d49a4611b3eaa48c23a48d333aa388c239f9e7669f977664fa008ac7885629589368c98b),(9,16783654,23,0x10e74e554dd1b7448d0a3d12053604981120529329923b0cc91d85d1e14689462c808041c9c7a70c1e8468969b1ea468a164d531406c256cd99091b0893b8c8361325075a6c7a91a6c50b06401083336cc933228c393),(9,17305894,15,0x43ad5ab32812dd0a746c21a604091e2902255f325b0dc3cd0e1d6855811a469812284284cb09865cc909866584c2e8f1a3731426114488ddbabc69f9de4c5611570f1d6871a1529187202010b272e9c307b3658c0a11d2446c37f7b51c2bc69f6c78b54923853161c19a972411a942b12d6553584d30241900460508113b6ad32a594b0b022423b62ed8336285891eeeaa709a9234cab14ac4ab368c38b),(9,16848934,23,0x10ecd953023d4b792e4e134f4f9c9e987373e5ade589384d373edcb15485032d1e106dacaa6b09a502900410744dab4aa0475c3d706083b1a59c2a04883c2bbcb1c26a89532ccdb324cc893811234e6c78b2ea4c89362c7a51a9b4d9362c4aa916a54edf49b846aa34a048a1c5044e553a9ba36e891e342a9d6d66470b52a508b29923b0cc91d85d1e14689462c39008089c7a70c8c987),(9,17371174,26,0x10e5cb975ab564e5c314a459d127478d8a121e3c7bf3d7180c37dbf952f85f1c4850a9d092840e3d3aa68ec2393489fd9a3611afce89402023e1c7ad993f3e42b132840e767cdc09f27b346c235589b664faa1c11508566c5526c48b170c8c38b875ab5696e8dba1448f14a57efcb9ab46897428e9b9d2f7b5fc334ed72abc689746c52f1c7e5ba36e853e1cf8f9e24593974e183c88d5103610d287200821589566d58a461c58f),(9,134222006,16,0x48910ec59b0a724c9c392e4e12ef4fbd2ab478d38769166448d55c594f0e2c95872c59c26b2c59c258bb02452c5ac502b0bc2878e658a1872c53c3ae58e12e529163555997605191a24768953362b332ec0a522c698126264893562c509a75ab564d2d70f5c287063c5e52a8d2f2a0ac22570f5c7830e1548d16605118b26c09302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(9,134223926,24,0x1021c78e9a850b553436134d8f14237a83628cc89f6c7991a245ad50a921b0b62c5199124b8f4a343830fa0cc933225c9d3a6c592a923879491c2770491c250b4e9c9c30f9439d1e3455952923866ddde94b09f1e5648d7071c9d2ce0d19244675531d847270c9c797464c3a814a0488a75ab564d22a557874e6248d868992b954361342570a5c3c71e0c5eae2aa784ad5bd6b4c8ac229c1939ff99617870f373e75b952f48d16605118726c09302280410),(9,134746166,6,0x43811d352644a51a54287506c49b142c5d350a0d8914b57af504911b0915e35c193ed8b9c6c5095ebb6d43613abc69f7071c193541b126c50f182d6af5abf6d49613ad8b922cbcf98946971e5e3472b14ac48f111d348915aa557874e62c0d874c46c2728992b95436134c089e6049814126245eacc0a30247d51a30ac4ae3c2875ab5914361ab27260dc3a646e138372c57c2a86c0000000000018de8d3ee0e193ba658e12a398115624518a469b1e6c49b142c5e42b14ac48f402080b972e04f9ea9fbe51385e993b7143617c58f50f9585d1e306869fbf5ab302450fae3c98b0e4e5c82810284a71e8c587),(9,134222246,16,0x111354a95ab3c7171b0bd3ef4c9d60619932ec0892974aa486c24919316b853e34f8fae1e78e151d4e9c3b573271ac270d30302db1e2e46d5a552f2289c3962561322570f1c29811312950a96b87ae1439b173d48d23164e9b62ec08b22648b06a75a44c6c21acd9532f5289c3ae44e1342968f1a24eb9c59530f18b384e09d71530f1ae384e1d325ecd6f314f09e6871a973b44c95b557cc93c275a1c6c5cf5234d0a96606118b26c09302251004),(9,134287526,18,0x10e032893a648ec239b1e6c5ca5aa7792446c2e0c9ca92470d492386aa52c264a8e2261b1e6c5db140c5a7469d11b143c587a6a8b1b0d3a911b0ded2a1b09cdea1b09f2a45b176c507b63c5834a1c6994e88d8a1eb8e2436138d8a363c18b2b1ea872830a8d0ab16994e6c19f0e2c78e4e4d5343616c78b069438d2932a0c2b1ea46a8142444890cba48ac3193061d68f167468c2b1e2a44a65193062c3a72ea923b0a62c1873a3c68c2b1eac509402020bab56bb4ad2283610cf0f1cad2e5a891585d1a14250087e3de1c3c903043f0254bb4a0c091d665e2c95871999c23879950614091422f461cd0e046c7991a6c18b1d29265d9506050880a71549c32e7dfc4a270ba347870a7a7d68f3a34259973568d1e8021d506140a10268992accba316cc893),(9,134224166,19,0x478f0135acae1b09e542a91a6448b5ab4c0c125c7a51a5c28710a1419922290a202010786a11a2468f69818a469b1e6e7c78e6854a164d52b54c6a1b0ae14f8d1c6e7d70f3c56ceb20d84ee320d84ccf20d847e320d84ab0305075aa956f5a9f49a561c8a270891ab878a1cdcf9d7064e186c7a91a6e55b142c1900420cc933225d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(9,134746406,18,0x1028506351955712470b63c5cb3834e4e9c32c248e1612470dce584709d2c922261ace248e16a753872e1b4711c3ce88e13a58e3a3ce851aa973a612c2e8d1e2ccb4712c3d689613c59c1a38e44b93a64a9822ca3c38f1a50e562878b2f2eb4ba0c6ba892385f1c3e652449c291e4e10000000044040000c636d489c2bc69f6a74cb43856a992c2388897460f272e3eb4e9923b08e4e3cbba3ce8c0a462c39a8f3a72abdbcc5613ed0e3a306850f6c7a30e462c3b62ed0a964818a048952a62e2b86ce369385e8d1274e513256e5aab8b8ae12ad8b8a38d8f3234598180cc08b02880210),(9,134289446,18,0x43a75d8d7aafeece44a030d2fa3854091029a0438bc6af1c3db1e6c18a48a94a88e1288023d3821c987a35c893a7cc96655eb567ed4e944e3c3488d5243610c8023e3821d187c39d0a3c7cd44817dfceb8a0c0a5e3879f6c79a9d6870414d26130b4281205f9cfee2830f4e1d147db1e4e3d30e10d8a260818b1522ca344812950a105074e9923b08e9d3247611ce8f3a3029008086a7446c523041cd8f373e5938f4e18b878f1ebd76b22a3614810a49c6d1b0a008226897a34ed1327cad56b8aa7e1bda62ae1389820edf15709f6c7991a3b44c956c50b0f0cccba30ecc893),(9,134811686,15,0x10e4468d123e551d85b12946979f6c78b942cbc68e4d5efdeb4f1b0bd1a70e95aafaa3612b52ab122f4c9cded1b0953abc69fca71b0b6245f2906c2d89362e532b86c2d89362ed8a1e2d6af5ebb95b561b6a4b0927850eb83270b2f3e6251a5c7978d1c1900410ac52b122e0448d5a5d7bb76b3224f8d195060e4d3abc69512bcfae147874bbd7a4f1b9584caf1ad0a9f394af5cded530af1b5ca9d3f65891b065a153848d657158691a6c48f5ebf278b66c26578d6854e9c5e7d51a5c78728302a74aa4d891a3d6cc761baf8e1e9a7578d5e7c72830a05092c50456ad599487461d0a3448f1494aa948ae62b0897461d1e24685461c59008089cba70c8c587),(9,536875190,19,0x12e5cb9b01556cae2b09e4c1a9166448d5bb7962ce16449c1834c48995e7c7101a3d40814268559122c56747a9163562bbb3ed0b1c7668c8a12c0c146b271549c2268996858a15665d00820cc933226d18b),(9,536877110,24,0x1021d3a74db491c2e4cba346c9119d54c7611c9c32d1a9c7970f1e3a6a142d6550d84d363c508da666db1e6468916b56999b24b8f4a343830fa0cc933225d18726a052812229d6ad5935acaa1b09a666d70a5c3c71e0c5eab52b6adf996385c1c32dcf9e666db952f48d16605118726c09302280410),(9,537399350,15,0x10e459b2c6d5bb52470af1a7c94ef2a4709ea911b086707250e3454c11a59230dab694b0927068c491a65010566c42b14ac48bad5a032ad2dd1b7428f1a10c0814252a5cd973bf99bc27949936bcf8d122202aa4c891a212e84c91585d1a24a0c20206d409102a30e2c9cba70c8c587),(9,536875430,27,0x43a155a95ad5934b5c2970f1c7835ab1e658e132d0e1e685691a2cc0c14665d00420cc933224e050a1418491c2e4cba34609119d54c7611c90314091134ea6d8bb62478b52b54db173c5acd54b384cb030c08929468706a6c0930225100420ac52d1aac4ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(9,536940710,27,0x43ad5ab26812d70f5c2840e48103143d2a55a97fe53615c187be3e7870855023260c1074bb595c5615c38f28303d409401040aa468b3324cc8b32e4e44e4d3a7d36c49b177668f9e2c1a95aa754c7616c18bbe3e78b32a923b0cc91d85b066c5df1f3c5894a343900410b46ab1eac52b128c98b),(9,536877350,19,0x11e3c04d6b2b86c27950aa4699122d6ad30304971e946970a1c4285066488a428808041e1a8548969b1ea469b9f0c5aceb8b384cb03052cc4c551b0866e598143144c95666d00420cc933225d187),(9,537399590,15,0x43b366031a0c248e1a91130d4c2386a711c27033a3d2871a25e308e16870a1508c0818236ada59c36d29616040c12b6aa709a9234cab36ac52b122e044ad695653158470aa4698186871a152cc09302250856accab4b746dd0a3c68a1297365ce95fe53617448d1e36bcf8d12ab298ac2b14261bdbcc5613ed0e147461d1e24685461c59010089cba70c8c587),(9,536942630,23,0x10ecd95302d30513845478d5bfc89c27979f1c3eb64c13872246c2f871cc55270957428f24281a91634106a810604dab50155a8eb87ae0c787045020c0aef2c709aa254cb336cc933224e044a7aa89616c58955231a9d3652950a346db9f24d488e6e58a94113954ea6e8dba2478d0aa75aab52a508b29923b0cc91d85d1e14689462c39008089c7a70c8c987),(9,537464870,11,0x11e3cf4d3d6ce95d9a361566cd1e562848d4021214087efdea973b0aa1468dda644aa7cec2ecd9ab4c892b36a8d0a3ede7adb752e6e134a4cab36a44091a56d3224fcdbe347d70a3c3ad5a566c55234d893628d8f162e1a45ab5699446c51b062c48f188c9a95fa9f1b09f6c5db146c789160d2871a401159b10ac52b123d187),(9,1073746102,11,0x14e9c0a7418eb4a38548932d4a94b6c6cb53a54d32b74a48e16e54fb62859c1a32a05281260b8860409119142850491230d489184d5291185d9a3250911a2c697492384950a6d4b947448d152343aa52c249c1a7244c98563d01010ac52b126d193),(9,1073748022,23,0x438142850512470b52ad8b14244672e1ca0528126044890aa9d353596289c2598141ae4c9b234dd1b6045916246a638ac34eb302844d5348e2b0ba346d81460449462c38509a6c09302261008209c3271e1e859b5962d613466cd9531ea2e48d85e9f396e91a6e7cb6248d85b962a1968f1a744d5a9e658e12ce0e1d706a89532c0a18666d00820cc933228c393),(9,1074270262,24,0x40971e3a6a0d8936285aa38bc35367619ab46bf3a7cdd549d84cca3438317b3658c7a0922361b7ba48e13f5223619438d162419a976a50a9d236995dee94b09fb694b09d7070b129235c1a32acd8f461c5a814a04889322cab36285c3532e5b651385d1a362aae2a9384aad3a3c687b567cc9ac275c1ca458d2b36ac50b1356a7996384b3912e0e1da254cb024c08b02880410),(9,1073746342,19,0x12e5cb5369e4e13ca270c0c6d270b12242d989c2117061c7e69d336efdba18b4ce1706289520cc91a6644b99557144e1eee2b0999c18d2f1c7d69d1a3c509a156ad9532ec3651385e9f395e916767cd0a5a3c689afe658e16870b3b3eecd193ac0c14ad8acae12d5b1906c219a162944c95665d00420cc933226d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(9,1073811622,27,0x10ead5815a4506c21a5da50604d997fe58e11eecf9950614091548d16115b2996c2592060874a499765418148020880a656589384d62513872c49c26850d096b2c5ac269418502900410268992accbb324cc893913674fa6c69a6dd11b09624548bf2eecc9f0cba9d489d85c99235247612528d061c756cea4d1b086a4e3708e3b24c8d563d00410ac52b128c98b),(9,1073748262,7,0x14e9c0a75abb2b15dd9f32d0e3a3068a94996130d7633248e17669c986871c9d327da152918716a8ca83a3068aa42898b0636118102446044a6c0930225084e55496284c342644ac2d0a91285a850d922b0b62c51d1b22e8c12342a94c91d849462c39010089c7a70c5d193),(9,1074270502,15,0x10eb5680ca5cb7428da9af75a1c2abcfad3a344d0afda48e1766d78e5e34fcb977f77d2c27c50996e853912ecf9b6871a9d2a465ba14e8d9832682302048a40896ad64b158451ba4698186048a10996130d5bbbcc8e13e4686b323848dc3075a1c6854a461c808042c9cba70c1ecd9b2c60508f75a8e1b6a4708eba9470af1c343352e4823528558102260edab4ca050a52130dd4a58530e0ce4e918ed8ba40c502166040c12eeaa709a9234cab14ac4ab368c38b),(9,1073813542,18,0x43a74ebd763564529238443912e4c3b34d83147274c9f2ccabc8a92470887429d187664f9a8902edd9235c897260cdd44d1f0af1e377a52c2e44bb34e4c193e21a9d6870a4cb0985a140902fcf775368e17429d1834f4e0d7264eb692385f552c2e4e99eb74b098dea470bb32e8c1ab922b0ba3428f884e3d30e6c513040c58a9b22ca32e48e030aa102874e5c3a453491270dfedf4b09f7274c9112e8dba3029008086a24e98a130a01029b958c3823628dcf964e3d3862e1e3c7af5f17d5c3666897a34ed13254fd5b7be2ae13f44c956c5191a2cccd8f0cccba30ecc893),(9,1074335782,14,0x10e5cb97026389c38cc7617245c9d7260cc62c9830436a04091576fdda3265c4bbc38de1385100454694181421c892264d95932e4cbfed6f0aa34a0c0a106cccd127578d5e7d3974e187878f1e4409169912a973b0f751d84f9a9fdbe7617274fa91a6559b3090a262c104d470d872a8ec2d8936285ad2b36a0c099469004110245bb326f60dc234e9fbede7bd1a54ecd5a36a3d38f4a9d3e65912566d51a3090a262c1158954205170d22d5bbb6d54e13ae0e20086579f30acdca34bc688562558a1e8c38b),(9,150995126,14,0x15ab40acca6692c2a851a664cb886040a129522440a5d4c961248c990563c609174ba992c249010114a9753158518b26b86201042d1215225c8815ea997c25d19320245ae1e325d531186a5532984a20202570c1f285889132056875a65d4c39633612ac0897265083a24344ae1ea85ae18a840a7c7df1c347a316812244bb54d2306c2ba4361bd21b09f38d8b17605181124eaa686c2c8b12357d69d9e7d61c1ab8f23262d70f1232443993df709c2a5e993a7ce56bd61436138532289c3962561339144e16264896e8a1b0b22c4b2686c348b3224686ae3c4d70f562c4ae182884b970ed505121b0d890d84e362c5199124eaa686c2c8b12357169d98706ae3c4c7a81826932a15248e1a92470d54a584cd4923854991255b1722d8a363c589232728d0b96b87a812a858a4040406)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(9,150997046,23,0x43a11eb46ad2170c5c28f0e292ad7f94d84f0e5594c5611c2a91a6e55b9f2c3d3489169d1a5c7970f1826456bcb943612891b0d850d8469f6854e64d0d84d145c7970f12b860a1d6b240ac229b1ea469b956c50b06402083324cc8939d395409d4eb6531584b302845d123c40d281030552a759814224194094a8508355a8d4ea64b0be3470cf53258644898c270df54d846be38304ba1469b9f2a790086051811204a3161c9c7a70c8c987),(9,150997286,14,0x4087123c4b4b8f30245251a5c2878cb5123ed50d84bb022d8b145c3d70c3d123b32eb878c60518112528d448f797286c334d286c234a246c36143611a24fb42a732686c26971e6c58bb024c08945c3d70c14189c4894d8126044a0ca74d812229cba71e191930e421c78f419926644b8fa1419922290a2418189d2652ab569923b0a71e5d20c28e8f0a344a3164c191930e80804),(9,151519526,18,0x1021c78f52a509ae246e11ad4e913855b162e90624281a34e8ed8b9e2d3aa32a921b09a38d8b1e48312140ccaa992c298316946978d1cac52b123c5cb973d54e9c906067478d0d655a648ec2906147478d462c9830e1426b56653aa992c23920c7428d1e2942ad4633227e17a35e9f3270eef32d877995c3fef3613a7ab9f2a4672418d8f148c38b272e9c30f462c38489121a6a9523cf7151b0bd3a7cb955834e2e3cb878eab1f1546c2b870f2ad8b961755acbc5527089a264e954e5d38f462c3b022303302880210),(9,553648310,27,0x10e856ad593485c3170a1c18f1494aa348bf93e5613eb87895c3171e0c385523459997402083324cc893913a74e4d41b146c48b063c329328d42fd4fa584fb62e45b146c783162528d0e563d01010ac52b128c98b),(9,553650230,23,0x10e74e9caa053746dd1220694081430f52a55a9ff54d85d0a36f8f9e348041080ca52a1468453add4c9617468f30286d81140208128c587270c9c787a16955a911d7065c3c4ae187870a8d5a3e55358570a1ef8f9e1c9b2686c35343615c2970f7c7cf0e0d48b1a402083336cc933228c393),(9,553648550,27,0x10e8556a56b26ad2d70a5c3d70c3c3835eb5be4561147e2360d7061e687291a6854b14665d00420cc933224e04e9c9a7536c5db126c50f160c32d52a711b066c50bbe3e58f44894ea486c2d8b175c7833022318142528d0e213a7240c329328c983162528d0e404022b14ac4ab1e8c98b),(9,553650470,23,0x439d3a72aa6e8dba246850c3d12044a6c09302230814a4ca5569923b0a41851d1e14689462c808041c9c7a70c1e8468969b1ea468a164d515406c256d6d50d8570a3d2b2686c2b8f0a345075a6c7a91a6c50b06401083336cc933228c393),(9,554172710,15,0x43ad5ab32812dd0a746d20c08698102478a448113cc96c370f5234d0e30245080ca1425ca9ce8f1a36aa658ac2e8f1a14488ce553b298ac2d893a36f8f9e342920c28808461c10b272e9c307b569944a965c996044e0c6051004211db176c19b142c48f468d3a3d06c490106c50bbe3e78b044d02a686c2c89102d3a850a921b0b62c4889e483101048502069438d2b14ac4ab368c38b),(9,1090519222,11,0x14e9c0a6caddba52470b72a7d48932d8a16a9a470d54b584cd4d2385499132872a1468b886040911914994d9b3e8f2923848bb32fcb9feaa4b08e3a33aa52c234b129d467d54a3846bb3e45d99192871a404158f10ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(9,1090521142,26,0x10e9d3a7018d4da386eb8aa3870a91c250e1fe6a4709da91370ce4e187d54a38540919cd48e13a34ad5491866d549f85d9f1e3248d7275c8933287086041d0a36488878f1d340a1934361666c888a4419122d2170c942170a1c187a30e4e1ce9d029d3ad32c5612c6d814234dd1b604591624414081432a98ec3029d660508d3746d81124415081518b0e4e1938f0eea859c9a27089cb16b099a4590082029991666d992461c997),(9,1090519462,23,0x43a74e032992470db992470b72a7ccb60cd8a169d3aa692c354cd612cac4a4283c63490d85b160d2875b6365a9d2a7e6cfa5f670eb4a385a953a7c6491a6558f5439589146823020488cf9b37fa9bc3fd54e1327460ea5b370ff4b784ec932367d549b8675548d852040cecc8c1b2871a9b7d26e11afcebb32ecd1f563d58a5624d8ba12e5cbb76d5445c317061c7cce4d13872c5ac266916343c509666d18b401083324cc893),(9,1090521382,19,0x478f0135ac8f1b0d5c551b0957e75d993ecc89b542a91a6448b44b55f1a86c256bd57e74fb42a58dca34b853024c08945c30710a1419922290a2020906041e1a85a5519640ac3123ae1e31a15285a26c50d85b1628b87ae181870a8d9343610d48b1a666d00420cc933225d187),(9,1091043622,15,0x438902256f325b0b438d0a9660498111840a566d426591c3bccb612a449461c5a72aad2d2289c37d69d5e7c689746c94cbbe4c5613abcf8d6871a152c68557ad77c992c275a1c245579f5e363161c9061440402272e9c3078d3a347a1418d289985c651c36d28e13a70cd9a593f0996a75b9f2a449172c80824283024cb8c1b08c98f285062e227e17a7cad2e2385e95324889d388082428906040d6ed554b3863ff55384bc088c0a10aa94b0a0201170c0c74919946979f1d6675baa96b09a0cb462f3e764995e386ab14ac4ab368c38b),(9,1610612918,24,0x40a7565cb976eda9a8e0e372c34f9ab751c1c6e58fb8346478a12ccd976b5b1546c219b962e55814462c9b024c089097369d3a76edcc707178e3e6adcc707178e3ee0d192e488ab363d6cea4d1b0865e3878d503119316a05281280808),(9,1610614838,16,0x489121553a7c944e17264d918c983522c8c393a6e8db022c8992351e9d36044952a759814226a9cc91585d1a36c0a302248bc62c8c9875c1970f1c2848ca755a95ac9aca9906923615c3c57848d8561c5a3c60d136b1286c229c1a323835ab796256132dcf8a6e5691a2cccd97605118726c09302261008),(9,1610615078,16,0x1122438e9ae586c2c89165c387d4c551b095b552db73ee0c9c3148d372a5999b66499912e4e9d360488a72e8c987181a9c78f5f1546c256d57b0d0e3b327cdd234d0a961e1acdac5a6709a32ccd97606118726c09302251004),(9,1611137318,20,0x102cd9530ed36513845448cd1c4e1f32270ac382872d1e325e4d938727c9c27f1549c255397149c786a458d071aac59b136ad4355125da51387cc4ac2b0e0d12b878cc5b2b0e2f9584fa71e9cba62c18707562cd8ae32c709aa254cb030c093022423c38f3bfa8ec2bcfaf1a3958a562478b2f3a72aad425a451385244ac28944e10000000004040400c6d0e192abcf8d12e8d91746094c9962b0d09912b091746092f3e35a1c6854b1a4e5c78aa15aab52a5c8b29923b0d09923b0cb992270895e347ba3645d1814689462c3918b0e906240c80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(9,1085590,27,0x10e8489322ab93a62895322a548ace8f18a458d554b5569d1a171ac9c344c951425997402083324cc89391428d0baecfb93ae0e491ae0d18324a950bcecfba3ce0e4a1ce0c9834c52448c3522461358248e17468c15a52230bb34e4c19244501010ac52b128c98b),(9,1087510,10,0x40874e9b0244645853465449c2462951a6a9d3553245618c5873a346c953726d812727589522644d36049811309c3270a5c3c78f22c6448d869166448d554ab469da2558913225556c962b0965c78756747a91634c09302260305b569547b765f9d3f8942e1a254ce531584b055c1871e31672c50c266b26b3412361123833a3ce0c98a458d3336cc933225d18726428508762cba3669958a74b89617274dd2e2585b1e2e70b539bad28e16a54ea70a5dd1b352469950243b326488a83080808),(9,1609750,8,0x50a162c31b365e3a3c6d40a131e4ca893844a316f4f876a5de8d6a14e95386a5cbb0f3a712c279c9d38e8d1b15166c76a5ce954b1d2185c371e1c6c78b066a5da9d2a1518792345cb726d40a522c49924465d9a146cb28f1db486c2da47611d6a42e17a34fb63c182feda585b9f2e58e95746891b631e6ad1ad4e97b31eeb088b85c445c288c2e17c38f1c7668fd289b8468636d4eb52e14a91b54a45e12575d9f7274db839246b8346518716a05281261010),(9,1085830,23,0x43a34e9d1b2ac4b0305492b148021b20c604d951270898a35a8508d4e95a7662d289b846d50ad4a9d56258185628db02480210234e9c05d2470cea66470ab122a30e6c79b062d36d552a586a95ac2d8f169438d3930ac5098a35a856a74a846040892b57aaa4ec23894da57170d3a574b0b62c49a912a16f9d3cac5491aecd2b12ecf9b322e5cba16f2409c3654f991385c1c1a74c1ac502b0e58a184d5a55e62561707071e7068c512a6500420284b324cc8a316ccd93),(9,1151110,18,0x43a74edb1b766cbe92385d1e5020c372cac5093ed4e9534caddab4fa48e1727540830dcaab1228fb63c5a44874605554978550a1121c9856294881268c912f2195aa692246122d83362e7a9b16d2470ee92384f95233970e6c18bd3e92470916c19b173c626d290b842d291185c983b246bb3e64b59a91230917461d9934802085629589362e5cb816ecba306aad59ab46857260ed12a6599108ccba810284a316ccd93),(9,1087750,23,0x43a116259c491b089a265b960c552c6b59142e11548d169e4170861b65a9da264a85666d00420cc933224e251a12a42616e58915634a6444c2592444c33222612c48cd2952130926e5a28d2a45010089c3270a8c987),(9,1609990,25,0x408b12aa72e183a587254891636ae368b865cbaf4ac861a5b2b0b23449e9c7260b3d3e6c52d1234ea3169cba70c1c2d12b16245ab2dc9b462dc893a9cb8d0c1d2c392a448b1b5ad64b158518b1548d164e5d3860e1589560498182242850651e3c39d4a4561153247611d246da562959b52344b63c2cb8594a852317187078ed8ba40a983862d2ef5b3ee8f38392870b7429d1b346094b97415587122b0b93a7073a3449c98362a3c59b1da973a54347a51170b52a5d2060a8c3c91a2e84b8761c48ac272e3c38e8f1a0e2ad5de2a7309cb67cd2b14a468b7275c9b24e4c092280804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(9,1153030,7,0x53a74d8b69238644e4911b0d4da3877a91c27cb20089c286943843a14e8f3a3068ac89b4a22e1654b6961de94b09f2d76c1c767cd154e190040b246887225c987274c92226e253a3569ae90985f9f3674c9263229a48898493936266ad1ae44b936635444c274c919d314261154ff984c26db123d187373e5a6ca489844d3fe51309b6a44ec51adcfb72c55008089c3270a5d193),(9,1675270,10,0x4087265344c235494489866244c238cca509866944c23a2951a26f56b922b0923e9cbce3c98b261c1a4ddab6a24e1227d3979a7529512946a40c143c8b3258d9f18470bd3874a8d23171a4dc2363e2c8b871b45c276964dc3ae34e13a34ba40c168959b1f5445c2d4a9748182ada51370a52a146b93a46f522ce8f3838a873a2468cab36611875624584872ecc96365db689b8528534f4fb52e74a8d23171a4dc236ae368b871a5bc2f4f8d3a9cba70c168959b75c445c272ed6644ab963ef2e70ac3c38de17c7c71e38553974e182ada51370a52a146b93a46f522ce8f5838a873a2468c9b0f1935a566e71e5468b06461d50e16a0c281280208),(9,536907926,8,0x50a10e8329d4f6a92c25dd1b3c9834a1ca851aa76aa448c2ecc9a6c7958a5624db62e58a0b664c911974995ba522f099a3ca48e123429b62e51c91326cb12a2c6a44bc3cd48e136e0e4a1c548b8326919316a05281261010),(9,536909846,7,0x14e9c0a6cabbe92385d993ee8f3a306a84e9922b0ba342a30e6c79b0628da48e17265d1a3058d886040911a54eb302844832814282892385a952846b78a2585c1c28e8f18106aad6fe5570b73e790086060ab028c0890257a75ea7fcce617460dbc7461b14247051aa77cdb62479b9f8c39b952c9c3270a5d193),(9,537432086,17,0x1021d0a0ca3260d2872a146a3b60cd8b9624518da4912f092a1ca48e1251da856a5ca1b9d5223610de548e13ce0e4a1c68adaa522f092726dc1a32a052812605d0a0ca5cbe52470b9326c4cb746d409747851a9d2e648ac2e8d1b50245461cd8f360cd8b9624525a814a0498462c38891221d8b4e4d99ad5ab270c5cf522c6981260503ab16284b03080410),(9,537497606,4,0x438f1e2adaac549922ac5091b22449a35a72e1c79912ace8f3a246959b2264c0a5a3645a644ad549c36a24e1232aa6e1951370911a6a8b9226559b30ac509bd48d5438d8f261cd89162a5d2140d1eb465d23b0d464f8d1c3c389489165891b59170da88b848d2c9b86944dc2446d27448d19566cc0a9b22d5a6c789529cb87363c48d2b36c48a9326158a1a24b489344cb5222a6894a34a9748512060a2e4ad1aa654c7138475a51386d989c2385199529c6e11d29a5619a53708e1514a8d132ab4e3c9cba62c90a0a4c383499a2528d48182a3161d008),(9,17830038,19,0x4b97025a9c68270b12266ad5665c8ad3b14aad0a347905020509a12646281585d9a14654cac902709aa102708a1b55c9da254c89665d00820cc933226d18b),(9,17831958,23,0x10e85953663ad1eb429d1a263c5c59430c7a59430ad123de9f3a3436280b842d12a6599b402083324cc8939b354c0a6e4db92240cceaa63b08e502841d133a72a814dd1b744881aa65370a81220f0abe69708e8a546a71e9c3270a8c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(9,135270550,24,0x40a72644996aaf2f3eb8f0e1e35c1c7068519532a5e5293856851e6a8289c39504e134286cac682b08a7068c89462c9b024c08909746851a6caf373ed8f162e5648d7071c1a24658d2a754a8e16a14b9ac12470e152384d122b4b0a52c249c1a324519316a05281280808),(9,135272470,23,0x439b367ccb938665cec2a05088c587569d7cc7611c49f9e6e58fcfa734a9619a5270a010409372cd488e6e7ca9d133a74ab958655cdc2a0488be5370bf3a7e9cd2a386694ac28041022d89373e58f0abe69708e8a546a71e9c3270a1e8478f16ac83ca1b0ae1c29f9f5a24e8d4d7b2c46c26971e6e7c7372c547864b224598e50c2e1d46170eb90b84b2e3c3832d1e771a45c264c0a8e989185c388c2e1323afb63cdcf965a7432d1e246d9538a04e18f8923610cb47981a25a9da265b962a1500820cc933228c393),(9,135270790,10,0x4380aa24b289170a650b84e285c2b942e1bca1709f3d3142e12c5f1289c344c955a74689ad32c5612cb8f0f0b6a5de2891b0b832732289c396256132584985c7970f0c3a356ad127cb5d0170e58a184aad3a246857c71d187c7cbae1e78726c931b0cb9f7ef64b8d85e9538b429d1b172bc6c2364185c215b953e24bae1eb8f0e0d48b1a555a24b289170d5c552b0955a746890ab879ebce1436138b8f06665d9161cc0c32344ac5a55597067c5871e3959364d0d8571e1c1a91634c4cb030ccbb12ac0911214282ae922b0c64c18b5a3c39d1a30ccb92a1495464c18716acdb258ac2987062ce8f1a30ccbb32445010084e04d4b369b52ed489d2a169d96060959a7ad28e16a54b9d60618122324c8d21366cf9d4f5445c2d4a917e5cf1fa4c951a2518b0e3a90305a2c62a50a548c9323501008ac7ab128c98b),(9,135272710,19,0x11e3c780971905c2c4895b36581822b4ec932b448d203d2040c1684589163a6bd96236134b8f2f3e3878d6e583154b1a3c6bb9622e132b4eaf3e38796906170e520b84b061b1b1906c219b962a1500420cc933225d187),(9,135794950,7,0x12e5cf533e6bf7ca270be34f8b1e4e5d3860b422da48b842a008f4e107261c917a54e9f323954f9cfdf289c2f4cbd2a753970d4225c50d843200841d187449f163c7cd449a513084befef7c9c2f4cbd2a74fa72e98b2e3c982061d7dfc0ab5b27d6c25981260608903c7d3974a5569d4e192840a345098956ab19689426114e4c224898449922765544c329e261de51309f3a56b579a5130955e7cf462c3aad79a5130965e7cec52abc70d4e5d010089c3270a3d18b),(9,537923734,6,0x43972e5dc50d8570e1ea040a1342b2696b87ae1438f4a5592c5615c7870aa468b332e804106649991364e9d3814f6486c2d8b1710c08122322726a6d8bb62458f52655247616c78b12946872020ac7885629589368c98b),(9,537925654,23,0x43a16ace2ca184c9ab5695475c1970f1c7855953e644e17070689a459c19346199b402083324cc893812242a9d4dd1b7448f1aa55a9ba3678d539922b0ba346d8112518b0e14269b024c08982142832d52470cf9a54b08e8a35b9f2a6b5991c2dca9624466ad1aa049840404270c9c2a71e8c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(9,537923974,27,0x43a15ab2696b852e1e38f06956a5e532d857061ef8f9e1cab258ac332c5615c1970f7c7cf0e1548d1640108332ecc933224e74e4d3568d4815010094db176c48b063d4a95aa754c7616c18bbe3e78b1065023260c10b53b5b549616c58f30305d8114010812946872b14ac4ab1e8c98b),(9,537925894,19,0x478f1e026ca41b0b2245ad5a606094a34b852e3c3880f4810305a16ad5cb71933e1c19b963ee0c9c3c62326957f27c6c27d70f5c7850e0d48b1a401199b20cc933225d187),(9,538448134,15,0x10ed5ab9699476c5db067c38b302048e183d1a34e8ffe55616c48bbe3e78b202012cd9446030c763522361a9a470b624d8f162a5d20508c081823dd54e1321a50e34ac52b12acd8b8959956a12dd0a746c8ba3078d129532c26197fcc26136f8f9e35314261151871640402272e9c3270a8c587),(9,545263766,27,0x43a1224c897fe2561706af9e767c798322a5489559814a45873a3c60d2ab16bfc4ac2ecf9e334144e17265814303ac64e1384e522ce8f3b32e8c1a142500820cc933224e44e9c9a83628d89160c7a9328d5247616c783162528d0e404042b1eac52b128c98b),(9,545265686,8,0x50a10e832b0e248e1b59b89613664e363c594491c2d25512c2d429532e248e1e1c4b09939b54961742ab06746cf4e9d669999c2654094e15d1b1e2a30e6c19b1e2c68a07664c911a542d3336449c3656a8b6923848d0f294b0b83851c91326e84e992470d332584ca70a3e30e6c188b62878b07b36bca59c2e0e1e32ccdb3224c94ebd7a743caa1b0b2244d3870c58f8fa170a3a2479c1c9439c1934a05281261010),(9,545787926,24,0x1025c78f3e9346c2352cf7ce170d430b85f163c7cad549b846ca3438305b569947a0c6da488b8578d3e569485c324699aa64b08e2215b066c50b1e25658dea9f4709ff2a4709e7070a919439c1934acd8f461c5a814a04889522d2b36245c3552e5b651385c993626b64b1584b2e3c3c707b36bcc59c279c1ca254cab36ac48b155a44ba9962ae12a2dd1b12e0cba14e0e1ea458d3024c08b02880410),(9,545265926,16,0x44890ea25a8e2c2e1c86170be1c78e0da4699122d8aa361cb157096c551b0b22c4a8992b535c85c25981262548934e1c305a76ad5a551d70f5c1870a3c6e326951f2906c21570f5c7850e0d48b1a606118726c09302251004),(9,545788166,26,0x102256a9c64e617060e1e0d5b2506c37b2506c393ea614e3d3850e7c706f325309eb3678c89c2ac5893760c9cb3672c49c2ac5893744cb438558116060a522d51e44e36730863c7191660518182442850a11d8cb7225c9b335ae1e6871a162a8c58748192052250c50a11d8ea923875991c258cca923865652c32dd0a372a44e113146996871a162a8c587481920522525ce9d42a486c2c6a551c257baa9c264b1156252144814786747a50e461c5ba36e85182480804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(9,545331206,26,0x4087193526448b06943a326a4c89160ca872830a048a27127271e1624edaa1b0b62c78a271e9c286943a2448d3a9ba36d891e2c5138f0b3568d4e3d3850ca872830a048a464c3888722447ac90a058f5b2b86c2b871e1e90a240a1a916531e3d56a552141e1a3ad1e903051b7ad9f7070cba3cc8b3336cc89230263d648502c7b8a1b0ae1c3d21448143522d22cf78b384cb33625d18664490a2722453e51270b932469f289385c9922e8d9230269d391ca24e172644ba306c8c8a761c449c272e28923875991c25a5489c3146b42c552064814a3cd5c470b42a50e1974788ba3625d1824291930e80404),(9,1610616982,24,0x40a7571955c2552d4f32170961b27cc49c2268992a164a994e144e114e0d0d12e0c9c605118b26c093022425d0a152a4da7ff92e16e7cbab363e28da7e728e17264db52e14b152446e14a34adf292384d9270688b8327119316a05281280808),(9,1610618902,16,0x489162c3ca79384e126c09302250e1ab0f29e2e15849b02450e53c5a670bb364e9ba36c8992354dc9b60498932264509a756a55f32170852c5fcc55c35bcc46c219b962f44c95b369c289c2284d5c5c57095665cdb834e0c9c461d81426c09302261008),(9,1611141142,24,0x40971e3c79f51c2e11d49a361a4e3708e92646860a5ecb1b56d93e92385b972cbc72f1a7c97952385c1c9438d1523699794a585c1c2c4a48d7068cab363d18716a05281222ad586963ae30b872345c36959b56284d2345834856295891e345a70e14bc9916559b142e1a98a9428d0f6b2c5ac26959b5628589a264ab024c08b02880410),(9,1610682502,27,0x10ead54b025cbb34b22e132a0c0f152d68f502949912206a408502c9976541814214c08a942841b6b2c5ac2694185028409a264ab32ecc933224e44d4b3a7a67c6170b72e59d9a7664f86a8e1708e2a156cea4d1b086a4e3708e926428d563d00410ac52b128c98b),(9,1611206662,7,0x4b97025cf98e270a60c3a534ac329c6e14c187452a9428d36114081426249532ad289c22ad989c238c899574a56114bc70d4e5d008089c3270a3d18b),(129,382,31,0x47a3469d27668dd5a8f4e1d60618142464852a55aa3e3878d3030c0a10491030b020488b72cdcab7265e4cb94ecd1b553663d3876e30ac231d9b3428ca9953a63e387ad309c231d9b355944e114644af1cbc6af169cb8f),(129,2174,24,0x1029d3a355c9d334ab3a3c69b962a6d38f2f56a55acf0f1d7064e271edcb17c554f0b72e549b028c093022426cd9939e1e395ebd7a141a942342f3438d8f14b6c4cb336d4a112528d16265579f1c753971f3a757af5e8506c50950bad0e353a52db234ccdb628488952658f2f3e9cb8fb2aa708e92646a818a05281280808),(129,33554558,8,0x142850635ee363cd4eb43859a972b1ebda6c7991a2d7e5cd503054a99df04e138a061a50284af1cbc6af167da9d2accd8f665c99424465cb9b5ebd7a12a83adb185a1c283991a2541a9466488962a4df9f3b2a73a3c6978e1a6d3971f3664d9cf0f1d38bc70f92345a818a05281261010),(129,2147483774,8,0x50a142beb9a384bd7b8d8f353ad0e166a5cac7af69b1e6468b596a758992accd8f665c99424465cb9335c9d332a73a3c6978e1a6d3971f3664d9cf0f1d38bc70fa4d2f0af1e345a818a05281261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(129,2414,31,0x478132850a1566aa48984495a8b222612cf0f3932f4a9d2444c576859a152872850a152a2ca9986e54cc27ad58cc2fcf1d2c56ad6d16570967878abc3a70c122290a0c09316556b6548960618992256a5ab1984b3d2af0f1daac08b42af0f3c3a50e0c401082f1cbc68fa9028d2cd2470922210a54a74693b3464db024c089440108372cdcab7269c797),(129,8558,19,0x47af5e850b6c8d3132ccd9222b2a9e164498912101a046840a162b2950a9d2d4f6613878689c2e0c1c32246565932b096ad7a85780d021522e8c1c28c88322c4851ab2a44ca542abe2aa7858912af8b3e3868cbf3a7a52a14ecd3f3c6d78e5e2cf8f9f3efdfa952a200840e6dabb85e1c2874f5da379ed44011e143879d9a664881d766599136dcb372a385a71edcf97),(129,65902,31,0x11e8d3a4ecd1b65536512c252c1c975245e116e853a3c61d9b3448cb1a5535511c252c1c974a25e116e44b93a61d9b359a48e124648b72cdcab7265e4cb94ecd1b5532e30ac232c1ca792656126e893a3c61d9b3428ca99532d309c232c1ca78a64e126e48b93a61d9b355944e114644af1cbc6af169cb8f),(129,524654,31,0x47932e53b346d54c9b31e9c3a13bb8ac231d9b3428ca9953274c7c70f04eed2708c766cd565138451912bc72f1abc58fa9510100902cd97e6cedae32c709ab4fcf3b346ccb030c093022428506547bd92c265d1b346094dd513708daa748a4188080428dcb372a9c797),(129,2097518,31,0x47932e53b346d54db9f2b0ce3c32f4cb4c2b08c2cf4e3f3c75d9b3428ca9953274c7c70f04b4c270d0a0e48984041214083263d393461d766cd565138451912bc72f1abc58fa54ab547c70f53b2fcebb326d8116060a1a40108406542851d944b0b83865d1b3158f14cd2470913412254b3ef18e13365f9b7a65e8d3a7181818c0a2008c089024dcb37269c797),(129,33554798,31,0x11ea5440108516246953b8fced838fcf1b6060d3022c09200840a372cdcab7265e64c9b39557aff765612c4de957e6cd0a7e78e9c40402405952af169985e183a5bd54cc2f4e95acc09342cf0f143842850a12950a96e853a36e8f1a3044924288080418bc72912bc6af169cb8f),(129,268435822,31,0x1023d1634b3491c248c916e59b956e4cbc9522652a155ebf792785912265abe2aa78589127ee8ae16850b3d3a55d9b346578e5e3578b4e5c7848f528d2604ac1a32c08b03051b966e55b932f3160c5e3978d5e2d3971e80210),(129,2147484014,18,0x1023d0a0c248e1639a48e16e58a9a979d25e116e44b93a6699b30cc9919cbb648ec33f6b0ec23550b34287563c906362c50bd0a15ebb092386dd4b2385d0a5e39d1e16e8d9ab74aa9611771d1e7070d3912e4eb93664b15716d8444c2c2a261612130b0b0984b3c3c74ad56154b0b0b2b84b3c3c55e1d18bc72f1a2ce5674799163555c9d6254cb3364cc11af5e8386154f0de7584f0af1a39d1e3ae8d9ab9b62ae13d325a691585d1a14e44af16e4d8e7a34e993176c38b8e8f1a30358996a748b438549d7bd62e387584f0b936e48993abc6981cc8d363c4da156870b2418513971e12254a91ee3ca998570e3cc8d0f644db972c563d4a3567dafb8cf09b1cd8f3234f469d325accfb33ece76938448b36f0f0e7a34ef18ab85e9d32dcb15a8c8b372a4cbd56b666895a35e993a553971e7181860446302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(129,67946,31,0x47812950abb66f4cb56330a42830b3f3c45f9b3b5ebd46850b15b366bfdda384b3d2a748bb364df1e386948994a8557af33bd0cc232a1c6850b15b64dd9b346424c595ebdbd1b3309b6850b15af772b4cc2759122d8aa661b2c2a6617850c117a74a93af5f258cc2c89162b5a91664489be3c69489af5f454cc2d0a152d5fdeccc25724ccc2c8916766c9d87060d3d3a64e0c401012f1cbc68f81499516246a6ca2584a587060e3b3664d120951a51624696ca25849587060d3d3a64e1440101372cdcab7269c797),(129,82282,31,0x11e049522652a155ebf792785912265abd162449beb2b85f1e6850b3d3a56c383071d9b3464249522662c195ebfba2b85a142a5abd16244abeb2785f1e6448b3b364de9d393160cb0e0c1c766cd19401012f1abc58f81499516246a6ca2584a587060e3b3664d120951a51624696ca25849587060d3d3a64e1440101372cdcab7269c797),(129,33620330,31,0x11e05265536512c252c4ef923b08e7428c3e3c70d120951a52d944b092b13be50ec239e0c30f8f1a385100404c48b72cdcab7265e04a5532e30ac232c56f962b0967448c3e3c70d0a093164ab8c2b08ab15be58cc259e1430f8f1a383100404a44af1cbc6af169cb8f),(129,67174762,31,0x11e9322551a516246c4df543708d7830c3d3a64e1440101372cdcab7265e52a15316495226c55f55330957850c3d3a64e0c401012f1cbc6af169cb8f),(129,2147549546,15,0x5bb73264a9b658284c2f0a183aac48a4008e04bb65c5ab985708a7879e143860ad970f0e189a24e8c5e3978d164ddca95254895e34720080a4d6d958578e1b2c48a272a62cbb65854cc2f0a182b69e187878e9c1880202562978e562578d166eedd95325d960c0b0ba2460dad12310040502e5ca9584f5cb8e8c1e4830a049972a661ba4330949c78620088890214bc72f1634abd99324a912bc58e4008249b5d330af1c2e689185664ab76584cac2e89182771d187478d8a400822d18bc72d12bc58d3b5eb57ad01a042855902244db40fb25b0826810a40af51a142ac8984640895e1c5abd7ad0267bc6585e181af0ebc1809a04292acc0b3c5a4e11211e0c5e34eba302dd1b742990224549be2cf871e386af5e956ad5aaedb07616d8330a00830ab93a61913364814c58a130dcb8eb056130d0a9d28801045c3052f1abc58e2cfa54a98b062f1a2d0040532e78ac2801049c3051695310045c3178d04b852f1638f57ab5eac0c964f0f192785e183dc64161e32af08a7261d8b36c89026810a16224dad7f7457096624c8c0af4589126d0b026810a5d1a56bd78501b68b0985e0c3cd0a0415138c96c2f0c3c3c532b56c2f0f0c4010140ab6b8d22c229c98666c8b4281190224589bd2af469d395e9d7a7034595c3c68ae17460f71a09878d2dc231c987a34ed438d0a04640891622559d7ef24f09662548c0af458912ac8b04640895b164ebd76b72c1c72608dce2d5b0f16ad85d123c31e9c7261e8d3b029dce329308c7261a9d22c89026871a042858abb26ec59b3465397)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(129,33086,21,0x47af5e86302784850a0aa6061513030bc38758480c2e8d1bc53030bb3664c14c60570b02840950a149f4c0c2ecd9a30d4e94a151f540c2f4e9c316707c0c261a9d28ccd926265890227c9d0a142bb0901874480c271fbe88185c993ae853a3668fdebdbe80613e7191a2661b1e2446e690198465cd20570b02262e80cc231b123d50e10a142f5eb8f9806118d4e9f3461a1c6c788b624d08144c38b068d5ab32a17da9d746cc1a6a45810284a856a54ffaa0c2e851b3450850d9203094b79c096137678c60c265d1b34c0c302840956cd2030b02049a942279b9f6e4c7372c9c317),(129,34878,24,0x40a75a8d3aae4e9b32dca964e18bd5ac9c3372c5f1553c2dcb9526c0a3024c08909b3a64e7878e065d1ffa8ec2fcf977870f52655ebd4c2585e9c7a64f9526493974c5834a3438ead9d39e346c341b126c50b5268d86a362859e953ef0e1e4e5c35549b8471d92646a818a05281280808),(129,49214,8,0x50a142bd7b165a9d666cd3132549a892385a95664cbc76c19b172c5091196ac5c9b18370cc3836a60bc36545e1382cdcba142e54a2385a953ae8f1422e891b942dc1c352d58b9ab46b93a6dc1c7068ca818a05281261010),(129,98366,31,0x11ebd77d54f0b3b38da9e112f46923b5b1553c2fce9ec554b0de7a71f9e3a49d9a762cdd132fecd97d8030be98185d1234a0418127ab56b0e20612c220c59b9346097460d3d1a79e9c24d4a1dad5ac38818530883166d4b1425e1838ec59e7669a9d28cc91b6264895274e9d7b5691280c2e4ca8106054aca047088cab4708a762dd99345489bc9f4f0dacab2b0bb1628dd2344ebe8fab86e6969985e8d1876a1c2b7aad5d1f470bd32ccd913b50a9c64689b6284ad4ab571f9d36a06083132e28302270c14f8e3628f8d36247930e2c1a356acc9a7ca2584e1a284a93224f8d3f3679b956e4c7372c9c317),(129,557118,24,0x1023d56b5b2c55c25a8993a54356ab2245effccb09e787050cb7ce4de136e4c893adcab73f48d164e18bb024c08b028423cd5a36756aca247616552476134d489524513161d2d58bfdb630bf3ee8d39326de1c3c7434e5d3568d96ac5df36fcfbc3874f0e4e18ba818a05281280808),(129,4227134,24,0x408f4d9d5c554f095a468d930d4ed5aab93c9e16e7de1c3adca8a3d48d13ab72e68f2b85b9f6e4dd1a187aa1c2b2244d5a3448cbd7bfd26c27073a342af9e7e7dc993a6d3862ec0a3024c08908f2d58b9ab46cea1428d15123b0bc38e8d1526509505113b0b52a51244ec2cc992223bf798c2fcfbc38e8d1e7264e9b0d3974b562ff98ec2fcfba346cf0e4e18ba818a05281280808),(129,33587262,24,0x1029d6a757f6d6c3fe4b61357cf1d6e7cdb72a593862f56b270cdcb17a2549b028c093022425cd9d2a63838683475d7cf3f3e5ebd664c24761b123b09c26e8d127e78fa72e98b061c756ce9539d1e341aca4dc238e8d36ae6ce9939e1e381aaa4bc238e9b92345a818a05281280808),(129,67141694,24,0x102b564e18bd3ab469b93664eb72a9c317a44cb3024c0a30224274eaf5ebcd5a365ab16fcdbd3274f952741b126c50b1e4e5c34b936546e11b3568d7274c9b942c72814a06281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(129,2147516478,24,0x1029d6a34eab93a6ccb72a593862f56b270cdcb17c554f0b72e549b028c093022425c99ae4e995b3a54e7478d06b0e370d4b14370944c593970d30e0e7264e8d36ae6ce9939e1e381aa38bc34aa48bc2493164e5c34a3439c993b49a5e11a6c5a818a05281280808),(129,35118,19,0x11ebd7ad5a050a9418552c2e8d186265e9d38442546af4e9c646981140108123d02b62aa7859bf36768996061a1c3cc09302241204287cac0b512d6571985e1c3031b143ca85261d48d3224413042c1a346a97ab5891d8682e7428c1a664491cbbfeaa613b7660d7874e1e6e7d20c28dca8e40402270cdcb17),(129,41262,17,0x1023d0a0cab3a3c698d4cd2470b83470cb72a58c5336cc9928dad8a61987075c6c79a1c2c906553ad4a942f52857a152b30aa585e1d7468f1c30ccdb1324c9154c592144e5c304895a22cb592c661356a70a7c68f3030706261c598124e5c3302880210),(129,49454,20,0x408d1e8c459735a4cc2b449d6c786b43830cb42adc9972d4d9d7b4d8f52345b14c6c2d0b15364d3970cc0c3024c08908f46850a37b6792c27af3838e8f1a6e7d99b32609372c4eecdb11270d0b12470b32649c983225a1639ad86e11b54e91a14195c6a75d1e34d0e186e4c93522d0b152e906202090304),(129,98606,14,0x47891a25dd540309dbab06bc3a71b936c49b9f6c79b95285864070986b54812130b72656c804c27091e8143b0ddd605309dbb0286e11afce9f3d76c80ec2f8f1fd6c8309d9834e5cbb6406e11adcf9e6a75a1c2a526804c33407616c78a373edcab7265ab54bbfdb0613adcf953d76d9a0c275b952cb0e2428b068c085ebd7af5a22e187ab3e981871480c2ecd1ba265fb53accd9125314340c2f4e8d7c6970a7c7170c3c50f952698b272e98206),(129,557358,17,0x40a141954ad593970ce8f1c351d8d4bee4db73ed8f3834e4e9c32dca974c18b12311d8c6d54470eb62384e0eb8d8f34385aa9d32d4a9748312062812244ad6ad4e149871ea468b3024c0c272e3032008c0a10),(129,2130222,24,0x408f42831cd2470df6c79b9f2ce4eb912e4d99664c9118d59448ec2b9d0a344a954a1d85d0a34c28961746891eacbac48ec2e8d0a24f0f1c1d418dc6c79c9d3245b936c49a1c2c906142f42bd0a95abb092387d7d2c265e1d666cfba347930e4830e1126493974c592140c12244ad4f2c53c24cb3024318114e5c3302880210),(129,4227374,17,0x408ec6852a1aa88e17070c1a299a48e12466832cd2470d0bee8f1832dcfd336d4e9a24d4a15a176eddd6c3708d3890619aa74a3324dcfb336dca932f42838656edbec25858491c2f4a9d167d99b267273a14e8f3a366a6ad1ae44b93ae4d9924612144c3939748303048912d5ab53970e1478dd7a75f2306c3a6436139954d615c7970a1cec59f36c4c95a44cd272e3033028c09303080210),(129,33587502,17,0x408ec686692385b9624d4a15a51ab50a98470ba1461f1c6e7cf0e666cd3324dcb372a4cbd0af52a57ad418552c2f0e984c39f1a3c7d99b4830e1526492144e5d3160c12244ad6ad4e147b8c8cc360e1a4c38b3030c090c4e5c32008c0a10),(129,67141934,19,0x47af5eb568142a3eaa58599b6265e9d38442546af4e9c60450042048f40cb14f0b024c08904810a1f2b0293224413042c1a346a9428d06144b0dd9835e1d3860cb3364ab6af2986ecc1a72a9d3ccc9116e7d20c28dca8e40402270cdcb17)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(129,268468526,24,0x1023c6a152832ace8f1a664c895254ab52a1ad8a616a548b73ee8d933c6ac612c2b9d0a7478d12983520c283a8b1b77e83628d891e34dcfb93ae4d9922dcab72658bd0af42a38ace8f1a6264a9126492144c593970c12255ad4f1553c24cb3024558114e5c3302880210),(129,2147516718,24,0x1023d0a0cab3a3c698d4cd2470b83470cb72a5a99b664c9118d7ab2e742891aa4f30961254a830a2387bd54c266a9d666da95224dd12347ab5db123b0b8346660d7875a1524f0f1c1d4a77d31d847363c69b936c49a1c2c906142f52b506542a3cc25858992a449ba3448f261c9061c4e5d31648503048912ad6a78aa9e126598122ac088c4e5c3302880210),(129,100398,12,0x1023c6ad5245664e8d126e4cc2e14dcf953cb0e0ebb7ae5eb66770ac1a68c0eb76e9eb923848b624f871a337cd9e3b7644d12f0c3c3c7560d5838e373edc9b72a592142e90304b366cd8b4f0f1c8d7af5caa447094764cb1ffeeab0bf3e7b8b6ac2b06bc3c713970d2871a226cedab56aeb28ed8316764df973ffdb4e17e7cec6e2ea70865839e1d3848f1be2aa709a9234ca814a04a83080208),(129,106542,22,0x11e04c893abdaa4689b42ad892812a0c0a6c78a1cb366cd8b4f0f1cc91330d22771b1e6c50964d2d878cd1c2c89927879e14386889d372a5f149986c1c366a48b32a052812a0c0c4c38426081addbb71235fa6d895522747363c52fcebd3a464d2d8701272444b83090a0a3832638bc2a850e3b4e6648998463e1cf8e116c49b143c804041668cc4811a25ea943b09a587140a18d8f0e1052eddaba668e122d0a19394589190e44b930e4899be78ea01010db73edcab7269c317),(129,114734,12,0x1023d6acc9f5890f2456114f0e997860e3336dcf9390e853a30e8d9a247addbb776eac1a715c8ca62f0ba24e48981533a66152344e96cd8560d387459a3376eac1a728b12321c987225c91337cf1d36dcab73edc9964850ba40c12cd9b2c63d7b171f9e6a50d3d387c3352e563dacaa1b0d22c699920cccb932274ddab569957767d997271db066c5cb123c6e5d7891b8a94c2dca96289c317767ec1c764cdca1668ca814a0c281280208),(129,622638,12,0x408f1ab549122ecd3ab06896e7cc155c28f2c383aedeb97ad99dc2b069a303ac7993184c5234d895f3678edd90f0c4d12f0f1d583560e38dcfb72a592142e903048d1e344b55347616c48d363c5161c2c5c757af6af56e241b094386ad3225524506c251f1c3478f95b366cb1b1729362478d5ae344709a7878e35285489b3b6ad36247a95c6c51b1e2560e1a325ad54aa45309434b8f2c3898b0e4e5c32830a05281280208),(129,2195502,12,0x1023d68d2245ac1386ed6b584b0927c69c9b3e6669d58344985c2961c1c7addbb6ae45e7478c2a1c2aecd3aa46891668cdcb97cf1d717b4998c239d1e3572effa1b846b91279c9d3260db73f50e3726592142e90304b366cb18f6abbb3f48b1a66483332e4c89d376ad5a6545991271db066c5cb12367a5ab175e344e2a530941c9c317767dd93762cdd83868ca830a05281280208)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(129,4292654,4,0x47912244c993956850985e1416e8d1e3836b989c35cc4e1ae63708d7275c91332cddbb6dcf93994d912badcfb72a4dc917274e291a6559b546858e30284ca912254ea6c225e172648d226e893a36f0e1e346048bb973c561b9fdcf617e7ce9a3d7af5ca7ae48e122e893726e8d9d3e69e60ac2e8d1e3176ab191a225617069e1e31a5a8e11265b93227e43c313449d5834e5ed2e7b09e6e7db93a870a8a912645eb96ccc613a7d51a5c78c0b15774b66c25669d12b06ac3839214185e44c9132ad77a7ced42a71214123539714987241819008),(129,33652782,4,0x47912244c8d3273050985d1a3cd0a1c2c354b051386b389c2e8f1a966c6b8b4c247619983b09625598484c249e147c59f1f3c7159b546858e14604c6ad21c567448d185c28f2c383aabd917bc758c27960e30b448dd2d770ac1ab073c3c71b9f3ac48b726dca964850617915e656917305617468c1e38552144c5939714987241819008),(129,67207214,20,0x1023c6891aa50ec2a052c3839b1e6e4d40918dca962f5ebd77efaa9e1b3654181245f553c2c48993d256d9506060dc6b570dce32af0b324708a830a05281825d8b7664dccb645308c7a35e996a45e9c3a54f93af4ebbf99948fe1186da1c6a74a913f489b624d8f261c593970c223c89121c46bbf307613ef0f0e7875a166854e46a6c895f798530bc38dca9e6e7c98ea6d89372659c91726dc9d32605094830ba01090304),(129,268533806,12,0x408f5a348ad22d612c2e8d182534eac1a2570a1c7addbb6ae46991785d1230a870abb34ea91a2459a33574cd1c247fd1dc321c987225c91337cf1d36dcab73edc9964850ba40c12cd9b31a4db517845ac1a3ad5a64cc9b62c48f31af5fee11c259f9e3e578c86c348b33244ebe5535859922698b2e3c38d272e1889d376ad5a655dd9f665c9c76c19b172c48f1bb068ca830a05281280208),(129,2147581998,20,0x1022468f1ad54a1d84d2830dcaa814d8f2c3838b96195ebcc99716dc506049ec54370dcc5e530e35298540a347941812f4cb5227468e99e9a3617a746d6b569548ec2cc8bc3ae0c9b316b1ad2c2cc8a812a859b506057d51d8550a344ad5ac554b0b322f0e9b24f0c3e34b851e1c724506c36aa914c26971e1d6b8906c269e1e5838e2830a05281230995993abda506291a26d0a8a396abe5235854186870ad2266940a18d89363c987164e5c3088f224488d32f567448d38798370b93a65d1a3c36b326123b0e291d84cb322ccd93746893c3ad0abc3c7074cb9acc7613ad0ab63c39a1c2c605092e906201090304),(129,100650,2,0x11a3c4891af5a7860e4a5428d373e39b1e6c48a372adc98c2e5abd6ad5ebcc9143308cb4f0c3e347110a3e54a1e44489a61c9cba62c19004),(129,114986,22,0x47850215bcd22b09bb77eddcb071d1832745ba36685363cd8a04251225dd543309dbb7eedab069e18326c6bc3a706363cd891440101373edcab7265e0260898106),(129,622890,4,0x468f0a342bd71d183561c2615830e3628d8f121cdcfb72a28b96af59956955fb48bc27c5ba36e85261c78d124850aa4189cba62c19002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(129,4292906,6,0x40b972e4c7109d127428d557245e957224c8d3074f57ab5eace94f8d1e93a225e1176a24e113a225617668d8a7a348bd327ce93a854e2428987241812d5ab529c447851e0c394dc91764dc89322cc1b3d5e9d7a73a63e387a4e489b846d6893844e489985e9c3a31d8b22ecc9f365691334889261c885200809397),(129,33653034,22,0x478502ac6856f36d2c26edaa16e8d9a1439b1e3ad8a0425129c688d9c16176a858aa8e0b0aa146860e6c78db6245100404dcfb122dcab7265e0260898106),(129,67207466,2,0x11e344891aeeb92984edd5835e1d38dcfb63c3863726d89372a50b17af5abd6af93ca6199ee46e11af063c3a7110a3e7930e2a509a22498b272e19004),(129,2147582250,6,0x15ebc0ad59f5c7460d68f2586577a17845ba36e851a387930e48309242812b567d69e183993ca6199ee46e11af0ebc1870d1e4c3910a28802222408a9380982260459397),(129,35132,22,0x11e8c0b76ae71ae584ed83868ce6da386e71a6784e393a64db030c0a3024408d1a176ec91a66a9d296e8674a586a383868c19a66db14248449140400b73edcab7265e053af4ebdcb8fcf1da870f9b62658182ac0a11b56aae4aa784ab02261b143ca8552344e8d7a77aa1c6468d9f6c78ab028c08b22648850a142bd2a75ea7d8c2e85353ad0e1f36698992b5df613c393e9e1356950a7668d9f626589526610896c78894a142bd77d84b0bfa9f630ba14f4e1d34db09617468d9f6264ada542999b646989962549984225b1e22d8a1240400a61c9cb86),(129,49468,31,0x11e041a75e8d16af4e996c78ab02858933ad3270bb16ecc9bab59aaa98d85f9b7a64eb030c8d1e2ac0a322c48989ad5e9dcb8fcf1da870db13256adab4fcf1ba468eb132c4a936060b3028c09112142857af414486c2aa43617874e3e98d85d1b35b243617468f182a4db16284abd7a14e852f9f630b438d8f1a30d4e9b2941f612c39b096137f3ec61bc71d1b34d8f186c509313258ad7a141f613c2e3e7d8c2f0e9c3793e9e1766cd363c60a55a0e3e7d8c271b1e6468c1d666db1424c4c9662549a11245010021a8c0acc0a3024408d1a5533512c25091140400b72adc9b72c9c317),(129,98620,19,0x47af5dfbeaa786cc2f81844b10245f553c2c48993d59f513c2d4894b332c3830f8d0e9a304c9849030896205a942279e8d7a71e993b59f552c2cc892b32ac3830f8e0e96284c9849030896205992227af3d38fcf1d762dd9a7664d9f2b7ef526448d1b7f93e9e1bd6b47d8c2d8a3d2a60e12a4c891abd4991234f4e193b7a52a14ec59c7665d9a367ed5c99584557d327b0d43856ae992b84abf3af8e1f36d8a5234d891e4c38b068d5af5fbd5ac50ec2f06332250e1d666cd12b76eedd98b060d39fd45e1a8d0a56fec4b0927850e2e182ab5528cc9113a2ccd46851f1c3576ed5ff8530bc3050e3324ecd332266f9d3679b9f6e547270cdcb17)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(129,557372,20,0x10285065668d96144b0bc3874a89bd5289611ce0e197429d1b7478d476c19b172c48c5db3756bc1834c1cd54470d78f418511c2f0e186c4930e6c7831f2d54b9db3663d770fb0a617478d56c1f4b0927878e1fbbbbec616c78fb4385831b30d4bb53a56ed2a1b846d0afaa89612f1db066c5cb12beff57d4c2dcb173ee4dbc3ce0d18395ebd8ef55309a726de9c3ee4c16aa5ceb12a6508922060d1b362b57b2fcd9f3c69a973ad0e342c56d5ab52d58b14e4e9b3d72b564e18b9db9c64a61e32c709519c64a61e32c7095726ce9eb070d5a8ed83362ed0a9e687291a2c6581260604a002c0890),(129,4227388,24,0x408f428349ab46bc3a844bc1871a95225194e9923b08e7479d1b7428d506946fbc3cdcfb336e0d3c3a65e0c38dca9466449922f42857a74abc95ac286e1787063a3c35a9d762cfba1468db13255a5d5af060d7874e3132c4a9342248946541a557874e30a2586fbeaa584fbc3cf063c3a70a94b76d848bc22d0893eccdb132449df7f2edd1ddf4f09542449b93226a7cbc22ce9f746dd1e7428d124e5c30183469d1a6e4d992e56ad1aae4e992f92a9e16e5cad2344c4b022c0a302480090),(129,33587516,19,0x11e041675a64e1b55f1553c2c0a15767cc3b34ac50b375eb576b6aa4e17a34e9f3cc8d3030c0a156458909af6b258ac395c5613c9870aa4698186050b312ac09112142850af5d84d2c3de29e1358b09617469d8b367cab62c50c12af5e850b4c2656154ec59b1593e9e1766cd186c78a5a54f96561162991a6c7999b6c5091f4c38b312a8449140400868d5aa56ab53fe2cc2c0c3c1870ea002c0892207aedd98b061c1b02b41d5d530bc38c0c093cc0910a0d283c30709202006a913a51b9f1cdcb372a9c317),(129,67141948,18,0x408ecabd0af41c30aa585e1d398aa9617a74c983e518912a4e85070c248e1d184b095ab5fe7d8c2ccd9f3ac4a93395d895624cc986c7930e42248b62858332a146834bef0f3c3a70c373eccd996e54a33224e854bfae69613b4cdb73ed8f1c6e548b628dc9964e18b8183468c76b66bd67e78f9b3a19b972ac8b13b972e4d5a3461e726ced8386581860504b02280090),(129,2147516732,18,0x102850a3463b86154b0bc3a72cd96144f0bc3875d0a12e8d9a6c583372e54994315e3d0aee34612c272dab74285ba3669b1e2a61b144c38316b39b0961b6add0a1668c53365e3d7a155c5b56c16561149873c18d8f0b666ce1d6468c3628598950cccb9342248d0a0c94481c37ac481c2f060e7879e1d384ef54a0385d0a1ce8f3a36e0e1a8ed83362e58c14af9ae961a942dd2917845b83461b1e38597512c2d8b553a5299b4e18bb12ac4991a1423d3ab8aa9e12a4c34664d2c512c2f061c6e549b4a944b0b72655d0a7070d0e4e18bc76c19b172ce4eb9366148d522ca212224c818372e5c9ab468c3c76ad1a356b5a8dc5b6615c3070a3cf469d4e1991a666d9162664bd9d2d270bd1a778d15c2f4ed83466a162a7181860504a002c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
def b72 : List Entry := [(129,100412,31,0x478106bd79d6b2a9ac372a1c6c5091a506065ca8d0a1c506140c154ee6972b8463f3af8e3e346db146c48f261c58ad79d6a93224694181971e68e2385e993b6a91a6c48a1c506140c1556d5c9958453f3675f1c7c69b146c48f261c5a4d95b65418186de9d1ac4c952646757af66cbf3a6f14c6c2ecd99b554236135699927668db13244a93b4d893e3458f5ab572a512c25093e387a51a4c5872830a0628142444890aa45cf9585d1b306a71e5c3860aaf4ebd36b6aa4e17a35c993ad8a122c6cad7aacead8c984f0987668ebb326db122859f553c36a64e17a34ed8718b0ae17a74e187668dd132549a12225008021a356acc9a7ca2584e1a284a93224f8d3f3679b956e4c7372c9c317),(129,114748,24,0x408f2242cab6aa6612af0ebc2872559ad9573612ce8f3a246d69d34a45a93235091123154860c2b0d6d262b0967879e143832ddb6e7c9a122a46ab36a4c89175b298ac34f298bc28449116e8db73edc9967479d123428bc890b2adaa9984abc2872559ab4eb553c24dd122a6d69d34a45a93235091123154860c2b0d6aaf0ed42a59e1e7850e0cb6c2656142449ab36a4c89175a9ba37489967479d1234293970c060c9932dc9b32355c9a8d2f08d7264dca342c8a812a06281480088),(129,622652,26,0x47ad1ab34bb772c54c265a911ad4e957c70a3e3e38f17ad5eb64a0d872506c2f8e1528f871f3c9cb86a45a041935225e1172ee3a3ce4e9be2a2f08bb070c919d3277090d85b163c7032ea923b0be2c7abd7a923b0be3c7caa72e98b061d66144dc2c6dbd3e54e919d5d47611ce8f1b52646ce993b8a8bc2e8d9e38a4c86943948d16a060992add1b16e0ca812624c19371d1eb07150e503069132e8daa16a04a830284489122ccd5a34ecac6d330a91ae0e0e522ccba3ce8d8c42444989122ce36d78548d522ccba363109112e8c0a4020092),(129,4292668,10,0x4091224c970c1a561787560e3966cb061785e1c2275d1b5438d0d1630c5996ac59b716eb60ac36665bfad6309f787873c18a469d164e5ab166ce59a7489ba24e8f1d746cd1842444c890c185619981f0deb53300e17245c9d36c8937267cbae0cb8f0eab56d3224e4db12644bd42af0a3c3cf0e9ca74ee3428e4eb12a44bd226e893a3ce0e3a3668c0c9922de3595849b83460e5661586dae6c2b830e9a746291b2cda9168488932060dcb971a352a50f1d92b6c44dc2f4a9d1b3568d936b878bc2f4f9e54385b936f46bd2a76c1a327141822a062002a0488),(129,33652796,21,0x11ebd7ad5af7afa585e9d38ffb7d4c2f4e1d766cd14256ae4c6c22a54a48b1b08b11724361144a54bef81b0a830a060911ddc361156c5be386a55650d8453b16fcebb346e45ab52d58b5024c12b9726ad1aa049828fce9b400442e18f8e2e14f8d0e3c7c9dfbd51a143875fdea8d0a1c953a4faf9b846a002a048c11956fe1744853b16ec99a377a62ce2d330a830a050818f469a7a70e9f956b4615c3334798c2f4f8d3aa06181132e28302270c155df1fa44cd362550e36287930e2c1a356655af5fcd23b0ba146da9d3850d12b76e448a982f098192842a142df1c3549912ad238a94c221d186a45d0a28f8e3a246af9d3679b9f6e4c7270cdcb17)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p72 : b72.all test = true := by decide +kernel
def b73 : List Entry := [(129,67207228,9,0x40b16644d5a3461d38e2cc896ac58aaba30ae12af0a3c3c30dc898a948b1b568d64e19b96265f4b58c2f46951cf0a0a7879e0c3a70c4c9121553b75be5617c79b953e5f1acac24c70a726cc1cbb8da6612b22dacac22afbfaaf0a372adc9973ef0f393660e0c90e4c4d187548d522cca12206e5cb93273ca0d85b160c36da89c3654a61aa63b0a60c586ca1638a1e3b66cf15c3878aa1c22cd919d3b8b46c3c696e12cf0a272e18f5b6558474e9d5de954e5c33d3e7a60e1a74e5c99c5b5611ca469db070ca830a05281880088),(129,2147582012,11,0x40912244970c1a5e160d2b0ac1c6de1d3966cb061785e1c3a4550e746cd0d30b2b0de9982f0965c1971e1d6922cac3597061cc960e1d122f0b12646a152cf0a127879e1d38c180e160d0708dab8aa0e12af0a3c3c71c9d764dc9137d985e15439c1c746cd193030548916b0661bb674b55c2f0a1b2a7269d3032cd99932ddac2786d612c3a5ac612cf0a1226f0f2a3438e4d1874c2b362948d424549912060c95766c1a5918560c38756f269784ea81862a44bc2ec99a3766c2db11370bd2a74e1b5469418543940c14355dacd22f092764dc987668ddab4fae36285b848bc3df05e1267091e9ab46b93aec99b543940c546941814648dab16ad4e7921b0b62c1aca92c2f8b0e2478e1b993a77150d85f160c78e4a1c6948d5031418526540a1280088),(129,100652,20,0x408f1a344bb469ffaa984d99aa44edd5835e1d38d893726dcf8c1cd8f372a58bd7af5df553c38aa0e1b38b0ae130ecd093732450cc231e8d7a70e9fa2658912656d2a154ebccca43308c6870a91a44cd3624987363c593970c063c6bd73550ec2d4a9d3f76ed8a1b8469fff5530bf3e76ec1bb71e60dc329d0a34e4d981a25b9332d48b73ed4e953d766d8713844be3c7f5b0ec2f0f1d9835a15383a75cd663b09d68547363cd0e1648310012e90304),(129,106796,4,0x478d61c261a973fb04c2dcf9d2a7af58a1d85b953f46ed8ea984eb73e4f5b14c2468c1b963cc61a6e891a726cc0932dcfb53adc9b52254f149872b54accadca16e8d9a6e4c92e14dcf953cb0e2428307516376fdb7c68f699a384d9cb74a25e116e44b93676eb43954e9432dcf916e55b932c5ebd6af5abb582aa64e112fcdbd32f4e1db963eae13971c3a3461e9c3ac4cb336449923e7930e4830aa42898b272e19001),(129,114988,1,0x11e3448977550cc276fddbbc526e1786248b522469936f0e9c18dcfb63cd893726dca942c5ebd7af8a6361c551b0de7a71f9e3aa853b16ecd1b3f44cb122549c4a8b1aaa6998508962648d754c070b1224de9f7a656893a34ad5ab5ebfd69985e8d3ef0f2112c4c932275ad9afa3eae17c78f9b624d08962648e969985e8d7a7de1e3a54e0cb56ad2a717df60ac27de1d394940e17245d9332ac48b1460dd3af4ebfd93f85a9d2a46f1c3e6e91334d89363c50b272e19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p73 : b73.all test = true := by decide +kernel
def b74 : List Entry := [(129,622892,4,0x11e356accae3a30f8e1a247a0d1bb76b5891d8493e3c7ce6b6a9875b6cc271c9b7260ed8a1b875b14c27548b987069912c75511c3ad88e13954e992372eadbb8d86e132246b73e79a9d6871a912a52b54accae7f52584eba30b851a24dcf953cb0e242830755a306e5c9ab468c3dc696e17a34e3930e4d8932758ddba89a261583069cb9fea8e13dae88e138e4c3936e449d3246eced663b08e4832a913ad0e363c51b9f6e54b17af5ab576571d187c70d1f3c987241848aa42898b272e19001),(129,2195756,22,0x11e2468902f53beea88e1c9a530b93064e91a943b0e55a98550b146cd5fbb6ac1a7860c9b5835e1d380460e6c78a53a306d5ca871b143dc655e1762cd3930e4e89326d8dbb79225e1ca147089166ad7f9a384f6792384d3930e4eb9126cc914004244b97ae5b33b8560d3a386543811b146c789373edc997811165cbd71c3ec1985858cc2e8930617845ba146cd187a656893e76d5cc1984c6571984d36253851e1b7ef5faf49912266ec1934f0c1d7fa3e661f747f08d37a5a6617a34e9fb4f0c3624f8d4e14f0ebe3e78e0c993a65abcf9a5613ef0e98a6b6bbd3e75089234899a1a28e48a1986d7194984d3c307063624d8f144c380a72e98206),(129,4292908,19,0x478155a55af32cfd6a9844bc3178d0e7a35e0c7a64fbc3c74e14b7be29e13f62cd989331b4ec2d944e1562c50e7878a4d18f46897a7ce9c718b0ae1c58570bc28f0f3d3e74e18374b1553c38a60e1b37f17d3c27dd0a7478c093b7ecdc74c270ad1a338c6bc2704ba30ec5ba1475d9f7478d923544c95af66cd4685223c18f0a3c3c70c1d9369c5a94f871e38632acac2299921aec5bb346cfb12a844b132440dcb972638a4e891a82e48b912e4d991a60e9eab56bc9851270897a35e993e748d42a712144c390014830206bb76ec48cb070c5b3a7566958548b14784cc1cb0620021069c3311a447830e148346d5ab795a9e1fed4b0929a3148d1628f52e2d770dcb9c6aa61287968c1b60e1234e4c3936644eb92386d39306691a664999b22800843a9c3373edca97),(129,33653036,19,0x11e055af9629e16c48b14a256bd79912950dc2b5e9d38d8f141afef5a7860e526448d1da8d8a3e387a52a14ec5bb34cc91b187d30e2cc4aa112440d7ad5eb5c70634552c2f4e9cb8e8c3e386891f400530e3c55316485120c081a346bb7660d397ac384c3ad87612871eff63b846ff60985e14397cd9e3b5161c485062002dcfb72a382270cdcb17),(129,67207468,22,0x478112657af49b12267da156c78e14a8b2e5ca9984f5eb9e3309e7a7de995a24e8d2b56bd5fad330bd1a844bd3244f9dbfa3eae13fa5a6617a35e9f3a56ae972b84abc3af8f9e394ebe521985a1c2a469136c49b1e283130e02982068902344bbae4a613b7560d7874e3624307363c04a516376c5fd11130bc18e449e726cc342872dea897845b912e4dd52874c9140042373edcab7269c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p74 : b74.all test = true := by decide +kernel
def b75 : List Entry := [(129,268534060,19,0x478155a64a2785b122c52235b55330e2a83856891a74657c55530e2a03871b54c225e8d3a7f2c53c2d89162944c95af5e2555992c661cae3309e706291ab2e0c3234ccdb63c4869d1969c18a469b1e6c48a1f626530e2c844b12a440d7ad5abb5d154f0bf367747d5c326d849c225e8d3ac4cb33644f923c55316485130e4831001081a346ad5aac1a3c3c961b069c98666cc893acc8923d76c754c27660d4830a373e3900108dcb372a9c317),(129,2147582252,4,0x478d5ab546571d1834dc995b12130be347091ebcbab5c746090a35468c1bb6286e11babca61e355309a7261c9b3a24c93d54470ddb143708d3354e91a306e5364e8d12726cc0932d4eb726d48953d36ed1acbac48ec3dd8761342999b25c58ce1e2c3b0cb562c533246df1a7860f13d6c8709132275b0ec2f0f1d9835a153852b54acca5d4913878a92c2e8c1913285ae14e8d9a24dc9953cb0e2428307516372edc651370b089b87244dc268c36247960e1a334444c327444bc22d60e583461cd51130dcb5ae48e134d891e19ae88e138e4c1db9a668e138e4c5324e4e9bb9a428e138e4c393ae4d89b8d8f2418d0e553a50c916e55b932c5ebd6af59f5c7460d35836aa4e17a344bd32774792c3a38ae1b3c690e11275d1834ccdb13244e12267930e4830aa42898b272e19001),(129,8421662,16,0x59b366c5ab50144e1562c530284afbf3e78e5cb90184e15a346302452fbf3e7bfe20c3c404e17a34fdf7c7cf1c3424e9ba6cc9d1a5a40c61a870b158184f0d58154f095ad02c9e12cf0f1d384cdd3664eb6502d84b3a3c6dc1c34c0a302462d5ab572e406158570e18778812c38c09e127c690612c70530287895ab54ae5f7e7cec7baa9d8b7c38fdf7e7ce856c19a1529a408616850e16c604f093147ae5cbefcf9e3bc670613956a718c184e322c7689526c0a1237c40ce1b9c40d616048a7fc41862f100b842bd1af4a9f3c76e7fc4184f7fc4184ebb3eec5bb266ec1c354d993ab8c0ae12ae4e9b6051c1c6049c1a3066d58b56a95680a1b0ae1c1989527a405617c38b0a3c70dd9b372e406138568d187b8811c39409e127c690612a7049db972fbf3e78ef19c184e54e328309ca459895266cd5ab9c6706138e4e9bb9c40d61a9c650612c79c9b3b60e1a624d89532c0c3028c0911),(129,8423454,24,0x1023d56b5b4595c25a9b3277df9f36f0e1e3a543566d574595c2569b3277df9f36f0e1d3c593860ac0a3024c08908f356cea4e3708ea143ca4dc2508ed49b85b1624f0e1e9264e8d0d3974da4e3708da143ca8ec25096b51d85a9522f0e1d9468f0e4e182a814a04a81880808),(129,8429598,24,0x408f59b53664eae8b2b84adf7e7ceba346cf160b55ad3664eb4ab2b84b5f7e7cf39326ce954e1433028c093022423ce5d2d58ba1d587612563076172648ba346e61c3c382cb562e75ca9628761287661c4c58750a159b162452853664c952ac49b1628e4c91befcf9d7468f1b4e1432818a04a81480808),(129,41975838,24,0x1023d56b4eb62b2b84b5f7e7cf1ba24ce950d59b53664eae2b2b84adf7e7ceba346cf164e182b022c0a3024423cd5b2e75271b8475f7e7cf1b922ce8d0d3974b562e6d271b846df7e7ceba346cf0e4e182a812a06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p75 : b75.all test = true := by decide +kernel
def b76 : List Entry := [(129,276856862,24,0x1023d56b5a9b3277df9f367aa163a543566d569b3277df9f3676a153c593860ac0a3024c08908f356ce96ac5df7e7cd9e9838e8d0d3974d96ac5df7e7cd9d9834f0e4e182a818a05281280808),(129,2155905054,24,0x1023d56b4d993ada2cae12d23a615c22b9615c225e1c7468f39326ce950d59b53664eae8b2b84ac8e985b08ae585b0897871c993ae8d1b3c593860ac0a3024c08908f356cb562e75871b84750e9837092e58370917871d1a3ce4c9b3a3434e5d2d58b9b61c6e11b43a60ec24b960ec245e1c7264eba346cf0e4e182a818a05281280808),(129,8423694,20,0x1022458916cdcdb15709e33656897a64e8d18d0e342c54346891ad5cd725b09d356970a7c68f0e18d0e342a593860ac0c3024c08908e903240a80804),(129,8429838,20,0x408b1222cb55346615c28d2e3c3863438d0b062b1a22c58c170da5c29f1a3c3863438d0a964e182b030c093022423a40c90284),(129,8487182,12,0x448b1229830186f3e30184fbc3cf0e9cbd91806134d89363cd0e16bd52806134b852e3cb0e262c38a941a1a3448c60a061baf8a0613ef0f3c3a72ee260184cb522d4eb43856ed2a0184cad12b4eac3894a8d2c507270c163a40c90284),(129,8945934,20,0x408b12cc5b31168c3a344d132d0b062b1ad46b51170c3c3855234d0a964e182b030c093022423a40c90284),(129,10518798,20,0x40b366cd8b4f0f1cb8e984e15a3465f7e7cf658a7849c6889c2bc1819a167878e1a1274dd3a56a246b4b850e18d831e6870b718a9878cb1c25bfe31c279d9f762ec1c346e89332c08b030c09108e902a40c80804),(129,41976078,20,0x408b1295389178c55c3ff18e17a7ce8d18d0e1b35449b42c18ac6891ad7192d84d5a5c29f1a3c3863438d0a964e182b024c0c3022423a40c90284),(129,276857102,20,0x1022458b12cd95a24ef18ab85e9d32306b42c543468d12cba60b8568d3b6ad2e147ac1a32307342a593860ac0c3024c08908e903240a80804),(129,2155905294,20,0x408b12245b3ee2ae133656897a64e8d18d0e342c18ac6891ad7d92d84d5a5c29f1a3c3863438d0a964e182b030c093022423a40c90284),(129,8423706,22,0x11e04284aae68b1584e5c5c31f1c3cc89b0223853030c8d302848850a1418511c3aac8e17878e6b48b8648d7225c9b3262a9d6a548949d54c7611d42866c2386de6fb185c9d7c70f99a66cc116c50f322688532344901004160425572e2c61584618d162b09cb916e5c6158460d3ad0ab030d0e14b93863a30f8e362878d0a94a853234d8f124c393852098106),(129,8429850,24,0x408f4286aa0b875445c3ad22e17224c96aa75a95284634e9cb1e1c18d8a1e2d59850ec2b9e0c3852a4c7830e6cc2985e1c287ad6731d84dd0ce6630917c71b143cc89961d1ab2e50e330bc3830a3a3c3991634885120b42952a0d273c18f0f1cb32a64e11379d9f7478db53ac4c95224d30e4428d144c591124e14302850aab5a559d1e35a4aae12c74ab028c088a4e143302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p76 : b76.all test = true := by decide +kernel
def b77 : List Entry := [(129,8438042,18,0x408d1e12aa356dbeb1586e2c18f46bd3878fe7495855893674ce8b1586c6989584c9ea870a8b14c8d05644cb556b66ce6a8d871546c24cd89c551b099b8d8f543858e954e1433030c0a3022423d4a1528569b6304e172644bc18e8d1e3071a9d4a348956946851b579d9f3665e1e6468c13cd4470dad7053098666d91a2754e913942ecd536544e11625e0c3979e614c27a6da726c4bc18f0f1cb8b063a3ce0e1a3261a9d4a35a912a52851a0e2d6733184d996871b1e3054a5baa62f08ba66c8b226c8d1644282a02088302),(129,8487194,30,0x47950b6180c2d8b1235326c5d2e030bc2854e9cb86030dc50186e3a30f8e1a6c51b122c3670c150b6480c371d187c70d5628b86124c5970a1d2ad52fe07b0bb3e4cd8b976edd3e206b0b93044c9fca04f09313fc0de1ff883099be76cd7013844bf3af8e3b327ffca0c2ecf937460dd501787faa0c2ecfbb266c59a4449316442930e041a3428d0ae74c0184c3628f8e2e18e8d122c287469cb3480cc2f0a1cbb76980cc264fddd29830997c7de1438b4ea52ab448d196e04cac24eb80ac26ed5bb74e980bc2e4491327f2813c24cc5dfe983099fe98308dbe76ce7023848bf3aecc9fff2830bb3e4d589362edbe3f489ba36a859a4448516ad4a04c2c3698502c2f0e18364ea802c268a5bb72eddac604f0b92260c893e4f3812c377fc60c267fc60c256f9db35c04e112fcebb327d991266ea80bc3540961fea830bb3e4cd8bb6f8fb226e8dca166894d00586de734184db226d8a127c71f1f7c68b52ad6e0513c2f8e1f93fd7061767ccd95c1846cb126ca13b75cd06136f8fbe385970c542d112546850e049c305),(129,8945946,24,0x1023d0a0c75445c3ad28e11ae4db912e4e996a54a118d3a54e59512951af0e0c16d8a1e2d59448ec2b9e0c3852a5891d85e0c38c289617870a1e5d6a660ec332c7617850e1b19528389983b0ccc198528d18d4e992255f1c6c50f161d1ab4b5d5287617870609746e50b28e8f0e6458d2214482d0a5418b47070cb0a238673c18f0f1cbd2d58b7225c9b3ce0e196a74a914c3910a345131644493850c0a142aad69567478d698ab84b1da264ab028298114e143302480110),(129,10518810,20,0x408f428526959e1e38698b8616470bc3c7324d1c392c8e17478d9a274ad30a2785e1c3c4efbf3f769502c2e850d7c7cf383869c897275c9b32588988cd172870b8560d196287617831e187c68f1c1d3ad5ace63b0b2266cc0e6c7991a2c885120b4a8349cf063c3c70c261c8851a4e153164448302850a95a6c78b52678d69e1762dd1e3744c93b8b2e94cc2346261cd8f343858d3022c0c0a4e143302480110),(129,12615962,24,0x1023d0a0d274ca1d8473c18f0f3c3a71a95284674a9cf30661787060b3d6974cc1d8684c91d8599322f0a3c3ab069c186dc4cf318667d8c27e84cc2984a392277a998c26ccd931d85e0c387874eaa63b08e7479913746cd2214482d0a169e614c2f0e1e6939e0c7878e5d9585308d9cf063c3c725ab16e44b126e4db83865a9d2a68a114c3910a44493850c0a142aad74615c34d993746cd698ab84c9da870ab028c088a4e143302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p77 : b77.all test = true := by decide +kernel
def b78 : List Entry := [(129,41976090,24,0x1023d0a0c58511c3aa88e1d56470967878e553a4da952251c4e5d59858ec259e14583460e9d6307611cf063c3af0a1e391ab5ba9f3b09f644e50b746ca0e747991634885120b4a850a57a73c18736614c2f0e1e2644a261c8851a4c593854448302850aad2a6e8d9aa24cab022c0a0a4e143302480110),(129,75530522,18,0x1023c69d42750cd8330bc386065336c89916c50f16a942b54a16547617830c251ad4e9c3c44ab4a943b0ed52984f1ca125489a98530ae7831e1e3864c251ad4eb52254a50a354c7616c78a94cea9b091644cb4a163910a0a88302b366cdcbefcf9ea31aaa70a1991627c684e17a34a9c126cedcb972a4684b850e6c18b7189985e8d2a30f1db070cb030c0a302280110),(129,276857114,20,0x1023d069418511c3ab0a61d54170eb4a98469a7225c9b3262a9d2cd4a918cd2838a985309a6143b0ecc2984f54a1d85d1e3464c353a946b5225474eb53307613039b1e6468b2214482b4a14a8386144f0de767dd1e36987221468c353ac4c9322553854c591120c0a142a569b1e2d66cd996ac5897478e9bb064d3030c088a4e143302480110),(129,2155905306,18,0x1023c69d42866c238652b7224599a66d9132261b143c5ab5eb4b9e0c3070a54a15284d60e270b93225e0c4a35a9d2254c1cd9e530ed61d85e0c7860e143d6ad6731d84d98a1433998c244c3e38d8a1e644cb0e8d6e5d0a152876128e0e3a3c62854a2385a9528e4c1112673a8ec2e8f1b644e50b1cc8b1a44282a20c0a347851a8d5b97170c3dc68b617c78e1d3372e2e187aa1c2ac898e141591a2d55ad9b3634549c2f469cb9a66ae138e8f3a14c89b22c6849bb98aa66118f46bd3864e954e1433030c0a302280110),(129,8489226,4,0x47851a14658e2b0dcb9d305613075f1c3d72c58ec271d1e3494aa428589251a9060e141614a9d738d9cc3ff1b613b60cba36f8f9c7460f1a24aab52b932b0ba364cf5c89c2b0ba3071d1e24685262c90a261c906240a19002),(129,8495370,6,0x102a5cb971c427449d0a358caae17244c9e3a60ac29d2b8dacc2e8c1a3c4ab5d615878bacc2e8c1a3d124561e2c8b0ba306890a38906262c90a261c122445916f7af9984f957875e1e389870c4c58a2224885200809385),(129,8503562,2,0x448b122c4b56ad52614330bc384cc1b3d528661e2a6b0bc3cf0c1c942cd0c2a885262c511121a1a2448cb2ed2a198568932b4ea52a36ed95a246dab488512b068cbc30f0ebc3cd0a9c2c30a270c15004),(129,42041610,2,0x112246891ad3830b1c1616448d5a7061112546855a7061b127c6970a3d77e7c5c27de1d685560d7878e1628386058916245b4f286617870f5eb0f0c1cb94330bc3878d152898b2224346261c885270a19004),(129,75596042,4,0x11e3428d0ae5c7b73f758c262f9b32f8f9e3b62c7617c78e122c94aa428287251a90605b932e547cf4f953a34f4ead124561242a6c5ff47b0bd3e54ed595537095fec7b0bd3ef4a9d1a78e262c90a261c906240a19002),(129,276922634,18,0x1023c6851ac58ec3774b1dc275f1f3d62c7617478d251a9060e1494aa428582ca9d295f1b1785d18122dd1b3c6a248ac379ff113f85d183a7dd1b7478d0a483130e48513164814304891a2465d6ad66c1d84c5322c899b18d8f0e442991a28582a00888302)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p78 : b78.all test = true := by decide +kernel
def b79 : List Entry := [(129,2155970826,2,0x11224689196382c369c5acd83b0b226e4e9b326097d51d84d5a716ab616c2a85b93a6cc98444951a156bc602c261b127c6970a3d77ee05c2f0c197875a155835e1e3858a0e18162458916d6d73d84f5ef786b0bc30f0e9c794330bc3878d152898b2224346261c885270a19004),(129,8489240,2,0x11e0c58316d5ae582709b317aa7c9c27ea349c37544e11878d4eb7fa64e1277cdbd3e7968c3b4b8a9ac2e4db930698933298b2224548a61c3510a121a0ce8d3966860b85e1438898161b2f0c1cb569c9b3155216134658e74a384cb2264969d1a78b0c5d51c2e1b2a3b08d3d26ed460b85f385c2f8f1c3f6d42e13a66eddb9552a6129552c61307ccac38b4e8d1928d0ead1ab34d6c530ae1870f2a3438a316cb22561c964709a9964708e3daa22e1d694708daa74a196d92c561ca65b08e3dae42e1d72470eb95384c8daa74a52344cb22242a4cdad1b3a92c328d53363910a257166931984718a870b312631a9d32d4a251a548a99d6984e11951c4e1b6a2708c9468746ad5a933fd3270bb3e6e14c9c2e4d9126b861e5468a0e9d338289c2b144e17850c3e3ef8d1c3cb1c4e1bb6cc4e13af8e3e3e7951a1d6984e1b662708e9a7461644485199d1a751a3926561a468c93851270dce2c8709c7260c913c591121571a5932984b14987072d3a94aad18344a70c15001),(129,8495384,19,0x11e0418b054a659386d5ae58270983cecd1b4c3910a16c4c894c58aa224441426749526503855891698716ad3070cb12ec59a362aad569b58a617831e1e3875b16298ca0e1c65570ed8cb84a632ab85b142c268992a4a15bb366dbe99586b3ea2784a262c39d1e3e74c1a55493161d67faddc2ecf9d7460d1ba532f0d2bd7525613cecfa61c59d9a362c559b36e960bc22e5ab16e851a307599b24c4ca112c4a91400808681059a94c90b0ab142eb4c9c2ec599371ad5eace270bb167cda9b56df4c9c2e4e9f31fd64e1767dc983666a4cbc3fd44e1767dd99362cf32343910a6458909adaa82e12992c2e1d7217094a468b56d325b0966a50ac6b56add4c17845cb562dc893260f3336c8d0e442991624441428d0a359a532b099b35b0561315d2561326e94cbc367aa58c260dc9322ee7563184c2e18f8e36287991a1c290892c94a924245002029c305),(129,42041624,1,0x479b166e2603861629038531624b850ea24d671a1985e18390994b562e99b5c78d262c4970a1cd4a312644e95192a14a9749c6e1b9b52a612832c1c7461d1e3669316243955269586ea4ac230d5949b8570c1c2a48b1b16ad594d261c4c5872aa75c4561255a6561266acad4c298b0e966c52d1874a291636942a54e5ab166cd261c28b32c554b0ed8a584a1ad31570b628589512655091121a146851a6ddbba3eb61fb87f0bc3178d14387d71e196f14cac24db48ac38d6561266e974ec3652761394ba661b695b0bc287060b7af8e3e3e7adfdc3f85d1e3ee8c3a36c89aa1668e9624385252a848a51a844a70c15002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p79 : b79.all test = true := by decide +kernel
def b80 : List Entry := [(129,276922648,22,0x11e036a392c9e127a2c8e1d325b093227aa15a39289e127aa88e1d7253093aa748c1a34ed4b562c55834e4c1b32ceb4c9c3926161562859ba4689b53a946896a44a949d3964ad0c2f08b5a25b141a30f5ace63b09ba39cc8e12350ab6287873234885322648142851a6ddf9f3309f5c78649b2e0c2a342ec58ec3628761296ac661b54330941961d1835fd8ee15c31f1f3c64ea52a8488e14946a11249002021604a85562e9497846a11246a156c5090b9b16a4d554d993966cd53664d59b52645b63c75b12285509112b6c34ac36526e11676cacac2a45891ab2e30ac375266117598561522c4ce3c3460a4c393850298106),(129,2155970840,6,0x1020c58316f4ead6bde1ac269e182830e5ab5cbcc613662de4993849b6893872ac9c24dd18375345e1a912f0d499784998cea470bb266c59a3d2bde1ac2e4db9306948b3339f5ce5e630b93260d3528f4e1e5a30ea62c88915229872214344829b166acd0c1b0d42cf0a1c852a5c9e334b0b930ec99936695e691786d3091784c3b32ecd13362d71e4c5892e1438e95192a14a9761c6e1b8d36954c254a2c3831d187478d9a4c5890e54b4d286c36e934ac266b34ac26cb2669586b34ac26c9c46958491db8a1b0dbba92b099bab2b09bcae2b0932d7445612538f0c3572c50dc25261c5c793165c3070a570b3a4bc34960e1664499236b69341c34a26e1a4d2f0d269585d9a364e994dc25489dba9070dd497873ba9c26eea4bc37525617668db12a4c8ce3c32ca4dc2b860e1524c8b1b16ad5a2cf6513c2d8b1295656a614c5874b146c9ad18a4c9d28a458d950a55bc5a4b0e2aa585c9d30a4699ceb4b09bc5a4f0e2aa78714c9c38ca9e11a74c635ab871ac9c38d72e11a75d183744c93b8e8c3e38b86562878d262c48753b78d7161324b1ad3c24e59b1535addb2f0c1c2832132b2916361a922f08e7478c6690d873a92c239d1e7460d9ac532f0cab5b629613d8b09613039d9a364e75aa99846363c987362858959a71309617468933c624f092266159b1475499523459542444a00405385),(2147483649,142639254,29,0x5ebd1af5c90ea836284901010b850c81732696c2b850c60518122172a68ec2d8914404140c50284183418b0e9122055e6d27091785080c134284de75470897830a11404044d815581460448281025e0c30f4ca50af4abd1a71f9e),(2147483649,142639382,7,0x17eedd8a942951a7af5e8c983161cfcf1dbf4a93394a8523160eeb132c4ab02844990651a406194a8523160c9d5d2057095604581860508127c69f167c38f51a2ce4a9128c583bcc8d322cc0a1226418c6881864a9128c583275b4816c25981260618142045e997a55e8d7e78e9c),(2147483649,142641174,28,0x17e52a15499464c1a187a141e1828cc883e922b08a264901010f8d3e2cf871e92a44d16315285861e8507860a33240f9449c224991404043d32f4abd1afcf1d),(2147483649,142647318,12,0x409121658b97b268cc259812286971e1d7ec29bda184e12ca870b7a55e1434f4c9db8c2b0be34b871e382452cad7b258cc268b565c19f163c3afbc3af0f1c60518126044c10a142858b12e9b3260e48b3466fbc3af0f1c5024a1222a05283080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p80 : b80.all test = true := by decide +kernel
def b81 : List Entry := [(2147483649,176193558,24,0x17e0566d4d993ab8acae12b1d3870a0c3166045814604884e5d2d58b9b49c6e11b1d3870a0c30e502540c502901010760556b4eb62b2b84b474e1c303a24c2956045814604884d5b2e75271b847474e1c303922c28d502540c502901010fce9e),(2147483649,411074582,24,0x102fd56b5a9b3271d387061aa160a54f566d569b3271d3870616a150c59f9e3ac0a3024c0890bf356ce96ac5c74e1c186983828d3d3974d96ac5c74e1c185983430e7e78ea818a05281280808),(2147483649,142639506,2,0x142850bb76fd2a4f8d16624cf192ac288e17265a953b7de1e7874e18284674e59762dd96ac5ad12642951b41e187851f163831f9d3d7aa98ec26aa6d32984a3e38f8d1e8c587220c881a21449010),(2147483649,142647570,18,0x102e5fa37991a64589bd32f4a9d3972ad9c59570997c58a9c7e74f3030c0a30224275f5d7a638cc25a83c30f0a1c187474e5941e187851f163832a58d985309828f8e3e34f8b0e7e74f2214883220680802),(2147483649,142655762,16,0x10a142a49a95650d8518b261cd2aa5394361461c98bbf72e2caab42bd2a3463022e0c98fb45b09c3af8f1abd72e2cb2b44bd323463022d0a9d6060d3438d8f142c28303b971f9e3b56ce2cab84c95a37991a64589bf3cf4cbd2a74e3030c0a302249002),(2147483649,142704914,28,0x17e3464f2a02c7c22e94098f849a224282ca462d10a061c1269450c061141e5528132f09316881a224885020cf8d3e2cf871e8b266d5628963e1460c991785060b529c91c0c30123e1041a1664818519324ac523040c5890e964ab2c5030c058b8410a8598a061464c9270c8c103176922e1121c2bd32f4abd1afcf1d),(2147483649,143163666,2,0x142850bb76fdda65370b912d428d3c64aeaa2385a953b7de1e7874e11305274e5976ed4a1d306616468c16d94330b62c50c951b41e187851f163831f9d3d7d75ebcc8d16a0f0c3c28b069c1876a6ca2584a3e38f8d3e2c7872206885220c49010),(2147483649,144736530,2,0x50a141a5ebec288e17264e9a70c288e1bb4b0a6172246937274cbe1cd833e3478b5f7875e1e38508989d3965da8d0a58e98330986468b191b41e147861f1a7c58e0c7e74f5f5d7af32345a83c28f0c2c1a7061da8d0a3e38f8d3e2c7872214883220649010),(2147483649,146833682,18,0x40b971f9e3b56ad9b49170890af46bd32fcf1da854e3028c0c30224274ebb756474e1e5ab16b44851a64acaa0f0a3c302df1a3831f9d3d1e67cec2ba6385c2b468c3b76eddb1d4cc6130546997e75f1c7c68f058c1c7220c885220680802),(2147483649,411074834,24,0x40a142fb4614470b0a2386ed2c2985c891a4df0e6c19f1a325a952bb2b0a611ac4c937c39d0a34e29312665f1a2cd42953cc288e17265a953a508b8bf2ba60bc22e86cc2984a4b562dc8922f8b0e3d3af4cc1d84b0e7e78e999d53e7618731c3e10ec89ca16759161ce8f1a4429106440c902850a156a4e8d1eab563a70e15f9e3b50a96605181114181b02480110),(2147483649,142705040,1,0x10a1424d7a1dee341b0ba3071b1416c899a6c78b5fbd7b8b06c2e8c1c35726d542444e960b842bd32f4abd1a71b142c7570c5c78712141a6cdaab1a5e994330b4a1985b125c2831a2c39e1c2966560cc261e9c7a64abf3c30ed5a356ccac2984c3d385118b26f4c9d8a546a122844a10a0d002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p81 : b81.all test = true := by decide +kernel
def b82 : List Entry := [(2147483649,142713104,3,0x1027569963b0961d396567851f1638329566969c30a27858913260a94462d18726f8e3e34f8b0e7e74f2224885220c0afd5697af42859d6a61644d50b242a1573a98550b4c1c5362418d0e2d65e187a64e14b2e2f5e8509d12153cac610c5871a31143bd38f4c953b56ccacab84c957e74f2112842a12280101),(2147483649,411140368,1,0x10a142bfb5c3616c5970e3d7af4387474cd1c246c197462a156c50587644cd16bd0e1c9b2b27089b065d18261d50b350e1c5b2717085a855b1426a8d0b4c1cb4c1ab860e7e78e92141a6d5955370951b356459355a2860f853062c51193328c5879365c306178550a3461193461c5bd325470ca355a5970c289e16448d182c5118b461c9bd32f4a8d7e78ea122844a10a0d002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p82 : b82.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71) p72) p73) p74) p75) p76) p77) p78) p79) p80) p81) p82)
end Cert26
namespace Q6TwoAxis.Pair26
def ids1 : List Nat := [126, 366, 65898, 574, 66094, 828, 66108, 1086, 66606, 1338, 66618, 66858, 66872, 32830, 33070, 98350, 98602, 33084, 98364, 98604, 16777278, 16777518, 16843050, 16777532, 16843052, 134217790, 134218030, 134218042, 134283562, 134218044, 134283564, 134283576, 1073741886, 1073742126, 1073807658, 1073742140, 1073807660, 36894, 102414, 102426, 8392734, 8392974, 8458254, 8392986, 8458266, 8458506, 8458520, 8421406, 8421646, 8421658, 8487178, 8487192, 536903710, 536969230, 536903962, 536969242, 536903964, 536969244, 536969496, 1610612766, 1610613018, 1610678552, 142639126, 142639378, 142704912]
def ts1 : List Nat := [1526406872092317722975692603108198085293451812454990144, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1530804487567815157094562719724898700892415850808019456, 1526406872092677412414377926629525963251170272789184832, 1526455054547175827297004661643407801213852688776102432, 1530804487568174846533248043246226578850134311142214144, 1530804204697429735743119681005271956672743654916918016, 1530900663897394314649119918822676262572675626300905728, 1530611474877997318457871446864433092991140149632455424, 1530611569168245688721247567611417967050270368374217216, 1530900852477891055175872160316646010690936063784440064, 1529450852890514538049933899462179296013154572290267168, 1529113575706507807800749489715711284570348438042466368, 1530900663896854780491091933540684445636097935799656704, 1530804204696800279225420364842948170246736349332147200, 1530611569167706154563219582329426150113692677872968192, 1530611474877367861940172130702109306565132844047684608, 1530900852477531365737186836795318132733217603450245376, 1529450852889975003891905914180187479076576881789018144, 1529113575705968273642721504433719467633770747541217344, 1526455054547535516735689985164735679171571149110297120, 1526454771676790405945561622923781056994180492885000992, 1520462797829838882263569311340954327074492771557970720, 1520462892120087252526945432087939201133622990299732512, 1520414709665229148205633373552729485213222113978620224, 1526454771676160949427862306761457270568173187300230176, 1520462797829209425745869995178630540648485465973199904, 1520462892119547718368917446805947384197045299798483488, 1520414709664689614047605388270737668276644423477371200, 1526406164915454946000371697505811529849975171891659104, 1529450475729161367557744092952911921818915236988917792, 1529306164090567669690933542736072837163256615214286944, 1530803827536076565250929874496004582478504319615568640, 1529305786929214499198743736226805462969017279912937568, 1526406542076808116492561504015078904044214507193008480, 1526454394515437235453371816414513682799941157583651616, 1529113434271135252405685308595233973481653109929824352, 1530900286735861299437587450552744949399577060832502016, 1530803827535806798171915881855008674010215474364992512, 1530610909135967562719586737100532031699781146680517376, 1530610909135877640359915406220200062210351531596995584, 1529450475728981522838401431192247982840056006821863456, 1530900286736041144156930112313408888378436290999556352, 1529112868529105496667400598831332912190294106977886304, 1520414568229856592810569192432252174124526785865978208, 1526454394515167468374357823773517774331652312333075488, 1520462232087719204165613270696721296293704153522510880, 1520462232087809126525284601577053265783133768606032672, 1520414002487826837072284482668351112833167782914040160, 1526117447347659490564689152803820608521809249266319968, 1526117494492783675696377213177313045551374358637200192, 1520318203320140384167945075361832742283725033223752288, 1520318250465264569299633135735325179313290142594632512, 1508141007209809426552444237784599825011522576620477504, 1508141007209899348912115568664931794500952191703999296, 1519739495264937561705603723548907526977120623789220672, 1519739495264847639345932392668575557487691008705698880, 1508140960064775163780427508291439357471387082333119072, 1508140865774436871157380056664122513922827248507835488, 1519739448119813376573915663175415089947555514418340448, 1519739353829475083950868211548098246398995680593056864, 1526406164915140217741522039424649636636971519099322752, 1529306164089893251993398561133583065992534502087755904, 1529305786928899770939894078145643569756013627120601216, 1526406542076133698795026522412589132873492394066477440, 1529113434270460834708150326992744202310930996803293312, 1529112868528970613127893602510834957956149684352604288, 1520414568229182175113034210829762402953804672739447168, 1520414002487691953532777486347853158599023360288758144, 1526117494492154219178677897014989259125367053052429376, 1526117447346985072867154171201330837351087136139788928, 1520318250464635112781933819573001392887282837009861696, 1520318203319465966470410093759342971113002920097221248, 1508140960064640280240920511970941403237242659707837056, 1508140865774391909977544391223956529178112440966075264, 1519739353829430122771032546107932261654280873051296640, 1519739448119678493034408666854917135713411091793058432, 1526116787315291442203356991412602703681890412489098336, 1526116787315246481023521325972436718937175604947338112, 1520317543287772335806612913970614837443806196446530656, 1520317543287727374626777248530448852699091388904770432, 1530225638077779313395185172073487991433693803762094848, 1525731610547441485502002878012875506964362903395959392, 1528727738906289802738063214924766183012902092172105792, 1528727597470917247342999033804288871924206764059463776, 1525731657692565670633690938386367943993928012766839616, 1530225732367847838939218631059808926513964792336802304, 1530225449497102728149090268818854304336574136111506176, 1530225449497012805789418937938522334847144521027984384, 1530225638077509546316171179432492082965404958511518720, 1530225732368027683658561292820472865492824022503856640, 1528727738906109958018720553164102244034042862005051456, 1528727408890240662096904130549655184827087096408875104, 1508478284393816156801628647531067836454328710868278304, 1508478284393906079161299978411399805943758325951800096, 1525731657692295903554676945745372035525639167516263488, 1508430054793923789708299859502697652993792340259807584, 1508333595593869288442628290804961377604430753792298080, 1525731610547126757243153219931713613751359250603623040, 1528727597470602519084149375723126978711203111267127424, 1528727408890105778557397134229157230592942673783593088, 1508430054793788906168792863182199698759647917634525568, 1508333595593824327262792625364795392859715946250537856, 1525731327676381646453024857690758991573968594378326912, 1525731327676426607632860523130924976318683401920087136, 1508478472974312897328380889025037584572589148351812640, 1508478567264651189951428340652354428121148982177096224, 1508430384809793085630116282117144712200748105855983936, 1508333925609738584364444713419408436811386519388474432, 1508478472974582664407394881666033493040877993602388768, 1508333925610008351443458706060404345279675364639050560, 1508333878464884166311770645686911908250110255268170336, 1508430384809972930349458943877808651179607336023038272, 1508430243374600374954394762757331340090912007910396256, 1508478567264831034670771002413018367100008212344150560, 1508333878464569438052920987605750015037106602475833984, 1508430243374285646695545104676169446877908355118059904]
def refs1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 0, 7, 0, 8, 9, 10, 11, 12, 11, 11, 8, 9, 11, 13, 14, 14, 13, 13, 13, 14, 14, 14, 14, 8, 8, 8, 15, 15, 8, 15, 15, 15, 15, 8, 13, 13, 8, 8, 8, 8, 8, 13, 8, 5, 16, 17, 18, 19, 19, 5, 19, 17, 19, 20, 21, 21, 20, 20, 20, 21, 21, 21, 21, 5, 5, 5, 22, 22, 5, 22, 22, 22, 22, 5, 20, 20, 5, 5, 5, 5, 5, 20, 5, 5, 13, 20, 8, 5, 5, 8, 5, 20, 5, 20, 13, 20, 13, 20, 20, 13, 20, 20, 20, 5, 8, 5, 8, 5, 5, 8, 5, 5, 5, 5, 13, 20, 8, 5, 5, 8, 5, 20, 5, 1, 10, 1, 10, 10, 10, 1, 1, 1, 1, 23, 24, 14, 25, 23, 24, 25, 26, 25, 25, 23, 23, 23, 27, 27, 27, 27, 27, 23, 27, 23, 1, 1, 23, 23, 1, 23, 23, 23, 23, 2, 2, 16, 16, 16, 16, 2, 2, 2, 2, 7, 21, 28, 7, 29, 28, 30, 29, 29, 29, 7, 7, 7, 31, 31, 31, 31, 31, 7, 31, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 7, 1, 2, 23, 7, 2, 23, 7, 7, 7, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 7, 1, 2, 23, 7, 2, 23, 7, 7, 7, 7, 23, 7, 23, 7, 7, 23, 7, 7, 7, 14, 32, 33, 34, 35, 36, 37, 38, 32, 32, 9, 9, 9, 39, 9, 39, 39, 39, 39, 39, 10, 9, 10, 9, 9, 9, 9, 10, 9, 9, 40, 35, 41, 42, 43, 43, 35, 41, 43, 43, 44, 45, 44, 45, 45, 45, 44, 44, 44, 44, 10, 35, 45, 9, 35, 35, 9, 45, 35, 35, 10, 45, 45, 10, 45, 45, 10, 45, 45, 45, 35, 35, 35, 46, 35, 46, 46, 46, 46, 46, 45, 35, 45, 35, 35, 35, 35, 45, 35, 35, 9, 35, 35, 9, 35, 35, 9, 35, 35, 35, 10, 35, 45, 9, 35, 35, 9, 45, 35, 35, 24, 24, 24, 47, 47, 47, 47, 24, 47, 47, 14, 24, 14, 24, 14, 24, 24, 24, 24, 24, 33, 33, 40, 40, 40, 40, 33, 33, 33, 33, 44, 38, 48, 38, 48, 49, 50, 49, 49, 49, 14, 38, 33, 24, 33, 38, 24, 38, 38, 38, 14, 33, 33, 14, 33, 33, 14, 33, 33, 33, 38, 38, 38, 51, 51, 51, 51, 38, 51, 51, 33, 38, 33, 38, 33, 38, 38, 38, 38, 38, 14, 38, 33, 24, 33, 38, 24, 38, 38, 38, 24, 38, 38, 24, 38, 38, 24, 38, 38, 38, 1, 14, 14, 52, 53, 52, 54, 55, 54, 54, 16, 40, 41, 41, 17, 41, 40, 17, 41, 41, 21, 44, 48, 44, 28, 48, 48, 28, 48, 48, 56, 57, 56, 58, 59, 59, 57, 56, 56, 56, 1, 1, 1, 13, 13, 13, 1, 1, 1, 1, 60, 61, 61, 62, 63, 63, 60, 61, 61, 61, 14, 14, 14, 10, 10, 10, 14, 14, 14, 14, 53, 52, 52, 52, 53, 52, 52, 53, 52, 52, 55, 54, 54, 54, 55, 54, 54, 55, 54, 54, 16, 40, 40, 40, 16, 40, 40, 16, 40, 40, 21, 44, 44, 44, 21, 44, 44, 21, 44, 44, 2, 2, 2, 20, 20, 20, 2, 2, 2, 2, 2, 1, 2, 13, 20, 20, 1, 2, 2, 2, 33, 33, 33, 45, 45, 45, 33, 33, 33, 33, 14, 33, 33, 10, 45, 45, 14, 33, 33, 33, 13, 10, 10, 10, 13, 10, 10, 13, 10, 10, 1, 14, 14, 14, 1, 14, 14, 1, 14, 14, 21, 44, 64, 41, 65, 66, 48, 67, 64, 64, 17, 17, 17, 17, 68, 68, 68, 68, 68, 68, 16, 16, 17, 17, 17, 17, 16, 17, 17, 17, 41, 41, 41, 41, 69, 69, 69, 69, 69, 69, 40, 40, 41, 41, 41, 41, 40, 41, 41, 41, 17, 41, 41, 41, 17, 41, 41, 17, 41, 41, 16, 40, 41, 41, 17, 41, 40, 17, 41, 41, 28, 28, 28, 70, 70, 70, 28, 70, 70, 70, 21, 21, 28, 21, 28, 28, 28, 28, 28, 28, 48, 48, 48, 71, 71, 71, 48, 71, 71, 71, 44, 44, 48, 44, 48, 48, 48, 48, 48, 48, 21, 44, 48, 44, 28, 48, 48, 28, 48, 48, 28, 48, 48, 48, 28, 48, 48, 28, 48, 48, 2, 21, 21, 72, 73, 73, 74, 75, 75, 75, 76, 77, 77, 78, 79, 78, 77, 76, 77, 77, 21, 21, 21, 16, 16, 16, 21, 21, 21, 21, 72, 73, 73, 72, 73, 73, 72, 73, 73, 73, 74, 75, 75, 74, 75, 75, 74, 75, 75, 75, 44, 44, 44, 40, 40, 40, 44, 44, 44, 44, 21, 44, 44, 40, 16, 40, 44, 21, 44, 44, 20, 16, 16, 20, 16, 16, 20, 16, 16, 16, 2, 21, 21, 2, 21, 21, 2, 21, 21, 21, 44, 33, 44, 80, 81, 81, 82, 83, 83, 83, 81, 80, 81, 80, 81, 81, 80, 81, 81, 81, 83, 82, 83, 82, 83, 83, 82, 83, 83, 83, 40, 45, 40, 45, 40, 40, 45, 40, 40, 40, 44, 33, 44, 33, 44, 44, 33, 44, 44, 44, 2, 33, 44, 10, 16, 40, 14, 21, 44, 44, 3, 12, 12, 12, 3, 12, 3, 3, 3, 3, 6, 26, 26, 6, 6, 6, 26, 6, 26, 6, 6, 55, 6, 53, 15, 53, 55, 27, 55, 55, 6, 6, 6, 3, 3, 3, 6, 6, 6, 6, 4, 18, 18, 4, 18, 18, 4, 4, 4, 4, 0, 30, 30, 0, 0, 0, 0, 30, 30, 0, 0, 0, 74, 22, 72, 72, 31, 74, 74, 74, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 6, 0, 3, 4, 4, 6, 0, 0, 0, 0, 6, 0, 3, 4, 4, 6, 0, 0, 0, 4, 3, 4, 3, 4, 4, 3, 4, 4, 4, 0, 6, 0, 6, 0, 0, 6, 0, 0, 0, 11, 34, 11, 11, 11, 34, 34, 34, 34, 34, 15, 39, 84, 85, 86, 87, 52, 88, 85, 85, 12, 11, 11, 11, 12, 11, 11, 12, 11, 11, 89, 90, 91, 84, 92, 91, 84, 92, 91, 91, 12, 11, 84, 84, 93, 84, 11, 93, 84, 84, 94, 93, 93, 93, 94, 93, 94, 94, 94, 94, 12, 12, 93, 93, 93, 93, 12, 93, 93, 93, 84, 95, 84, 84, 84, 95, 95, 95, 95, 95, 11, 11, 84, 84, 84, 84, 11, 84, 84, 84, 93, 84, 84, 84, 93, 84, 84, 93, 84, 84, 12, 11, 84, 84, 93, 84, 11, 93, 84, 84, 53, 54, 54, 53, 53, 54, 54, 53, 54, 54, 3, 37, 24, 15, 15, 37, 47, 3, 47, 47, 18, 92, 19, 89, 92, 92, 89, 19, 92, 92, 96, 50, 49, 97, 96, 49, 97, 96, 96, 96, 22, 94, 72, 94, 98, 98, 98, 72, 98, 98, 3, 8, 8, 3, 3, 8, 3, 3, 3, 3, 99, 51, 82, 100, 100, 82, 99, 100, 100, 100, 24, 37, 24, 37, 37, 37, 37, 24, 37, 37, 15, 12, 12, 15, 15, 12, 15, 15, 15, 15, 25, 47, 25, 47, 47, 47, 47, 25, 47, 47, 15, 53, 15, 53, 15, 53, 53, 53, 53, 53, 86, 89, 89, 86, 89, 89, 86, 86, 86, 86, 15, 53, 86, 88, 86, 88, 53, 88, 88, 88, 94, 88, 98, 88, 98, 59, 58, 59, 59, 59, 15, 15, 86, 86, 86, 86, 15, 86, 86, 86, 88, 62, 62, 88, 88, 62, 62, 88, 62, 62, 15, 53, 86, 88, 86, 88, 53, 88, 88, 88, 86, 88, 86, 88, 86, 88, 88, 88, 88, 88, 53, 53, 88, 88, 88, 88, 53, 88, 88, 88, 18, 89, 18, 89, 89, 89, 89, 18, 89, 89, 4, 5, 5, 4, 4, 5, 4, 4, 4, 4, 22, 94, 22, 94, 94, 94, 94, 22, 94, 94, 4, 8, 5, 3, 4, 5, 3, 4, 4, 4, 86, 93, 93, 86, 86, 93, 86, 86, 86, 86, 8, 12, 8, 12, 12, 12, 12, 8, 12, 12, 15, 12, 93, 86, 86, 93, 15, 86, 86, 86, 3, 15, 3, 15, 15, 15, 15, 3, 15, 15, 19, 19, 65, 19, 19, 65, 65, 65, 65, 65, 22, 92, 68, 94, 101, 102, 98, 73, 101, 101, 18, 19, 19, 18, 19, 19, 18, 19, 19, 19, 92, 92, 103, 92, 92, 103, 103, 103, 103, 103, 19, 92, 19, 92, 92, 92, 92, 19, 92, 92, 89, 92, 92, 89, 92, 92, 89, 92, 92, 92, 18, 92, 19, 89, 92, 92, 89, 19, 92, 92, 72, 75, 75, 72, 72, 75, 72, 75, 75, 75, 4, 28, 67, 22, 22, 67, 4, 70, 70, 70, 104, 83, 71, 105, 105, 83, 105, 104, 105, 105, 28, 28, 67, 67, 67, 67, 28, 67, 67, 67, 22, 18, 18, 22, 22, 18, 22, 22, 22, 22, 29, 29, 70, 70, 70, 70, 29, 70, 70, 70, 22, 22, 72, 22, 72, 72, 72, 72, 72, 72, 98, 79, 79, 98, 98, 79, 98, 79, 79, 79, 22, 94, 72, 94, 98, 98, 98, 72, 98, 98, 94, 94, 98, 94, 98, 98, 98, 98, 98, 98, 72, 98, 72, 98, 98, 98, 98, 72, 98, 98, 94, 89, 89, 94, 94, 89, 94, 94, 94, 94, 5, 5, 18, 18, 18, 18, 5, 18, 18, 18, 22, 89, 18, 94, 94, 89, 94, 22, 94, 94, 4, 4, 22, 22, 22, 22, 4, 22, 22, 22, 106, 107, 106, 107, 106, 106, 107, 106, 106, 106, 94, 107, 106, 86, 94, 106, 63, 78, 78, 78, 78, 63, 78, 63, 78, 78, 63, 78, 78, 78, 89, 93, 89, 93, 89, 89, 93, 89, 89, 89, 4, 12, 18, 86, 94, 89, 15, 22, 94, 94, 94, 86, 94, 86, 94, 94, 86, 94, 94, 94, 25, 37, 25, 37, 37, 37, 25, 25, 37, 37, 55, 52, 52, 52, 55, 52, 55, 55, 52, 52, 6, 34, 23, 39, 6, 39, 27, 27, 34, 39, 91, 42, 43, 90, 91, 91, 90, 91, 43, 91, 30, 108, 29, 109, 29, 108, 109, 108, 108, 108, 31, 110, 74, 111, 74, 111, 110, 111, 111, 111, 6, 23, 23, 6, 6, 6, 6, 6, 23, 6, 95, 46, 80, 95, 107, 107, 107, 107, 80, 107, 9, 34, 9, 34, 9, 34, 34, 34, 34, 34, 11, 39, 11, 39, 11, 39, 39, 39, 39, 39, 27, 26, 26, 27, 27, 27, 27, 27, 26, 27, 27, 47, 112, 54, 113, 114, 114, 115, 116, 114, 26, 25, 25, 25, 26, 25, 25, 26, 25, 25, 26, 25, 112, 25, 117, 112, 112, 117, 112, 112, 109, 97, 96, 112, 108, 96, 112, 108, 96, 96, 110, 117, 117, 110, 110, 110, 117, 110, 117, 110, 26, 26, 117, 26, 117, 117, 117, 117, 117, 117, 112, 99, 112, 99, 99, 99, 112, 112, 99, 99, 25, 25, 112, 25, 112, 112, 112, 112, 112, 112, 26, 25, 112, 25, 117, 112, 112, 117, 112, 112, 117, 112, 112, 112, 117, 112, 112, 117, 112, 112, 27, 55, 27, 55, 55, 55, 55, 27, 55, 55, 27, 55, 115, 55, 113, 113, 113, 115, 113, 113, 115, 109, 109, 115, 115, 115, 115, 109, 109, 115, 110, 113, 111, 57, 56, 56, 113, 111, 56, 56, 27, 27, 115, 27, 115, 115, 115, 115, 115, 115, 113, 60, 60, 60, 113, 60, 113, 113, 60, 60, 27, 55, 115, 55, 113, 113, 113, 115, 113, 113, 55, 55, 113, 55, 113, 113, 113, 113, 113, 113, 115, 113, 115, 113, 113, 113, 113, 115, 113, 113, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 30, 109, 30, 109, 30, 109, 109, 109, 109, 109, 31, 110, 31, 110, 31, 110, 110, 110, 110, 110, 0, 23, 7, 6, 0, 0, 6, 0, 7, 0, 115, 117, 117, 115, 115, 115, 115, 115, 117, 115, 23, 26, 23, 26, 23, 26, 26, 26, 26, 26, 6, 27, 6, 27, 6, 27, 27, 27, 27, 27, 27, 26, 117, 27, 115, 115, 115, 115, 117, 115, 29, 29, 67, 67, 67, 67, 29, 29, 67, 67, 74, 73, 73, 74, 73, 73, 74, 74, 73, 73, 0, 7, 65, 0, 68, 68, 31, 31, 65, 68, 103, 81, 69, 106, 103, 106, 106, 106, 81, 106, 17, 17, 65, 17, 65, 65, 65, 65, 65, 65, 19, 19, 68, 19, 68, 68, 68, 68, 68, 68, 31, 30, 30, 31, 31, 31, 31, 31, 30, 31, 31, 108, 70, 111, 75, 118, 110, 118, 119, 118, 30, 29, 29, 30, 29, 29, 30, 29, 29, 29, 108, 108, 104, 104, 104, 104, 108, 108, 104, 104, 29, 108, 29, 108, 29, 108, 108, 108, 108, 108, 30, 108, 29, 109, 29, 108, 109, 108, 108, 108, 109, 108, 108, 109, 108, 108, 109, 108, 108, 108, 31, 31, 74, 74, 74, 74, 31, 74, 74, 74, 111, 76, 76, 111, 76, 76, 111, 111, 76, 76, 31, 110, 74, 111, 74, 111, 110, 111, 111, 111, 74, 111, 74, 111, 74, 111, 111, 111, 111, 111, 110, 110, 111, 111, 111, 111, 110, 111, 111, 111, 110, 109, 109, 110, 110, 110, 110, 110, 109, 110, 7, 7, 30, 7, 30, 30, 30, 30, 30, 30, 0, 0, 31, 0, 31, 31, 31, 31, 31, 31, 31, 109, 30, 110, 31, 110, 110, 110, 109, 110, 105, 100, 105, 100, 105, 105, 100, 105, 105, 105, 77, 61, 77, 61, 77, 77, 61, 77, 77, 77, 110, 100, 105, 61, 77, 77, 115, 110, 105, 77, 0, 26, 30, 27, 31, 110, 115, 110, 109, 110, 109, 117, 109, 117, 109, 109, 117, 109, 109, 109, 110, 115, 110, 115, 110, 110, 115, 110, 110, 110, 54, 37, 37, 52, 52, 39, 54, 54, 47, 54, 37, 37, 37, 34, 34, 34, 37, 37, 37, 37, 42, 36, 42, 36, 42, 42, 36, 36, 36, 36, 50, 32, 50, 32, 32, 32, 32, 50, 50, 32, 37, 32, 32, 34, 36, 36, 37, 32, 32, 32, 37, 32, 32, 34, 36, 36, 37, 32, 32, 32, 32, 32, 82, 46, 80, 80, 51, 82, 82, 82, 32, 32, 32, 36, 36, 36, 32, 32, 32, 32, 34, 36, 36, 34, 36, 36, 34, 36, 36, 36, 37, 32, 32, 37, 32, 32, 37, 32, 32, 32, 52, 39, 39, 52, 52, 39, 52, 52, 52, 52, 90, 87, 90, 87, 90, 90, 87, 87, 87, 87, 52, 39, 87, 85, 85, 87, 52, 85, 85, 85, 58, 85, 85, 85, 58, 85, 85, 58, 85, 58, 52, 39, 87, 85, 85, 87, 52, 85, 85, 85, 85, 95, 107, 85, 63, 107, 62, 63, 63, 63, 39, 39, 87, 87, 87, 87, 39, 87, 87, 87, 85, 87, 87, 85, 85, 87, 85, 85, 85, 85, 52, 52, 85, 85, 85, 85, 52, 85, 85, 85, 90, 42, 42, 90, 90, 90, 90, 90, 42, 90, 35, 36, 35, 36, 35, 36, 36, 36, 36, 36, 84, 87, 84, 87, 84, 87, 87, 87, 87, 87, 11, 9, 9, 11, 11, 11, 11, 11, 9, 11, 95, 46, 46, 95, 95, 95, 95, 95, 46, 95, 9, 36, 35, 34, 35, 36, 34, 36, 36, 36, 11, 39, 84, 87, 84, 87, 39, 87, 87, 87, 39, 34, 34, 39, 39, 39, 39, 39, 34, 39, 43, 43, 66, 43, 66, 43, 66, 66, 66, 66, 91, 91, 102, 91, 102, 91, 102, 102, 102, 102, 91, 43, 43, 91, 91, 91, 91, 91, 43, 91, 91, 46, 69, 95, 103, 106, 107, 106, 81, 106, 43, 42, 43, 42, 43, 43, 42, 43, 43, 43, 91, 90, 91, 90, 91, 91, 90, 91, 91, 91, 91, 42, 43, 90, 91, 91, 90, 91, 43, 91, 75, 119, 70, 118, 75, 118, 118, 118, 119, 118, 48, 48, 64, 64, 64, 64, 48, 64, 64, 64, 83, 80, 83, 80, 83, 80, 80, 83, 83, 83, 48, 36, 64, 46, 64, 46, 36, 71, 71, 71, 42, 46, 42, 46, 42, 46, 46, 46, 46, 46, 49, 49, 71, 71, 71, 71, 49, 71, 71, 71, 98, 101, 101, 98, 101, 101, 98, 101, 101, 101, 78, 107, 78, 107, 78, 107, 107, 78, 78, 78, 90, 95, 90, 95, 90, 95, 95, 95, 95, 95, 98, 95, 101, 87, 101, 95, 87, 79, 79, 79, 59, 79, 79, 59, 79, 79, 59, 79, 79, 79, 95, 46, 80, 95, 107, 107, 107, 107, 80, 107, 35, 35, 42, 42, 42, 42, 35, 42, 42, 42, 84, 90, 90, 84, 90, 90, 84, 90, 90, 90, 11, 36, 42, 87, 90, 95, 39, 95, 46, 95, 46, 46, 80, 46, 80, 80, 80, 80, 80, 80, 95, 95, 107, 95, 107, 107, 107, 107, 107, 107, 107, 80, 80, 107, 107, 107, 107, 107, 80, 107, 90, 46, 42, 95, 90, 95, 95, 95, 46, 95, 36, 36, 46, 46, 46, 46, 36, 46, 46, 46, 87, 95, 95, 87, 95, 95, 87, 95, 95, 95, 54, 47, 47, 54, 54, 54, 54, 54, 47, 54, 54, 47, 116, 54, 114, 114, 114, 114, 116, 114, 97, 116, 97, 116, 116, 116, 116, 97, 97, 116, 57, 114, 114, 114, 57, 114, 114, 57, 114, 57, 54, 47, 116, 54, 114, 114, 114, 114, 116, 114, 114, 99, 100, 60, 61, 61, 114, 61, 100, 61, 47, 47, 116, 47, 116, 116, 116, 116, 116, 116, 54, 54, 114, 54, 114, 114, 114, 114, 114, 114, 114, 116, 116, 114, 114, 114, 114, 114, 116, 114, 38, 32, 38, 32, 32, 32, 32, 38, 32, 32, 97, 50, 50, 97, 97, 50, 97, 97, 97, 97, 112, 116, 112, 116, 116, 116, 116, 112, 116, 116, 25, 24, 24, 25, 25, 24, 25, 25, 25, 25, 99, 51, 51, 99, 99, 51, 99, 99, 99, 99, 24, 32, 38, 37, 32, 32, 37, 38, 32, 32, 47, 37, 37, 47, 47, 37, 47, 47, 47, 47, 25, 47, 112, 47, 116, 116, 116, 112, 116, 116, 49, 49, 64, 64, 64, 64, 49, 64, 49, 64, 73, 102, 68, 101, 101, 102, 101, 73, 101, 101, 41, 41, 66, 41, 66, 66, 66, 66, 66, 66, 81, 82, 81, 82, 81, 81, 82, 81, 82, 81, 38, 32, 66, 32, 69, 69, 51, 66, 51, 69, 43, 43, 69, 43, 69, 69, 69, 69, 69, 69, 50, 51, 50, 51, 51, 51, 51, 50, 51, 51, 96, 96, 119, 119, 119, 119, 96, 119, 96, 119, 96, 49, 49, 96, 96, 49, 96, 96, 96, 96, 96, 51, 71, 100, 105, 83, 99, 104, 105, 105, 49, 50, 49, 50, 49, 49, 50, 49, 49, 49, 96, 50, 49, 97, 96, 49, 97, 96, 96, 96, 96, 97, 96, 97, 96, 96, 97, 96, 96, 96, 111, 118, 118, 111, 118, 118, 111, 118, 118, 118, 77, 100, 77, 100, 77, 77, 100, 77, 100, 77, 97, 99, 97, 99, 99, 99, 99, 97, 99, 99, 56, 76, 76, 56, 76, 76, 56, 76, 76, 76, 111, 99, 118, 116, 76, 76, 116, 118, 99, 76, 99, 51, 82, 100, 100, 82, 99, 100, 100, 100, 38, 38, 50, 38, 50, 50, 50, 50, 50, 50, 25, 32, 50, 47, 99, 51, 116, 97, 99, 99, 112, 97, 97, 112, 97, 97, 112, 97, 97, 97, 51, 51, 82, 82, 82, 82, 51, 82, 82, 82, 100, 82, 82, 100, 100, 82, 100, 100, 100, 100, 99, 99, 100, 100, 100, 100, 99, 100, 100, 100, 32, 32, 51, 32, 51, 51, 51, 51, 51, 51, 97, 51, 50, 99, 99, 51, 99, 97, 99, 99, 116, 99, 99, 116, 99, 99, 116, 99, 99, 99, 88, 85, 85, 85, 88, 85, 85, 88, 85, 85, 113, 114, 114, 114, 113, 114, 114, 113, 114, 114, 57, 57, 57, 58, 58, 58, 57, 57, 57, 57, 55, 55, 55, 53, 53, 53, 55, 55, 55, 55, 60, 60, 60, 62, 62, 62, 60, 60, 60, 60, 54, 54, 54, 52, 52, 52, 54, 54, 54, 54, 53, 52, 85, 85, 88, 85, 52, 88, 85, 85, 55, 54, 114, 54, 113, 114, 114, 113, 114, 114, 67, 64, 64, 66, 65, 66, 64, 67, 64, 64, 59, 101, 101, 59, 101, 101, 59, 101, 101, 59, 92, 92, 102, 92, 102, 102, 102, 102, 102, 102, 106, 63, 106, 63, 106, 106, 63, 106, 106, 63, 91, 91, 103, 91, 103, 103, 103, 103, 103, 103, 88, 85, 103, 85, 102, 103, 62, 102, 103, 62, 58, 62, 62, 62, 58, 62, 62, 58, 62, 62, 56, 118, 118, 56, 118, 118, 56, 118, 118, 56, 108, 108, 119, 119, 119, 119, 108, 119, 119, 119, 105, 61, 105, 61, 105, 105, 61, 105, 105, 61, 96, 96, 104, 104, 104, 104, 96, 104, 104, 104, 57, 60, 60, 60, 57, 60, 60, 57, 60, 60, 113, 114, 104, 60, 119, 104, 114, 119, 104, 60, 56, 56, 56, 59, 59, 59, 56, 56, 56, 56, 56, 61, 77, 62, 79, 78, 60, 76, 77, 77, 56, 57, 56, 58, 59, 59, 57, 56, 56, 56, 59, 58, 59, 58, 59, 59, 58, 59, 59, 59, 56, 57, 56, 57, 56, 56, 57, 56, 56, 56, 60, 61, 61, 62, 63, 63, 60, 61, 61, 61, 55, 54, 60, 85, 58, 62, 114, 57, 60, 60, 88, 88, 58, 88, 58, 58, 58, 58, 58, 58, 113, 113, 57, 57, 57, 57, 113, 57, 57, 57, 61, 61, 61, 63, 63, 63, 61, 61, 61, 61, 62, 63, 63, 62, 63, 63, 62, 63, 63, 63, 60, 61, 61, 60, 61, 61, 60, 61, 61, 61, 85, 85, 62, 85, 62, 62, 62, 62, 62, 62, 114, 114, 60, 60, 60, 60, 114, 60, 60, 60, 57, 60, 60, 62, 58, 62, 60, 57, 60, 60, 67, 64, 64, 66, 65, 66, 64, 67, 64, 64, 73, 102, 68, 101, 101, 102, 101, 73, 101, 101, 19, 17, 17, 19, 19, 19, 19, 19, 17, 19, 103, 81, 69, 106, 103, 106, 106, 106, 81, 106, 41, 43, 41, 43, 43, 43, 43, 41, 43, 43, 92, 91, 91, 91, 92, 91, 91, 92, 91, 91, 19, 43, 66, 91, 102, 103, 103, 68, 69, 103, 75, 119, 70, 118, 75, 118, 118, 118, 119, 118, 29, 28, 28, 29, 29, 28, 29, 29, 29, 29, 104, 83, 71, 105, 105, 83, 105, 104, 105, 105, 48, 49, 48, 49, 48, 49, 49, 49, 49, 49, 29, 49, 64, 104, 70, 71, 96, 119, 104, 104, 108, 96, 96, 96, 108, 96, 96, 108, 96, 96, 74, 74, 74, 72, 72, 72, 74, 74, 74, 74, 76, 77, 77, 78, 79, 78, 77, 76, 77, 77, 74, 76, 75, 59, 101, 79, 56, 118, 76, 76, 98, 59, 98, 59, 98, 59, 59, 59, 59, 59, 111, 56, 111, 56, 56, 56, 56, 111, 56, 56, 77, 82, 83, 63, 78, 106, 61, 77, 105, 77, 2, 33, 44, 10, 16, 40, 14, 21, 44, 44, 4, 12, 18, 86, 94, 89, 15, 22, 94, 94, 0, 26, 30, 27, 31, 110, 115, 110, 109, 110, 82, 82, 82, 80, 80, 80, 82, 82, 82, 82, 63, 107, 107, 63, 63, 107, 63, 63, 63, 63, 61, 100, 100, 61, 61, 61, 61, 61, 100, 61, 11, 36, 42, 87, 90, 95, 39, 95, 46, 95, 25, 32, 50, 47, 99, 51, 116, 97, 99, 99, 55, 54, 60, 85, 58, 62, 114, 57, 60, 60, 75, 67, 67, 73, 73, 68, 75, 75, 70, 75, 67, 67, 67, 65, 65, 65, 67, 67, 67, 67, 64, 83, 64, 81, 69, 81, 83, 71, 83, 83, 64, 64, 64, 66, 66, 66, 64, 64, 64, 64, 65, 66, 66, 66, 65, 66, 66, 65, 66, 66, 67, 64, 64, 64, 67, 64, 64, 67, 64, 64, 73, 68, 68, 73, 73, 68, 73, 73, 73, 73, 101, 106, 103, 78, 101, 106, 78, 79, 78, 78, 68, 102, 68, 102, 102, 102, 102, 68, 102, 102, 101, 102, 102, 101, 101, 102, 101, 101, 101, 101, 73, 101, 73, 101, 101, 101, 101, 73, 101, 101, 103, 69, 69, 103, 103, 103, 103, 103, 69, 103, 17, 41, 66, 41, 65, 66, 66, 65, 66, 66, 19, 92, 68, 92, 102, 102, 102, 68, 102, 102, 68, 65, 65, 68, 68, 68, 68, 68, 65, 68, 69, 81, 69, 81, 69, 81, 81, 81, 81, 81, 103, 106, 103, 106, 103, 106, 106, 106, 106, 106, 106, 81, 81, 106, 106, 106, 106, 106, 81, 106, 91, 43, 69, 91, 103, 103, 103, 103, 69, 103, 66, 69, 66, 69, 69, 69, 69, 66, 69, 69, 102, 103, 103, 103, 102, 103, 103, 102, 103, 103, 75, 70, 70, 75, 75, 75, 75, 75, 70, 75, 118, 105, 104, 77, 76, 77, 77, 118, 105, 77, 70, 119, 70, 119, 70, 119, 119, 119, 119, 119, 75, 118, 75, 118, 75, 118, 118, 118, 118, 118, 118, 119, 119, 118, 118, 118, 118, 118, 119, 118, 104, 71, 71, 104, 104, 71, 104, 104, 104, 104, 28, 48, 64, 64, 67, 64, 48, 67, 64, 64, 70, 67, 67, 70, 70, 67, 70, 70, 70, 70, 29, 108, 70, 119, 70, 119, 108, 119, 119, 119, 71, 83, 71, 83, 83, 83, 83, 71, 83, 83, 105, 83, 83, 105, 105, 83, 105, 105, 105, 105, 104, 105, 104, 105, 105, 105, 105, 104, 105, 105, 64, 71, 64, 71, 64, 71, 71, 71, 71, 71, 96, 49, 71, 104, 104, 71, 96, 104, 104, 104, 119, 104, 104, 104, 119, 104, 104, 119, 104, 104, 76, 76, 76, 79, 79, 79, 76, 76, 76, 76, 75, 75, 75, 73, 73, 73, 75, 75, 75, 75, 72, 101, 73, 98, 101, 101, 98, 73, 101, 101, 74, 118, 75, 111, 75, 118, 111, 118, 118, 118, 77, 77, 77, 78, 78, 78, 77, 77, 77, 77, 79, 78, 78, 78, 79, 78, 78, 79, 78, 78, 76, 77, 77, 77, 76, 77, 77, 76, 77, 77, 101, 79, 101, 79, 101, 79, 79, 79, 79, 79, 118, 76, 118, 76, 76, 76, 76, 118, 76, 76, 56, 76, 76, 59, 79, 79, 56, 76, 76, 76, 83, 83, 83, 81, 81, 81, 83, 83, 83, 83, 78, 106, 106, 78, 78, 106, 78, 78, 78, 78, 77, 105, 105, 77, 77, 77, 77, 77, 105, 77, 19, 43, 66, 91, 102, 103, 103, 68, 69, 103, 29, 49, 64, 104, 70, 71, 96, 119, 104, 104, 74, 76, 75, 59, 101, 79, 56, 118, 76, 76, 106, 80, 81, 107, 106, 106, 107, 106, 81, 106, 105, 82, 83, 100, 105, 83, 100, 105, 105, 105, 77, 61, 77, 63, 78, 78, 61, 77, 77, 77, 77, 82, 83, 63, 78, 106, 61, 77, 105, 77]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work1 : certified 1 1 ids1 ts1 refs1 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids9 : List Nat := [758, 2678, 524918, 2918, 525158, 590438, 4342, 6262, 528502, 4582, 69862, 6502, 528742, 71782, 594022, 16777462, 16779382, 16777702, 16779622, 17301862, 536871158, 536873078, 536873318, 537395558, 4790, 6710, 528950, 70310, 594470, 131766, 133686, 262838, 264758, 786998, 852518, 1049270, 1051190, 1573430, 1049510, 1114790, 1051430, 1573670, 1116710, 1638950, 536871606, 536873526, 537395766, 537461286, 1073742518, 1073744438, 1074266678, 1074332198, 5302, 7222, 529462, 70822, 594982, 1049782, 1051702, 1573942, 1050022, 1115302, 1051942, 1574182, 1117222, 1639462, 536872118, 536874038, 537396278, 536874278, 537396518, 537461798, 37046, 38966, 561206, 39206, 561446, 626726, 1052854, 1054774, 1053094, 1055014, 1577254, 8392886, 8394806, 8917046, 8395046, 8917286, 8460326, 16781494, 16783414, 17305654, 16781734, 16847014, 16783654, 17305894, 16848934, 17371174, 134222006, 134223926, 134746166, 134222246, 134287526, 134224166, 134746406, 134289446, 134811686, 536875190, 536877110, 537399350, 536875430, 536940710, 536877350, 537399590, 536942630, 537464870, 1073746102, 1073748022, 1074270262, 1073746342, 1073811622, 1073748262, 1074270502, 1073813542, 1074335782, 150995126, 150997046, 150997286, 151519526, 553648310, 553650230, 553648550, 553650470, 554172710, 1090519222, 1090521142, 1090519462, 1090521382, 1091043622, 1610612918, 1610614838, 1610615078, 1611137318, 1085590, 1087510, 1609750, 1085830, 1151110, 1087750, 1609990, 1153030, 1675270, 536907926, 536909846, 537432086, 537497606, 17830038, 17831958, 135270550, 135272470, 135270790, 135272710, 135794950, 537923734, 537925654, 537923974, 537925894, 538448134, 545263766, 545265686, 545787926, 545265926, 545788166, 545331206, 1610616982, 1610618902, 1611141142, 1610682502, 1611206662]
def ts9 : List Nat := [1387233643014898192800282554312399730683396617917747235, 1530900852477891055175872160316646010690936063784440064, 1529451041471011278576686140956149044131415009773801504, 1385783832008018416201096534951902764123875563907109123, 1387233643014538503361597230791071852725678157583552547, 1530900852477531365737186836795318132733217603450245376, 1529451041470651589138000817434821166173696549439606816, 1385783832007658726762411211430574886166157103572914435, 1387233454434401452273530312818429982565136180434212899, 1530900663897394314649119918822676262572675626300905728, 1387233454433861918115502327536438165628558489932963875, 1387233077273048281781340506309162608370896845132863523, 1387233077272868437061997844548498669392037614965809187, 1529450852890514538049933899462179296013154572290267168, 1385783643427521675674344293457933016005615126423574787, 1530900663896854780491091933540684445636097935799656704, 1529450475728981522838401431192247982840056006821863456, 1385783266266168505182154486948665641811375791122225411, 1385783266265988660462811825188001702832516560955171075, 1529450475729161367557744092952911921818915236988917792, 1529450852889975003891905914180187479076576881789018144, 1385783643426982141516316308175941199069037435922325763, 1530900286736041144156930112313408888378436290999556352, 1530900286735861299437587450552744949399577060832502016]
def refs9 : List Nat := [0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 4, 4, 4, 4, 5, 4, 6, 6, 6, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 2, 6, 2, 6, 2, 2, 6, 6, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 5, 0, 4, 0, 4, 0, 4, 6, 2, 6, 3, 7, 2, 2, 6, 6, 8, 8, 9, 9, 8, 8, 9, 8, 8, 1, 1, 1, 9, 1, 9, 9, 9, 9, 0, 8, 0, 0, 0, 8, 8, 8, 8, 4, 8, 10, 0, 4, 11, 12, 11, 12, 0, 8, 1, 0, 0, 8, 9, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 8, 1, 0, 0, 8, 9, 8, 8, 0, 8, 1, 0, 0, 8, 9, 8, 8, 1, 1, 1, 13, 1, 13, 13, 13, 13, 0, 14, 0, 0, 0, 14, 14, 14, 0, 4, 5, 10, 4, 4, 10, 10, 15, 10, 16, 17, 18, 19, 16, 19, 19, 16, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 0, 1, 1, 0, 0, 0, 1, 0, 0, 13, 14, 13, 13, 14, 13, 13, 14, 13, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 1, 5, 1, 1, 5, 5, 4, 1, 1, 4, 4, 1, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 5, 5, 0, 0, 0, 0, 0, 5, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 15, 10, 10, 15, 10, 10, 15, 10, 5, 5, 5, 5, 15, 15, 15, 15, 15, 4, 4, 10, 4, 4, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 4, 5, 10, 4, 4, 10, 10, 15, 10, 4, 5, 10, 4, 4, 10, 10, 15, 10, 5, 5, 5, 5, 20, 20, 20, 20, 20, 4, 4, 21, 4, 4, 4, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4, 5, 5, 4, 4, 4, 4, 5, 4, 20, 20, 21, 21, 20, 20, 21, 20, 20, 4, 5, 5, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 5, 0, 4, 0, 4, 0, 4, 5, 1, 5, 1, 5, 1, 1, 5, 5, 5, 1, 5, 1, 5, 1, 1, 5, 5, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 5, 0, 4, 0, 4, 0, 4, 13, 14, 13, 13, 14, 13, 13, 14, 13, 2, 2, 2, 9, 2, 9, 9, 9, 2, 3, 8, 3, 3, 3, 8, 8, 8, 8, 12, 11, 12, 22, 23, 11, 12, 11, 12, 6, 6, 6, 7, 20, 20, 21, 20, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 8, 8, 9, 8, 8, 2, 2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 13, 2, 13, 13, 13, 13, 3, 14, 3, 3, 3, 14, 14, 14, 14, 2, 2, 2, 13, 3, 13, 13, 14, 13, 6, 2, 6, 13, 20, 19, 19, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 2, 2, 2, 13, 3, 13, 13, 14, 13, 2, 2, 2, 13, 3, 13, 13, 14, 13, 2, 2, 2, 3, 3, 2, 2, 3, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 2, 6, 2, 2, 6, 6, 2, 2, 2, 7, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 3, 3, 3, 6, 6, 6, 7, 3, 7, 3, 7, 3, 7, 3, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 21, 21, 20, 20, 21, 20, 20, 6, 6, 6, 6, 15, 6, 15, 15, 15, 7, 7, 10, 7, 7, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 15, 10, 10, 15, 10, 10, 15, 10, 6, 6, 6, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 20, 20, 20, 20, 20, 7, 7, 21, 7, 7, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6, 6, 6, 7, 20, 20, 21, 20, 20, 6, 6, 6, 7, 20, 20, 21, 20, 20, 6, 6, 6, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 2, 6, 3, 7, 2, 2, 6, 6, 6, 2, 6, 2, 6, 2, 2, 6, 6, 6, 2, 6, 2, 6, 2, 2, 6, 6, 7, 3, 7, 3, 7, 3, 7, 3, 7, 7, 3, 7, 3, 7, 3, 7, 3, 7, 6, 2, 6, 3, 7, 2, 2, 6, 6, 13, 13, 13, 13, 13, 13, 13, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 11, 11, 11, 22, 22, 11, 22, 11, 11, 19, 17, 17, 19, 19, 19, 19, 17, 19, 13, 13, 13, 13, 19, 19, 19, 19, 19, 8, 8, 11, 8, 8, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 11, 9, 8, 11, 22, 11, 11, 13, 14, 13, 13, 19, 19, 19, 17, 19, 8, 8, 9, 9, 8, 8, 9, 8, 8, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 22, 22, 22, 22, 22, 9, 11, 11, 9, 11, 11, 9, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 22, 8, 8, 22, 8, 22, 8, 8, 11, 8, 8, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12, 23, 23, 12, 12, 23, 12, 23, 23, 23, 23, 23, 23, 23, 23, 23, 12, 12, 12, 12, 12, 12, 12, 12, 12, 23, 22, 23, 22, 23, 22, 22, 23, 23, 12, 11, 12, 11, 12, 11, 12, 11, 12, 12, 11, 12, 22, 23, 11, 12, 11, 12, 12, 11, 12, 22, 23, 11, 12, 11, 12, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 16, 22, 16, 22, 16, 22, 22, 16, 16, 11, 11, 18, 11, 18, 11, 18, 11, 18, 11, 11, 11, 22, 22, 11, 22, 11, 11, 16, 18, 18, 16, 16, 16, 18, 16, 16, 8, 8, 11, 9, 8, 11, 22, 11, 11, 22, 22, 22, 22, 22, 22, 22, 22, 22, 11, 11, 11, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9, 22, 22, 22, 22, 22, 9, 9, 9, 9, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 11, 8, 8, 11, 11, 11, 11, 8, 8, 11, 8, 8, 11, 11, 11, 11, 11, 11, 11, 22, 22, 11, 22, 11, 11, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 11, 9, 8, 11, 22, 11, 11, 13, 14, 13, 13, 14, 13, 13, 14, 13, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 19, 19, 19, 19, 19, 13, 17, 13, 13, 13, 13, 13, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 19, 19, 19, 19, 19, 14, 19, 14, 14, 17, 14, 14, 17, 17, 17, 17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 18, 18, 16, 16, 16, 18, 16, 16, 23, 23, 23, 23, 23, 23, 23, 23, 23, 12, 12, 12, 12, 12, 12, 12, 12, 12, 19, 19, 23, 19, 23, 19, 19, 23, 23, 12, 17, 12, 17, 12, 17, 12, 17, 12, 12, 12, 12, 23, 23, 12, 12, 23, 12, 19, 17, 17, 19, 19, 19, 19, 17, 19, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 16, 19, 16, 19, 16, 19, 19, 16, 16, 18, 17, 18, 17, 18, 17, 18, 17, 18, 16, 17, 18, 19, 16, 19, 19, 16, 16, 16, 17, 18, 19, 16, 19, 19, 16, 16, 13, 14, 13, 13, 19, 19, 19, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 13, 13, 13, 19, 19, 19, 19, 19, 13, 13, 13, 13, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 14, 14, 17, 14, 14, 17, 17, 17, 17, 14, 14, 17, 14, 14, 17, 17, 17, 17, 19, 17, 17, 19, 19, 19, 19, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 14, 13, 13, 19, 19, 19, 17, 19, 10, 12, 10, 10, 15, 12, 12, 23, 12, 20, 20, 21, 16, 20, 16, 18, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 8, 1, 0, 0, 8, 9, 8, 8, 2, 2, 2, 13, 3, 13, 13, 14, 13, 20, 20, 20, 16, 20, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 23, 23, 23, 23, 23, 23, 23, 23, 23, 12, 12, 12, 12, 12, 12, 12, 12, 12, 15, 15, 15, 23, 15, 23, 23, 23, 23, 15, 15, 15, 23, 15, 23, 23, 23, 23, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 16, 20, 16, 16, 16, 16, 20, 20, 20, 16, 20, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 13, 20, 19, 19, 16, 16, 6, 2, 6, 2, 6, 2, 2, 6, 6, 5, 1, 5, 1, 5, 1, 1, 5, 5, 6, 2, 6, 2, 6, 2, 2, 6, 6, 13, 13, 13, 13, 19, 19, 19, 19, 19, 10, 12, 10, 10, 10, 12, 12, 12, 12, 4, 1, 1, 4, 4, 1, 4, 4, 4, 2, 2, 2, 7, 7, 2, 2, 2, 7, 19, 19, 19, 19, 19, 19, 19, 19, 19, 9, 9, 9, 9, 22, 22, 22, 22, 22, 13, 13, 13, 13, 19, 19, 19, 19, 19, 9, 11, 11, 9, 11, 11, 9, 11, 11, 13, 17, 13, 13, 13, 13, 13, 17, 17, 2, 2, 2, 13, 2, 13, 13, 13, 13, 10, 12, 10, 10, 10, 12, 12, 12, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 23, 23, 23, 23, 23, 23, 23, 23, 23, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 12, 10, 10, 10, 12, 12, 12, 12, 10, 12, 10, 10, 10, 12, 12, 12, 12, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21, 18, 21, 21, 21, 18, 18, 18, 18, 21, 18, 21, 21, 21, 18, 18, 18, 18, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 20, 20, 16, 20, 16, 16, 16, 16, 8, 8, 11, 8, 8, 11, 11, 11, 11, 0, 5, 5, 0, 0, 0, 0, 0, 5, 6, 6, 6, 3, 3, 3, 6, 6, 6, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 8, 10, 0, 4, 11, 12, 11, 12, 4, 0, 4, 0, 4, 0, 4, 0, 4, 7, 3, 7, 3, 7, 3, 7, 3, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 8, 22, 8, 8, 22, 8, 22, 14, 14, 19, 19, 19, 19, 19, 14, 19, 8, 8, 11, 8, 8, 11, 11, 11, 11, 14, 14, 17, 14, 14, 17, 17, 17, 17, 0, 8, 0, 0, 0, 8, 8, 8, 8, 20, 20, 20, 20, 20, 20, 20, 20, 20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 16, 16, 16, 16, 16, 16, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 12, 10, 10, 15, 12, 12, 23, 12, 20, 20, 21, 16, 20, 16, 18, 16, 16, 10, 15, 10, 10, 15, 10, 10, 15, 10, 15, 15, 15, 23, 15, 23, 23, 23, 23, 15, 12, 12, 12, 15, 12, 12, 15, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 23, 23, 10, 23, 10, 10, 12, 10, 10, 10, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 23, 23, 12, 12, 23, 12, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 12, 10, 10, 15, 12, 12, 23, 12, 20, 20, 21, 21, 20, 20, 21, 20, 20, 20, 20, 20, 16, 20, 16, 16, 16, 16, 20, 20, 18, 20, 20, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 16, 21, 16, 16, 16, 21, 16, 16, 21, 18, 21, 21, 21, 18, 18, 18, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 16, 18, 18, 16, 16, 16, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 21, 16, 20, 16, 18, 16, 16, 20, 20, 20, 20, 20, 20, 20, 20, 20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 4, 5, 10, 4, 4, 10, 10, 15, 10, 6, 6, 6, 7, 20, 20, 21, 20, 20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 23, 15, 23, 23, 23, 23, 20, 20, 20, 16, 20, 16, 16, 16, 16, 15, 12, 12, 12, 15, 12, 12, 15, 12, 20, 20, 18, 20, 20, 18, 18, 20, 20, 6, 6, 6, 6, 20, 20, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 23, 23, 10, 23, 10, 21, 16, 21, 16, 16, 16, 21, 16, 16, 10, 12, 10, 10, 10, 12, 12, 12, 12, 21, 18, 21, 21, 21, 18, 18, 18, 18, 4, 4, 10, 4, 4, 10, 10, 10, 10, 12, 11, 12, 22, 23, 11, 12, 11, 12, 16, 17, 18, 19, 16, 19, 19, 16, 16, 16, 19, 16, 19, 16, 19, 19, 16, 16, 12, 11, 12, 11, 12, 11, 12, 11, 12]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work9 : certified 9 2 ids9 ts9 refs9 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids129 : List Nat := [382, 2174, 33554558, 2147483774, 2414, 8558, 65902, 524654, 2097518, 33554798, 268435822, 2147484014, 67946, 82282, 33620330, 67174762, 2147549546, 33086, 34878, 49214, 98366, 557118, 4227134, 33587262, 67141694, 2147516478, 35118, 41262, 49454, 98606, 557358, 2130222, 4227374, 33587502, 67141934, 268468526, 2147516718, 100398, 106542, 114734, 622638, 2195502, 4292654, 33652782, 67207214, 268533806, 2147581998, 100650, 114986, 622890, 4292906, 33653034, 67207466, 2147582250, 35132, 49468, 98620, 557372, 4227388, 33587516, 67141948, 2147516732, 100412, 114748, 622652, 4292668, 33652796, 67207228, 2147582012, 100652, 106796, 114988, 622892, 2195756, 4292908, 33653036, 67207468, 268534060, 2147582252, 8421662, 8423454, 8429598, 41975838, 276856862, 2155905054, 8423694, 8429838, 8487182, 8945934, 10518798, 41976078, 276857102, 2155905294, 8423706, 8429850, 8438042, 8487194, 8945946, 10518810, 12615962, 41976090, 75530522, 276857114, 2155905306, 8489226, 8495370, 8503562, 42041610, 75596042, 276922634, 2155970826, 8489240, 8495384, 42041624, 276922648, 2155970840]
def ts129 : List Nat := [1526406872092677412414377926629525963251170272789184832, 1529451041471011278576686140956149044131415009773801504, 1529306494106436965612749965350519896370212380810463296, 1526406872092317722975692603108198085293451812454990144, 1529451041470651589138000817434821166173696549439606816, 1529306494106077276174064641829192018412493920476268608, 1530804487567815157094562719724898700892415850808019456, 1526455054547175827297004661643407801213852688776102432, 1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1530804487568174846533248043246226578850134311142214144, 1526455054547535516735689985164735679171571149110297120, 1192536829442857634827897414909695511285630867135316295, 1192536829442497945389212091388367633327912406801121607, 1192488646987999530506585356374485795365229990814204455, 1192488646987639841067900032853157917407511530480009767, 1188139213967360200709027298292994895686666828782291463, 1188139213967000511270341974771667017728948368448096775, 1189637207429098081629525376188701578166588759114041415, 1189492660064523768665589200583072430405386130150707239, 1189637207428738392190840052667373700208870298779846727, 1188042849057643992066403181222575463845865076140069127, 1189492660064164079226903877061744552447667669816512551, 1188042849057284302627717857701247585888146615805874439]
def refs129 : List Nat := [0, 1, 2, 0, 3, 4, 5, 3, 6, 7, 3, 3, 1, 8, 1, 4, 1, 8, 1, 8, 1, 1, 1, 4, 9, 4, 4, 9, 4, 9, 4, 4, 4, 10, 2, 2, 5, 10, 2, 2, 10, 2, 2, 2, 6, 5, 5, 6, 5, 5, 6, 5, 5, 5, 8, 10, 10, 9, 6, 6, 6, 9, 6, 6, 11, 0, 0, 3, 11, 0, 0, 0, 11, 0, 0, 7, 3, 3, 7, 3, 3, 3, 7, 3, 3, 1, 11, 11, 4, 7, 7, 4, 7, 7, 7, 0, 2, 0, 3, 5, 3, 5, 3, 3, 3, 10, 8, 10, 10, 10, 8, 10, 10, 10, 8, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 8, 10, 10, 8, 10, 10, 10, 8, 10, 10, 8, 10, 10, 10, 8, 10, 10, 10, 8, 10, 10, 8, 10, 10, 8, 10, 10, 10, 8, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 6, 9, 6, 6, 6, 9, 6, 6, 6, 9, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 6, 6, 9, 6, 6, 6, 9, 6, 6, 9, 6, 6, 6, 9, 6, 6, 6, 9, 6, 6, 9, 6, 6, 9, 6, 6, 6, 9, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 11, 1, 11, 11, 11, 1, 11, 11, 1, 11, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11, 11, 1, 11, 11, 1, 11, 11, 11, 1, 11, 11, 1, 11, 11, 1, 11, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 1, 11, 11, 1, 11, 11, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 4, 7, 7, 7, 4, 7, 7, 4, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 4, 7, 7, 4, 7, 7, 7, 4, 7, 7, 4, 7, 7, 4, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 4, 7, 7, 4, 7, 7, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 1, 1, 8, 1, 4, 4, 9, 4, 9, 4, 4, 4, 1, 8, 1, 4, 1, 8, 1, 8, 1, 1, 1, 4, 9, 4, 4, 9, 4, 9, 4, 4, 4, 8, 8, 8, 9, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 1, 8, 1, 4, 9, 4, 9, 4, 4, 4, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 3, 3, 5, 3, 3, 3, 5, 3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 5, 3, 5, 3, 3, 3, 3, 5, 3, 3, 5, 3, 5, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 5, 3, 5, 3, 3, 3, 2, 10, 2, 2, 5, 6, 5, 5, 6, 5, 5, 5, 10, 10, 10, 6, 10, 10, 10, 10, 10, 10, 10, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 10, 2, 2, 5, 10, 2, 2, 10, 2, 2, 2, 6, 5, 5, 6, 5, 5, 6, 5, 5, 5, 10, 10, 10, 6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 2, 2, 6, 5, 5, 6, 5, 5, 5, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 0, 11, 0, 0, 3, 7, 3, 3, 3, 7, 3, 3, 11, 11, 11, 7, 11, 11, 11, 11, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 0, 0, 7, 3, 3, 3, 7, 3, 3, 11, 0, 0, 3, 11, 0, 0, 0, 11, 0, 0, 7, 3, 3, 7, 3, 3, 3, 7, 3, 3, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 14, 12, 13, 14, 15, 14, 21, 23, 18, 19, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 14, 12, 13, 14, 15, 14, 21, 23, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 14, 12, 13, 14, 15, 14, 21, 23, 18, 19, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 16, 18, 20, 19, 22, 12, 16, 17, 16, 21, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 16, 18, 20, 19, 22, 12, 16, 17, 16, 21, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 16, 18, 20, 19, 22, 12, 16, 17, 16, 21, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 18, 18, 20, 14, 15, 12, 16, 17, 18, 21, 12, 12, 13, 14, 15, 12, 16, 17, 18, 19, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 13, 12, 13, 14, 15, 13, 16, 17, 20, 22, 20, 18, 20, 14, 15, 13, 16, 17, 20, 23, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 21, 18, 20, 19, 22, 14, 21, 23, 16, 21, 23, 18, 20, 19, 22, 15, 21, 23, 17, 23, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 21, 18, 20, 19, 22, 14, 21, 23, 16, 21, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 21, 18, 20, 19, 22, 14, 21, 23, 16, 21, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 23, 18, 20, 19, 22, 15, 21, 23, 17, 23, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 23, 18, 20, 19, 22, 15, 21, 23, 17, 23, 14, 12, 13, 14, 15, 14, 21, 23, 18, 19, 14, 12, 13, 14, 15, 14, 21, 23, 18, 19, 19, 12, 13, 19, 22, 14, 21, 23, 16, 19, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 15, 12, 13, 14, 15, 15, 21, 23, 20, 22, 22, 12, 13, 19, 22, 15, 21, 23, 17, 22, 16, 18, 20, 19, 22, 12, 16, 17, 16, 21, 16, 18, 20, 19, 22, 12, 16, 17, 16, 21, 21, 18, 20, 19, 22, 14, 21, 23, 16, 21, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 23, 18, 20, 19, 22, 15, 21, 23, 17, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23, 23, 18, 20, 19, 22, 15, 21, 23, 17, 23, 17, 18, 20, 19, 22, 13, 16, 17, 17, 23]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work129 : certified 129 2 ids129 ts129 refs129 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids2147483649 : List Nat := [142639254, 142639382, 142641174, 142647318, 176193558, 411074582, 142639506, 142647570, 142655762, 142704914, 143163666, 144736530, 146833682, 411074834, 142705040, 142713104, 411140368]
def ts2147483649 : List Nat := [1529451041470651589138000817434821166173696549439606816, 1529450852890514538049933899462179296013154572290267168, 1529451041471011278576686140956149044131415009773801504, 1530900852477891055175872160316646010690936063784440064, 1529450852889975003891905914180187479076576881789018144, 1530900852477531365737186836795318132733217603450245376, 1529450475729161367557744092952911921818915236988917792, 1530900663897394314649119918822676262572675626300905728, 1529450475728981522838401431192247982840056006821863456, 1530900286736041144156930112313408888378436290999556352, 1530900286735861299437587450552744949399577060832502016, 1530900663896854780491091933540684445636097935799656704, 1529306494106077276174064641829192018412493920476268608, 1529113575706507807800749489715711284570348438042466368, 1530804487568174846533248043246226578850134311142214144, 1529306494106436965612749965350519896370212380810463296, 1529113575705968273642721504433719467633770747541217344, 1530804487567815157094562719724898700892415850808019456, 1530611569168245688721247567611417967050270368374217216, 1530225732367847838939218631059808926513964792336802304, 1530611569167706154563219582329426150113692677872968192, 1528727738906289802738063214924766183012902092172105792, 1528727738906109958018720553164102244034042862005051456, 1530225732368027683658561292820472865492824022503856640, 1526406872092317722975692603108198085293451812454990144, 1520414709665229148205633373552729485213222113978620224, 1526455054547535516735689985164735679171571149110297120, 1526406872092677412414377926629525963251170272789184832, 1520414709664689614047605388270737668276644423477371200, 1526455054547175827297004661643407801213852688776102432, 1520462892120087252526945432087939201133622990299732512, 1508478567264651189951428340652354428121148982177096224, 1520462892119547718368917446805947384197045299798483488, 1508430384809793085630116282117144712200748105855983936, 1508430384809972930349458943877808651179607336023038272, 1508478567264831034670771002413018367100008212344150560, 1530611474877997318457871446864433092991140149632455424, 1529113434271135252405685308595233973481653109929824352, 1530804204697429735743119681005271956672743654916918016, 1530225449497102728149090268818854304336574136111506176, 1530803827536076565250929874496004582478504319615568640, 1529305786929214499198743736226805462969017279912937568, 1529306164090567669690933542736072837163256615214286944, 1529112868529105496667400598831332912190294106977886304, 1530610909135967562719586737100532031699781146680517376, 1530225638077779313395185172073487991433693803762094848, 1528727597470917247342999033804288871924206764059463776, 1528727408890240662096904130549655184827087096408875104, 1520462797829838882263569311340954327074492771557970720, 1520414568229856592810569192432252174124526785865978208, 1526454771676790405945561622923781056994180492885000992, 1508478284393906079161299978411399805943758325951800096, 1526454394515437235453371816414513682799941157583651616, 1526406164915454946000371697505811529849975171891659104, 1526406542076808116492561504015078904044214507193008480, 1520414002487826837072284482668351112833167782914040160, 1520462232087809126525284601577053265783133768606032672, 1508430054793923789708299859502697652993792340259807584, 1508430243374600374954394762757331340090912007910396256, 1508478472974582664407394881666033493040877993602388768, 1520318250465264569299633135735325179313290142594632512, 1520318203320140384167945075361832742283725033223752288, 1526117494492783675696377213177313045551374358637200192, 1508141007209899348912115568664931794500952191703999296, 1526117447347659490564689152803820608521809249266319968, 1508140960064775163780427508291439357471387082333119072, 1525731610547441485502002878012875506964362903395959392, 1508333878464884166311770645686911908250110255268170336, 1519739495264937561705603723548907526977120623789220672, 1519739448119813376573915663175415089947555514418340448, 1525731657692565670633690938386367943993928012766839616, 1508333925610008351443458706060404345279675364639050560, 1530611474877367861940172130702109306565132844047684608, 1530225449497012805789418937938522334847144521027984384, 1530804204696800279225420364842948170246736349332147200, 1529113434270460834708150326992744202310930996803293312, 1530803827535806798171915881855008674010215474364992512, 1530610909135877640359915406220200062210351531596995584, 1529112868528970613127893602510834957956149684352604288, 1529305786928899770939894078145643569756013627120601216, 1529306164089893251993398561133583065992534502087755904, 1530225638077509546316171179432492082965404958511518720, 1528727408890105778557397134229157230592942673783593088, 1528727597470602519084149375723126978711203111267127424, 1520462797829209425745869995178630540648485465973199904, 1508478284393816156801628647531067836454328710868278304, 1526454771676160949427862306761457270568173187300230176, 1520414568229182175113034210829762402953804672739447168, 1526454394515167468374357823773517774331652312333075488, 1520462232087719204165613270696721296293704153522510880, 1520414002487691953532777486347853158599023360288758144, 1526406164915140217741522039424649636636971519099322752, 1526406542076133698795026522412589132873492394066477440, 1508430054793788906168792863182199698759647917634525568, 1508430243374285646695545104676169446877908355118059904, 1508478472974312897328380889025037584572589148351812640, 1520318250464635112781933819573001392887282837009861696, 1508141007209809426552444237784599825011522576620477504, 1526117494492154219178677897014989259125367053052429376, 1520318203319465966470410093759342971113002920097221248, 1508140960064640280240920511970941403237242659707837056, 1519739495264847639345932392668575557487691008705698880, 1525731610547126757243153219931713613751359250603623040, 1508333878464569438052920987605750015037106602475833984, 1519739448119678493034408666854917135713411091793058432, 1526117447346985072867154171201330837351087136139788928, 1525731657692295903554676945745372035525639167516263488, 1508333925609738584364444713419408436811386519388474432, 1508140865774391909977544391223956529178112440966075264, 1508140865774436871157380056664122513922827248507835488, 1520317543287772335806612913970614837443806196446530656, 1519739353829475083950868211548098246398995680593056864, 1520317543287727374626777248530448852699091388904770432, 1519739353829430122771032546107932261654280873051296640, 1525731327676381646453024857690758991573968594378326912, 1508333595593824327262792625364795392859715946250537856, 1526116787315291442203356991412602703681890412489098336, 1526116787315246481023521325972436718937175604947338112, 1525731327676426607632860523130924976318683401920087136, 1508333595593869288442628290804961377604430753792298080, 24354675091496948380802635926352654440626681216521119, 24354580801248578117426515179367780381496462474762911, 24354580801113694577919518858869826147352039849484927, 24065486072099952189554163968109484859091204548106655, 24065486071965068650047167647611530624946781922828671, 24065156056095772728230745033164471417991016326685023, 3768131975783079800949892921151953025796448399300767, 3768131975648196261442896600653998791652025774022783, 3767801959778900339626473986206939584696260177879135, 3045065136907335519945595958061200778683115361329215, 24161945272064531095554401785513790759023175932087199, 24016973601237668406918686497954755497590140005573183, 3382672336918245230453424639474225662589437830518943, 3382672336783361690946428318976271428445015205240959, 6764213189507211905322169459550192044770527804556191, 12756092746210365323938360295392047905328030389770911, 12756092746075481784431363974894093671183607764492927, 12081538378196904825569540802456025019715761894332831, 12081538378062021286062544481958070785571339269054847, 2269808498041019419128396090500257104774329846129183, 1595254130027558920759576597564234219162061350691103, 24161662401319420305426039544559168581632519706823327, 24354533655989509446231458485377389117786930478605151, 24065297491603211662801922474139736740830767064600991, 24017256471982779197047048738909377674980796230837055, 3382106595428023650196700157564981307808125380087967, 3381965159920584715625522716589715984968374642171999, 3044687975913854466441112970121704542162240394403903, 12756187036458735587314481042376921964458249131529119, 6763930318762101115193807218595569867379871579292319, 12756045600951296652743303601401656641618498393613151, 12080972636706683245312816320546780664934449443901855, 12080831201199244310741638879571515342094698705985887, 3767943395286339274197651427182204907536010915795103, 2270091368786130209256758331454879282164986071393055, 1594876969034077867255093609624737982641186383765791, 12177997578161483731569778619860330919647733278313375, 12177337546422891887936933390966212505736202086124191, 6089375950748640616824987725659546981767603083854239, 12033308778079731833062425573255917835605353577063231, 12032648746341139989429580344361799421693822384874047, 3189753936989087418452949004665613862725495062579359, 1884631729921295638760290049777151918957975502611231, 1883971698182703795127444820883033505046444310422047, 24354675091451987200966970486186669695911873674761343, 24354533656079431805902789365709358607216545562123359, 24161662401004692046576381463397275368628866914519679, 24017256472072701556718379619241347164410411314355263, 24065297491288483403952264392977843527827114272297343, 24065156055915928008888083272500532439131786159659359, 3382106594753605952661718555075210137086012253819007, 3381965159381050557597537434597899048390684141181023, 3044687975374320308413127688129887605584549893412927, 12756187036413774407478815602210937219743441589769343, 12756045601041219012414634481733626131048113477131359, 6763930318447372856344149137433676654376218786988671, 12080972636032265547777834718057009494212336317632895, 12080831200659710152713653597579698405517008204994911, 2270091368876052568928089211786848771594601154911263, 3767943394971611015347993346020311694532358123491455, 3767801959599055620283812225543000605837030010853471, 1594876968494543709227108327632921046063495882774815, 12177997578116522551734113179694346174932925736553599, 12177337545748474190401951788476441335014088959855231, 12033308778169654192733756453587887325034968660581439, 6089375950433912357975329644497653768763950291550591, 12032648745801605831401595062369982485116131883883071, 1884631730011217998431620930109121408387590586129439, 3189753936674359159603290923503720649721842270275711, 1883971697643169637099459538891216568468753809431071, 3045065136727490800602934197397261799823885194303551, 12177290401253745576413207577307790731456285173484639, 12177290400624289058713891414984004305448979588975455, 12032743036679432612477031971678642970253656210150463, 12032743036049976094777715809354856544246350625641279, 6088668773571135382654424042111098325287309728481631, 1884065988520996418174896448199877053606278135698463, 1884065987891539900475580285876090627598972551189279, 3189046759811582184282385321117165206245201707206751, 3044499395237269220346209715488017445042572743872575, 6378753550642377334825701177872464681563517235774367, 3189376775995606364948466016726117626204620095654047, 24161945272019569915718736345347806014308368390327423, 24016973601057823687576024737290816518730909838547519, 3189376775321188667413484414236346455482506969385087, 6040486318713031061342365506901382404886433407369791, 1691336169088579132926662307361013372002772851264543, 1691336168459122615227346145037226945995467266755359, 6088998789755159563320504737720050745246728116928927, 6378093518903785491192855948978346267651986043585183, 6764213189462250725486504019384207300055720262796415, 6088998789080741865785523135230279574524614990659967, 2269808497861174699785734329836318125915099679103519, 6378753550597416154990035737706479936848709694014591, 6378093518229367793657874346488575096929872917316223, 1595254129847714201416914836900295240302831183665439, 6378046373734639179669130135319924493372069130945631, 6378046373105182661969813972996138067364763546436447, 6040769189727908930484720388851913050565934883177535, 6040769189098452412785404226528126624558629298668351, 1691053298073701263784307425410482726323271375456799, 1594688388357492621160190354991050885521518733234463, 24161615256150273993902313730900746807352602794183775, 24161615255880506914888321089904838339063757543639903, 24017067891575961029966138125271599046149973830849599, 24017067891306193950952145484275690577861128580305727, 3189046759451892745597061799789287248526741373241439, 3044499394877579781660886194160139487324112409907263, 6763883173323187724656088763941239624811109416108895, 2269902788379312042175847717817100653334163671405599, 1594688387997803182474866833663172927803058399269151, 6041146350451622904975210735795500818797964599558975, 1691713330082060186431145295300509608523647818189855, 1691053297714011825098983904082604768604811041491487, 6763883173592954803670081404937148093099954666652767, 6088668773211445943969100520783220367568849394516319, 2269902788109544963161855076821192185045318420861727, 6041146350721389983989203376791409287086809850102847, 6040486318353341622657041985573504447167973073404479, 1691713329812293107417152654304601140234802567645983]
def refs2147483649 : List Nat := [0, 1, 2, 3, 2, 4, 0, 5, 0, 5, 0, 0, 1, 4, 6, 7, 1, 8, 6, 9, 6, 9, 6, 6, 8, 10, 8, 8, 11, 4, 10, 8, 8, 3, 5, 7, 7, 7, 10, 7, 3, 3, 7, 7, 7, 11, 5, 5, 11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10, 2, 0, 1, 1, 1, 8, 1, 2, 2, 1, 1, 1, 4, 0, 0, 4, 4, 4, 4, 4, 4, 8, 6, 6, 6, 8, 8, 8, 8, 8, 8, 0, 6, 7, 1, 8, 11, 4, 10, 8, 8, 12, 13, 14, 15, 15, 16, 17, 12, 12, 17, 12, 12, 14, 17, 18, 18, 18, 19, 14, 18, 14, 18, 18, 18, 17, 20, 17, 20, 20, 20, 20, 20, 20, 13, 16, 18, 21, 13, 22, 23, 21, 21, 23, 21, 21, 19, 22, 22, 20, 22, 16, 19, 22, 22, 19, 23, 23, 23, 19, 19, 19, 19, 19, 19, 15, 12, 13, 13, 13, 22, 15, 13, 15, 13, 13, 13, 12, 16, 12, 16, 16, 16, 16, 16, 16, 12, 18, 21, 13, 20, 22, 16, 19, 22, 22, 22, 21, 21, 21, 22, 22, 22, 22, 22, 22, 24, 25, 26, 27, 27, 28, 29, 24, 24, 24, 29, 24, 26, 29, 30, 30, 30, 31, 26, 26, 30, 30, 30, 30, 29, 29, 32, 32, 32, 32, 32, 32, 32, 27, 24, 25, 25, 25, 33, 27, 27, 25, 25, 25, 25, 24, 24, 28, 28, 28, 28, 28, 28, 28, 24, 30, 25, 34, 32, 28, 33, 33, 31, 33, 25, 28, 30, 25, 34, 33, 35, 34, 34, 34, 35, 34, 31, 33, 33, 32, 28, 33, 33, 31, 33, 31, 35, 35, 35, 31, 31, 31, 31, 31, 31, 33, 34, 34, 34, 33, 33, 33, 33, 33, 33, 36, 37, 38, 36, 36, 39, 38, 36, 36, 36, 38, 36, 38, 40, 41, 42, 42, 43, 40, 40, 41, 41, 41, 41, 40, 44, 40, 44, 44, 44, 44, 44, 44, 36, 45, 37, 46, 37, 47, 45, 45, 46, 46, 46, 46, 39, 45, 45, 39, 39, 39, 39, 39, 39, 39, 43, 47, 47, 44, 39, 47, 47, 43, 47, 37, 36, 42, 37, 37, 47, 42, 37, 37, 37, 42, 37, 41, 46, 37, 44, 39, 47, 47, 43, 47, 41, 41, 43, 41, 43, 43, 43, 43, 43, 43, 46, 47, 46, 46, 47, 47, 47, 47, 47, 47, 48, 49, 50, 48, 48, 51, 50, 48, 48, 50, 48, 48, 50, 52, 53, 54, 54, 55, 52, 53, 52, 53, 53, 53, 52, 52, 56, 56, 56, 56, 56, 56, 56, 49, 48, 54, 49, 49, 57, 54, 49, 49, 54, 49, 49, 53, 49, 58, 56, 57, 51, 55, 57, 57, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 48, 59, 49, 49, 58, 57, 59, 58, 59, 58, 58, 58, 51, 59, 59, 51, 51, 51, 51, 51, 51, 51, 55, 57, 57, 56, 57, 51, 55, 57, 57, 58, 57, 58, 58, 57, 57, 57, 57, 57, 57, 60, 61, 60, 62, 60, 63, 60, 62, 60, 62, 60, 60, 61, 60, 61, 64, 61, 65, 61, 64, 61, 64, 61, 61, 61, 66, 67, 65, 68, 63, 69, 65, 65, 62, 70, 64, 66, 64, 69, 66, 70, 70, 66, 66, 66, 70, 70, 68, 68, 68, 68, 68, 68, 68, 66, 66, 66, 69, 69, 69, 69, 69, 69, 69, 60, 71, 61, 61, 67, 65, 67, 71, 71, 67, 67, 67, 71, 63, 71, 63, 63, 63, 63, 63, 63, 67, 67, 65, 67, 65, 65, 65, 65, 65, 65, 63, 65, 69, 65, 65, 68, 63, 69, 65, 65, 72, 73, 74, 72, 72, 75, 74, 72, 72, 72, 74, 72, 76, 74, 77, 77, 77, 78, 76, 77, 76, 77, 77, 77, 76, 76, 79, 79, 80, 80, 79, 79, 79, 81, 72, 73, 73, 73, 82, 73, 81, 81, 73, 73, 73, 81, 81, 83, 75, 83, 75, 83, 83, 83, 73, 77, 73, 82, 78, 82, 82, 82, 78, 82, 72, 75, 77, 73, 82, 82, 79, 83, 75, 82, 78, 82, 80, 75, 75, 80, 75, 75, 75, 80, 75, 79, 78, 78, 78, 79, 78, 79, 78, 78, 78, 83, 82, 82, 82, 82, 83, 83, 82, 82, 82, 84, 85, 86, 84, 84, 87, 86, 84, 84, 86, 84, 84, 88, 86, 89, 89, 89, 90, 88, 88, 89, 89, 89, 89, 88, 91, 88, 91, 92, 92, 91, 91, 91, 84, 87, 89, 93, 85, 93, 91, 87, 94, 90, 93, 93, 92, 87, 87, 92, 87, 87, 92, 87, 87, 91, 90, 90, 90, 91, 91, 90, 90, 90, 90, 95, 84, 85, 85, 85, 93, 85, 95, 95, 85, 85, 85, 95, 94, 95, 87, 87, 94, 94, 94, 94, 85, 89, 93, 85, 90, 93, 93, 90, 93, 93, 94, 93, 93, 93, 93, 94, 94, 93, 93, 93, 96, 97, 96, 98, 96, 99, 96, 98, 96, 98, 96, 96, 96, 99, 100, 101, 97, 100, 99, 102, 103, 104, 100, 100, 99, 105, 99, 99, 105, 99, 105, 99, 99, 106, 98, 101, 101, 101, 104, 106, 106, 101, 101, 101, 101, 102, 106, 106, 105, 102, 105, 102, 102, 102, 102, 104, 104, 104, 102, 102, 104, 104, 104, 104, 107, 96, 97, 97, 97, 100, 107, 97, 107, 97, 97, 97, 103, 107, 107, 99, 99, 103, 103, 103, 103, 103, 100, 100, 100, 103, 100, 103, 100, 100, 100, 97, 100, 101, 97, 100, 104, 100, 104, 100, 100, 108, 109, 110, 111, 109, 108, 112, 113, 108, 114, 115, 108, 110, 112, 110, 116, 110, 112, 110, 116, 110, 116, 110, 110, 112, 117, 112, 112, 117, 112, 117, 112, 112, 111, 113, 118, 111, 111, 113, 118, 111, 111, 118, 111, 111, 114, 113, 113, 114, 113, 113, 114, 113, 113, 114, 116, 118, 118, 117, 114, 114, 114, 117, 114, 109, 108, 119, 109, 109, 108, 119, 109, 109, 109, 119, 109, 115, 108, 108, 115, 108, 108, 108, 115, 108, 115, 110, 119, 119, 112, 115, 115, 112, 115, 115, 108, 109, 111, 109, 108, 113, 108, 113, 108, 108, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 121, 122, 123, 124, 131, 132, 133, 128, 129, 134, 135, 136, 137, 138, 125, 126, 127, 139, 140, 120, 141, 142, 143, 144, 125, 145, 127, 146, 147, 148, 149, 150, 151, 124, 152, 153, 154, 128, 155, 156, 157, 122, 158, 159, 160, 161, 162, 163, 129, 164, 165, 166, 167, 168, 169, 126, 170, 171, 172, 173, 174, 175, 123, 176, 177, 178, 179, 180, 181, 182, 121, 183, 184, 185, 186, 187, 188, 189, 190, 120, 191, 192, 193, 194, 195, 196, 197, 198, 199, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 121, 122, 123, 124, 131, 132, 133, 128, 129, 200, 135, 136, 137, 138, 131, 132, 133, 139, 140, 130, 141, 142, 143, 144, 131, 201, 133, 146, 147, 148, 149, 150, 151, 124, 152, 153, 154, 128, 155, 156, 157, 122, 158, 159, 160, 161, 162, 163, 129, 202, 165, 166, 167, 168, 203, 132, 204, 171, 172, 173, 174, 175, 123, 176, 177, 178, 179, 180, 181, 182, 121, 183, 184, 185, 186, 187, 188, 189, 190, 130, 191, 192, 193, 194, 205, 206, 207, 198, 199, 148, 135, 136, 123, 124, 125, 126, 127, 128, 140, 156, 121, 122, 137, 138, 131, 132, 133, 139, 129, 134, 135, 136, 137, 138, 125, 126, 127, 139, 140, 120, 141, 142, 143, 144, 125, 145, 127, 146, 147, 134, 149, 150, 208, 138, 152, 153, 154, 139, 155, 200, 209, 136, 158, 159, 160, 161, 162, 163, 140, 164, 165, 166, 167, 168, 169, 126, 170, 171, 172, 210, 174, 175, 137, 211, 177, 178, 179, 212, 181, 213, 135, 214, 184, 185, 186, 187, 188, 189, 215, 134, 216, 217, 218, 219, 195, 196, 197, 220, 221, 120, 121, 142, 143, 124, 125, 153, 127, 128, 147, 130, 141, 122, 123, 144, 131, 161, 133, 146, 129, 134, 135, 136, 137, 138, 125, 126, 127, 139, 140, 120, 141, 142, 143, 144, 125, 145, 127, 146, 147, 148, 209, 150, 151, 144, 152, 145, 154, 146, 155, 156, 157, 142, 208, 159, 160, 201, 162, 163, 147, 164, 222, 223, 224, 225, 169, 145, 170, 226, 227, 173, 174, 228, 143, 176, 177, 229, 179, 180, 230, 182, 141, 183, 184, 231, 186, 232, 188, 233, 190, 120, 191, 192, 193, 194, 195, 196, 197, 198, 199, 148, 135, 150, 143, 124, 125, 153, 127, 128, 155, 130, 121, 122, 123, 124, 131, 132, 133, 128, 129, 134, 149, 136, 158, 138, 152, 126, 154, 139, 140, 120, 157, 142, 151, 144, 152, 145, 154, 146, 147, 148, 149, 150, 151, 124, 152, 153, 154, 128, 155, 200, 209, 150, 208, 159, 160, 201, 162, 163, 155, 164, 165, 223, 224, 168, 169, 153, 170, 171, 227, 173, 234, 228, 151, 176, 235, 229, 236, 180, 230, 213, 149, 214, 237, 185, 238, 187, 239, 189, 215, 148, 216, 217, 193, 194, 195, 196, 197, 198, 221, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 156, 141, 122, 137, 159, 131, 161, 133, 163, 129, 200, 149, 136, 158, 138, 160, 132, 162, 139, 140, 130, 157, 142, 151, 144, 160, 201, 162, 146, 147, 134, 209, 150, 208, 159, 152, 145, 154, 163, 155, 156, 157, 122, 158, 159, 160, 161, 162, 163, 129, 202, 222, 166, 167, 225, 203, 161, 204, 226, 172, 210, 234, 175, 158, 211, 235, 178, 236, 212, 181, 182, 157, 183, 237, 231, 238, 232, 239, 233, 190, 156, 191, 192, 218, 219, 205, 206, 207, 220, 199, 164, 165, 122, 123, 168, 169, 126, 179, 180, 172, 202, 121, 166, 167, 124, 203, 132, 188, 171, 190, 210, 135, 136, 137, 138, 169, 126, 127, 212, 215, 120, 222, 223, 224, 225, 125, 145, 170, 198, 199, 148, 234, 150, 151, 168, 152, 153, 236, 128, 221, 156, 157, 166, 237, 159, 160, 161, 239, 220, 129, 173, 174, 136, 123, 168, 169, 126, 179, 180, 181, 202, 121, 122, 123, 124, 203, 132, 133, 180, 190, 210, 135, 175, 137, 185, 177, 178, 127, 212, 215, 120, 222, 142, 143, 225, 125, 145, 179, 146, 199, 148, 234, 228, 151, 176, 195, 229, 236, 128, 221, 200, 209, 175, 158, 231, 205, 232, 162, 163, 140, 164, 121, 122, 123, 124, 169, 126, 127, 180, 190, 182, 121, 166, 184, 138, 203, 132, 188, 189, 190, 213, 135, 175, 137, 185, 186, 187, 133, 212, 215, 130, 141, 223, 224, 144, 131, 201, 188, 198, 147, 134, 149, 228, 208, 185, 195, 229, 154, 139, 155, 156, 157, 183, 237, 231, 205, 232, 239, 220, 129, 120, 165, 142, 143, 168, 125, 153, 179, 128, 199, 130, 141, 166, 167, 144, 131, 161, 188, 198, 129, 134, 149, 175, 158, 185, 195, 178, 154, 139, 140, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 148, 135, 136, 123, 124, 125, 126, 127, 128, 140, 156, 121, 122, 137, 138, 131, 132, 133, 139, 129, 120, 191, 223, 193, 225, 152, 145, 197, 198, 199, 148, 216, 228, 151, 194, 195, 196, 236, 146, 221, 156, 157, 192, 218, 231, 205, 206, 239, 220, 147, 120, 157, 142, 151, 144, 152, 145, 154, 146, 147, 164, 165, 166, 167, 168, 169, 126, 170, 171, 172, 173, 174, 214, 167, 176, 177, 178, 170, 171, 181, 182, 165, 183, 184, 211, 186, 187, 204, 189, 172, 164, 191, 192, 193, 194, 235, 196, 197, 226, 227, 164, 165, 183, 167, 176, 177, 178, 170, 171, 172, 173, 174, 175, 123, 176, 177, 178, 179, 180, 181, 213, 174, 214, 184, 211, 186, 187, 204, 189, 181, 173, 216, 217, 193, 194, 235, 196, 197, 226, 230, 202, 165, 183, 167, 176, 186, 187, 204, 171, 172, 210, 174, 214, 184, 211, 177, 178, 170, 189, 181, 182, 121, 183, 184, 185, 186, 187, 188, 189, 190, 182, 191, 192, 218, 219, 238, 206, 207, 233, 227, 164, 222, 192, 224, 194, 177, 196, 170, 226, 227, 173, 234, 217, 193, 176, 235, 229, 197, 171, 230, 182, 191, 183, 237, 219, 238, 232, 207, 233, 172, 164, 165, 183, 167, 176, 177, 178, 170, 171, 172, 120, 191, 192, 193, 194, 195, 196, 197, 198, 199]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work2147483649 : certified 2147483649 2 ids2147483649 ts2147483649 refs2147483649 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids1.map (fun h => (1,h)) ++ (ids9.map (fun h => (9,h)) ++ (ids129.map (fun h => (129,h)) ++ (ids2147483649.map (fun h => (2147483649,h)) ++ ([]))))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([1, 9, 129, 2147483649] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · refine ⟨_,_,_,work1,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · refine ⟨_,_,_,work9,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work129,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2147483649,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 22 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 8201 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 268435465 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : 278 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 105 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 32790 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 16777238 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 134217750 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 24585 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 2105353 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 268443657 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
    · exact False.elim ((by decide : 2415919113 ∉ ([1, 9, 129, 2147483649] : List Nat)) subd)
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([1, 9, 129, 2147483649] : List Nat)) (hd : D ∈ charts (count u x))
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    ∃ D H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨sh,col,top⟩ := atChart u x hu hx lo hi D E hE db
  obtain ⟨ids,ts,refs,cert,sub⟩ := dispatch _ (by omega) D hd subd
  obtain ⟨l,h,inl⟩ := menuMem _ _ _ ⟨lo,hi⟩ sh col top
  obtain ⟨H,hl,F,adj,fix,hit⟩ := resolve _ _ _ _ _ cert l h
  refine ⟨D,H,sub H hl,F.trans E,fun i j => ?_,fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy D H i = mass x (E (F i))
    have t := columnTypes u x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold hole at ind
    rw [occupancy,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega
end Q6TwoAxis.Pair26
namespace Cert26
open Q6TwoAxis.Pair26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = (labels26) ∧
    (labels26).all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ (labels26)) :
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
set_option maxHeartbeats 1500000 in
theorem reject (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ labels26) (G : N ≃ W)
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
  case isFalse => simp at occ1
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
        cases ca : v a.val <;> cases cb : v (a.val+32) <;> simp [ca,cb] at t ⊢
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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
def host : Nat := 14499974248376049297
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
end Q6TwoAxis.Pair26
end
open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj link fr
  obtain ⟨D,sub,p,E,lo,hi,hd,hE,db⟩ := fr
  have hx : ordered 27 z := ⟨inj,link⟩
  let y : Pair26.X := fun i j => z i (p j)
  have hy : ordered 27 y := by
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
  obtain ⟨D',H,lab,G,hG,hm⟩ := cover 27 y rfl hy lo hi D sub hd E hE db
  let x := y
  obtain ⟨r,m,s,e⟩ := reject 27 x rfl hy D' H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  refine ⟨t,ht.bd,ht.inj,ht.link,fun a => ?_⟩
  change m = host at s
  subst m
  have u : host.testBit (t a) = true ↔ present (physical x G r) (t a) := ⟨e.1 _,e.2 _⟩
  change host.testBit (t a) = true ↔ _
  rw [u,present,decide_eq_true_eq]
  change (∃ i, t (z i) = t a) ↔ _
  simp only [ht.inj.eq_iff]
