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
def b0 : List Entry := [(22,10729,26,0x42a352cd89d6547611ce8f1c375f0a57c25d8953340c24185191642248b226c881289329342cd081c290695462549d2a9c2c8617c79c1838c4c966255893204683040c270b838e0c982084889485062a1c8890a),(22,68073,14,0x4289066c99b5ea973ac4ab126647de71b86bed9af84bd7625599726bcf8f1a46651a36aab93accb9bb4f0f39366191a324da1539468d87061a1c6468a9352646a12226d2e997979f1a3cc3438c8d363c58a54a9064b132468dab8e4e9ba769b1e2ee4d9832848896468ab2265961c485160d184a95289320d870618992345499424448d6871a1528daa372ab0e175c7921418589aa348890a),(22,526825,12,0x54a906a3084c2a861610270ad1a772590c2e8f1ac55430b93ae0d1914619122c258912a420c9a8c4ab120648c295519166440d12a0c10289c2e0d383260822242909112b072c1a71214),(22,2099689,16,0x4499320d1854951a14c891352644d2624d81222386b438d0b1485064d2a56ef3a3c6db5cb2a0218021418060218d68f3ae8d982ef8f1f2c69893583961c1ac4c916159b5359343093a2dac8617469b9f26e4c9b2e5ae40ac2e8d4e1eb871e3084889152aa322cb0e2c1a3991a644d10a2490a0c),(22,33556969,16,0x10a252a4c20d4c58430955902b0ac1cf0f1c1261891265aa5460daf373e5dd1e30c48952d61c1838a871a194a62a1c906343869a16282a544a8b0e0ca2d0ab02251916644c72214c8d12),(22,268437993,16,0x106151a2c2252d18430966759d1e6e58baa1ce8d9a1861a142a4e95260ceab93adca97726cc3428589d87060d291a6455195462536ae4e9bb5b3cbe1f76570bd3a7cf66aa185c987274d97645863428547291a88532346591324264d2854a2536ce8f1bb3ababe1fb55b0be3c7cee6b2185d187478d9718d0a16543851aa8c8b302849895624c6a112c4c91),(22,2147486185,28,0x1120c99b518906254e99230a551644d910344a83040a270b834e0c98208890a42444af1eb072c1a328d2b1664ceb2a3b08e787869d355db97624ccd03088512685908922d0ab42090614),(22,33620457,26,0x42a912c56957a754f7b2f0fbddb8449558347bc3a7dd1b16b07177478c0c393a6576854e562e7abd75d3178d1ef8f343854faed973b0dc6a75a1c2a3eb1e2e3920c28c8b32264a644b13a95e995bdecdc3ef75e112d0a971af0e9f746c9b42c3dd1e3050e4f9f51b546e54bbe3c5961c1a7eb36b963f0dc5a7561c1a5cb4e3c3d21418a872a168890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(22,2147549673,28,0x1120d1a33214a64689525469112143948b5234c93130a949a4a8d0b626498aaf26cd97874c33362d89927b6abe12e8851242248b42cd0a9483264d4852991a254951a4448516624d895322c8c29546532344d499164a7d1b365e1d30acd9352645dd69f847a2242909112b072c1a90a0c),(22,2621929,16,0x10a24161498590c37308615c38f68b2185e1e385aa64b2184b2a1ce8f38386ad5c8158570e3ce4da916e0e383464c099326c5eb9e630dcc1787ab98c26cb4e1e7950e30b0e0d54685b1328449119329342ca8d0e687120c282a54a895161c1906c3438c0c2932258114830a322c385b23488512),(22,34079209,28,0x44852aa322cc881a2526941a5c2c8619b6959b1ef0e989af0ece1e78b312a4482a342e830a5556550c255e1d2cf0f383460821222511214b072c1a328d2c12470f182384d503088512685908922d0ab42090614),(22,268960233,25,0x106a42a52694b5ae4e9bbf71e6e13def66e13faac7e1d6e3f09eaa5de9f3b59e6e1767dc9d363cb2a1c3550b342a55a9536ca4dc235c9d1c6c5f1829859163540c22144920c28c4ab1204614a9546a4b9ae4e9bbfb2a7e1ac5cf7bd9d85f1e3f69e761dad3f09e6a5de9f3b59e7617479d9f7274d8f4830a322c547322068944994a9342c4151a1c52830a5571550c255c9d2ce4db83460824283111214a46a91684889),(22,2148008425,28,0x1120c9a8c4ab120648c295519166440d12a0c28d2595430967878abc3ae0d383260822242909112b072c1a328d2c12470d9d704709d356b6c12c27a6f181b846f1ae184e9a32dcbd03088512685908922d0ab42090614),(22,100663785,19,0x418542230a98b08612b571550c255e1d583960d3860610a349a162b32655af7a676166fcd9e3e76ede71b876bcdc278feaeaf875bcec2fcf1f3a5ee2e3cb4e8f6859a151ca458d68708241850551a93255c5db3c7613cf4fb52eb479d70607291635a1c4830a322c559104428909a90a94c9972e6ae9b8570f7c7cf552e75c18542c70d6870b0aaf2ed8b666cfb32ec8b22144920c28c4ab12084491),(22,2181038569,10,0x14a95261120d4c58430956d55e1d6e54bac1ab073c3c7048c30d0a16624499089329342cd081c2952a5460b200e16d4dd1b6e4cb897478c312254b109ebc7ac1a7121418a872a1669112),(22,26857,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(22,534761,12,0x152a41a8c214814a04186448b096244a9095064d4625589032468304244848302511214b072c1071214),(22,4204777,8,0x41851145030c0814955161c6440d2428b070c254a931264151a4448511a346144a2d0a945030532244c8293284889),(22,33564905,16,0x10a54a8945a156044a2c183843234c8b32264a24c98a87086871a1529058485020c09a552936e16430b8305df1e5420b1c625550e34c49a11245214188890a),(22,67119337,12,0x152a41a8c214814a04186448b096244a9095064d2624d890324685081584848302511214b072c1071214),(22,2147494121,10,0x52a54984483204a81030c342859891264265061250896264890ad7d0b612ce8f185e3d21418a872a1069112),(22,34081001,12,0x54a951842c68430a81028c3224598912a424caa14204e12088948302960e12b06ac1071214),(22,268962025,25,0x106a42a53150e5420d0a90a281810885124830a312ac4811990a5546459910344a8309060822242921418a46a91084889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(22,2148010217,12,0x152a41a8c214814a04186448b096244a90932a830444882122bc7c8302960e12b06ac1071214),(22,35653865,10,0x14a941a4c31a10c2a04186850b0962449909926a41a572e590c372e8612ef8fba373879e6d42eb61ee85b09f746cbba3c60b31264482c38368304244848302521418a872a1069112),(22,69208297,28,0x44a5068cc52354883226428a060421124510a24d0b3420524caa1420561208890a583909112b06ac1090a0c),(22,2149583081,10,0x52a50693089206281061a142c258912642650612508962648909351c107070cc8126121418a872a1069112),(22,100665577,12,0x152a5461068610c2a040930c89166244a90932a8289c22960e12b06ac1071214),(22,301992169,26,0x10a64193429546254998a4da9ba367b8590c342eb61ee85b09f746cc7172185d183c5cb312ac49901a468309060821222521418a872a102a8d490a28181090614645908922c89b22088512),(22,2181040361,12,0x152a54610a0c812a040a30c89166244a90932a8508138482224bc7c8302960e12b06ac1071214),(22,2415921385,9,0x51a30a8b089206281061a142a29912264264a852a8b226c881a243a8304448848302921418a46a91065091),(22,369098985,16,0x41851184830a040ca3326709a18784d0c3c56861365f8ad0c23e8613c34309e1ae86309b2f5d0c611e607291636c283021a1626d0aa41850551892a570aa187840bc3c66861365f8b50c23e8615c34305e1ce86309b2f6d0c611e607291a2ec28302191618d0a15644d10a242615289264f0b2187840bc3c66861365f8b90c23e8616c34305e1ce86309b2f750c611e6150e1a2ec2830206342858554645981424c4ab12684491),(22,2248147177,12,0x54a906a30a18430a810619122c258912a424caa1c5086120848c8302960e12b06ac1071214),(22,26985,16,0x4184c2251a28144e140c270b83868a9340c2b0b838e0d1918628d1a5c26861766dc1834d0b1332d0a9415468d4b5c2a8617274db830719166850aa214c8d19644c909a50a954b3678590c2e8f1d36e0c1c6850b0a355191660509312ac49a112c4c91),(22,76137,14,0x42897ad2ebd6ac9cec2bc3bf2ed0abc3a6cf8f3072d58b8f3696182e44b1224df9f3a64db8da9630d3d984f093726d0911264c577c7da157860e562e7975cbd72a9cec2bc3bf2e74fba3662ca8ec2707d77c7eb17746dd187c70f32266ad2ebd6ae3f3a6cf8f30d0e363cc8d162952a5ab571c393274d98b75d3875c3cdbe3ed8b9e2ac89b2345961c4850612a54ad5a88e2e393a65a1c28daa372a5d21458706183712ed74e1d70f3af8fb42ad8bb4385170c3c589aa348890a),(22,534889,28,0x44a34aceb82384ee14a5878c29c26b5c29c274cd03088512685908922d0ab4205214aa8c8b322068941a94a852b2e8d9a78758993058ad4b2b20561c964309a7878ed96d62b09b7879c1a7874c313259895204683040a270b834e0c982084889444852c1c90a0c),(22,4204905,26,0x10a8c4a952cd99d9b67e11ed4bbd3ee8f1d3765e1d746cc2c1c718992a32cd8cf0470b42a70de14a9878c29c2733c29c26d8953340c24185108922c89b2204a24ca546cd99daba7e11eccbbb3ee8f1d3765e1d746cc31328449168549b42070a41a5518952752cd975b430fdc2184fba3c74db830718996255893204683040c270b838e0c982084889485062a1c8890a),(22,33565033,14,0x10a251a361c18687191a6458a93b18594e1398554e13540c2112468b42ac89b02240a54a8c8b105871214184a95283490244c2b204e15c7863428584b1224c82a348890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(22,67119465,16,0x106242614d9d555343095364ead6595430965502b0ae1c78ad1610270bc384dc993a5cc0aa346a587060e322c54cb2268851219328c2a35eeeaea185c983a5edbb367cc8a64489b42a39a1c685920c282625268598122952154b6ecdfcb1585f1e3eb071c14c8916485063132c4ab12684491),(22,2147494249,26,0x10a8d4b39e0de1375f0a57c25d8953340c24185191642248b226c881289329342cd081c290695462549d2a9c2c8617c79c1838c4c966255893204683040c270b838e0c982084889485062a1c8890a),(22,592233,28,0x112bd74f3178e5e347873f460cc84ba3ecb9d8579f0e3c95254691121575e1d7c7cf0e52344999ab63eab9b8579f0e3c6a11354e912ed0b342a527cf4f51b966e54b873f260d4950991234da3dcb1f85b9f0e5d1121575e1d7c7cf166254899aad63daa9f85b9f0e5caa12334e891eb072c1a90a0c),(22,2165097,26,0x429912f4e995a3af0e5de9d1a3cfb42c50e566d7ae53b8c2c8e17264c117e3df9b3adc99f9f72c7e11ff68b613eb069c2e592141966ca12226654b973a661e2ea70a9123670f3af8f9648506583865d18746cf2a1c2a75ead7a74793450911361c18321df9d5835f9b1e7cba428706445d528761af52e7612ff547613e70794a890a2c3830751b284491a9c6ca612960e197461d1b3cc8b322688512),(22,33622377,28,0x112bd7ae9e62f1cbc68f0e4cfd2856265e9d1d7871e7de1d1aa873a3c6051a9cba3dedaa3b09a5e7c38f1c885563c48bb42cd0a949f3d3d46e59b956e4cb873f2a158ad7aa476e1cabc3a7d9132ec8b3a3c6091aacda3dcb1f85b9f0e5cb4e3c8890a1eb072c1a90a0c),(22,268503401,9,0x1468b385496553c2d0a16ad92c9e12ce8f3b3e6851bb366d3eaef363e10e39f9f3c74db8308853234c8b129f3e25939b85a9d28b060e1b1c7b70edcb373e5ca93ab56ecd991d7871c3cf974830a449936fd7c554f0e2f2b85d9a364cf7b3ab857873f1e95fcdb4b0d87260d1bac7893726bcf872ed0b0f1c51acfbf7e7aa385873547c249b966e4c3ae1478d8e8f4953ccc36aa961b6a5709a5c787221449b966e4c38fa5eceae16e1d10a24dcb37267cba42830adab488512b069c98726cea91a65091),(22,2147551593,12,0x54a906edc6b4ee363c49c9b6e4cb98336ba4e1b93ed307c21ed2e14f8d0e726cf39306668f3b65ad16e4cb98526569d1a264dcb365c3a346cc1e6d09e58ac34dd1b3428f4a646910a249c3ad1ed4b9d624d60e1ac4ca11244b158326a559abe15cb1f8671e152991a4429b1e241c797b560d3936e4c3c3c74b3126c4a99230a551a361c1832c8b15644cd129e9e8d26e58ad46e59b95265c3dd69f847a2242909112b072c1a71214),(22,2623849,14,0x11214cbcbaf2f3e3cb41c144b0b020468d860608293284889ac5db163c36d6091d84c58b5b3696136f8fbc3a65e183cd0b342071754a1d860d1e2a3b0b830644e151d8489c1fb54a617c70f322cc881a254a9342c4151a4448514a95215abd71b5a7e6cb9d3eb8798546971e14c891620b06ac3890a0c),(22,34081129,28,0x449f3d3d46e59b952e1cfca8551916644091aacda3dcb1f85b9f0e5cb4e3c8890a1eb072c1a3295199375c11c2747614a3846d0308449144289342cd0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(22,268962153,29,0x41a34625a8138655a71385e749c36aa4e17e5cf9e645873234885129a3d68d18d0a102b1265aef8ab09ab48892a3428714a1c5a8612090a0c726dc985234c899312152a5aac8e1d5d470be3e7950e345a957ad65d1b3c7d81834d0b1015ae08e160409552ed4a94852aa322cc881a2552950bed4bba3cf4f983456a3ab1585b6ab1584b9f79d2b0dcb1585f973e79b6b92d84be573b85f1f3c68b312a4111214b47ac1c90a0c1b52977c6b84d5ae35c309a44289393754bb9309061462418953284491),(22,2148010345,28,0x44a34aceb82384ecdc293708d99ae076178787552ef469d3340c221449a1642248b42ad08148326a312ac4819230a5546459910344a830a2aa04e12af0eb83260822242909112b072c1a90a0c),(22,6293865,12,0x5482c215d7502709da58a6861726c9b834e4e9914628cab571c9d376add33010a090c0805010c6602140218100a1218c3975c3cf9e7275c9b303991a4428cb2264acdcbb6653cc158453a346cf9e5a3d60e30a4cad3a344c9854acdc7478dd9b74d404302428200c0431a808600850401848630e5d68f3ee8f1d746cc1a156191a606093126b070d626508922420c9a52a6b8d33878b99c2787ceb5a3f08f7a7de1e3bc66e617479c9d36e0c1a442893126c4819230a551644d910344a830d10270b83260822242909112b072c1a71214),(22,35653993,10,0x52a549844838b0861d314309c1230c3428598912642644a4d08342c50e566d7aa70b21869dcee75b0b70efc79d22e8db7266081f9f72c7e11f4bed16c241b933eb069c2e59214193287172184824283293e2d6083e3e71d1b7460f2a1c69112),(22,69208425,28,0x44a5068cca336fed51d84bfb51d84ff1b5585e18ac5df1f3c3f8a8ec2e4c3c3c7498e5234c89936675951d8473c3c746f1825858933340c21124510a24d0b3420520c9a5526dfbf4cd97fbd5b0fdee784b9fe2e3f0bc30d8bbe3e787cee2d3f08f7a7dc987878e96442893126c4819230a8d0a35191626e4e983346c383065913204a83040a270b83260822242909112b072c1a90a0c),(22,270535017,10,0x52a54984189a30861d31430991824c3428598912642b52bd3a6568ebc3971a3cfa41840a44993a941a2a4c89b38306e1c1d630f783184f9d3165d58fc2eac3e10e75d18665dd9f36c4ca1124498f1ad08146d3efdf9f4b4587c241b930eb449d36363d2d2e5b0906e4c38fa5f68b6120dc99f2e90a0c2d66ca11246852624c8d82065d18746cf2a1c69112),(22,2149583209,26,0x4289329342cd081c29420b0a9472590c24cb3a3ce0e383260490a9424ac1ae0c98392695cb2e8d9eb2d9d5d6c2eac3e10e5d68f3ae8dba3c60b3126b0e0d6264821124521418a870aa3530511c36706d1c26ce5cdb05309e9d8547611dc6d8613c70cd03090614645908922c89b22088512),(22,100665705,20,0x4c99716dc7176f60dc27da152061091127af5fd5d3b0b42a5cb574e1f579dc2d8b17ae9c3b42cd4b953d5febcec2f8f16d6f9f0979e1de953e76bd76858ac72ebc3af3e3c70da34b0491c35edb3367c9edae184ba214844d03049a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(22,301992297,24,0x109c52a4c20261610070ac9a186abac2184eb73edca971231a142cc4893217ef5f8f4a9c4bf73ab613a3189560508906e4c3972c3e9d2a54feed6c2c0a112058bdb267dd1b747950e3429c5195120b0a9386f5a6d82709b3fb304e13c5c4ac1a307322c55814644d8112146a322d40a11644d9103488512),(22,2181040489,19,0x10a95261120d4c58430955902b0ac1cf0f1c1230c342859891216e65c4850650a4d0b14b040e3a30e8f2a1c6cd0a95528d87061a1c2b6999ba06199762548a41851916644072214c8d12),(22,2415921513,16,0x1120c261468d2d1843096ed3430ba3668a93a5da686126e4db83464c0aa34655ae1b4309bb5ebcae13ce4eb9366073234a46996458ab226885121326a42a56786d0c26ecfcead85d1e3ae8d9834299122cc49ac1c35899625508922320d199461525468532244c7291a644d2624d81222d0b342a90614),(22,100729193,12,0x54a972e4f4e1f8b5dc23e7a70eb072d1e367a70ef873f1ef469fa7ff0de136d893726d48b73e5cf1d7060b15b13e6cf9ddbec61566c50b127eedfbd1db872c5cad5a91db872c5fd615c31db872e54f8f7879e1d30b072c1a71214),(22,2181103977,28,0x44a50ac569d1e652f7b370fbdd7844ba364de1d1a1c7aa16a87177478c0a353a557644cd562e7abcaae9d78f0e2d91a26ba3cafb63b09a5e2c38fac78b8e44289342cd0a94950ac4ead1e554f7b2f0fbddb844bc3a55d1b161cbb226c8b0f7478c12353e9529e9db970e4cb2a342eb368f4beb96c269b930e5cb4e3c3d11214b072c1a90a0c),(22,6816105,16,0x106144613edad0c23ed5cb6b4309d36b8f2c38a8d2e1e3acdcbab4309e36b4eac38a4cad1eb070db36aeb50c278eab36a8d2932ac7aa1ca468b303264cb16eb6d8c26cc2a34a4c8e522c6b43890614152a54498d0e14b176d758c274c2c3890a0c52647291a2d91a4428909932614498d0e14b17ae798c278c2c3890a0c546950e151253234b070c442981424345b13284491),(22,36176233,22,0x10a25082c31610c3a62861399628613460490a542a49583550b5439d1e3860d499e9e7b73e5c3dc5a7671e1eb0e2c1c36f68b2186d4d787558f5834d98393e6dce9984ebe387eea50c3752c6130b0e0d9c3cf2a34a870b2084491194a63438a871a4831a10282a54a895161c1961c186871b1e4830a3220385b23488512),(22,69730665,28,0x44a5068ca9b2dc9b3b7db48ec26fd48ec27f8d92c2f0c3e3e7ad48ec2f0f1d1e3948d522cc89c12470f182584cd0308449144289342cd081483264d485355b93676ff0e2d85c5cfc202220020200020218c3977260ddb766cfdcc9786e9cfc3bdc3e10e6db177861f1f3dc5a5e1726dc987a7de1e3a3c9509bddcb61566de1e1ee4e98444851616c4819232a8c29d65e187874f59566e69d1ec8b1220a4c8ba0c2b64b2184b3c3cf0eb83260822242909112b072c1a90a0c),(22,2150105449,14,0x428906c58c113b0be3c70d58b5b609616858f1cc143b0ed82984f7181d85f1e38c8b1a3340c3020468ca99f707617c79c1838a469a522ccd894a45996061a1c64688212224a54a8c8b105871214184a952896a4da6d64309b42444ac1ab8798587171e18d0a1620a85aa348890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(22,101187945,20,0x13265c5b71c5dabb306e12ed0b1f6854818424548b127af5fd5d3b0976854b5779d5f097ae9c3b62e5aba70ed4bb42c54f2eb8e2b6ac1d84bb42c40c2224a858aae9c3bf2ef8b1e7a54f9dbf5ebb42c54ec72ebc3bb36bc5af3e3c70da34b0491c249a1622d0ab4207120c),(22,302514537,22,0x10a250a94a836bed4eba36dcf977478c1a2a45841616430dcc2184f64b2185d1e3424c499e9e7b73e5c3d58f72c561cae5b09a9c7979f0e5d69d1e378590c369b36c2d867616c2dc3ab1e7cb9b3136e74cc276ea50c3752c61303670f3ca8d0b42258952242970b2186d36c2d8550b366082a34b8f0e194a6519dc348e1e2b4709bc18470981f2f8b91c23dd1b7460f211245a151aa85aa1c9061a6840a0a952ad44a16a6bad9784ebe3eb87ac1a6d0892231b143ce0c3220385b23488512),(22,2181562729,20,0x13264294baf78ec2d8b1e5e3c5dcc183b098b92e5ad123ed8b746eb173ae8c1e6459910344a952685882224a8d0a1c368d2c12470f182384d2112885503049a1622d0ab4207120c),(22,2416443753,25,0x41a90a952932f864dc3df1ae13a3fde0dc2e4e9bef0370b93ae4d9854386aa1668b0a9bee06e11b2f5c0bc22dc9baa5ced030885124830a312ac4811893214aa32fbe19c3df16e13a3fde0ec2e8f393a6fdef0c2e4eb936619162ac881a254a9342c4151a444850e290a54aa8c8b322068712a0c2ae2aa184ab93ae0d393660822242921418a46a91684889),(22,369099113,20,0x1420d1a33b8d9ec27abfdc1d878d93c3c6c7617e3dd8b3678fa7e091f0af1abc58f0fc6d3e16e1cb8e2ac8b1344284929bc6aee16a54ec2a54abfbc1b878d53c3c6a6e17e3dd8b3674fa7e0a1f0af1cbc58f0fc6b3e16e1cb96625498a95c616611dc614e116885121a84491b041c418546bb098f843cec1386760ac364ec611c3638f613270a668f86b613c23c6bac2784ed6db184db73e1cbf6c278559b16d0b1368545096049811206120c),(22,2248147305,19,0x41a90a95c7babab6199aba6e15c3d50b1c7aa971a75c186870b0a976c5b33740c22144920c28c4ab12046151a97265c7db3c7615a3d48b1c79a971a75c18687120c28c8b156440944a1469342c54c4c99738750c277b613c35b6c6136607291635a1c6859a152052830ed3430d6da18558b366082428311121484889),(22,551017,8,0x112a54830aa322c4940a12c489520b0e0c83468b42a41499130a9526840b2a34294506040c2214490892290614),(22,33581161,16,0x10a241a10270a81026954a5c2c8617c78b383071895422550834c499119329342ca8d08687120c282a544a8b0e0ca2d0ab02251916644c4323488512),(22,2147510377,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(22,2631785,10,0x52a51184190254083126c2c38a0c0862650892231a142c426419342a38386189032468304244848302521418a872a1069112),(22,4728937,12,0x54a9058429029408312a52c1c2191a44289096244a9095064d4625589032468304244848302511214b072c1071214),(22,34089065,20,0x132642518524616040c51b151c461daa2309e35830961c2a3b0ba3c68c342c56d5cd9d2309d68559163cc8d303041091124950a1c228d2914a24611140c12685908922d0ab4207120c),(22,67643497,12,0x152a41a8c32a10c2a04186448b096244a9095064d46255890324685081584848302511214b072c1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(22,268970089,26,0x10aa41a34647bde185c9d726cc291064a8990a281810844914830a322cc881299064d46255890324685081984848302521418a872a108890a),(22,2148018281,12,0x152a41a8c214814a04186448b096244a9095064d4625589032468304244848302511214b072c1071214),(22,37759081,16,0x10a54a8945a156044a2c183843234c8992893262a1c21a1c6854a4161214083026954afc2e8612ff708617c78fb830a841c625550e34c49a11245214188890a),(22,71313513,20,0x4c99094615118581031468b2264149942444925428708a34a4c2b36673679185f9f1eccbbc3c6ced9bb3b09cfc3be03e10e3d9973ef0f1b7874c2a1c28431324e4284428450304908922d0ab4207120c),(22,2151688297,8,0x41851145030c0814955161c6440d2428b070c254a931264151a4448511a346144a2d0a945030532244c8293284889),(22,100673641,12,0x152a54610a8610c2a040a30c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(22,2181048425,16,0x42952a251685581128b060e10c8d322cc8992893262a1c21a1c6854a4161214083026954a5c2c8617c79c185420b1c625550e34c49a11245214188890a),(22,335554665,16,0x4289064b132458483084889616786d0c26d89362648aa1ca0c28122065283466709a186af081d85740fc202002220002200218c38fd9e4309e767cbb93a6fba13c2e4d981ca441968544b1224da164830a0a89520d195c2a861a7c207615d03f08080028200028002630e3f6790c279e9f2ee4d9df68570b93a6072910644b12254651685581128c8b322688512),(22,2214602857,12,0x152a41a8c214814a04186448b096244a9095064d2624d890324685081584848302511214b072c1071214),(22,101189737,12,0x54a9532c50c2c89166244a90932a8289c22960e12b06ac1071214),(22,302516329,26,0x10aa4895830761747871851338a88c23948d133b0a8ec239d1e302120c28c8b32204a650a5430b617478b1861538c90c259895235b2a16c259d1e304121418a872a108890a),(22,2181564521,12,0x54a951842c68430a81028c3224598912a424caa14204e12088948302960e12b06ac1071214),(22,2416445545,25,0x106a42a53150e5420d0a90a281810885124830a312ac4811990a5546459910344a8309060822242921418a46a91084889),(22,102762601,20,0x13264caa9230aa14394891a2294895830761787871851338a88c23948d133b0a8ec239e1e302110a24d0b34207120c),(22,2183137385,10,0x52a506930c68430a81061a142c258912642649a90695ceee430ba367bba16c2e8dba3c60b31264482c38368304244848302521418a872a1069112),(22,337643625,25,0x10695489224ca58386b936627f040f843ce791878207c3c664612e1c7cdbf73c7e13def78613e3dc9d726cc2c1cb0688185a47181184450305110a24c49b1204664a85428d464589b93a62bf080f843ceba1878407c3c5a8611e1cbd3bf43cbe13def74613ee4e97726cc322cc8990243a87142184848302921418a46a91084889),(22,2216691817,28,0x44a5068cc52354883226428a060421124510a24d0b3420524caa1420561208890a583909112b06ac1090a0c),(22,369100905,16,0x41851264ca35d387e27430d13b184c5e68f86f747c275b9f0e5ebc72ebc38f68589b42a386946120c242832c283020551892abaa48f843f0813868609c260bac1a3ac2830206322cd0a15644d10a24261528926bac50f843f081586860ac260bac1c36c2830206342858554645981424c4ab12684491),(22,2248149097,12,0x152a5461068610c2a040930c89166244a90932a8289c22960e12b06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(22,2449475689,10,0x14a941a4c28610c2a04186850b09624499099260d0a5430b612ce8f18a5c2c861e2e4309efa85b0ba3c60b312ac4990223687142184848302521418a872a1069112),(22,2516582505,16,0x41851184830a040ca3326709a186b6d0c26e8613c3436c6136607291636c283021a1626d0aa41850551892a577c218786d0c26fba18c3436c6136607291a2ec28302191618d0a15644d10a242615289264f7c218786d0c26fba18c3436c61366150e1a2ec2830206342858554645981424c4ab12684491),(8201,4854,14,0x4d872e7aeadbac7612cccbb32429d9a7e78f9b270295491d8494a34a8508914d8126044c5bb6f4c9f546959b1480410464c59d8776ed08175c1c10628906244c955e7d69d26bc58f),(8201,6774,23,0x43a13e6d9a8dcb3028f4e187a65b953a7ece33b384cad3a3d99b402083324cc8939b469d1a96191a2cf4e3030658142480410a1518d07260c9625229f3aa385c99362981860490082154a119f4e8d3b0f4e3030dcb124021a9420f4c9b6a447373e54ea3269c787),(8201,529014,31,0x4db1610082145891a9572616c348d3f3c5d8122cc08b0288041030f4e3d32f4a9d86bc3af16b4e8f),(8201,5094,15,0x5dbb76850b6e0d3936c499822e32ae170618912101a046840a1c32561cb5542e7cac2ccb91cae2b090a0e8c3322c88129c78d0a94a853b34fcf1b5e389af167d69d),(8201,70374,31,0x4d872d55a5060440b9f2b0e5715859926e59b952e12cf173384ca83020d4e3c2a55d5958453b34fcf1b5e389af163e5c3b0e25a81420c3b34fcf3322ccb933745891464c5bd38f4cbd2ab479d),(8201,7014,7,0x136050a1439444c2e4c9824469ea88f85a952346a916a54b94094e9b024467d4a97e8b689d848bd326df1e385a9d47a71b9624d48951d51b966e54f97a6c093022510042076bd3bb4e9d7bf41c986c50f16246d8903244aaf3e9cbad3a3d193),(8201,529254,15,0x5dbb76850bf6efd0ba74b0925e3958a461cb8b3ce0d393644c5162448406811a102870c9586bc3af167d69d),(8201,72294,18,0x439b7efcf5cda4761746850e365e8b122f4cbd2a7d9536d21f0bf3e6db172d4edcf912840e7a71e9532fcf97746dd0a7460d1e3b5e9dfaf774b95c271b142cbc71e365579f4e5d69d1e1e3d5b344c95664599b5a747a30eccb93),(8201,594534,31,0x4d8f0eccf5ce1408546850e7e78c3f362cbcbab3d72870f877387c25850e7e78a3f2e6d18b0ef4e3122f4cbd2a761af16bc38f),(8201,536871670,19,0x4b9732dc89901c10386171e34bcf8ea14199222a0c20202168c143e848913e7d87665d9a3e3968f182aab52ac0a18665d00820cc933226d18b),(8201,536873590,18,0x1026c3a142d6ca2585e1c6c58f5198e0e4a1c55c1934ccd945028c332ecc893a75ebd39941b551c2e0c986850e1b2c5579f229cba326bc7071f42c4edaa530b62c7968f583940a345161c50606089121553746d913357171e587073028c08ad1e286303080410),(8201,537395830,14,0x136048b1725cfb0ecc9f365150b5c78d0ab55b2a16c25854ab53e3bf2e7d187362d70a3d5a5f9955845ae147a91634c093022c0a18587082c10321af0ebc58f),(8201,536873830,4,0x142850874ecb9326e6d4a8dca9658706271e5c398664c9119b32f57874199266449975e1cfd0af5d1872754b917860f342ad0b1c875ebb42a5a83324cc8975e7c9af0e387a41851010),(8201,537396070,14,0x136054a971acf6e1db9f2ec08989f3d18716f8f9e2a5ad5a5c28f5eca47f0c391a3b0aa142f2914c2dca872e7fcca4c27a91634c093022c0c14587082c08321af0ebc58f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(8201,537461350,14,0x4d86bc5af0e3e02c10b020c),(8201,37110,11,0x53a7026d363ad28e132d4a973aa448860409119b228b1a1418491c2e8d127a70c3528548d07245c9832808085628eab126d193),(8201,39030,24,0x1029c9ab36a658cf84b383874bd12a66ae2a93868992ab4e89605118726c093022426d1a146859666c9137870a1563435511c2f0e1466489d0a90e9f288f84d876a5cb332649e9c6a50a91a1e52a617070a3d2ae48993aa052020a0488),(8201,561270,21,0x136eddb3661ee88f85c547c2c0a10ae59b970e4558b37034c55c2c08b02841408307ce40a2c4890522d48832264c9b142a50612470d4b2385d1e3448b352e46cde5c3ae1e36d48b52e511877a7d40a30f4e20202c42d12f4c9d),(8201,39270,17,0x1021cd63751244c2d0a1c2b42853d52470b62cd4a97726c9147260c896288e2616a5da942b4a2261d69470947261e9532b449d0f4285dbad0e15afab08e16870b352a766b912e4e99666cc332e8c3946648984874e9ddbadcf95a95356d1c2dcf9c2cd4a9d9ae44b93a64d970f76a59666d689387589562649b030c09302880210),(8201,561510,25,0x1365c3a1525c8d95872c64c269812145100420e4c39221cdd7a675f097461c5bd3ef4e3d2a761c0ab8c83e1bbc6326138c0c172944ad5a975b9f2c5d8146254890a1425d0649143e16c5da152ce8d121451c9b31425d0b0c9a1639738711c2d0a9c7478d121451c9b72608a020103ad3aa4589),(8201,626790,25,0x4d9126057c675f097461c23922e4d8b3151a579141f087d64530972c5100410f4fbd38f4a9d810e54896e4d981caae5ce1584e5d41584c4e3c6aad5bb77170ec38d076130f8f1f6858e172944ad870e2b0db7c7cf1cb975f1f3dc387617c78e1a726dc98223850708b4ea916a4409),(8201,536875254,11,0x53a7026dbb74b24617060c9a5e7d58a1ea448860409119aac7ab126d193),(8201,536877174,8,0x1361d0a142cf94b385c1c7068cb3365140a30ccb92a142d7953586e1e707250e7064d33365140a30ccbb324449d3a75ebd3a0daa8e17264c5e6871b1e28bc71b2c5579f2445397464c38fa1627d09d3ec3e387dd1b3c491930f2871a50288a932a0c2d1e25010),(8201,537399414,11,0x4d9f0244f5d698127c68f1f566d499304072b14a4409916acd2c9184c9ab56ed5d4a5849193d658debaa4709e7070a917064d185e7d59b404178e10ac52b123d187),(8201,536875494,19,0x12e5ad123e8556a56d5a553ec3e38eccbe2c7d70f1c78549ca427089766691634c0c14401199720cc933226d18b),(8201,536940774,9,0x43973e5d860a27098502053b34cc8bb32ccb9f364edc8b74e9d3e5f470ba3c488973e60d2932acda326ac529102d68f),(8201,536877414,7,0x1369d3814d1247c2e4c9b08c0812233edd3bf6e553744851a3c44cbb6ce270b671385d1e146a9d0a951e1c6c7991a2d531715c271b962ac0a200841c9824e4899363a9d1a8802302840954a880210aa508b72cdca9f2e269d7a74ebc0a0aa22617264c342810b3020488955e3968936bcfa72e3d193),(8201,537399654,27,0x10e5cb9f3ca247c3431287c241c987244cde70e2b0ea71584a1c6e59b957e78bd0c8e270ba3c802522c41d187449d993438f8a132d55ecae2b0ba2459d1e34bc70a5a2579f1e1e6ab12ac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(8201,536942694,17,0x439b018a2489851247c2d4b942b229d3657fb7d2c27dd1e357db1e6e7db142c48bb93629c9832118dab4cac3892384e362858f129d3ea447c2dcbbe2c7cf4a1c690045060aa814a4c88134ebd3aeee452da5844393066f3c6850e3a30e8f1a2a4978e5a24b2f3e6d3971e1e3dab56a72e1c28c1eaf5bbcaec2bc71e3f48b1a6649689666c7a30eccb93),(8201,537464934,24,0x1024cd90ac50f170e5cf96c144e17265d1a36385079f1e7ae70f8e3e34787173eacda932ac5230e2d68f12126cbb56eea5ec2e0e193d7bcbaac279c1c7064d2f3eacdaf1c8c38b50290041ea0488),(8201,37558,8,0x14285086caa488c2a851aa76aa448c2ecc9a6c7958a36d8b961651993244695aa0cc89b270d95aa6d8b9ea375d9f7071c9d33ca48e172648d0e52470b93245b143c6cb0b968c5b3364c95d976d45e11741d12b245d1e3675c1c7064d281461010),(8201,39478,16,0x48b16153869586eb869585a142ab833e2cf8f9e1cf4e9c334e9d3875ae6993984e372a5981474783973646b56af628996870ab02250f59cb167099666d9912e8c3d22c4e9ba36c08b22648d0aa75ab564d6aa9c6c26999b5c2871e0c5eae58ab84ad5b79636e132dcfb33675b952f48d16461d81426c09302261008),(8201,561718,17,0x10285062a226e1ba9226e1711370b63c5b544dc25cf9cd6d4709d3361244dc2d0b1cbb61f64dc2ecd9a3ecb848dc269a163865a976a74a94250e5f289b86c9d7264d876376ea269787944dc26cfb834739b51c274ada48d2f0b93a49c1a726cca30e2d40a3022458b559a561727558b36c4a99ad5a72e1c18f522c6981414c09303080410),(8201,627238,18,0x56acc9448dc2ba46e1bae246e17060c9f39ada9613b8a46e16a45a9d2a68b9481123dfbf6b63e1b541f0bd38f4ab93064d9d7cd1f0ef68f84ed72a7d18b0ed8b941172e5ac0986f4c7098473d3ee4d993075c344c3a5a2613b50a9cbb1ed987c21ceb438d8bb42a510080859940a952b3891b85e9d2e54e48911864512c2e0e182890c1e1b921b0aa1c1d50b5060508ad0e748dc36ce9613ae246e1b674b09d3921d185628d8b4e1cba428804043556ab1b8e4c3d386489d6b71c54dc2708dcb584b0df746cd3d3261e9f7a70e956c5db142c19948969164611680208746dd187428d448f30e2610e804046c5db146c18b1e),(8201,135862,21,0x136edd730dc655c341ab428419923cecd332e4d58b3701c087040c19390dad697bdcae114fcd9e4c18a572cdcb935e3978b3e3e7cfb76244a10a851ab260dbd32f4e2326385ad1ef4f9d),(8201,137782,21,0x136eddbed6bd7464c3b42c50f43737e93820cc9372c79c1a30ccd934e1cb99390e3a6dd51b0960cdcb935e397873e3e7cfb6eec58402081ab260dbd32f4e2326383ad1ef4f9d),(8201,660022,29,0x13e7a3161ec58402084b8f3ea548fceb96160490080c40b552839f9e2e8c38bb26cc3d32f4abd387d68f),(8201,201382,25,0x136eddbf7dcdbb68c98b7068c173d0efb5b55b2ae114cc93c30d0b147668f332e4d58b3654e4396e6864ac2a041814ecd935e3978b3e3e7cfaedea464c18216aa50bbd2af4e2326385ad1ef4f9d),(8201,725542,31,0x4d8f0ea47a93d30e2c1825528fcd8b2f2ec4bb13d50e342845930fcb9b462c3bd38f4cbd2a761af16bc38f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(8201,266934,31,0x1365c3a356c2010c0c1420ccbb3224cdd163610086061814204519316f4e3d32f4a9d872a5ca7668d8880aace2c9584cdd625589922ecd9a2142cd0bae32561b992b09eef86709a385189532ccdb32e45418404040a26bc72d3abc58f),(8201,268854,31,0x4d8f0e8d9a8dcb30288041820ccdb3224cbd16361008606181420451930ef4e3d32f4a9d871e3372c5d355bb57b7c6c2d8f146240cb336477546c36605dddf1b0be3ce0d1c5028418626599b62408956e5cb0626bc72d3abc38f),(8201,791094,31,0x1368d8ab523cf86c1c5e168e2f09a0000010101010001c6a8d0a7e6c58e0cfcf370e58bb0286100820c6c2010c0c3028408bd38f4cbd2a761af16bc38f),(8201,332454,31,0x439b023260d76ecae372b08ab069c183866b956e5cb0894aaedde192b0b83064e5def72b099d152b0b42871b972b76ab42872b956e5cb3b3668520101178e1f2e7cbb1d72c6130ccbbb346c73d38f4cbd2a2968f3a4e6d16245e997a54eaf1e8c98b),(8201,856614,31,0x4d8f0eccf8f5355d4c252a2608d8a160c39f9e30fcd8b2f2eacf96a1c3e1689020658e1f0a60c5850e7e78a3f2e6d18b0ef4e3122f4cbd2a761af16bc38f),(8201,1053366,27,0x43a1567cbb1cd056130ecd0a7664fad1e75acf7a7d68f7a64e95665d00820cc933224e6c0914d8126045c9930427ce7e78fd2651aa48ec2d8f062c4a51a1c808083aac52326ac78b),(8201,1055286,31,0x1363d187663f9a8d85b960c80418664999b2642a912f469f3aa384dd52e451930ef4cbd38f4a9d871e3372c5d355bb6ae286c22ad9a6240cb336cc911dd51b0956e5cb0626bc72d3abc38f),(8201,1577526,31,0x4da362d79cb184dd6f35cb097a458d302570f184020831b08043030408bd32f4e3d2a761af16bc38f),(8201,1053606,27,0x10e6cf9cfcf1fa54ad5ab861f1c3c588328091c2614c18216a76b6a92c2d8b2008798182ec08902528d0e5628eab1e2e84f9b3ed4be582b0bd3828c3b3439f9e7a55d993a7eab52ab4e8f40108332ecc933228c593),(8201,1118886,28,0x1361cbbf76cd132cc8952ef2870ac2a041855738561506043e347978e3e2aab52accbb324cc89b27769dda77edf0e3385c1834ac52f1c78b95228c999566d79f163e7cfa2c48a326f4c8e16f4fad1ef4a9d),(8201,1055526,17,0x10e9d380ca6484c2983169d3938f0d2873a14e8f3a306821b604094daad4a9d4e3cb878f1efc0a176eda5429f715c2f8f1a3856d2a156cd193012eb12ac4c905e38fb336cc9065a747a30eccb93),(8201,1577766,31,0x4d871e8d98fe6b26140103187e6c855225c5cb9f2eb2c70f84b5eace891a4c5830a7e7873f2e6d18b0ef4e3d2af4c9d86bc5af0eb4e8f),(8201,1120806,17,0x439ac69f2da385e9f36d4b95a6e4dd52ef4a993b5e9ddaf75e38dab85f1a3c71c982a64d965e7d3974e1969d1e1e3c7bf6ad4e147bbc86c348b1a5e38fb324ccd865a747a30eccb93),(8201,1643046,31,0x1361c79f1ecf9ab187cef5c268c061cfcf3f365c5cb9f2ec72db184c587461508342873f3cfcb9b462c3bd38c48bd2af4c9d86bc5af0eb4e8f),(8201,8393398,15,0x10e050a0cc91197419926644da81460448556ad33246d71e1d65cb12266cb322ecc9ba459912342aab52ac0a3024c08984020813b74eec0b75324617060d2b14218902a44caf3eacda3262d69d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(8201,8395318,7,0x4d814e453b161e9c32e8d1b6050530304a453b1639d51c2f4a9c34e4c9b605053030c091121468bd32568546341c9832589552942854b6f4fd93659e9c30f4c926a50a91404041dbb76ed36b420381061a10286e050a179971b2584d1e685891470604312044e192abc7270cbcfad3a3d193),(8201,8917558,31,0x4db1610082145891a9930b61f326309ea4698122c8043022c0a1030f4abd38f4c9d86bc3af16b4e8f),(8201,8393638,31,0x1361cb5542050a159f58ac2592067478c1108523260c802522c41f280c341d18664423a3cc8812342a52a14ecd1b26bc72f163ea544010851a3625bb36698184011812462c990aa44a3d2af4e3d32b479d),(8201,8458918,31,0x4d872d540b2fb25613343e5613166e64ac265d183c10d597377864ac360d1c62548995061004102a52ab4cc928308020814ecd3f3c6d78e26bc58f970ec3896a050830ecd3f3ccc8933745891464c5bd2af4e3d32b479d),(8201,8395558,31,0x4d871e7d48166c3b346d8182154894a880824281070627458d440118146060811464c3bd38f4cbd2a761c6809b29c6c2c8916201a350bad0e342a5285d6871a1528cc8922d4283324452140c808045e389ad3abc38f),(8201,8917798,31,0x4da9510042146c599f0f5c94c348b071cec5bf3c6d81234c0c200842a9128f4abd38f4c9d86bc3af16b4e8f),(8201,8460838,31,0x10e6d16245e957a71e993abc7879b02326bb767546c2d0a1539dce361766ccd26448d160c2252a1576ef7a2b85a142a72d99766cd20101178e1f1e7c0a890a262c12a6b22984a200821e951cf4e3d321968f3a8c393),(8201,8983078,31,0x1361c79f535914c252a262c90a041c185cb9f2ec7343184c585469418102873f3c6d18b0ef4e3122f4cbd2a761af16bc38f),(8201,536875702,27,0x10e8559162b3a3d48b1ac592b0bb34645303051ad6c551b0866858a15665d00820cc933224e048a6c0930226084e9f451346c245d993e1a95491b8494a343901010ac52326ac78b),(8201,536877622,23,0x10e74fa74d94e7428d30204493f367cf4c71b86952a7fcc6e1366884c91b869ff31b84db028c0890257cc6e13e7874f6e7e30e2c9c3271e1e8597266b564d3ed1a50d8453e347d70f1c783302862d5a9ffe56e11edcf9e3148d16402199b20cc933228c393),(8201,537399862,27,0x439f2e7cc68f86638dc2fcf178c5ab3e91b85d1a24b8f262c9cb861c28fca953bfb48c2e8c1e3422dacac34283691585d1a2445418404040a5e393864e5d79f1e1e7c78f3ed1c68d85b1624fcf3b34ac50e0c5cfa30eac78b),(8201,536941222,27,0x10e74f954d94e6c18b1210fcb9f3d69238dc24abd348e370b60c48b7eb9b86638dc2d83362458bd26449f167e5cf9e1d3e45471b85d1e312840e767cd2b14ac78bad5ab2690d1b0ae1e392040c50f5ab59505615020c0a9ffe56e11fbe46e17e3cf9ea468b3324cc8b32e8c593),(8201,537465382,7,0x12e5cf9f5991298d1f096acc89372cfcf17acc89262cb8f272e1a04c71b853067479d1808a841a3e38d8a8d5ab4abad2b08a3c51008092e74aa4e891a3c6efdd6958693a2468f56d958693a2468d8a2cbcfaf1c9cba70c3d18b),(8201,1073746614,31,0x4d970ead1b08043030c091028ccbb3224cdd163610086061814204519316f4cbd2af4e1d872a5ca7668d8855032b8ac2c8910766cd50a0cc9115061010113830a26bc72d3abc58f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(8201,1073748534,31,0x1363c3a366a372cc0a20106199220ccdb3224cbd16361008606181420451930ef4cbd2af4e1d871e3372c5d34acae1b0b2246a85cf8d8599b2373e361666c9202021b972d3850626bc72d3abc38f),(8201,1074270774,31,0x136c584020854a9561f99318691a7e6c5b70e5d8122cc08a01042e1430f4e3d32f4a9d86bc5af0eb4e8f),(8201,1073812134,31,0x4d970ead8766ae1828ccbb3224cdd1624519316f4cbd2af4e1d872e0448dbdcfe16e5cb1410ab2b8ac373e561665d9162469008093830aabbe2ae12acc8bb32ccb9b5e389ad3abc58f),(8201,1074336294,31,0x4d8f0ecd48f527a61c10316b850c3f362cbcbab625d89ea8708146ae1828fcb9b462c3bd38c48bd32f4a9d86bc5af0eb4e8f),(8201,537002678,10,0x1361c0a142c4e4cc8b065439d1e34e4cb336ccb9228a0c089132b465c18b3024b8f0e6050c2010409ab163e043a74ec4e4cc8b065439d1e34e4cb030c0a122eacd8b973eb465c18b3324b8f0e665cda3164c82810b478c),(8201,537004598,18,0x1026c38f5efb63c5934e7ca1b08a6469b1e2cbc71f666c3332e4e7579d3245617468f165e7d397149c32f1c8c9871f42c4ef2a530b62c7968f583940a345161c50606089122c5c7478d2a9ce143610cc8b3a3c6960e38c0a2d1e286303080410),(8201,537526838,7,0x1367cb815ab30245171e8c5970620296081c3264e993a85064e8d362c493975e7ca1e38a0c0a4e1901010bc72d183d18b),(8201,537592358,12,0x4f9e8c58780b042c083968f),(8201,537133750,14,0x1361c8812265beab2b09b7068e2e3c6080a976d51a154285ebd45c196854b1cffceb0bc387af51dea570957064b3838e8f1a28ccba8146199136808085e7c9af163e04b872e7d8ea82b0987668fae3c6c98a916151a154e9debd45d996e54b1fffceb0bf3e7af51d2a570957064b3b3ee8f1a2ec0a2b146d811308c98b587082d1eb040c),(8201,537135670,7,0x4d814e9cfbd23ff26c26170a3cb0e462c3a8ceadadf3612839f9e6e58cb72a7cda70c5e458b171930ac2e8dae1c78d312a6554f9cfb85614e5c33e3c7cd2c1c7181414c0c11213a7d39d62c3b3269010506161c3c6cfa72e1940a583840ca75e74c9d33656174685083cb462f1c5938636bcfa72e3d193),(8201,537657910,15,0x10e74e4d5e668a8d84e156c51b175e7cb1e0cbc72b142e64c9d3a850b76d9511c202020002ac640a038cabe2c68cd6d9585d1a36508a83028f270cbcf9c4e5d01010bc723161d68c),(8201,537723430,12,0x4f9e8c58780b042c083968f),(8201,537920182,12,0x40973eb5886c899a60609462cb8f2c38b830e15229b024c0898a74d81222acd8a464c590973ac4ef2a1b09e348082830b0e0616a052c1c2168f),(8201,537922102,19,0x11e3cc4d31e506c48f4eb5f9e36136f8fb624e0d1e5028c1c4040b08af7ebb52acc8b3246cb2e3cbcf8e0cb460fa165c99b4aad4d5c3d70c3c3854cbde779613f70f0c70729167064d18666d00820cc933225d187),(8201,538444342,14,0x4d810e3c89f1ed7995584d3024c08973eb8f185c2830b973e5deace891a8c59706367d71e148c587587082c10321af16bc38f),(8201,537920422,19,0x12e5aa9931e50e5c2b0b83245d123141d187448f1c404021ab77e8565c1a91620cc8b3245d71e34bcf8e14b460fa136657896970a5c783165e7c70f9f3e5d67d62b0965c7850e3eb478caeecfd22c690046a5599720cc933226d18b),(8201,537985702,4,0x13244899366704c2b8f2e0c3c70a307274f9d62c4ff3b6709f32acd9ab860f0b14b47ac1cb0e240c31008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(8201,537922342,23,0x439b3e746a6ca73a146901024fcd846e58f1f815af5ea729d0a36c08b03068f92bf7b2996c2c891a36dcf96b5b549616c5894a34b855c307961c20b020e189c3271e1e85ab5695445c317061c28f188c9a54d5c3d70c5c7850e0d48b1a401199b20cc933228c393),(8201,538444582,14,0x1360438f3ed7954984c1f5c7a51a5c2830b973e5deace891a7d61f0b72e597065c7851f368c587587082c08321af16bc38f),(8201,537987622,14,0x4d870244798f1c284c393826134cc9332260e3336b8f175c18504896ad33246e51a5c2971e0c802085e7c9af0e3e02c08b040c),(8201,538509862,12,0x4f9e8c58780b022c103968f),(8201,1610613430,8,0x142843a14eab52a5e6d8b0ecc9a587160e18ac7ab146ca0b664c9119b0e5d06649991364e65b7065193566dc1a38bc70b1ea05281861010),(8201,1610615350,18,0x1026c3a11e826daa1b08e6c58a281418c332ecc8939d5e9d7a6da45617468d95225979f4e5d193149c32f1c1c7d0b13e754a0d85b160c1d68f583940a345161c50606089122c53746d91334aa9ba36c899a5838e3028c08ad1e286303080410),(8201,1611137590,14,0x4d810e3c7913fc7cbc3e72c617669d99367d814604981130b85062e2e5cb9f62c3b326bca26c260f9b8c59706148c587587082c10321af16bc38f),(8201,1611203110,14,0x4d86bc5af0e3e02c10b020c),(8201,38070,11,0x14e9d38137544bc2d4a9d522441760409119b268b1a1418491c2e8d127a70c3528548a020228c84021c9820f4ab92264eab126d193),(8201,39990,21,0x4d81668549c2c0a18a7731715c27181460609512666c68e1384e3028c0c313244859a162858b375c491c2e8f342cd4b9f36699932470a20204541852644099362859a341992266ca54a14f96d1c26d9932459a976a508984041e9f7a7043d32b449d),(8201,562230,25,0x4d9322055c572f0a30e5d814604483936605d46942f383570f18d54470912c5101010f4fbd38f4a9d8702addab76b5a7e6df1a3c7d3866858bb024718182944addab5b299cc2593862ec0a1c625581260608900eb4ea916a4409),(8201,40230,16,0x44875aa6338d84a97ab962ae12b69b1e666db952f48d16a98aa3612accbb22c4aa55a95de9f38759972cc4ab024449d3a6c09114e5d1930e1a9c68f6999ba469a152e59357c641b0959e41b0971d69b1ea469a156c5cb06606118726c09302251004),(8201,562470,25,0x1365c3a152be58b78691a2dfeb8e12ec09144010839301dc91375dbd2b9787fa57c26cb17461c5bd3ef4e3d2a761c0ab56ef18b3878c6bc26ec1a6049a1638c0c270c5ca512b12aa72e198146254890a14285d64d0b38347195e5c39d1e34d0b3438549240c51c9b314285d65c248e134d0b1cb175f487c27da976858d3438549240c51c9b72608a020103ad3aa4589),(8201,627750,31,0x136043ad5ab327d21f0ba36689143dbcc3e12d76ed6bd5b8712c2e0c12345170ead69e1828c893e34fcd9e3865b956e58bd69c9871e4c592144e5c307b376ee342b874a11c246a166850e230e54c2932acd8b0976cdd878d6ae1deb47091ae59b970e802153671499506148b10264c9b35e3d5914230f922984c3d38503167e5d1874011f9e36c48bd2a2c42d12f4c9d),(8201,536876214,11,0x53a74e04db76e9648c2e0c1a32bcf8f522441760409119aac7ab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(8201,536878134,19,0x11e6cf8e9a83e70d86d547c7181430f8d1e6e5500820cc88e0ccc9372cccd9f125e0489356a658b384b3838ccd97a255814706981232c0898211eba65e38fd0a142d5fc9f6b09f7064d3336d8f14226283628cc8922c1a83324cc897404042d123d187),(8201,537400374,7,0x12e5cf9ebab567d23b0b02048a272e98b0698e1f0d8b0a4419eb96f0b9326033e38f8d3e2cfcb9e1c7cd89932e4d0a142b5c91184f3691186f4ce1184e1a6c78b122846f7573784f38346178e4e18c9b5e7d397404042d123d18b),(8201,536876454,19,0x12e5ad123e8556a56b564d3ec3e38eccbb347d70f1c7835ab1e658e132d0e1e685691a2cc0c14401199720cc933226d18b),(8201,536941734,27,0x4393265d5af8b2461cb1530b83861d9a2c51004a255d9f1e6444f9f628609c262d587c70f28302073b34ecc9f5a3c4b32ecc933224e6ab1eac48b),(8201,536878374,23,0x10e84f9b1ea6b20d84a372c19b95127ece34b384cad123d99b401083324cc8939b02253604981128427d29cca9ea92385b9522e8d9a3c49b963f4a648ec24a3161c808044e184a3269c787),(8201,537400614,7,0x12e5cf9ebab48f9d84a260898b272e1aa544010858b189c3e1f319308660498113280210b860a3e38f8b3e34fcb9e3e38d89932e356accab3a3c68914404025ebcf20340852c107060e1afee6f0ff95d85d127460d1e2cbc72f3e6cca72e9c32d123d18b),(8201,536943654,23,0x439b022465d4d8b52a47f6cec2fcf9b3c3a8b122dca965265418282274fa74f5491c2488bf36dcab72c7cf2ea74a9cc70986644ec2d4a942268dcc91d849462c7872010104a70c9c7879f1e6cfad51f1c3d2283614810a372a384b72c18fd9736bfc59c2fcf9ecb16709aa254c195a247b324cc8b3368c393),(8201,537465894,11,0x1363c09f1e7d67d23b092b0e1f1c30f8d1e526559b3e5d2144c587040ca4409bf7af528d224de7070c984021b1408d83123458bc68f1bfb84c2d8a042e5a7063cbc72f3eacdab123d187),(8201,168118,27,0x10e4cba0a0c0a404045dbad6ed27669a103852b962a7e048bb5aa5612a29d9a726082910ecf995a744b32ecc9139b22c50b1435a88c2f4a943848d5265cb0961e5b4b0bd3ef0f1ce704b0942c4a879cd584a3838e891a3161e9c7669c9832808085628ea326ac48b),(8201,170038,25,0x4d8122e58bb4ed933ee8dba2468f3c5575c54ac255f1f7c58770e2185d12347aed2a6ecd9aafdeace1666cba30e4cfb42ac09342c50e0ab975add86dc3b7267cb953ce0e3028e0d1820a4409af5d1872752448b7535c8ac259812461c9b93629c1a3080410aa50bbd2af4fbd38b449d),(8201,692278,24,0x40ad5ab26872275c6c375f1c3eb4ea9322570a16393870c5cf4893364daafae4be12ef4aa30ef4f9e707159b327458a956959b17950561562c52d3a2691a2cc093028426cba942a5ef184b09ebd2873a3c69e9f7a64a922d7bca8ec23a77950d8434a1c6ae1e296ad72da585e9f3649c1a7879c19388c38b5028ea020a0488),(8201,170278,16,0x448d4e956a71a50e7428d9e6060d1760491930e52a546b367546c29c3892ef4e95396a926aa41b0ae1439187267a9c34e1cbe520d8518726698126060a06a70e25d6872a9d6854a270c1cbc4ab52bbd3e70eb5c96570e4aa1872615c260f3d3ef4e2d12f4c9d2b6999b6c78b86b51db066c5cf3030d0e14461e91a27121d3b4a930e14c0c363c6d3970e1991a60519132459004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(8201,692518,28,0x4d8776eeea9385b972a7e840a0caef0e2585f1e3ed0a9a24d0b240c10a3c8955a954e5c31eb56ad715958451e6858db02451004b06885b970153e715853067c78704147dc1a726dc1030643d9bb76d358d3aa3610cf87372c5de143ddd4fe17c78d1556291873e6159b5264589935dbdbd5c5f0d081aae26108d83127040c1aff55f09bff55f09e2d54a177a551877a7c5ad12f4c9d),(8201,757798,31,0x13604394ba53e3478756ad5993a3448a1ede61f096bb76b5665ab89617060d1228a9f0e7c68f1938dcab72c5c5556a552144e5c307b376eb5d18570f7a2b84d372c5da14385558a461cc2932acd8b0976cc3bad776d5c3c6eae134d0b146e5caa8141d0043671499506148b10264c9a91f5914c21aa97288c3a0082c43d32f4abd38b449d),(8201,299190,9,0x5dbb76cd986cc991562cdc0b3a2a4e1562cdb028c08905020c1f3856043ab76455bafb8ce1db16709e6858fb3365c51c6060a512ac489320a45a9106569d),(8201,301110,16,0x489166ed8d1c2709c60518932a469d38776ad854e1c5611c70a372cfcf3b347eeb8aa185a1438dcb373e553860e5cdd5ab76ef78b384fb336d0b1c285e8952772add78a9f0e7c68f1f726cb9c6051895624c89914b4e899356ee8a9384e155a744d59b729b9374499e12569d5bdff98e13cf4f9726e4dad12f4a9d7069c1c32c0a302261008),(8201,823350,8,0x50a0c66d8b12eeb8d2385f1e3e6cd2814a459c12d4e959baa88e17a71a953aa449922526cbb76bc60bc2f0e1e3f7a8b122f4abf2e7fce98c27a83122f4abc28f4fbc3c70ddea9a2f0bb367fca8bc2e8d9e9439c1c356bca4bc279c1c726dc1a328c38b5028ea81261010),(8201,301350,29,0x102850a8c6a57461de9f7878b332e4ce54717f9616c26e9b0b0987cb98c298706461c9ba3678d3d3e59a977a70a9823468c7461da9726558c7461d99726d4a914818a048966cd1a70d3872ef4e15ab8aa361c56570f98ab84f3d3e59e9c2accba30e4cd98b30ea54aef4f9c2d52e3bfee6f0a61c68f3d3e59e9c2a9cb87664cdb0304435960618112880210a951004215eba30e4e8d0f35a7098274ffd69c26f5c69c24d0046060855225ca3d3ef4e3d2a65689),(8201,823590,7,0x1266cba1525d7c5b2b0f1895856387c29830e35ff98e13c5bfd71c25c5144011e9c20e4c3922f4abd3e6ce99bb76eeea938603408d0814ae59b973e70acbb6a9fbe715853862f75f287c2dcb957c71f165c18f0e3f42840bb77be11c27da163972eeef8f84fb52ed0b1e6870aa40c10a11b972edda2c08953e78a583842edcbafdb972a50fba3ce0e382060d0aa156ed5bbc62e617e78f97385289520e48b9306ccad3a2518b),(8201,888870,29,0x499312347b3e6aa617870c3122d4a972c52cd96362a448c269e9c6a50a91376ed78c1785e1c3c7ef5ea983b08e3fe74c613d7aa6cec239e9f7878e1b4d79a2c6c2ecd9fbaa1b09e2d287383868c59566d41814191874010588bd7af5c912550b14e0418bf2e4aa1029d8b36ba4aa16a840a6c18b941c68b489323ce98c2e8d0a726c598a8d23f8a0f843b60cd8b96b860a200820f3d3ef4e3d2a65689),(8201,1085622,11,0x14e9c09b4eab52a5cea9122181024466c8a2c69d7b1ce08e130f4e1624f4fb52e548d07245c9832808085628eab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(8201,1087542,21,0x4d810dad360488dda78aa861bb8b8ae1389c3372c49c9836c48996e7cb87c55270d132c48932142c587975f1f3c68e11526541840404099362f5e943940a3570f187a71e9f404043d32b449d),(8201,1609782,21,0x4dbb75e58b0808087c68f406b671549c2ac59b2ec08905020c1c3f028b1224148b5220c899326c5ebd28728146ae1e30f4e230ef4fa0202c42d12f4c9d),(8201,1085862,9,0x43bb76eeea9385b973e70acbab76ed0719430b83041992387cbd06accb92a240ad072619926241895222aeb5665cabb3ecc89b324eed3bb4edd3b38548e130c081234ac5172a451933eacda9322d69d),(8201,1151142,21,0x4d810e54b6acc8b32e6cd35b342a4e130ccdb132471549c344cb3225c513b36e9d3a6c9f491c2e8f1a24dcb112e7cc2b36a4ca3262c243b36599136a4ca8304d48b10264c9b77af4a1c6bff08c370c5f2e7958a368023d38f4fa3262c42d12f4c9d),(8201,1087782,28,0x4dbb75abea93855243c34d5449c2c08120e6df549c2ccd93230db876e4cb953ef2850b6c9f163ee4db326488d3a74f871bc2fcf97364b8c5cc24e9b936c093126450042142853d9c4b0b62c5df1f726d9932446c10347a853aad4ab32e4dc9b24e0d3922e08183226bd7461c9d1b2ccd93aa44bbd2af4fad12f4c9d),(8201,1610022,7,0x499b2e5d0c5b2b0f1895872c50c2e890e7478d2008f4a90724453d38e4c3d3e6ce99bb777549c2dcb953f2edaa7ef9c5614e18bdd54a1f0b72e55f1c7c597063c38fd0a171e1c7478911b9778b8ac2f871f3d60e10a0e893922e0818342a855bb71e1c7e79d9a3e5e89520e48b9306ccad3a2518b),(8201,1153062,24,0x4091266d3c582b0f9de384d5c3cf4fa30e4dc9b7a55c917a70e991576edd6a8921e17d5270b3364d5449c28c987230db936e1cb9f2a729ddab76d634158453834cc91c461cb9fa2549b936e48995a744849b3af7954984d06f2a3b08eb87ad5ea9b3b08e7a7cdbc3ce0d3d2ae0c9c3aa052008a0488),(8201,1675302,7,0x1265c99b2ef798b784f5e5439d1e348023922f4abd38f4f9b5060e991422edd6bbaa8e122dcb953f0244b726cc2a98a1308ebf778704c270f76f8986e284c2f871e3f71e1c7479d9f366b1a04c2e48b9366054abd73e5613f38f0a4c393974c583045220cad3a2518b),(8201,16814262,11,0x53a74e04d63ad28e132d4a9d522441760409119b228f2891848d17a55c9132808085628eab126d193),(8201,16816182,25,0x136053a74e1d5adfe2ae13c9c3373edcb156050397364aad5bbde2ce13eccd946648bd12a4e9b936c093126448291026bd7461c9c3a77af461c5af9e3752a536048816aa51c9b229c307a1231650c3ae2ce1282900820cc9230eccdb3224cbbd38f4fbd2ab449d),(8201,17338422,25,0x1364d79101be2caf875c97c2c09302844b10566c517461c5d4bcd2f287118550a345875c3c5101010f4fbd2af4e1d8702addab76b4aa192b08a7c69f9b3c7d3866858bb02470a512b76ad6ca6730964e18b9c605189560488900eb4ea916a4409),(8201,16814502,21,0x1361d081425d6b38b2ae132d0e1e481853336ccb926858214b38aa4e1665d9923744c90b74205d68702146648d3336c4cb32ec4811276e9d3baf2dbe3478e35285c89f526559b464c589936ef54d9d8651a1d4fff39c246f973cac51b7a71e9f464c5ad12f4c9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(8201,16879782,25,0x4d93229d3d5747097228c9ab36285d4697af287118550a3438b5c3c5100410f4fbd2af4e1d810e5e343386ed5bafe87cac2f8d1e6858e143eccbb12a44555665e8956644d9308b4ea916a4409),(8201,16816422,19,0x47815abe320d84a94ab8aa8612b57cca4c2d0e1d6854a52345aa62a8d84ab028c8b12a956a577a7ce1d2cc0a312ac0911214283324452144040206a11a25a6c7a91a6854a164d3a03619e41b0941d94e8616c50b06666d00420cc933225d187),(8201,17338662,25,0x4d872edaa7ef9c5614e19b962f75f287c2dcb957c71f165c18f0e3f7efddad7603408d081c28e89270cdcb152e79fd6bbdbee613851b954e19b962fddc5617c38f1f342a840a0caedd6870abb3ee8f1aaad8bb42a589240c10a55ab76ed6604938638fcf372c7cb94a254839226c3a91626a54401085ebd7afcb8731c3e14c1838a762cdf9a9d85b062e38d16b878a3d38f4fbd2ab449d),(8201,16881702,17,0x43a74d8cd7225c9d33766dde51270b8aa3879491c2d0b145029004107049fe5b470bd3e766b912e4e992a6c94089358a93226a9d6a54a0893375444c354a352a74cb1bb4d97692384d126e58fb93666b2248986eb890984e393665b9f24dcb35285569d12804044e18b878f5eb5791f1b09f6a758994810a15b56a72e1c28f52345999b0ccc9332e8c393),(8201,17403942,8,0x10e6c6a8e230aa143936440d86a5e7a7cab840d84e363cd8bb62848b5459186a388c3fd44617e7cf1ba9223092946875ab921b0929c7959b546950e1418ea9122e6cb932ea798a984a3d38f4ab9226cc8a3b2eeddbbbe2ae1e7747091ae59b972a7ce1b526540a5a744a3161d004),(8201,536907958,24,0x409749924697868a489b848d291b84c9b2c4a8d489b848b8326919316a052812229c9b795a4e135cda4e1372ada0ac229c1a726ccb0282518b26c09302280410),(8201,536909878,24,0x1021d3a74d244dc2e4cba346c911a4caa48dc26894ea0d8a36247a30e2c9c3170f1d35468d84750a16b2a8dc269b1e2846d3336d8f323448b06a0cc933225d18726a052812229c99189a56114e0d19ad5a7246c21999b2f95a4e12d6ada0ac229c9b7068c89605118726c09302280410),(8201,537432118,17,0x10285064a248e1512370a91265c48dc36b8961127259a5918548916e8dba1478d479d31a3e150245461c1db066c5db1e2c48a4b6289a5e1e513709ba913709a2b49a5e1726dc1a328c38b50294093022448876944e1b4e4d99ad5ab270c5cf522c698120ec0a2b16284a010c0c10),(8201,536910118,20,0x1021c7a0cc933225c9d2655a9ba367a8d0a6e8d982b55a952342ab52a45d183c5cd12a3acc8e122d0ac61c591930e90304a7193579151b0959e41b0971c1ad476c19b173d48d16606118726c09302280210),(8201,537432358,17,0x4087265d09741234ac2e8d1214903147260d99a16a24e17264c56b521f092aad4a97b66470b42a5920628243d0a0c5244dc289a261551370b62e18b15a52370f749b84d3936649188f55a952e9031463439b51c2623b52e903142aac52b36a4c89461c5848952b43a93b836138c4c8b4e1cb95b56ad4e5c3851b6c5cf52345981260603302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(8201,537497638,4,0x126448938b26e1b571a5618eba26e1fcd130b52857b60dc2f8e3e2c7cbae0c38f328e91a2616c50ba46958530e0c58911ef2370ba246959b32605230e2e1cab663b08e5595a561b4a270deb5f2b09fb5c2b09c32e8f3a36e8c12356cc261b661f0db31d875b66c3e5b3616870a9e2e52d992c24a3161c2a55d695845261c183c8b56b0961251ada8ec23ab656cf84ba4281a9169cc24361bd6bec613e5aadb3b984bdae2b84a9c485035b51d8473a3c4b9b51c244d2b36a4c9856291871625008),(8201,1073778870,11,0x53a7026d363ad28e132d4a973aa448860409119b228b1a1e728e17a70c3528548d07245c9832808085628eab126d193),(8201,1073780790,20,0x40a1421d362da48e19b61c491c2d0b1c1269a9d2b35c9d5224c9b512470b62cd4a970ecc9922336e3c38754093022459a776ae2e338599b6858b9ca2549b024658115a744a010c0c10),(8201,1074303030,24,0x1024c99b53ccb1c259c1c3b44a991756ee2e2b84e51325569d12c0a3024c08909736854a1523b092387ca91c269e9f0cd4b9624e4c952370a5062f4a917851c19387518716a052020a0488),(8201,1073781030,17,0x4087358d0f18470987a71a976a50ad0d69470947261e9532758dd711270b42870ad0a14f5491c2d8b352a5d20628e4d927260cad3a243d08eccba40c51992461c984890e9a72e1ea55a9938b6138759972cc4aa30e4d81860483302880210),(8201,1074303270,25,0x4d87028507244c5dbafeab9226e86ae23848d06449c1a7245c9b305cfb42c72eeef8f85b973ed0e342c5520628122556ac48954e5c35de317309ca2558116060a2008403a916265c3a157ff31c25083922e4c5f2e1cdd7fe95f097461c5bd3ef4e3d2ab449d),(8201,1074368550,25,0x1364498157ff31c25dc910970a39362cc54695e5ffe2984da3161fcd54c25cb5c305100410f4abd3ef4e1d810e52e1caaedcf9584fdce1584e5d59584ddd41584c1ac663b0cc715866384c2a2276198e1f0b52e54a4ce1d84e1a726dc982318b0e152a70a4c3830708b4ea916a4409),(8201,537006262,9,0x43973ec4b502843b3564c3b32ccb9f364e048a6c0918562959b464c829102d68f),(8201,537008182,7,0x4d814e9cfad4aa98ec2e851a3d18b0eacfcf372c7cda70c5e458b0a9e3891585f163c38e19a759d1e4e18bb22ce8d9a60505303048850b13a9ce7478da72e1a50e344901050614995028409a75ebd36b79a1c6c798102848b2f1c9c31536bcfa72e3d193),(8201,537530422,7,0x49972e4d072ca45617468d925060caf1c29386404078897027cb9f5ab3f3c5eb567e78bb0284a316ad5981424b8f262c9cb863e6c710502052d1e2518b),(8201,537006502,9,0x43973e5cfe4a270bb34385332eecc9f364edd3b73a9cedaa1b0866c5891e9438d2b145cfa932acda3262d68f),(8201,537071782,9,0x4b873e5f25138540814ecd3b32ccb9f266edc8b74e9cea9f3b08e74789173e60d29328c9ab36ac529102d68f),(8201,537008422,18,0x1021cd9caa73a3c685329923b0cc91d85d1e146a3161c26bd3aed5a142a6cb2f3e9cbaf1cb448fa8d4aa72e90a262c9c7860f1e3d4a95ed2a14c8d33367db1e38987166a552140cb448f665d1872612254b8d8f167951aece2b84b956c58f1c60603302880210),(8201,537530662,27,0x10e5cf9f2eb2450f8494c50f84b5648e2b0926e59f9e2f5a47cac2513044c5971e4e5c350e72270907479d187449d993428f8e132d55ea0e8c5220e89167478d2f1c293865a2579f1e1e6ab12ac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(8201,537073702,18,0x439b0272a9ce8f1a14ca648ec3324761747851a8c587576a552144e5d3164c38304b5cb6961373a9ce7478da72e1a50e34a0c2932a052008204d3af5dade6871b1e6810a155e393862c6d79f4e5c7878f1ebdf6c78b26917143611480404b573e56114c8d363c5978e3eccd865a247b32e8c393),(8201,537595942,11,0x1364464d6e9646c26695f6c79b172468b06401042f3ebc72b36ac50f8f023cf9f22d3225df356134a4c984c5872b147d59b2e90a040cac7a91025187),(8201,537137334,9,0x43973e5c09f628289c261d9a1c4140814cc8bb32ccb9f364e048a6c0898562959b464c829102d68f),(8201,537139254,8,0x1361d0a146cc74de2a3616870b54dab8579f9468706665cd95bde554e11d70f3834e0e1928a05188f6535bb57303617c70f1fa9a1b0dd50d84f383868b5a5c7a51a1ca0518afdd23615e38fb12a6599b0cccb91274ebd7a732cae1bdff93613cd0e143658aaf3e45397464d78e4e1838fa162c50a9c6b0cf7c7cf2d1f28714386940a22a4ca83025010),(8201,537661494,9,0x4397027cb9ed944e1b1f384e138e8f1ab18b85617c78e512ae48bb34679a09c2e4c983e6c710502050781227cf8f1df386c3b303617c71f1a3d69f68ec269b1e2cc0a302218b9f566d4991c6158a20a44230e2d68f),(8201,537137574,19,0x4b96b448f9f267cb7ca270f451384f3b34287097664fc996aaf4cb15857062cb8f0e14ecd3b3e656891eccbb3226d18b),(8201,537202854,9,0x12e1cf973ec3051384c3b343940814cc8bb32ccb9f266e45bb74e9b180fb48e19db223610cf871e08dcb3528548973e68c29328c9ab36ac529102d68f),(8201,537139494,23,0x439f363cf81535906c25085048510100839b960cdca893f65cc0a1ad2ce1c69670954818a04c696709030656891eccdb3224e6c0894e8c6d573b0edaaf84f6b79d85f9e3e3a7eb31d85b1e1cdcf96331af7fe6d84f343839b9f6858a9b6061811284274fa3aa256122dca9f15428d1a14dc9b3064a94d66470d470e130cce09851244c2e4cbe3461b9f3c71a942a463161c808044e184a3269c787),(8201,537661734,25,0x4d873afceb8d86f533b984e362858b868f1a37f48985b142c10bdd48d86bdd4ab84ab628d8b960c7958a5e7d78e566c5cb552ef70e1584e3a3cbcfba306cd2f1c293974e1918b0e3e1cf9f2e5d0c502b0e271587190ac21bac4ac278a512a8021014ecd3922e4c1b3e383ad1ea4589),(8201,537204774,15,0x10e3c0912642aeee2b0ba366970e1464c24281135fbd66f3838619917664d1b7d61b0d56a559917669d993723e361b32303614400440000000000c6d0a9c5028c3322ecd3b326ca1fb8f1b0dc40d87cb86c2f8e187e6df1a3f385362878b57bf6af57a9b570956645c19386251a5c28d965c7979f1c802080d65cc0918b2561ef16709a14131a59c220c512a65991666cb93a75e9d76d79a1c29fb68e19113ff29c2d0e1440104393064f15225978e4e18daf3e8c9a72e1d689),(8201,537727014,11,0x4d811e7c79f21f60ec2fb476134e1f1c7c68f18526559b3e5d316485072b141822910264464d7ed4ed0d84d17af72a3612ad8a362e7979f566cb065e3900410ac52b123d187),(8201,537923766,11,0x14e9c09b6edd2c9185c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,537925686,8,0x1361d0af1e8d0afdd2ce13eccd983218b352accb92a11ed26caa1b0969439c1934ccda81418c332ecc911274ebd3af4db551c34ccae1326cb122a451934e5d79f5e393860e3e858b142a711c2cc99234a051c22a4ca83025010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(8201,538447926,11,0x1360489f3e3c7b5de556134c09302218b9f566d4991c6158a20a4409916acd2c9184c9ab56ee383864f5963e548e17070a917064d185e7d59b5e3901010ac52b123d187),(8201,537924006,27,0x10e849975e5e58958453b3459d9f1e667cb548144e1e4a270981c29d9a7664fad1e25a95665d00420cc933224e6ab1eac48b),(8201,537989286,27,0x4393265cbaf962ce12cecf8f5061d9a1420ccf97618289c26140814ecd3b327d68f12d4ab32ecc933224e6ab1eac48b),(8201,537925926,27,0x10e9d380ca6484c298316b17ef2f1c3dd9f32f0e3a3ce8c1a08c081223367ae6ce2b0d69963b0967448d0aa5b369612529d0a35fccde17c68b1e1d3ab2e48e2b0ba342890e7e79b963e253864e3cb878f1ebd7b4a853324ecd167e7978e3ed4ab322187a30eccb93),(8201,538448166,11,0x4d8f3ed4f8f6ab122ef8b1f3cacdca34ac50e0c26d5bb572d328ed8bb60c589382070c193d3af5faa76b0b6245cb068d1ffcaac2d89172d754361caeab0b624d8b960c78d2f3eacdab14bc72b123d187),(8201,537991206,9,0x438f3e3cfb5ae4fe1356970a7c68f372acc8b324dcb0e0cccd9f2e4e9d363caa8e12ae4c9137027ce9caa9a45098491a14fcdb72c78fcc70986dd39921309235fcc261377cc2613e7a3161c1275aa9b3b09b946872814a4ca830802084e18ba3261d68f),(8201,538513446,9,0x10e5cf812e7cc709866284c2e8d1e3e6e3164c1820e50205079f1e0479f22d322553e7617c78d18526559b3e5d316081872b14a44230e2d68f),(8201,545263798,11,0x14e9c09b6edd2c9185c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,545265718,24,0x409b0e85a666c8d9b5e52ce17070f19666d991253aa9c6c21a85c28e891e7071c199438d139d6e9ba246af9b5e7cf270cbc723261d40a1ea0488a7367c79f5aa3e387b27d6c2f8f163e187099321556c562b0965c7870a7068cad123da95605118726c09302280410),(8201,545787958,11,0x1360489f1e7bfb4c093e3478fb0221959b52647185628829102645ab34b2461326ad5bb5fd29612464f59bde548e13ce0e117064d185e7d59b5e3901010ac52b123d187),(8201,545264038,27,0x10e6ab1eac48ba1265cbff12b08a7669d9f1e667cb54f944e1b0f8e1ee4a270981c29d9a7664fad1e2500420cc933228c593),(8201,545329318,11,0x4db74e9db914b2461706042b146891132bcfab363e9db91cbe8e1307c8a932acdab1eac5291025193),(8201,545265958,17,0x10285086ca6484c2983169d3938f0d2873a14e8f3a3668398664c955bd5994348e1f0af1e1cd332648758a1e6c961664c91ab860f3438d0b240c54a04890e9cde5b270d6a9c384e1387b9c89c258d393224da71e1ed54625691634ccdb1324d818604832008c0a10),(8201,545788198,25,0x4d970ef4bbd92c5617449d182c9c30a34bc75f3cbcf87376ad5afe94b0b02048c1eeeaa709a562978e5e7d187566c58f970e7cb55422544c5836b89584a512a80210724470a7261d9a3e1cdad1ea4589),(8201,545331238,9,0x1023cf873dfd66648dc871dbec61726ccbe3861f1a5c28f1f4c59214263834e553a9ba24e8dba3078d0a98e1f0cc389866387c33143e1a6e8dba24685143d18b0e9efef4eace890a346e9ecfa58494a542a43a30e851a3678fa62c90a261c191930e12d5ab169db27c58fb32648e1e373a74f9f524506c251f1c7c58f870c7a50e34a052008a4ca8302168f),(8201,545853478,7,0x1265cb971af527448d16be78daf3ebc70a4e190041e227cb97027cc48f866287c2ecd198c593061c11408146cfad1e2518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(8201,553652406,11,0x14e9d38136dd2c918558a32bcf8f522441760409119aac7ab126d193),(8201,553654326,23,0x439b029d660508d6a73e66d2c2e8d0e7e7cd9e6051811253db9f8c38b109d54c7611ca05202021386129c787a1367c74cfa0361d5f1b094b4b853e3479b951c19b963e264b932b448f666d00820cc933228c393),(8201,554176566,7,0x49972e4cbbd7365613d42b6532d84b117449d1e34808272ebcf9b32bc70a4e18788973e04b9f44c3e1a263b0bf3c5e316ad598142498b2e3c9cb863e6c80e502052d1e2518b),(8201,553652646,9,0x4b9f3e5c3e4a270bb34ccbb322ecc93367c70aa76e9f352385810252871a228c9ab36a4cab142d68f),(8201,553717926,9,0x43973e5f34138540814cc8bb32ccb9f364eddba74e9b1e52470b72c549112e7cd2932acda326ac529102d68f),(8201,553654566,23,0x10e84f9b1ea6b20d84a372c19b95127ecb932b448f666d00420cc933224e6c0894d8126044a109f4a7329ce851a3c49b963f4994c91d86648ec2e8f0a344a3161c808044e184a3269c787),(8201,554176806,7,0x12e7cb973ce287c359238ac248bcc71584b5691f2b0944c113974c58350e7227090744ac917664d7450f85f977c597067468f1f3628709972d556c962b0ba2459d1e346d79f4e5c52f1c9c32d123d18b),(8201,553719846,18,0x439b029d3b2e4c9136ca74c91d8474e9923b08e7429d1b3c6a7363d187164e18b84a74ec91373aa48ec328d0e4e18ba932a052008204d7a74ebde9ce851ae9b4b0ba3478a9136bc7270c5979f5a253971e1e3c7b2e4cb322ccd865a247b32e8c393),(8201,554242086,7,0x12e4c4972e349bd7365613d49d123464b2f1c2979f369cb944011386103e5cb9f3e051315868989c2ecc9a8c5930608a041f1c6c52d1e2518b),(8201,671092918,11,0x13645ebd79c688c2e0c1c2c6a9d3af5e87f32b85b063055b142c488df2e7901010bcfaf1cac50f81229b024c08a9326158a20ac7a91025193),(8201,671094838,9,0x10e3cf8e9a856d5f1b0949151f1c6050c2e14f8d1e6e5500820cc88e0ccc9372c7cb93814e9b024469d660508d691d24561746851e6051811606094f6e7e30e2c9c3172142858e6a470a8146892932454184040423261d68f),(8201,671617078,9,0x10e04f8f223cfe5f3b0f2c0d85f1c7c69b163c7d8110cc093028a4c982eac50e20a440b973e7c07f33e7614e18bd8a262b0987c71f165c19f1a3c414083e38523161d68f),(8201,671093158,11,0x4daf4e9d781426544c37af54e2b84e1a6c78318685021660409112b7af4efea6b0b62418b1abe78baf3ebc72b143e74f9c9a9b624d8b96a341214b2608a02010f1f0d4e8dab14ea5d2c2d8b177c7ce1e6060812b1698122164c11946872932ac52b1e25193),(8201,671158438,11,0x13645e9c9af3440d85c18385831aaf4e23628d83122d7cb9e5e7d78e401042b143e048a7469f2c258677351d8473a3c689152f648a9326158a08ac7a91025193),(8201,671095078,6,0x40873e3cfa9ac836128dcb3324dcab3227cb8e4d6b2b86c27950aa4699122d6af322c4a51a5c7979f5c2872d123c9cda74d812229cba3262538f0e428508752bbeaa584fa71e553974c583b326488a42880804),(8201,671617318,7,0x4b9f2e7bfadabe7616e54a270cdcb177ca1f0d4f352b0946e54bbe38f8d3e2cb831e3e2870996aa4d6bce325617060e16fee2b09e326979f4e5c52f1c9c32d123d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(8201,671160358,18,0x439b0272a9ce8f1a14ca648ec3324761747851a8c5874f7f5df552c2552143c7d3974c5930e0c12c5a6539f0e6c18b1e393a9f3523848a72e1a50e34a0c2932a052008204d7a75e240bcd0e363c20a4ca8985a1408548af1c9c3165e7d3975a247878f1e057c551b095aad4ab62858449aa90a512a6500808199915a247b32e8c393),(8201,671682598,11,0x4d811e7c79f2397cec2e1f1c7c68f5922a4c983e5d2144c5872b141822910264464d7aa686c35ea546c255b146c5c91afee1b09e5e7cb065e3900410ac52b123d187),(8201,1610617014,27,0x43a1267cbb14144e130ecd0a7664fad1e2500820cc933224e6ab1eac48b),(8201,1610618934,17,0x409b0e847a172d3336e0d2814e0c9c301999728cc913a75e9d7996570ffe4d85a1c2854d96249cbaf3ebc7270c8c9871f62c4fa9c470a3261d68f9438d281471418526448891629b936c499912f0e3030c0a302480410),(8201,1611141174,11,0x1360489eba7bfb4fb476134c0930285cfb0221872b36a4c9856288291026459a5923099b7658f952385c1c2a44d5a65e529617070b127068c985e7d59b5e3901010ac52b123d187),(8201,1610617254,15,0x12e4cb86aa87f8958483324b830e7669991767c99b322a9dbb7fd54e13464ba326acdaf3ebc72b142d689),(8201,1610682534,19,0x1265c9972ffc59c2a0c0a7669d9f6644d991e225cb9ef944e15021d9a7664fb32e6c52d1e2518b),(8201,1610619174,23,0x10e84f9b1ea48f8d84a372c19b95127ece34b384cad123d99b401083324cc8939b02253604981128427d29ca9f48ac2e8d9a1449b963f4a648ec24a3161c808044e184a3269c787),(8201,1611141414,7,0x12e5cf973df387c3126384c2128d07260cea713875c4ec265818604900421548946e55b962f02b3e91585d1a2523e4e1c647f09960458186048a104c113164e5c30e147cd89972ffb8ac26d79f4e5c52f1c9c32d123d18b),(8201,1610684454,23,0x439f367c77c6030be70d8540a1151e3ee138717dcc264c1c402121408dcb061c25b953f65cff8b387bc59c27cc512a656891eccdb324cc8939b0272e1ca05089d3d553d512b0917d22b0ba3648d372cdca9f14ba9cc70986644ec2d4a94233247612518b0a1c804044e184a3269c787),(8201,1611206694,7,0x1265c4932e34bb9b2b0ffc5d84d2f3e6cb2f1ca0c0a329cb9440113861e225cb813e7cc71386638ac2ecd193f18b260c38228106c52d1e2518b),(8201,536907990,8,0x142843a1375445c2d4a8528a448b664c9119736932b74a45e133479491c2468536c5ca392264d9625458d0a912f0ba3649a942a45c19341519316a05281261010),(8201,536909910,24,0x1029cd8b8aa4e1a264a89935719c5c25e89532b4485605118726c093022426c3a142cf94b385c1c7068cb3365199725435505c35f57c5c2ccd9f2cd4a94665d992224e9b1a6e4d994a548a72e8c98750282a020a0488),(8201,537432150,24,0x409b2ed32b57af50a2d0a94e52470913ee0c9c365895ebd53e5e1766cf967071c1934b8750b8f0e1465418a4897879491c26cad291785c9b32d8b916c50b12b35225e122e0cba3668f230e2c2a814a048893266d5c6717097461c2d12a645d56b8aa4e1b5962ae134acdab148c38b2f44c955a144b024c08b02880410),(8201,536910150,19,0x47af5ead0c96170a0084199223032905c2c09302241204287cb40b35b1595c2598126050c5132c48904a10aad1216845b34cece132b4485401199b20cc933225d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(8201,537432390,17,0x409b0d8ca89384ad0a12d92488f875491c25e5487c2d4b957478d5f7e7db1e6855b172c29c9b2451c98321e3b1a1ca226130d4a152e8c3a9322c4c3a9418d0a94a48e17068e12726cc982cb448b4a1d2144a54284896ad5a8753258ac29cb964a543ab1628d9ea959a972b48b1a604968960602a008c0a10),(8201,537497670,24,0x409b0e2c7b76a5387c7071e3f8aa261f31630b438531544c3de2c616870a372c7f9444c2d4a11345caab36a4cab142e54b95c9c4e11ce4c9b34c144e1ca8270ba246aba09c26f1a04c38d03e1c682b0f98d185c1c345ca512ae48b93664523161c4c39126ae33b384bd4aefb08e13f3b08e12e5abf6fa384feb3a384b9c237ad9f5439d1e7070d252a90a2b366450b5a252870a126cbb2c6dbe89784fd489784d352ed4a15237af5a64e2c9619dc4b09791f4b0b62e50b123e73cb98c3fdcde1acc893f2ef8b1f7850e1e5d530761a9b3b0be3e70f0ebcecfb838e8f4a1c68ddaf292f09ec69170d12ae489b7071c1a328c38b50282a008a0488),(8201,537038998,18,0x409b0e5b3364e732a92230ba306a84c91787a992c26dd1a30d8bb62858f5531d84726a921b08ea14ef3890d84e5491d847363ce8d1b30d8bb62858358a594b099506151a148c98b0b0e5b336a052d0a4d48b12224488761c289c2e3256132ccd9c64689ab162968512c0c302880410),(8201,537040918,18,0x1021cdb142c4e7121b0b62c1adbe3ee8db62c7a50e385140a34a4ca83026bd3af39f48ac2e8d0aa8f8e3628e8d1e8c38f9b4e18b252a9cbad12143c78f5ebbf4cfa43617c6871e3e56fbf3ed8f32345833336b4485665d1872622448871d9972762c3c54e245617c5871e3866e3c38e8f322c691930e298145a144b03080410),(8201,537563158,18,0x1026c3b4cad4ebce2436138d8a06a923b08e3658c4e4d510361a8b1b0ba3661b142c1a50e34caa488c2e8c1aa11db066c5cc362858f58a594b099506151a142e5cb93435652c2e8d252a50ca83029386369cba3161c2c3a12ec58e5c4b0cce0f85b066c5cb1c7478d29326d40a28a0c2d0a1d48b12224488761e2a7122b0be2c38f1cb8f0e3a3c683ab16b42b028284a010c0c10),(8201,537628678,4,0x1361c78ad6472c2b879c95c3caa961246b9d15c25959b30a4c974850aab14185ca912974b746cf1a3039556cae2b09ea45ac3851384e5e7d92b09f7192b09c32e8f3a36e8c12355ab56d66530eb32f85f1f39e4d2e16870a9e2e5194c91d85d1e344a3161c2a5564e5e71e4c592141498706462c38987223c973ab2be1d72670eaca584977ab384d1630acd994850ba52a2920616b44a50e15008),(8201,537170070,8,0x1361cb9741991506051b274286a88b85a9528469d344b170b52a5c8d1635bae51c27b9591c3d728e13c5b9a91c269a976a50a91a3429b52e50ab834e489936a0518464c585872e833226d40a50609a91625010),(8201,537171990,16,0x48933642aa954a143c38942e1269c3972d0e8934a1cab028e0e0e70685056044c988f0e3c5c491b0d132dcb156644b930d4e9d1ab2154ca1585c38ac3b4c5613c7075e9973b08e7479d9f34aaf373ed0e363c6a30e2c28a393066b5e6870a5f3cdcb373e54da70c5e455a8f2e70ac33385617c6871e38aa658ac374c5613cdcf9a8c38b270c5ec4ae1384e31325581414c0c11464c3ad0a25008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(8201,537694230,10,0x1024c893371645c344aa30e1559b706981132605c3b162cbcb6f8f9e60508d6e1385d1e3670d55aaab164ac38d6561366b1994c3338761db19b09e383b198ac3187164e18b94a256ad478aa670ac23ae70ac2f871a3c71534b1586e98ac279b9f35187164e19c9b2ec0a312a44cd5a25570956051811301d685562c4909b42831d51170cbd54470eb32384b270c6d18b0f54b996a54a1150610100aa0488),(8201,537759750,4,0x4d871e2c7912ad38db46309c3c3b1546c38d4ae11dca2361e6a4708e226a568d3186a1c6c78d261c5959b5264c172a90a2b14185ca5d2a44b746cc1a3d18b0e5562ca2513848d651384d9cbcfb45613ee3456139714261f2e2b094eee2b09fe2e2b09c3d7ab70ac271d9f7478d99a0a270dea1f2b09f7070cba3ce8d983530e26198e130d4997130be3e726944c254f1798e1f0d79941f0be387cf4ca1d8665cec3338761a263b0983e736994c3b4cbe17c7ce1e2f34a3e1c66970b5225da1c2a523161c2a5569c793974c592141498706462c38987223c8931ab546ef8f9c3ca8d0ec592b0e33338476a895875991c2388f6bad86d9f7071d1e5438d16566cc982e94aa4282920616b44a50e15008),(8201,537956502,27,0x43a126ab52accbad0a2500820cc933224e6c8a3429648c347ca52c2e0e383454c1233aa22e1a6922461a912309ae7047098a52230bb34e4c1924d4b95228080856282a326ac48b),(8201,537958422,19,0x478b1e862a8d8483324dcb066644a979102449c4a170b834c09512a658113040550a11ecf94b385c1c7068cb336a050630ccb92a11ed26caa1b0969439c1934ccda81418c332ecc911404042d1215187),(8201,538480662,24,0x4093266f988b86895461c2b8382ccc5ab5ae4aa0a2708a7069c19387a551315845461c593862e8c5876aa921e18f6b2c55c26959b562830bc65570872f44c955a144b024c08909b2e75ef2a1b09a0de547611d70f50b3459477154b0b63c1bf6d2c2dcf972c54d92631e95a716470dc88d85f0e3c6cb60923849066a5ca917069c19388c38b50282a020a0488),(8201,537956742,27,0x43a115a95935f2c45c259d9fa254cad1215997401083324cc8939b029d3b3fd2ce1767dd9a32c0c17254eab52a5d81222428b1d69470992294aa40c8080456282a326ac48b),(8201,538022022,27,0x4393266cbc59170a830ecd0a767d0040b44a883355a955a144b32ecc933224e6c8a34ecd365fb69616e7db062ce8d12305cab1a6c92448c3ca48e1305aa448c2e8c1a24d4b95236a9488c24a9d3fe94b09724e4898767dd9a328020856282a326ac48b),(8201,537958662,23,0x10e845b38d2ce132ccdad121500420cc933224e6c4a3aa2261234a5484c249b962a808044e184a3269c287),(8201,538480902,18,0x1026c38f1e2b2daa4b09a6c58aab36ac5065264b8b9ca92284c33142612cf0e3a306854c7098473299213096a12dd0a746c8ba3068f32bcfdf489c2ecc9b3fb5c9613c9cba61c693160c8c587130e3d1a1ad2961d6aa70ba1468c19aa452952e9032d122d2870a122c56b113862e543d9738b22e1978b25617469397149c323161e89536656890ac08a008c0c10),(8201,538023942,23,0x438b166e2a93850081344c842b675c59c344a995a242b336cc933224e6c4a7469c848a130ba3429c98366496a889848d3fe51309b952130926e7db962a804044e184a3269c287)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(8201,538546182,4,0x1361c78b1e45a644b2c55c38aa96125ce48e1d9247092226a5526c48d261c5959b5264c172aac506172a6384c239564509852284c33142612cf0e3a3ce8dba3048d4c389866384c3fcc26198a130be347cf17992130928c5870a957ae70ac27271e4c585261c1918b0e261c88f275c59c2acd99aa44ba52a2920616b44a50e15008),(8201,1610649750,8,0x142843a1375445c2d4a8528a448b664c91197369d3a68962e16a54b9223458d0e52470ba3449a942a468754a58493834e4899361519316a05281261010),(8201,1610651670,17,0x409b0e86aa0b863d7d5f1709f0c599976a54a33244e9d77d2470ccfa384b270c7c9272e8c9a52a1c2d8b1538d61a9c470b3264a50e34a052d0a71418526448891629b936c499912f0e3030c0a302480410),(8201,1611173910,24,0x1024c991e62ce1566dc1a142ccd5f31570955a144c9ab8b8ae12ab42b83425c1938c0a3024c08909b2e8d0b91d35470d847066859a973850ab18f412446c29225e1e524709ba912f0ba3668b120cd4bb528548d0a51170f949785c9b2a46e147071c1a328c38b50282a020a0488),(8201,1611239430,4,0x1361c78b1e45a644ae546c37223612352a761a913b0911c6a5526c48d261c5959b5264c172a90a2b14185ca5c3955c51386e64ac3722561ba52b095237565613666ea0ac260d4c709866387c331c4e1c663b0999913b0912f34a7612a523161c2a54e1498706462c38987223c8931ab3224a8d0eb992b0dc895848ccc9d86644ec2447527448d16566cc982e94aa4282920616b44a50e15008),(268435465,17830070,27,0x10e8556a56b64b2184b3c3c75997402083324cc893913568d9d51c4611cf0f1d563d01010ac52b128c98b),(268435465,17831990,31,0x43b94994a54290082049f1a7c59f0e3d458c952250082045e957a35e997878e87b9193067c59f0e3d25489a31e3eb6a384786665d99222808087a55e8d7a65e1e3a8c393),(268435465,17830310,27,0x10e8556a56b64b2184b3c3c75997401083324cc8939ab46cebd7d47613f28d0e7878eab14ac4ab1e8c98b),(268435465,17832230,31,0x5ca4ca1d3a6fcd9760443902519352d921b0924040206461c9aa14f8d3e2cf871ea30d8d36048807aa5c8c7b35e3eb6ad859920c588bf363ecb336cc8bf1e5d18726f4aa912f46bd32f0f1d),(268435465,18354470,31,0x5c94a85464d499124040206461c5be34f8b3e1c7a4a9131e7c7a366d909c22500421548861cfcd978f5ef5b5358558a345832f1cac4ab36fcb8f461c5bd2af46bd32f0f1d),(268435465,537923766,8,0x5ca162843b15524615428d491aa448b664c919227a5d1634b0491c249c1a2a4519316a053832a04bc3c61010),(268435465,537925686,26,0x1723579d4dd1b74485271e5d1930e9aba3269cba71e1c33e3ef8b3e1c7a03820e0418),(268435465,537924006,31,0x5c817af464c18b0e872e5d096a79289c2bc70d1e45d1214249d1a78548e17428911464c5c3764dd8b36e0c9a097ad53df25b0b32e4d8117064d966049c1a4010818b1193067c59f0e401083e34f0c1e),(268435465,537925926,7,0x53a74e058612470b93262e3a3ce8c1a086d810244674e554dd1b7449f163429e183d7175e98e2b096a6e8dba24e081a146295bd9b4b09b24f8d3e3ef8b1e1c9c7a70c5d193),(268435465,538448166,14,0x5c811e1d47098558a163eb4c909849462c1ef5e872950a167dc193498b260e1825eb56b26cac2ac59b7064516706981260450042062c58b56a356fdb2b0a3169c7970eb830a375f15d2c25e895604493e3e6500420f8d3c30f8b1e),(268435465,1074794678,24,0x5dbb76cc0b2c089050204c36accbb3224d6ab1eac48b365469f80e08381065e1d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(268435465,1074796598,24,0x176edd6b02954dc2a048860408c36e1db932e5469f80e08381065e1d),(268435465,1074794918,27,0x10e855ad2203610d92c8612cf0c1d6b8aa8617861e9f3a55997401083324cc8939b3ec3b34ecc9fb15527613328d0e7860eada5b370d549b84d3c30f4cbd3e746ab1eac52b128c98b),(268435465,1074796838,25,0x5c9f3ebd3ff53b0a70c6ea912e8c98e0f6d27e1ae8c9a72e1e6891ef4fbd2af469d814a85d625648d722599b224d943992130a60c1cb556a55997461d99b6644992706823c3ae0818),(268435465,1075319078,25,0x5c814a85a973558f923458a726dc892259924207863d2909855891e2e6484c21e1c7ba94b0ab123db174c385a60e18b1208e0d3820627cf461c5c3af6d2be12eac52b362e5d7fed5b0964e18da72e8c5879a247bd2af46bd3ef0c1d),(268435465,553652406,11,0x53a7029d4aa52a5c6c78b352854b88604091191479448c2469529118493b34650105a3558f10ac52b126d193),(268435465,553654326,8,0x152e50a8d69b6aa584db32644abe3ed8bbe3448f16bd7a52a1468751a7ae08e12446bc78f42d64fb584d333645b120c3cfa30e4e83625548976854b3c3c51010),(268435465,554176566,16,0x1721cb972faa0ac2e8d1b1426b4aba62b08a7c38b270c9cb8f0f1e3a691697486c24959b7c684be3eb850e6c5831790ac52b123d187167af5ead5a1d4d0d8550a169c3970c38d3024d0b3c3c51008),(268435465,553652646,20,0x5ebd7a5cb875ab332e4970626287ca54285c3764dd8b367cd0e80d02342059e1e),(268435465,553717926,27,0x43ad938b61bd02d6f915865c95e3478e76654091421a153f48d340850b556a55e143ccc93322ccb939172a4f7c7df0e2c7a7547118473c3c5168d563d00410ac52b128c98b),(268435465,553654566,4,0x1528508752e4c909853067c68f160ecc9922256f56ad45993aa44b921cf0f342c903342a51010),(268435465,554176806,20,0x5ebd7a5cb875ab272e19d120e28dca54285c35e1d78b1e7cd0e80d02342059e1e),(268435465,553719846,22,0x1722538f71e3611e8c3936c5db120d2950a402023e3ef8d3e1c7a0478d1e1dea4699926645b9f263c717a74ebd363aa48e17668c9b3e488d36c4aa912e8c987a76a4286c31d70f1c2a91a461c9b624d8b86685443c3cd0214),(268435465,554242086,15,0x10e256813af5e9749d1236694093e2afdeaa63b0aa1468daf3e39a151059e1e2959c584c32a6284c229f0e3c5ab3c3cd0b1440202272e9c3079172a44b881b0ae1c18b1eb553446134f0f14566d00410ac52b128c38b),(268435465,1090523318,27,0x10e855c5543095aaf0eb42a51997402083324cc893917287289185c9922766ad1af0e94563d01010ac52b128c98b),(268435465,1090525238,31,0x17205dbb2548932363c74d0e95490d8494a344d78d5c2870f0d4e960fa58596092385d99346c911464c3c36e4db872ed0b151176ad3ef1670b3364d8126858b996045a152052a5492a44bd325900820f4abc28f469d),(268435465,1091047478,15,0x10ee40bb7578d3f5994b9776ea91a66d489c2bc6bb327cd8996e8da812a870a3449a162a22ab022d0a902959b54de65b0959532c561148041025187167850ea70c9cb879172a50b51230917a35e9f7a64a9db34b246132f0e94566d01010ac52b128c38b),(268435465,1090523558,21,0x5cb76d19317254899f536761946872b148c9ab12ac78b36f46bd3ef4c9d80d023420f0e94),(268435465,1090588838,11,0x14e9d36376e2e92385b16287f55d1c2f4f9d3371a946a74a92225e45ca93ea388c239e8d7a7de992a766ad1af0e94401158f10ac52b126d193),(268435465,1090525478,7,0x102254a74d811249cb960d4d8126044a10a142a5ca932c2614c18b352e74a92234abd1c12470912ed0abc3a49a164818a202011193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(268435465,1091047718,21,0x5c9f3d1871726ddb53584d2b14acda30e2e6891ef46bd3ef4c9d80d023420f0e94),(268435465,1090590758,21,0x172044a93d7d47918570a1c3e7a61c9c7879f3d30e0f347892c18449522500808f4fbd32f469d811a32eaebcfa72e3e93224a8d2812291931c1d343aa41b0cd5a3570f50245131d4f6912c2491934e5c386685843c3ad0214),(268435465,1091112998,11,0x478f52a5c9ef46bd3e74a84da41b0a40852e549f3de8d3e987049ef46b73e5691a6c48eb62858b86911aa388c23ae206c376da88c27578d5e7c706401159b10ac52b123d187),(268435465,1610617014,8,0x50a9425d0b7ca48e136e0d12464c5a814a04b83244a98a162858875524615429489166999324648bc3051010),(268435465,1610618934,8,0x50a162858874eab52a5eaa48c2e8539126c39a664c9192252854a152db692384db83459993245540970648bc2861010),(268435465,1611141174,8,0x142c50b1425cb746c5554918550a172dc9b502948b1248d113252831974192a923863db6e7d59b1ed8317461cb1270685a814548b832a04bc2861010),(268435465,1610617254,16,0x5ca94ea658ab84b136048ab832c0898a7593577d31b0d87669d99367c706b3ae2ce132ccd97462da1626c09342ac08b03051004),(268435465,1610682534,27,0x43ab02b48a0d8435ab1962ce15024c8aa468b08ac903342c11e1828d6b48a8d843342cd02142accbb324cc893913a7d8a899f546c2dcb962af0a187669d993e19754711869d489d848b83262a48ec24a51a0c3968d563d00410ac52b128c98b),(268435465,1610619174,16,0x1722546b529b726c09162e558110c629c64d5f5906c25da151c19a16461c9b024c08b03051004),(268435465,1611141414,16,0x5ca9532c55c2598122ac0898871abc8b8d84b86175a32e972ed389c3a9c6e11a6c48a4e3c717af2e5bf91f270c8f9b8469b142538f3e9cb86462c3b42cc09342ac08b03051004),(268435465,1610684454,23,0x10ea54b56ed65895845201064c5234dcf9609675c59c265e182966a62a8986de58ab84d0608f0a18a265b966e7cab336cc933224e2408cba93224a8d0a1d4ea916855b122cf0c082972b54656dc19746cd373e5494e98a1308a8c38b18a7b6a96125548b42af0c342c51008089c7a70c8c987),(268435465,1611206694,15,0x1021dcb2c6d5bb52470af1a7c93834548b83262cd2c9184cbc305159b562958917125c9971aeb59c375a8e122d0a96fed6f0aa34bcf8e366454d131a5cbfee3709b152ddb6d2d864e88000071500003192346d891526540a12bcfb42a5978e1a9cbbc3051386462c388872158a56245dcad32c2612c62b5791344af1a7c9342cd0abc30513974e1918b0e80404),(268435465,1627390134,27,0x10e855af265725138453b3425d993ed0b146ad0a15665d00820cc933224e44d9f469729238493b3445d993eb070c5ab060d404158f10ac52b128c98b),(268435465,1627392054,16,0x5c99229d791323ea68d8437faaf8579f5c1878d12ccd97685918726c09342ac088a1c521d3a6c09119caab4cb1584b53746d811645891a155aa53fe65709b6e7d60d2ac08928c587270c9c7970f1e3a6b961b0b2245970e0c3ea62aa184adac902b08aa469b952cccdb324cc897461c9bc2831008),(268435465,1627390374,16,0x44a912a436adcbb1224e9b56c5c953a7ff2361ff9ab08e562958f6e7d5896264d9760488a3262ca862c32644a7325d77cd1b09f665cdcbaebcfb32e6d70a1e35a15462c9b022c09342c1873c1851004),(268435465,1627392294,4,0x172a50a10ea4cb2b85b972a1d9932248b2c1c9030c8f5d1930f46833244ea912ed0ab42c903241851010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(268435465,1627914534,4,0x5ca1459468faae9612e3abbeca585d9b3fb6a9612e8c5873464956c1247092aa5c8b42c903342a52854a1523c7fed3f0b73e3cbccb2b85b970eb07240c5891522b06a42831010),(268435465,17862806,27,0x10e45ca3769248918493b347c8d2a52230927668c9ea3ca24612345e957244cbc3c7501010ac52b122e855c5543095ad92c8612cf0f1d665d00820cc933228c593),(268435465,17864726,31,0x172932872950a40203902519306461c9be1cf8d3e2c7a8b1872548940203902315285461c9bd1af4cbd2af0f1d),(268435465,18386966,31,0x1723260d2954beae2b09b5026706102918b0ef873e34f8b1e8a942c9532f9b49c26d40a9a14409462c3bd1af4cbd2af0f1d),(268435465,17928326,31,0x17293225295464c19004102918b26f873e34f8b1ea2c48c953152854010409462c9bd1af4cbd2af0f1d),(268435465,18452486,31,0x17232687290089c285840d2a32a402024e0c2918b0ef873224f8d3e2c7a2a587250089a245840b262a9402024d0a2518b0ef46b122f4cbd2af0f1d),(268435465,537956502,30,0x162c2020229d3ff65f097252e8657158500820e890a462c9c8a0e89202021d0a36f8fa60cf873e2c69e18),(268435465,537958422,26,0x172357a723fdaac221d0a257cd97464c3c8baa1b0889c2833e2cf8fbe1c7a03820e0418),(268435465,538480662,30,0x102448b1632b8ac2ac599746dd127c38d0a1242c58a12fba92c22dd1b742893e2c68ca02021e18),(268435465,537956742,31,0x17205ebd193062c39fd1a783e8e1244683324cc8932f0dd93762cdb8326825eb54f27d6c2ccb936045c1936598127068818b119306401083e34f0c3e2cf871e),(268435465,538022022,4,0x162e48a795c561462c9ba36e893e2d3833e1c28f1abd7a3260c38b43a74e45be5f4709f12e8512222e4cbca8270ba24284a3164e44395c9c4e11c4d58b12e851b7064d3c3c61008),(268435465,537958662,7,0x14e9d381618491c2e4c98b8e8f3a306821b604091189465544c2575444c34a5484c249b962a45010089c3270a5d193),(268435465,538480902,14,0x5c810e3aebd32c7619963b0cc91d8492b365cb2a34282de94a851a4c592050c2ef2eace890a3518b231698307097ad5ac9b2b0ab166dc1914598124011c1a2062c588d6eb7eda58495f2e6d18b0f6ad7fb258491b5c2833e3e65f16401083e34f0c1e),(268435465,538023942,23,0x10e25cbd5af3e90984fba3648d18b122e284c2f870a34f0c1ebdfcc2613cdcfc61cdca9640202270c9c287b569e183d7bbc9fc27ece58b384cbc30f8f9ea458d3324cc8b3368c393),(268435465,538546182,18,0x5c80caf4c91d853061c5a44b8f1f6486c35247611cd8b170d3970e48182a30e2dd1b70644ba1468232bcb92383c352476116983861c5940a4011c1a1062c487428d328d2ae48ac22918b0ef87360c5a35c90d8433e1cf8b3a146900410f0c1e),(268435465,1610649750,8,0x50a1418b2b7ca48e13658ab326e0d1270648a814a0498a1421d8b1552461542948934645b326488bc3051010),(268435465,1610651670,8,0x50a162858874d4491c2d8b352a5eaa48c2e8539126c39a664c9192252854a152db692384db8345999324a04b832548bc2861010),(268435465,1611173910,16,0x17245992ac59b156a52b166e8289c2ac58a12c093022e0d383262448b1621d5ac9c305c5a670e58d784da70c9c2970eac5b0246981132d0b342a284b03051008),(268435465,1610715270,27,0x10ead7abfe42e10ad021629fe2ae1b1fe58e134f0c3408d0b14a264ad8ab8beae12af0a187669d993eccbb324cc893917225489529d36c5c953e52470926a5c8960c542b834e0c98b166a448c244d5aa52230927668cbc305100410ac52b128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(268435465,1611239430,4,0x1721c78f1644e9346715000004e88000318e2a000049d10000633eacdb224a8d113298b0e152aeb49c2e0c9ab573b0daf9d84fa62c3959b56284955b2bfb8dc373e6e13e69738dc329c6e12a98b0e566d499562848d2e1a3c89375a561fed3b0daf9d84f8e566dc1a322a689a922e5cdc373e6e13f31c6e11cacd8a954a68c800005710000318d1900004ae20000633eacd9234c48a932b872b1424b252a34ba40c145c9538da4e17244c895b56544dc24629512364cd1294685462c3988f22458b16944e198e2708e94d2b0ca71b8470d3465a16142518b0e903342a902bc3051008),(268435465,554700950,19,0x12e5cb80ab2a0ac2c891aa26730ae0cb8f0e203d4081426849c5943099e50270caa102b08a7668c89402199720cc933226d18b),(268435465,554702870,23,0x10e85ab5e205611479c690c3e648613d48b1a402083336cc933224e74e553568d5024453746dd127c58d0a3d338761a4f8d1e99c3b0f9b4d84f128c587270c9c2a71e8c987),(268435465,672141462,8,0x5cb142c50874b2461542948916cc9923444c9e974696092384911464c5a814e0d2812e0cbc3c61010),(268435465,672143382,26,0x5caf5d1930f3e7ff29b846a70a9c323261ef8f2ef8fbe2cf871e80e083810f0f18),(268435465,672141702,26,0x5ca102c50af9ae9612ecc9913211d0a2519306401083e2cf873e3e7a051a15a8b54814a86665d916244e1cb932eb7392d84b332e3c68a66489b1a54f9951c2d42972dce08e124551931764491706423c3ce0818),(268435465,672143622,23,0x43a17236c80d843467c39b062c7af5e6e7cb3834f0f18401083324cc8938972850cd2130b62c4889e9d31c2611cf0f184e3d010089c3270a8c987),(268435465,672665862,26,0x172050a2d63ecaa585b160d2aa9616e583979d0e50b1c903250e14aba14498c7871e3f35238558a2e3c586e65470878ed4ba40c943852b64491706423820627cf462c3d78d43f484c2490104e14223169c307be5c7be3ef8b3e1cf0c1e),(268435465,1611665558,8,0x50b142c43a5c670a912ecd8b34cc99232465dba3e728e1226d19370685a814e0ca81261010),(268435465,1611667478,8,0x50b142c43a5c230d2e3385d1b15246d4e3585c9b502848734cc9923246851b2ccd93254ad33364f0491c2cc99222e0d3832a05281261010),(268435465,1611665798,11,0x53a74e058b14b8ce1a9c6b0ab1424d19f30470f982585c1a32602176040911a3669b02460858f3947098b1538d616048d3030408cfaa93b08e767e48d7668cab14ac4ab1e6d193),(268435465,1611667718,7,0x14e9c0a75e6591c2983169554b0aca89853062d146a50a54d84604091189354d154913095709130b93044c8994d1308d404138f089c3270a5d193),(268435465,1612189958,11,0x478f023c8e0b86470dc362471ac2ac51a566d4991236df923f84ff920b86990dc23558a5624db024e0d3022e0c982e412040c16058a5c67099b2c63c7f18470f952384d170de5a8e14a34295236bca52c24a48d7068c9809669719c266cb022e0c98401082b14ac4ab363d187),(268435465,1619005590,8,0x50a16285886d324615429489766c59a664c9192252a50a942de692384db834cc9922ca04b83244abc2861010),(268435465,1619007510,21,0x5c80d69c8c552b08ac5527089706918726c093832158112142a50b6da48e136cc9b83448b38324540a50250101062050a10f6952c21d99324d0b350a4443c30d0814),(268435465,1619529750,8,0x142c50b1425cb746c5554918550a172dc9b502948b1248d113252831974195b7d24709fe524709b461cb1270685a814548b832a04bc2861010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(268435465,1619005830,16,0x172a35a7531595c259c1a26c09052ae0cb022629d9c594f099b1654ff91385d9f1a24d5a55fe2561767c70a7668c9b462da1626c09342ac08b03051004),(268435465,1619071110,27,0x10e44d4b3a7be30b84f86a8e1708e2a156cea4d1b086a4e3708e926428d563d00410ac52b122e7cb9f2e07f29b87f98ec29030508a040a1c246df1f62a546d552050c10b35a98acae12d8b0ae140202052af0a187669d993ecc933228c593),(268435465,1619007750,4,0x50a942a5086b2a2614c192850ecc9922c44a98a1435491c2cc992685920522d0abc3051010),(268435465,1619529990,4,0x142854a1516544c31e1dcaa386ea55c26559b562558a163d30e4c1c347876ac8e1b695b099566d58a562458f4a3528748182962454898a0c686a92385a16246520568548bc3051010),(268435465,1619073030,4,0x17242aadd245612532c5612d1d70f48153164c1c30e934ecd4955370a50a548d22c4dd1b1ae0cba2468529abca24e1232aa4e12b1d68f48192954a1c28da756a368eb122e15a347922c903230e1689526e4db834e489912624488f62c53a6e8d92a7aa48e124e4d91464cd190e903342c902b42a284bc3051008),(268435465,1619595270,15,0x10e445fed170858d7523610cbc70d8b6be2e10abc69f566d00410ac52b122e2495321c244c36944e1b4a270db3138471a6859a15282ad244c2f0a18322655d2958452f1c35008089c3270a8c587),(105,38806,18,0x436490c06148b030a470185d1e3638d50ab4efeef8184fb63c946b53a6cab62e45b142c2e855b38b206132d4e95665db16288c5b336cc893ab4ece303384cb53ad8b17acccbb22c4d28d6060ab028c0890),(105,104086,17,0x10e2b1a74d244bc2d8b122f55744dc2ecf977274d991b4e9d6b8d8f543859a9424d4ea51a6da972a2eb5ab755b14ae54f9ea468b3324ccbb3368c593),(105,33592982,17,0x1018d0ad421d3e92470ba346c5982cd4b926a50ad0a15a2d5f14470bc3874696665da9528ccda316619922622b53b59348e134d8f352a5eab32ec4a934c38b3028c09303080410),(105,137110,14,0x56ad594480c2d4ab3265d810284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,138902,14,0x15ab40aca241e16a559932e21810284a2cdacd4bb52874ad76f7c6be1265d2959e7c6ae1e79316),(105,153238,15,0x10e2afdcf1b0d72cdcb9f2b56ad65cf1b0bf3e79b1628cc933365d69d4a54693a74d7185c35973c6c2fcf9e6a75a942add79f4a546b62c5c92b368c98b),(105,202390,14,0x15ab565d44b0b52acc997284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,661142,23,0x468adef5c3c33c5af1e7c6cdacd4a2e3c3da9d4a34a8e9d42f5a7e6cfd23441b126c507b63c98716),(105,4331158,23,0x10e2b7bd71b0cf1cbc79f1b369b2a102eb832e0e08306ae303150e106a5092b363da9d4a34a8b97028508ad2db832e0d1c5a746b52a50c08b769f9e3f48d1066487b3368c593),(105,33691286,14,0x15ab40acba89616a559932e21810284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,67245718,14,0x56accab332e4d810284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,2147620502,14,0x15ab37acd4a15664c917872eb3324ccb9b27166d66a51a973a551939e345ae1e79316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(105,8394646,27,0x10e6c5a74234e6c78b56ea04b0ba34793161cc0c1024d48b52854ed1ab469d5605093b3ee4c193a418a268185c9d3356b4ee60470b9327930e2c75814604981820452951aac78ba1562d58d39b1e2d5bc814c2f0e1e4c58730305168f1a766cfac98b0e6a50ee35c1847d1329469520cc933228c593),(105,8396438,21,0x1357c6b9a387e13941b126a45a106870a50d2e3f0906c49f1c6c50f163f5ab40a176f3834668d9666c9b83270c086040935225171e4c5870fa14e9d8ace8f322c6ac5c7478d3d3864db0304ac698c784e6344784c51324d00820d4a35227528d),(105,8459926,18,0x438cca2cda759a947479d9f7664db52274ad5bd44b094bd2470919e7d2951b7e2d36a44a9d5e7d71e566d78d1e6874ea716e353b50e15aab4ea52a348ab363db1e6c5130e2c2e5c5b38da7e1b759f9e6458d35287ced13256aad3a94a8d1eccdb3228c593),(105,8918678,25,0x1022d5ab632c54c348b1a6049e9c6060a1d1b44ac5ab62a522c69e9c3ac0a3024358186254890a14282489185b166a54a12234295e4c39b1e2c51954a171b1e6a748956c50b127071c1a3080808),(105,41948822,17,0x10d8d6a716acefdb470ff92384d3f3e78ea61cac78d60610083659814604884da702832a8e0e1ab9a388e138d8f261c58c086a5181024acd8f6a7528d2a2e5c0a1422d268e0e1ab59348e134d8f261c5969d1ad4a9430222d55a758141ac4a9066487b3368c593),(105,2155878038,11,0x14e9c0a09224616c59a95296d8d4ba946b53a59c1c6a50a9a6552e363cd4e957071b142ce0d19302181024462cda742c5674799163561e9c7668ca010c0c106a509352274ac69d4e855e6f470b932748362845b123c592959e386ab1e6d193),(105,16783254,11,0x53a74d2440c2d8b352a5d81024462cda6d4bb52274ac69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,16785046,13,0x55ab02aa2407859932e21810284634eaad8bb62878b576f7c6be1265d3169e7c72d1e75295),(105,16848534,11,0x14e9d35d2470b62cd4a9724462cda6d4bb52274ac69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,17307286,23,0x458cdef5c3c33c5af1e7c74eaad8a2d3a3db1e4c38b0d9b42ed97e6cfd13241a916a507b53a94695),(105,50337430,11,0x53a6c69b52e5581024466c5a6d4bb52254ec69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,2164266646,11,0x53a6de9b62459a95225e6c5a6d48b52e54ece8d4db126c5cb1e9e386ab1e6d193),(105,134223766,23,0x458d0ef5cbc2bc78bab42ad6fe05f0bf3e78a10664918b5a3ceb3224c74eaad8a2d3a3db1e4c38b0d9b423565c787536c49b932c41a946a447b53a94695),(105,134225558,13,0x156ac0aaa221e16c599932e21810284634eaad8bb62878b576f7c6be1265d3169e7c72d1e75295),(105,134231702,14,0x56ad02b2890b85a95664cb886040a12875a856abe282e17870eb030804352a50833225ead68142d3a34604302050ab322ccb92275ef5cbc25d1939e7c5ae1e79316),(105,134289046,20,0x115a46ab557511c2cc9912f59750ec25de9f5a3de1e3a38e559cb47a61cd8f1d6c5cb0d9b4eed68cb871eae58fd1324da916a5c7a51ad4e95),(105,134747798,23,0x456f1af5c3c31ae5e116bc78e3f5672d1e987363c75b142c366d0bb59f9e6e58fd13241a916a507a51ad4e95),(105,136320662,23,0x4686def5cbc2bc79f175a856b161f1a3944cb0305100820cc8ae1e8c59e664898e9d42f5c7e74fd43841b146c487b63c98716)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(105,167777942,29,0x458d3aab62ed8a1e2d0ebdef9d86b55664491e3f5ab3aba985e1c28fcf9e6648b93af7ae5e12e8c98b4c5872d1e36b50a7449906a4530e2cd4bb52894695),(105,402658966,23,0x458d0ef5cbc2bc78ba156ad6fd7530bf3e7918b5a3ce9420cc933224c74eaad8a2d3a3db1e4c38b0d9b423565c787542c41a946a447b53a94695),(105,2281707158,21,0x1357c6a74ee68e1f84e363cd4a3020488d36c49a912e8c996175ab352e5171e4c5870fa15a9d72659a9720d4a35227528d),(105,395158,21,0x1366ac8da18061a841a142c7170e183eb4c58327afa68c9ab362c7bd3e7130e2cd4bb5287528d),(105,403094,15,0x4686bf73c5c35cab72e7c9d39d5573c5c2fcf9dbed4eb73e5463628d8f17566d193165ab565d4170dc7e74fa828186430304260838b86352a5ca2e3c98b0e),(105,33949334,13,0x55ab19a40982160c3922e2e3cb0e0c60610082039b162e527409152b3c3c718143042a344040a4c38213161cb47ad1875295),(105,268830358,15,0x1163435f5cfb72e4e9df6c79a9d6e7cbab368c98b2d5ab35285d71e4c58715ab56358ba98579f1cd8b145a30bad3a94a8d),(105,1181590,14,0x10e5d6665d992375ab332e4971e1e4e6c59b5971e6a5ce95195dbcf3e5d2951b169cd6a74bab365570c5e347a3262d316),(105,1183382,15,0x11632fdcf0f0d726dcb9f2d36b352e7570c5c793161c56ac69cd8f166f599925c789af3e98b0e2eb462d3a94a8d),(105,1189526,15,0x4686bf73c5c35cab72e7c9d3a6d8b92566d193165ab5686defb53a5559b5e7c5b3265c92e3c98b0e),(105,1197718,27,0x438b369cdaf59f9e3f7f7be6c27db1e2c309352e74ad76f7ccbe12c5d2959e7c6ab1e2eb40a1166d97264e95ab65c993a94a8d5030c08ca6430c5ab65c993a377ca6c254c5234804102cccbb3248c593),(105,34735766,15,0x1163435f5cfb72e4e9d36c48bab368c98b2d5a6b53a5d70c5c793161c56ac69cd8f166f599925c789af3e98b0e2eb462d3a94a8d),(105,68290198,15,0x458d0d7d73edcb93a74db122eacda3262cb4dacb8f352e7570c4c58715ab1a7363c59bdf5c7999b462c9af3e98b0e2eb462d3a94a8d),(105,2148664982,14,0x56acde6cd5c3c6353a94695664cb929b0e5d6665d992364e78b1ab87ae1879316),(105,16910230,14,0x56ad5b0480c2cc9976040a129b51a59029848144a5661c1ab862e1e79316),(105,16912022,14,0x56ad5b0483c2cc9976040a129b5dbdf1af849974a5679f1ab87ae1879316),(105,16918166,15,0x4686bf73c5c35cab72e7c9d3a6d8b92566d193165ab56818584615c30430205092e3c98b0e),(105,16926358,27,0x438b36cd7a77db1e2459d9f32d4b9d2b5dbdf32f84b179e7d2951aac78bad16ad5b37db1e767ccad1e50e8d9ebc7d73e946952cccbb3248c593),(105,16975510,14,0x56ad597512c2d4ab3265ca129b0e5d66649997364ebdeb8184bcf3e2ec808c2212951ab87ae1879316),(105,17434262,23,0x468adef5c3c33c5af1e7c6cd9ab878c6a7528d2a3a74e8abefab362da9d6e7caad1a3c6363c98716),(105,19007126,30,0x11a6c397599976648d93aedcbcf3e8c98b1ab87ae183a84ca103308c4022a1c20d8a362498716),(105,21104278,29,0x1161d3b33e6df5c7860e767ccab1e6c5cf5fbcc7e11c3d18bae7c9b52ed4a159d0e5d9bf57c994c250f3d38ecf99665cd93aedcbcf3e8c98b1cb47ad1894a8d),(105,50464406,30,0x11a6c39759992665cd93aede79f2e8c98b4a546ae1eb860ea14eae992184a936c5d00820d8a362498716),(105,84018838,30,0x469b0e5d66649997364ebb79e7cba3262d2951ab87ae183aad3a1488136c4928d2ad8bb62898716),(105,285345430,30,0x469b021cbacccbb3246c9d7bec5f097464c5904a566081ab862e1e3a9d5a1508156c5118b26d8bb62498716)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(105,2164393622,14,0x15ab37acd4a15664c9179b0e5d66649997364e78b1ab862e1e79316),(105,537003926,14,0x15ab56d54030b52a5d810284a6d4b14370944a5661c1ab87ae1879316),(105,537011862,14,0x15ab40adaa82e16a54b886040a128122b3028c09182151a592a984a94404261c10b87ae1879316),(105,537020054,12,0x408ab34306c350b342870ac39756b6531985a1c2c519976648d93aedef997c258bcf3e8c98b4a5568f1a42850506170d650c1b0bc3879a972ad161c4a546b62c509283080808),(105,537069206,14,0x56ad597512c2cc9b52a5ca129b22a342961a0613862c80dc2212951ab87ae1879316),(105,539100822,14,0x15ab565d44b0b326c08122e526c091598126050c10b25370881ab87ae1879316),(105,541197974,23,0x4586def5c6c33c72f1e7c5cb9cb9e3617e7cf5bca65f09a5e7c72d18cc90f666d18b2636050a0cae3a3ce0e1a664c928186044c59a4c6611c32a1c40208352894695),(105,570558102,14,0x56ad02b2ea25859936a54b886040a129b0245660498143042a58a1b84a4c38212951ab87ae1879316),(105,604112534,14,0x15ab32acccb936040a129b0245660498143042a58a1b84a4c38212951ab87ae1879316),(105,805439126,14,0x56acd2b352e5581024526c091598126050c104a566081ab87ae1879316),(105,1073874838,13,0x156ac669640a612130e5d697c0a61213c59f5a3d61c1839b162e52754b143b0944c5a61c1cb47ad1875295),(105,1073882774,12,0x408cb34305c350ab42870b4397599976648d93aedef957c254bcf3e8c98b5c3d3161c428508cd2c4aca984cb53ad4b9558707362c509283080808),(105,1073890966,15,0x1161afdcf1b0d72cdcb9f274e9cd306030d0506042cd0c1b09c402080c6a51b1624d4e97566d1931656ad5506030d8a0d84448606100820b46362c5ca2d3a94a8d),(105,1073940118,13,0x55aad2358a0186608583071c6c58b949d22a342961c0613862c80ec2213161cb47ad1875295),(105,1075971734,20,0x408cd2c505c3306ac1870753a1397ef29f846d73e3d40c308c5936c5db124c38b08911ac64d1984d34385ab4396ccd93a4e9bbb3e6cd23262d70f2e98b0e18c0c302480410),(105,1078068886,15,0x4586bebb72e7e6ef31f86b9f6a5ceae18389d3a736e306c3724361404042e1cd4a0c6a74b92464d59b1656ad580d2c506c33071c1121818402081728b46252ab4e8d),(105,1107429014,29,0x45ad028509937ad0fc2f4f8f7068e28186090898b2a1c18804104c38b352ed4a159d0245660498143042a58a1d84a4c38213161cb47ad1894a8d),(105,1140983446,29,0x45ad0284c9abe9ab368c98b7a7c79c5030c0898b2a1c18804104c38b352ed4a159d0245660498143042a58a1d84a2020213161cb47ad1894a8d),(105,1342310038,29,0x116b40a1426c3a6acd8bdf43f0a3164c7a818609261c22a102cd4a352e5674091598126050c262c426081cb462d1e94a8d),(105,9439126,19,0x459d1aaceb76f23c0c269890336e80602840481850004e37c70c312065f1a3e7999b66488ad3a587cbab5a87f6418483f3e799923acc89bb8b8f2d3a3e61c4c5874baab4eb3226d68f18367cd975971e66499913698b0c1d197cd98f4e1d58a9e6613cc030b12045f1e7a74e0c3e5a6d6b779e9c336e80501840482860004e37a70c322069e993eccd925c79a913a98b2e18387a51a5518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(105,9447062,30,0x4681229cbabd722e17264ef58cb84aba346d18b26c08b0246084397419916648d93a57d8961248c98b987101010b87ae183a0439d91e2e11f9182e1199632e16244ad2344e9c859629d01060302820083063767dc9d563cdb12a65f1a3831818228c98b214284e86bed9810283060204030637275c1c6254cb336f8d1f274d59b464c58f5030c1140404362498716),(105,42993302,27,0x10e845ab3a456eb1630bc38e8d1e3098b0e5a3d68c3a35008a25483324cc8938b366d39f39f9e3f7af40010a01090c050809c6c0c105820e1abcf4e3b347d71e4c5871218d489d2b469d590c0c2d188041d24418c88d3ac0286008484018404e37c7ce6489985f1c3478b5c5c7961c1cb4e8c606100860488114a546ab1e8c98b),(105,17827734,27,0x438b369b52ed489d2b1a7536c49b173c5abb79e7cba62c392951aac78ba1571810c25599720cc933228c593),(105,17829526,29,0x45a71ab4d5c3d70c3c3a7af1f5cfa61c589b52ed48959d5dbdf1af849979e7d3161cb47ad1894a8d),(105,17835670,11,0x14e9c0a78222e16a54b8860409119d1a7536c5db123c586576f7cabe12a5d3169e7c72b1e6d193),(105,17893014,15,0x10e2c65f5cfb72e5a6d65c79a973a98b2e1838ad5aaccb915a752951a4e9d3a6ba48e16c59a952e488ab368c98b),(105,18351766,23,0x458cdef5c3c33c5af1e7c74e9cb478c6c7930e2c366cd8cbefab362db1e6e7cb2e1c3c6353a94695),(105,19924630,30,0x46a73d7ef29f8468f462eb9f26d8bb6245a6c397599976648d93aedcbcf3e8c98b1ab87ae1898b0e),(105,51381910,27,0x439b166d36a45a973a5464e8d4db126c5cb1eaedcbcf3e98b0e4a546ab1e2ead0a240ab322ccbb3248c593),(105,286262934,27,0x438b369b52ed489d2b1a7536c49b173c5abb79e7cba62c392951aac78ba156b658a184b15665d00820cc933228c593),(105,2165311126,13,0x156ab79d3968f18d8f261cd8916664cb919d0e5d5665d991364e78b1cb47ad1875295),(105,135268246,21,0x1366ac8d7e9b624d48b7265f77ccc2dcb9fb8f330be3e78b1c5c3860fa73e7d69ab861e4c5871f5f593165c787567e7ab963e3d18b26d4bb5227528d),(105,135270038,15,0x11632fdcf0f0d726dcb9f2d36b352e7570c5c793161c56ad55c60f0ce6c78b375e7d3161ccc99722b462d3a94a8d),(105,135276182,30,0x11a9cf9db982e17c7063e355ca9f5fbd67e13e3d18b26d8bb6245a1c0915aaf9d0b85e1c3bd632e12b779c9dc275c197c7dc1c345d8116048c10a14a856665c89a3142d3a3461991248084c38209d7bd72f097464e79f16b87ae1898b0e),(105,135333526,23,0x10e2c6bd72f0af1e3a74e5a307b63c987161b366c6a6d89165c38635223da9d4a34a8b8b56756fd7030d902f8443f3e793161cb462d1e746c69b3570c1ed4e8e4a35b962acc933228c593),(105,135792278,23,0x458cdef5c3c31ae5e116bc79f1d3a72d1e3130e6c78b0d9b3635dc593f0996c79b9f2cb8735223c6251ad4e95),(105,137365142,22,0x4e9d59e2e15860a061a769d1a60608d36c5d81164698182440e50a0c52445c2d222e13465b1722494184040423262d68d1e329cfdeb3f08f462eb9f26d89362e7930e),(105,168822422,23,0x10e2c6bd72f0af1e3a74e5a307b63c987161b366c6a6d89165c38635223da9d4a34a8ba116aceadfe2be17e7cf262c3968f5a30ea0103689520cc8b3248c593),(105,403703446,29,0x1169cf9f5a6ae18793161c7d7d65c793161d59f9eae58f8f462c9b52ed48959d02453ab5bfb17c2fcf9e2e98b13604981130426081cb462d1e94a8d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(105,2282751638,13,0x156ab79d3968f18d8f261cd8916664cb919d0ead666488d0bd73b0c8f2f5f0bc38610083c419926644ba62c4e78b1cb47ad1875295),(105,537921430,22,0x4e9cb22da799869d36a44bab368c98b2a7168d1e329d59716de478186910356e86ec0185f1c30c48197c68fad18347b336467af4a347d73e5518b26d8bb6247930e),(105,537923222,30,0x46a716ac0a13b98d1c31bc7e1ef78f09f7071c1a323d40c3022d303148d10666c88d9ebc7d73e9469526d8bb6245a6d7bd7370979e7d2951ab862e1e98b0e),(105,537929366,11,0x53a74d2445c2d4ab62c5d8102446746a6d8bb62458f576f7cabe12a5d3169e7c72b1e6d193),(105,537937558,11,0x14e9d34911b0b52ad8b176040911af4efb63c48b37a7357486c2b98361402080c4a3493522569eb32f85a9522d8f362458bcd8b4e8d3b0804303048817b1610082164c352e45d992a31d9a9e34fab1e6d193),(105,537986710,14,0x56acca1d35d2470b52a45bae91d86f38ba585d183831d996a4528d2aac7bb3e6c59a664cb929b23c340c361a0613862c80dc2212951ab87ae1879316),(105,538445462,22,0x13a7455902d70cc36d06613040e50a1bda7e1ae7da97244541840404155a3478c8b56050633bc791c3e6e8e13ee4d8f7069c1c32a06181122c58b53c14100424280c202718b36f8fad1e64e0c4021818a4688111b3d7ef19f8458f4a36b9f2ad8bb6247930e),(105,540018326,14,0x15ab37877ae2e19e3578f167d993245e6c0914f194dc24d8116048c10b25370881ab87ae1879316),(105,542115478,23,0x436f16f5c6c33c72f1e34fd39b4d958c594b0996061008213e65d2c332e66199c5f09c766500820e8c2e3c39d9f344862b1e6da914a34a8b9742de58b384cd2344199266447a316ccd93),(105,571475606,27,0x438d3a9b62ed891e2d36b45ad028283021b5d2c38de9613f8ae661c5c5f09c767cd3030804106a44b9524b8f0caede79f2e94a8d4c5872b1e2eb50ab44a90664530e2cccbb3248c593),(105,605030038,27,0x10e7469d4db126c5cf16194d95360448128b369b2b0dae961bdc4b09f398b296132b8f30308041024d488c2ade79f4a546974c5872b1e2e856a45883324ccbb3228c593),(105,806356630,14,0x56ad0dbc59e3578f3f4e6dea3808140c00140a0c18d008606083b326995e9198500820ecd1f18946ab1e6da912a2d9932e4a6c0914eacb666d18b2e4d8126044c104a566081ab87ae1879316),(105,2685404822,14,0x56acde9c39b7ae961bd74b0deb9986f717c271d9934c0c2010406251aac78b36d4895664cb929b0e5d6665d992364e78b1ab87ae1879316),(105,150996886,13,0x156ad5511030b326d8b176040a119d51a59029848144c5a61c1cb462d1e75295),(105,151004822,14,0x15ab40aca242e16a559932e21810284a043ad5aaf8a0b85e1c3ad4a976044a5a6468913af7ae5e12e8c9cf3e2c854b1423094404261c10b87ae1879316),(105,151062166,20,0x116334b14030c0a118442c187074e9cb478c4c39b1e2c366cdbb1970e6858e3932d48b52e3c6251ad4e95),(105,153093782,22,0x4e9d4182e1acf170d2746a83144c170e888b84e196c5c8b6284919316808085a3478ca14f7d32c24c83624d8bb6287930e),(105,184551062,13,0x156ac6aac5993604088e6c58b949d5ab566962876138c08122e52a34aceaea617e7cbb02440a55fec5f0977a7de1438793161cb47ad1875295),(105,419432086,21,0x1366ac8d428687998747ccc27db1e6a5d993244683624d48944040b085c3860fa75a8542059a9426d4bb5227528d),(105,553650070,14,0x56ad594480c2d4ab3265d810284a6d4b14370944a5661c1ab862e1e79316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(105,553651862,14,0x56ad594483c2d4ab3265d810284a6d7bd7370974a5679f1ab87ae1879316),(105,553658006,11,0x53a74d2445c2d4ab62c5d810244634ea6d8bb62478b576f7cabe12a5d3169e7c72b1e6d193),(105,553666198,23,0x1161b7be65f0969e7e9b7a6d891622acdaf3e3c5d0ab6f2686c269c99666db1628804106649991462c98da1334706c350b1c59a50661383100820d4a352294695),(105,553715350,22,0x4e9d168300c36c07e1a74da912eacda3262c4155a3478cab4f7d32c24cab62ed8a36247930e),(105,554174102,14,0x56accab2ea2585a952e6981024526d4b1c3709cf14370d76e5df1f38512951ab87ae1879316),(105,555746966,30,0x11a6c397599976648d93be53708b1ab87ae183a84cd283308ca87100820d8a362498716),(105,557844118,23,0x4586def5c6c33c72f1e7c5d1b748d332480410726599b664518b263684cd283308ca87100820d48b52894695),(105,587204246,14,0x15ab565d44b0b52acc9976040a129b52c70dc273c50dc35ec5cdc25df1f38512951ab87ae1879316),(105,620758678,14,0x15ab45acc9810664c90d6a54b949b52c70dc273c50dc35ec5cdc25df1f38512951ab87ae1879316),(105,822085270,14,0x15ab34acd4b9560409149b02ad660488d8a1b84a252a426081ab87ae1879316),(105,2701133462,14,0x56ad59bb52acc9976040a129b0e5d6665d992364e78b1ab87ae1879316),(105,1610614678,20,0x458cd2c814c24261c69e40a6120b47ac3830755a7425f288186deef8184fe4d0184d195a307b3366118b26d89302045b174c38b0da71ab5096c24061b7bbe0613e6b1640c26570c1eccd98604090ea0d8934205918b26d4bb52294695),(105,1610622614,8,0x50a10e82488b85b166a54a0b664c9119d197c3dcf170d72adcb933f4e9b62e4959b464c5961f53cb14c25131698707281861010),(105,1610679958,20,0x458cd2c500c33042c1870755a72edef93f84f8f666e91a462c9916c5db124c38b0da75adef8bf84fb3364b7cb1c2d8916a26518b26d4bb52294695),(105,1612711574,20,0x4680d2c505c3306ac1870448a75acb33744c9726c088c6061812402080ea73d7ef29f8468fae7d18b26d89362e98716),(105,1644168854,13,0x102ac8a7565b3365d18b26c092d1e318182922b55874ec68e2384e64d2384d1b16cc9974c38b3024b478c606181422428d0aaccb92462c9b1a15a84eb7bbe8e13f9348e134ccd8f5030c261c5999728cc923164c8a02021295),(105,1879049878,23,0x10e2c66f3cfaf1e3a9d39d43444cc3a2e661767dd9a32c0c201041b14184558f36d89261c586d3a71a6d0d12330e8b9985d9f358b266132c0c201041a941839b1624ac79b6a4528d2a2e5d08b22ab0286168c1b59a946e58aa0104199266447b3368c593),(105,151126934,14,0x56ad5b0480c2cc9976040a129736ca8bc2345ae1eb862e1479316),(105,151134870,14,0x15ab56c14170b52a5d810284a44ba8b2308b5c3e61c10b862e1479316),(105,151143062,21,0x1366ddbb5ab3f3c5f9d26c25ab3c3cd4bb42c50f9c726478cad66e4cc9984650999430906c48f3d3ef4e192cd4bb5287528d),(105,184681110,14,0x56ad597512c2cc9b52a5d810284a44d97516461163570f10b862e1479316),(105,218235542,14,0x56accab332e4d810284a44b5c3e50b10b862e1479316),(105,419562134,14,0x56acd2b352e55810245244d5c3e60d10b852e1879316),(105,1090651030,11,0x53a7199550258484a34cba812c24151a1439b162e4a752eaa4b0924c5a51a1cac7ab146d193),(105,1090652822,29,0x116b53a7667af1ef4f99364a7af1f5cf934c38b352ed4a159d5dbdf1af849979e7d3161cb47ad1894a8d),(105,1090667158,15,0x438abf73c6c35cb372e7cad5ab76c706c271c99666db1628cc9175a752955a30693a74d92e90d8642460d8462f1a7d0082153436134d8b1724acda326ac50b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(105,1124205206,27,0x10eb45ab5672d18b479d28367afae7c7a51a5530e2cccbb3244e7459b36b3528d4b9d1856bb79e7cba52a353161cac7ab148c98b),(105,1157759638,29,0x116b43a73958a563cd8b9ebeb9f1e8c5934c38b352ed4a159d0e5d66649997364ebb79e7cba3262d3161cb47ad1894a8d),(105,3238134422,27,0x10eb45ab5672d18b479d289870dae54b332ecc9139d166cdacd4a352e746262c5678d1cac7ab148c98b),(105,151258006,13,0x55ab570500c2d8b176040a119d51a59029848144c5a61c1cb462d1e75295),(105,151265942,8,0x11a74e5030550ab7274a79987794cc27c7a81432fe929f847be3e71a9d2ad8b916c50f16ad59a4c5830e352a5ca54b1423094987170c5c28f262c39010),(105,151274134,13,0x156ac0ab9e08e1664cb886040a119101543ab554286c361436138d8b172965899224cd576f7ccbe12c5d1939e7c5901551a5932984b14404261c10b47ad1875295),(105,184812182,21,0x1366c65902a106850e4ea177744cc35c99f5fa227e1464c5be3e71a972280836287940a105970e1e328536a5e89320d4a35227528d),(105,419693206,13,0x156ab4aad8b9660408949d22056ab62ea61bec5309f2ec08945c79316202a6081cb47ad1875295),(105,553911190,14,0x15ab4569640a612130e34f2053090587060d6a54b949b2eca8dc22c6ae1eb862e1479316),(105,553912982,22,0x13a74e3cc2b0ad1aa040c1e2aacf99e6e66118f8e1f5f32d3ccc231f1c3e3d28d2ad8bb6287930e),(105,553919126,22,0x13a72c9c798561562c79c502060aab4e9c39cac7ab142cd919ebc7a3175cf932ad8bb6287930e),(105,553927318,15,0x1161afdcf1b0d72cdcb9f274e9b52e4559b464d58a1656440550ead5b6d143616c59f9e3ee4cb3365ca55665d814626599b224cd10562c5546964ca612c5261c40404252ab460d),(105,553976470,14,0x15ab348b638a61583069c6a54a17912ea808c22d70f10b862e1479316),(105,554435222,14,0x56acde2deb878678b5e3c69f6a54b94912ea8c8c22d70f10b862e1479316),(105,556008086,23,0x10e337bd7170cf1abc79f1d3a72b1e29b1e4c38b0bb72e34b5c2870f6e58fb932cc8b3368c593),(105,558105238,23,0x438adef5c6c33c72f1e7c6d099a206611950e201041a946a4528d2a2edcbb746ac596d143615c39f9e1e34a201041b953e28d3932ccdb3228c593),(105,587465366,30,0x11aac3a73958a563cd8b9ebeb9f1e8c5934a34ab62ed8a16912e6d46918468b5c3d01010b862e1498b0e),(105,621019798,30,0x11aac3a74e72b14ac79b222e7afae7c7a3164d28d2ad8bb6285a6cbbea3708b5c292951ab87ae1898b0e),(105,822346390,30,0x11a44d5c3e60d10b852e183aac0a10e9ce563d58a362e7efa1f847d73e4c8a51a22a102ad8bb62898716),(105,2701394582,14,0x15ab378b2e5ae143d99b462c6b3224da95285e5cd5c3278d16b852e1e79316),(105,1610875798,11,0x53a715bdefaf8578f3f3a75bb6ba20616995f0b03040d197d1030df03f8481f182a72d18ac52f3e3d30e6c50b0d6a54b919d362d7bea7f09fa1540be1bea8309f20d4a35225ca8caf7d4be12f3cf8d4c5a51a1cac7ab146d193),(105,1610883734,19,0x12e5af8dbbe7e16e5cb1f5c3850fab5a340a164aa61987140c5028c08b08043438c0c5132407149ebc7a61d5cf962accbb3226d18b),(105,1610891926,15,0x4586bf73c6c35cb372e7c9d3a6d4b91566d1931656048aac0a3022608546964ca612c5261c404042d1894a8d),(105,1644429974,24,0x40ab0e9d3913b160cc3d698e1398d46617070d262c3958f18ac51b2e2e8934a34ab028c08909d166c397431614c3d63661398d4a617070d332e51991364edaf3eacdca348c98b1e56a349870a252a353161ca06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(105,1879310998,24,0x102ad68d226ae1e2a5d3e74330e989984c9b464c5ae1eb850c1c5d28da858ab022c0a109d362d0acd4b91a72f9b14c38d8a61326d18b26d4bb52250aa62c3e60d1ca05281880808),(105,687866774,14,0x15ab56512030b52acc9976040a129736a34bc2345ae1eb862e1479316),(105,687882902,18,0x1021b2aa64b096946997532584b2a34285d1a15a7eef8d84ff278d8479e6c58a251accb957265991462c988ab339d1cc271673a1984e0c4a34ab028e4cb02280410),(105,687932054,14,0x56ad597512c2d4ab3265ca12912e02c8c22d70f10b862e1479316),(105,692060822,18,0x1021b2a921b0ca1ca851a1742acf5fbcc7e11c3eb9f4a34ab32e51991462c988ab316693198470ca87128d2ac0a302280410),(105,721420950,14,0x15ab565d44b0b52acc9976040a12912ea2c8c22d70f10b862e1479316),(105,754975382,14,0x56accab332e4d810284a44b5c3e50b10b862e1479316),(105,1224737686,13,0x55ab554440c2d8b33265d8102846754f2c530944c5a61c1cb462d1e75295),(105,1224745622,12,0x4680b34305c350ab4287084e86bf73c5c35cab72e7c9d2746a85594f330caf9984fe92b984e353a55b1722d8a12464c58f5029010105a5d7bd72f0979e7d19316b87ae1498b0e),(105,1224753814,12,0x1022acd0c1b0d42cd0a1c2b56ab0284569d4a54690872e2afdcf1b0d72cdcb9f2ab468f274baa92c24a51a464c5a81480808),(105,1224802966,20,0x11a2b4b14030cc10b061c1b366ae1e31a9d4a35a972a3a9caeb22b08aa46918b26d8bb62498716),(105,1226834582,20,0x102334b14170cc1ab061c1d429cf5fbca7e11a3eb9f462c9b62e4530e6c48b08a75a34a746a6e329b879c65c2746ae1eb860a1c5f2c53c2d8b96a26518b26c08a010c0910),(105,1228931734,20,0x408ad2c506c33072c18706d1a176b9f665c9137265a9d4a35a912a229caeb22b08aa46918b26c08b02480410),(105,1258291862,13,0x55aac6ab32e4d8102846748810ead5f31530e362f85e9f385d81229598146048893affdebe12f3cf8b202aa7962984a4c38213161cb47ad1875295),(105,1291846294,13,0x156ad55d4470b62ccc9976040a119d52a55acc09112071a55914fcc94c24d81214804176044840abfd8be17a7cbb0224260838513161cb47ad1875295),(105,1493172886,21,0x4d9ab232f7cf330b72e7e850d0f330e8f9984fb52e488d06c49a91288c98b2c80828142170e1e328566a5ea1620d48b5287528d),(105,1761608086,11,0x1366ac8b1b470cc2d0a162a7158a5c3878ca3cd28e12294ac93236752eaa4b0924c5a51a1cac7ab1425193),(105,1795162262,8,0x12e74b871693a355b1489c35344e134cc894665c9262c549ad1a3c728182674e8b1a93a35429491c34b48e13445b176c509162aa04ad1a3c6526528d124c58723262e6cb871a850a512b0d2d2384d116c5ca5a64689164a549ae1c3e48b1aa04a81829010),(105,169622,31,0x11ab56aca247616a5581028cc9922f62c201042ddb462c9d2e994b092acc0a302440cd67e5ee143b59f97b449f9d3661f1c7c68f0ea74e1d5bcfb8ae17a74e156c51d9a1648dd5ab16f3ed2785d9b34f4e0d6c48a1dae549d3aad8a3f3adca9b6c49b932f4eab6295ca936c49b173c98716),(105,16815766,17,0x438b4e9a4897858106c58917ab55444dc2c08362c50bd97264e9b1b4e9d6b8f0e363c59a9460409251ad4e9b6a5ca8bad56d3a34d8f30205283528c48154c38b332ecc92316ccd93),(105,398998,23,0x1163436f3cfaf1e2e5df5c7969d5e7c7b3368c5931d3aab628b4e8f6c7930e2c366c6acb8f0e5f7d59b16d8f261cdcf966a507b53a94695)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(105,8525462,30,0x11a843a7167cd7e74f95abff2861b262c3d38e4c3b3465f9f3a94a8d563cd8b8b567cb7e6cfad1e746cfcae3f08f4a34ad2348c593402083628d8916872eb459ad4e95a541d183562c50104414050410146332f0ebe3e72c3b32f8e1a60610082094a8d28cc91b27166d6a941e183962c44045014111004146332e8dbe3e6ac3d32f8d1c60610082049a943a56956a74ac3b328043030f8e1a3650832bd22f0ba366aad4b0f4ca010c0c3e3470eb0284094f3e94a8d464c5ae1e98b0e),(105,16914070,14,0x56ad02b60911859932e21810284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,134354582,22,0x4ebd79d506c519102501c087040c1a39562ad1a769c3ddf570dea165e9930c881a7a70e8b6c509572694695aad8a3f3adca973e3e855a7a649e12655b1720d8a36247930e),(105,1073878678,13,0x55ab19738dc379c6e13ededdb6995f09a32cc92316ccd935e7c78e6c58b94af7ebcf4c38b23166c9b7a70e87eba187fa17c2610084c38836282cdb6245a5a316ccd932f62c2010425f3797845d93661e9c7a64fad1e75295),(105,25171606,29,0x45970ead08d39b1e2d5ae3c38793161c8041028cc8b3244cdd1a7469d5605093b3e64d90634eff889785e9c3cf4f92726ccd3b2e4c9b6048811464c5ad1e36853874e34e6c78b56b4e8d1e4c58712563c59b97ce3461378db4611f44ca3164d00820d4a352294695),(105,142612118,8,0x50a10e86689185a95282d99324461d0a11a8b47070ccdbb5b2a6133d569617069c1938b8f0f6a7528d2a39b16284a845a4d1c1c353ab511c379c1a33cd68e17064e2d3a3db1e4c38b0d6a54a3324449d1a1468326c58a15706891963439cd1c249a942b4bacd2c249c1a32451931661010),(105,151000726,17,0x116ad55d4470b326d8b176040a599d793161d52ab62e5ae143cf4e3d3eb47993a366d6a171e1c6c79993254d812624c8261c59a976a507a51ad4e95),(105,671094422,17,0x40a1412448c2d4ab62c519932566f5e4c38b50b852d123ce0e383464c08ad4ed3a34d8f352a5eab32ec4a934c38b3028c092010c0c10),(105,17172118,23,0x458d0dbcf3ebc78b976dc995a7579f1eccda3164c74e9cb478c6c7930e2c366cd8cbefab362db1e6e7cb2e1c3c6353a94695),(105,537265814,14,0x56ad15a6b6298560c3922c6ad2984d2c3831818402080d6a54b949b02454eac370b834718143042a58a1b84a4c38212951ab87ae1879316),(105,17958550,30,0x11a9c5ab3968c5a3ce8d9ebeb9f1e94695462c9b62ed89169b0e5d66649997364ebb79e7cba3262d2951ab87ae1898b0e),(105,135399062,14,0x15ab43cd72f0e779784fcdff35f09d5c3178d5e7c78b664cb929b56ed8b9b84e2e68786e7579b84c3e34cc9139e2df1c3e5ebffaaf84bd7ad61e99b461f1a244df973f5f5b17c25de9f38752951ab87ae1879316),(105,1074923158,31,0x53874e36d7978578f1cd8b12165e5c5ad1a6db81bb4461e77c30987a704322069e993ab860e255cb372e56ac66e58ba52ab462f1cb4e8d1e8c5938762c2020226f5cdf846d93a61d9a766558f175aac59cb46261cb478d3b5ca96664918b665c99b),(105,151127702,13,0x55bb56ec6e6c730ac18f8f0e3ed8b173851c99b33af54f19530943c98b3d3e3968f7a7168c3275295),(105,553780886,11,0x53a71adf37978578f3ee4c8e6c58b92b33af262c3a9536c5cb5a2479d9a767ccab1e6d193),(105,1090651798,29,0x45ad0e9cfb2ecc9f563cd8b9ebeb9f1e8c5934c38b352ed4a159d0e5d66649997364ebdeb9d84ba3262d3161cb47ad1894a8d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(105,1610745494,31,0x14e1d38d7be5e15e3c7362c48597975a345ad0377c8c3be0fe13021810285570c5e34712abbbe9e16c48a572a987168d15b955e3473324dcb171e8c5938762c201042c987665d9a563c5d6ab16873be58485930ecca61c35d9a295ca96664918b665c99b),(105,26216086,19,0x4b8b357c67cf330bee1f84e5c79985f1c3c58fae1c32de2c9f84cdb74d1e3618014061012081802138c43d38b860e64599102469f9e7a64fb52274ad58d3addb6993f09a6240cdb80180a1012041402138c43e38c48197c68f9e2d7d71e5e7c73324b46114a5569d1a3e8558b3ab7fca187fc50c265f9f3c98b0e5a3d68c1a771550c3ce28613a946d1325500820cc933226d18b),(105,152045206,29,0x45a71ab4d5c3170f3c3a7ef59f847a61c5918b26d4bb522567408756b7eba185f9f3ccc917b2c4c91275ef5cbc25d1931642c388c3e584613d30e2020213161cb47ad1894a8d),(105,554698390,19,0x4b8d397daf9f85b973eb468cb79347e135562db81bb246110c48195a30691ae55f1a3ed8bb62478b56acccb924c5971e1c3e856ab8aa8612a5999720cc933226d18b),(105,672138902,31,0x469d3a2ef6bf85b972ab468c1f4e2d5a1e75be13161008606083e38f8d2316446d72a4db126c5cf16ad5a1def978578f16cc9922f361def9b86948eaf370984020833245df1a7c71295273c58d5c3170f3c98b0e),(105,1611662998,31,0x10e9d3a6ba48e16c5981024d4a912f62c2010429da25648987669d99563cd8b9716b6efab85991255cb15ab1b77d6c2cc9162294aad18bc70d8b19b965e386b322dca971f56b33255cb156645997368c593),(105,687867542,14,0x15ab565d44b0b52acc9976040a129b52c70dc273c50dc35ec5cdc25df1f38512951ab87ae1879316),(105,1627391638,17,0x43a74d7491c2d8b352a5d8102566953ffa5f097625485a24ecd3b3eac799362e5dbad562c0ddf230885a3130e1ac0814ae54b332e7dd1a66487a316ccd93),(105,687997590,25,0x39),(105,1224868502,13,0x55ab1aef36398560c38e4c8e6c58b949d66a78ca984a3d38653161cb47ad1875295),(105,688128662,14,0x15ab4569638a615830e5194e8d72a1b86c70dc27170f5c30523168041372658112035a952e5244ba8b2308b5c3d01010b862e1479316),(105,1627652758,31,0x12e1cb8d56aef83f858102846b956e5cb2e1c2898fa74e2ce9d7d0fe1502060a9e3978f1ad4a912e8c98b8756b46eb9df0bb349468e7664a572c55991665c9ce9b17ae6fc2ecca62c55d9a193c68e5629193563c59b),(105,1761608342,31,0x13a34e8bbdafe16e5caad1a3cb0c7f2ef7cbc22cbc38b2377c8c2dcba0202170c2a4d78b5e347a62c3a33f87bd6fe126ac58f8716753bdf470df43f8500820d8a116c4860d563c5b72adc9972cfe6def9b846974c5970c5c3c70a),(278,31913,6,0x52a505828302589126413164851112),(278,81065,6,0x56a552451b35a8d98000c00000000000c6bc7a61c74a97767cd93526509112e0c1c34793164851112),(278,539817,9,0x51a3118222419a142a414994245418),(278,4209833,9,0x51a309824281991226414995061091),(278,33569961,6,0x14ab5290c109112e0c1a3c413164851112),(278,67124393,6,0x52a505828302589126413164449214),(278,2147499177,6,0x52a505828302589126413164851112),(278,597161,6,0x56ad52954913d48d12e0c3e3e70d152f3879e4c59214444930e),(278,2170025,9,0x146c59b33ed74ec29830e9a3d48d3aecf9b344d0915061499),(278,4267177,9,0x59a36224f7a7d30e0cd0a1c2b3479d5265418424548d),(278,268508329,6,0x14aa56ad3ee78dc2a448d9c3d30e3cdcf972a4d2144449316),(278,2147556521,6,0x52ad520d2b352cd60000e00000000000c6bc7a61ca469e3a70d9a526541812c48952e4d3164851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(278,2628777,9,0x51b109824281991234410915265418),(278,4725929,9,0x146cd188c11120cd0a153a414994245418),(278,268967081,6,0x52a90582830258912a413164851112),(278,2148015273,6,0x52a90582830258912a413164449214),(278,6298793,9,0x51a309824281991226414994245418),(278,35658921,6,0x14ab5290c109112e0c1a3c413164851112),(278,69213353,6,0x52a505828302589126413164851112),(278,270539945,6,0x52a505828302589126412144c59112),(278,2149588137,6,0x52a505828302589126413164851112),(278,37756073,6,0x106449a5518952749c1a624c80d30468305060821222530e4851112),(278,272637097,9,0x51a309824281991226414995061091),(278,2151685289,9,0x51a309824281991226414995061091),(278,2415926441,6,0x52a505828302589126413164851112),(278,611497,11,0x1260c892aeeb838c4aaf3ee4e8f726cc982235489),(278,4281513,9,0x51b3627bb3e6a58f364d499523548b5061091),(278,33641641,6,0x14aa56ad4aa419ebc7a91aa45896244e1a3cdcf972a4d2144449316),(278,2147570857,6,0x52ad520d2b352cd60000a80000000000c6bc7a91aa459e3a70d9a526541812c48952e4d3164851112),(278,2643113,6,0x52a5218212225c1834413164851112),(278,4740265,9,0x146cd188c11120cd0a153a414994245418),(278,34100393,6,0x52a90582830258912a413164449214),(278,67654825,6,0x52a90582830258912a411124c59214),(278,268981417,6,0x52a90582830258912a413164851112),(278,2148029609,6,0x52a90582830258912a413164449214),(278,37770409,6,0x106449934aa312a4e93834c49901a2cc11a0c141820848894851112),(278,2151699625,9,0x51a309824281991226414995061091),(278,2181059753,6,0x52a505828302589126413164851112),(278,2692265,6,0x15ab52a8ddf1f3868f261c5d3164851112),(278,4789417,11,0x1260c892aefae69784baf3ee4e8f726cc982235489),(278,34149545,6,0x56a55244f522e70f7c7d30e12e0c1c34791124851316),(278,67703977,9,0x166cdb5b784ecb1ea469b522d4995061091),(278,269030569,11,0x4983224ab8d71a5e10cbc72f3ee4e8f726cc982235489),(278,2148078761,9,0x166cdb5b784ecb1e6d4995061091523548b),(278,37819561,31,0x1264c19179a5e15e3cc111a2e34288badacec23ec3e38f8d1e284874fb6b3f08f48511124c3832830848a91aa4589),(278,71373993,9,0x59a36224f522e68f7a7d48d0cd0a1c2a754184245499),(278,2151748777,9,0x166ccfb6b3b0a60c38ecb1e6d4995061091523548b),(278,100734121,22,0x11215191264c65cbc78e1a2db1e308449168559132451306),(278,2181108905,6,0x52a9067af1ea46a916a0c096244a934c5930e4851112),(278,335615145,6,0x14aa56acf930e3cdcf972a4d2144449316),(278,2214663337,9,0x166cdb5b784ecb1e6d4994245418523548b),(278,6821033,9,0x51b109824281991234410915265418),(278,36181161,6,0x14ab5290c109112e0c1a3c413164851112),(278,69735593,6,0x52a9218212225c1838411124c59214),(278,2150110377,6,0x566e5d3164851112),(278,38278313,6,0x1220c993529547070d15a8e0e312a4068b22628304244828302530e4449214),(278,71832745,9,0x146cd188c11120cd0a153a414995061091),(278,273159337,9,0x51a3118222419a142a414995061091),(278,2152207529,9,0x51a3118222419a142a414994245418),(278,101192873,6,0x52a90582830258912a411124c59214),(278,302519465,6,0x52a90582830258912a413164851112),(278,2181567657,6,0x52a90582830258912a413164449214),(278,336073897,6,0x52a90582830258912a411124c59214),(278,2215122089,11,0x106449b6e4d993045489),(278,2416448681,6,0x15ab5cf2f84f174c5930e4851112),(278,104862889,6,0x106449934aa312a4ea3838c4ab1264068b30468305060821222530e4449214),(278,2185237673,9,0x50a36191a26498424818a5b766d91a644c910523548b5061091),(278,339743913,9,0x51a309824281991226414185265091),(278,2218792105,9,0x51a309824281991226414995061091),(278,369104041,6,0x52a505828302589126413164851112),(278,2248152233,6,0x52a505828302589126413164449214),(278,2483033257,6,0x159f1e4c5930e4851112),(278,6886441,11,0x1064c892aefae69784baf3e3dc9d726cc981a45489),(278,36246569,6,0x15ab5d3af853072f387a61c792144449316),(278,69801001,6,0x56ad74ebe13c987174c1d3164851112),(278,2150175785,6,0x159ba60e5d3164851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(278,38343721,9,0x4f9f197587c71f1a3c393060e7eee36d784ac68cbc707b6b9f0a60e18fcb3734e8f4245418523548b),(278,273224745,9,0x51b1667cfaedcb873f2c79b3455499523548b5061091),(278,2152272937,9,0x166cdb5b784ecb1e6d4995061091523548b),(278,2416514089,6,0x56ad3bcbe13c5d3164c393074851112),(278,2185303081,23,0x468512349926963e15e3c68ba362e0000002a225a204a63390a290200000302c63dd1b3c69a9d6870ad8b4000000a8a13881298cb488a40800000c0b18f7874f1c666d91a6e549a830848a91aa45890e5090e9f26734bc235489169872428889471e98386),(278,40375337,6,0x4191264d2a8e0e1abcf1a5e19c3cf3838e0d101a2cc11a0c141820848894c393074851112),(278,73929769,9,0x51b1118222419a1438410915265418),(278,2154304553,9,0x51b109824281991234410915265418),(278,2183664681,7,0x10a246aed8b962849306),(278,338170921,6,0x56ad3bcbe13c5d3164c393074851112),(278,2217219113,7,0x112342aed8b922c51306),(278,306713641,6,0x4191264cfaf7a768bc33aa6e1c080408000000000c674db1206a71e2b1cb8f56b5134bc200000001500050018de34bc279734bc25c83d2a75d9a36bc79f1a2cc11a0c082830848894c393074851112),(278,2185761833,6,0x4883264d4a8e081ca551c1c34c48151a2c898a0c082122a0c094c393074449214),(278,2420642857,9,0x51a3118222419a142a414995061091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43)
end Cert26
namespace Q6TwoAxis.Pair26
def ids22 : List Nat := [10729, 68073, 526825, 2099689, 33556969, 268437993, 2147486185, 33620457, 2147549673, 2621929, 34079209, 268960233, 2148008425, 100663785, 2181038569, 26857, 534761, 4204777, 33564905, 67119337, 2147494121, 34081001, 268962025, 2148010217, 35653865, 69208297, 2149583081, 100665577, 301992169, 2181040361, 2415921385, 369098985, 2248147177, 26985, 76137, 534889, 4204905, 33565033, 67119465, 2147494249, 592233, 2165097, 33622377, 268503401, 2147551593, 2623849, 34081129, 268962153, 2148010345, 6293865, 35653993, 69208425, 270535017, 2149583209, 100665705, 301992297, 2181040489, 2415921513, 100729193, 2181103977, 6816105, 36176233, 69730665, 2150105449, 101187945, 302514537, 2181562729, 2416443753, 369099113, 2248147305, 551017, 33581161, 2147510377, 2631785, 4728937, 34089065, 67643497, 268970089, 2148018281, 37759081, 71313513, 2151688297, 100673641, 2181048425, 335554665, 2214602857, 101189737, 302516329, 2181564521, 2416445545, 102762601, 2183137385, 337643625, 2216691817, 369100905, 2248149097, 2449475689, 2516582505]
def ts22 : List Nat := [1530804487568174846533248043246226578850134311142214144, 1526455054547535516735689985164735679171571149110297120, 1529451041471011278576686140956149044131415009773801504, 1530900852477891055175872160316646010690936063784440064, 1526406872092677412414377926629525963251170272789184832, 1529306494106436965612749965350519896370212380810463296, 1529451041470651589138000817434821166173696549439606816, 1529306494106077276174064641829192018412493920476268608, 1526406872092317722975692603108198085293451812454990144, 1530804487567815157094562719724898700892415850808019456, 1526455054547175827297004661643407801213852688776102432, 1530900852477531365737186836795318132733217603450245376]
def refs22 : List Nat := [0, 1, 2, 2, 3, 2, 3, 2, 2, 2, 4, 5, 0, 5, 5, 0, 5, 5, 5, 4, 1, 4, 4, 4, 1, 4, 4, 6, 7, 8, 9, 10, 8, 8, 0, 1, 3, 2, 2, 2, 4, 0, 5, 5, 5, 4, 1, 4, 4, 2, 5, 0, 4, 1, 4, 4, 9, 3, 0, 0, 0, 3, 0, 0, 10, 2, 1, 1, 2, 1, 1, 1, 6, 9, 10, 11, 6, 6, 6, 11, 6, 11, 6, 6, 6, 8, 9, 3, 9, 9, 2, 10, 10, 10, 2, 3, 3, 2, 2, 2, 8, 4, 5, 4, 5, 4, 4, 4, 11, 7, 8, 9, 7, 7, 7, 9, 10, 0, 11, 0, 0, 7, 9, 7, 7, 7, 5, 8, 8, 8, 0, 5, 0, 5, 5, 5, 6, 7, 8, 8, 10, 8, 8, 9, 10, 6, 1, 1, 1, 8, 7, 4, 4, 4, 8, 10, 8, 8, 1, 4, 4, 4, 1, 4, 9, 10, 11, 6, 6, 6, 8, 9, 7, 7, 7, 8, 10, 8, 8, 6, 7, 9, 8, 10, 8, 8, 9, 11, 9, 9, 6, 10, 10, 10, 6, 11, 11, 6, 6, 6, 7, 8, 8, 8, 9, 7, 9, 7, 7, 7, 10, 8, 8, 8, 10, 8, 8, 6, 7, 8, 4, 0, 3, 0, 0, 0, 3, 0, 0, 1, 2, 1, 1, 2, 1, 1, 1, 6, 9, 10, 3, 2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 2, 3, 3, 2, 2, 2, 4, 4, 5, 4, 5, 4, 4, 4, 0, 7, 8, 0, 5, 5, 5, 0, 5, 0, 0, 0, 0, 5, 0, 5, 5, 5, 5, 5, 5, 5, 0, 5, 0, 5, 5, 5, 1, 4, 8, 4, 1, 4, 4, 4, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 1, 4, 4, 1, 4, 4, 4, 1, 4, 9, 10, 11, 6, 6, 6, 8, 9, 7, 7, 7, 8, 10, 8, 8, 6, 7, 9, 8, 10, 8, 4, 0, 3, 0, 0, 2, 1, 1, 1, 2, 3, 3, 2, 2, 2, 5, 4, 4, 4, 0, 5, 0, 5, 5, 5, 1, 4, 4, 4, 1, 4, 4, 2, 5, 4, 8, 2, 5, 4, 0, 1, 4, 4, 11, 9, 8, 9, 11, 9, 9, 9, 6, 3, 3, 3, 3, 7, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 3, 0, 6, 7, 10, 6, 10, 10, 10, 2, 10, 2, 2, 2, 2, 8, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 11, 6, 11, 6, 6, 6, 8, 9, 9, 9, 9, 10, 10, 10, 10, 6, 11, 11, 6, 6, 6, 6, 11, 11, 11, 11, 6, 6, 6, 6, 6, 11, 11, 6, 6, 6, 7, 8, 8, 8, 3, 9, 9, 9, 3, 9, 2, 10, 2, 10, 10, 10, 2, 2, 3, 2, 6, 7, 8, 7, 8, 8, 8, 5, 4, 5, 4, 4, 4, 8, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 9, 10, 11, 11, 11, 11, 7, 9, 7, 7, 7, 8, 8, 8, 8, 9, 7, 9, 7, 7, 7, 7, 9, 9, 9, 9, 6, 10, 10, 10, 11, 0, 0, 0, 11, 0, 7, 7, 7, 7, 9, 7, 9, 7, 7, 7, 8, 5, 5, 8, 8, 8, 5, 0, 5, 5, 9, 10, 6, 6, 6, 6, 8, 7, 7, 7, 7, 8, 10, 8, 8, 10, 8, 8, 8, 10, 8, 8, 9, 11, 9, 9, 10, 10, 10, 10, 6, 1, 6, 1, 1, 1, 8, 8, 8, 8, 4, 7, 7, 4, 4, 4, 10, 8, 8, 8, 10, 8, 4, 1, 4, 4, 8, 9, 11, 9, 9, 6, 10, 10, 10, 6, 11, 11, 6, 6, 6, 7, 8, 8, 8, 9, 7, 9, 7, 7, 7, 10, 8, 8, 8, 10, 8, 8, 6, 7, 8, 9, 10, 8, 8, 11, 9, 9, 9, 11, 9, 6, 10, 6, 10, 10, 10, 6, 6, 11, 6, 8, 7, 7, 8, 8, 8, 7, 9, 7, 7, 8, 10, 8, 8, 8]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work22 : certified 22 3 ids22 ts22 refs22 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids8201 : List Nat := [4854, 6774, 529014, 5094, 70374, 7014, 529254, 72294, 594534, 536871670, 536873590, 537395830, 536873830, 537396070, 537461350, 37110, 39030, 561270, 39270, 561510, 626790, 536875254, 536877174, 537399414, 536875494, 536940774, 536877414, 537399654, 536942694, 537464934, 37558, 39478, 561718, 627238, 135862, 137782, 660022, 201382, 725542, 266934, 268854, 791094, 332454, 856614, 1053366, 1055286, 1577526, 1053606, 1118886, 1055526, 1577766, 1120806, 1643046, 8393398, 8395318, 8917558, 8393638, 8458918, 8395558, 8917798, 8460838, 8983078, 536875702, 536877622, 537399862, 536941222, 537465382, 1073746614, 1073748534, 1074270774, 1073812134, 1074336294, 537002678, 537004598, 537526838, 537592358, 537133750, 537135670, 537657910, 537723430, 537920182, 537922102, 538444342, 537920422, 537985702, 537922342, 538444582, 537987622, 538509862, 1610613430, 1610615350, 1611137590, 1611203110, 38070, 39990, 562230, 40230, 562470, 627750, 536876214, 536878134, 537400374, 536876454, 536941734, 536878374, 537400614, 536943654, 537465894, 168118, 170038, 692278, 170278, 692518, 757798, 299190, 301110, 823350, 301350, 823590, 888870, 1085622, 1087542, 1609782, 1085862, 1151142, 1087782, 1610022, 1153062, 1675302, 16814262, 16816182, 17338422, 16814502, 16879782, 16816422, 17338662, 16881702, 17403942, 536907958, 536909878, 537432118, 536910118, 537432358, 537497638, 1073778870, 1073780790, 1074303030, 1073781030, 1074303270, 1074368550, 537006262, 537008182, 537530422, 537006502, 537071782, 537008422, 537530662, 537073702, 537595942, 537137334, 537139254, 537661494, 537137574, 537202854, 537139494, 537661734, 537204774, 537727014, 537923766, 537925686, 538447926, 537924006, 537989286, 537925926, 538448166, 537991206, 538513446, 545263798, 545265718, 545787958, 545264038, 545329318, 545265958, 545788198, 545331238, 545853478, 553652406, 553654326, 554176566, 553652646, 553717926, 553654566, 554176806, 553719846, 554242086, 671092918, 671094838, 671617078, 671093158, 671158438, 671095078, 671617318, 671160358, 671682598, 1610617014, 1610618934, 1611141174, 1610617254, 1610682534, 1610619174, 1611141414, 1610684454, 1611206694, 536907990, 536909910, 537432150, 536910150, 537432390, 537497670, 537038998, 537040918, 537563158, 537628678, 537170070, 537171990, 537694230, 537759750, 537956502, 537958422, 538480662, 537956742, 538022022, 537958662, 538480902, 538023942, 538546182, 1610649750, 1610651670, 1611173910, 1611239430]
def ts8201 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1387233643014898192800282554312399730683396617917747235, 1530900663897394314649119918822676262572675626300905728, 1387233454434401452273530312818429982565136180434212899]
def refs8201 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 0, 0, 1, 1, 1, 0, 1, 1, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 2, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 0, 1, 1, 3, 2, 3, 3]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work8201 : certified 8201 3 ids8201 ts8201 refs8201 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids268435465 : List Nat := [17830070, 17831990, 17830310, 17832230, 18354470, 537923766, 537925686, 537924006, 537925926, 538448166, 1074794678, 1074796598, 1074794918, 1074796838, 1075319078, 553652406, 553654326, 554176566, 553652646, 553717926, 553654566, 554176806, 553719846, 554242086, 1090523318, 1090525238, 1091047478, 1090523558, 1090588838, 1090525478, 1091047718, 1090590758, 1091112998, 1610617014, 1610618934, 1611141174, 1610617254, 1610682534, 1610619174, 1611141414, 1610684454, 1611206694, 1627390134, 1627392054, 1627390374, 1627392294, 1627914534, 17862806, 17864726, 18386966, 17928326, 18452486, 537956502, 537958422, 538480662, 537956742, 538022022, 537958662, 538480902, 538023942, 538546182, 1610649750, 1610651670, 1611173910, 1610715270, 1611239430, 554700950, 554702870, 672141462, 672143382, 672141702, 672143622, 672665862, 1611665558, 1611667478, 1611665798, 1611667718, 1612189958, 1619005590, 1619007510, 1619529750, 1619005830, 1619071110, 1619007750, 1619529990, 1619073030, 1619595270]
def ts268435465 : List Nat := [1530900852477531365737186836795318132733217603450245376, 1530900852477891055175872160316646010690936063784440064, 1529451041470651589138000817434821166173696549439606816, 1529451041471011278576686140956149044131415009773801504, 1530900663897394314649119918822676262572675626300905728, 1530900286736041144156930112313408888378436290999556352, 1529450852890514538049933899462179296013154572290267168, 1529450475729161367557744092952911921818915236988917792, 1530900663896854780491091933540684445636097935799656704, 1530900286735861299437587450552744949399577060832502016, 1529450852889975003891905914180187479076576881789018144, 1529450475728981522838401431192247982840056006821863456]
def refs268435465 : List Nat := [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 3, 2, 3, 2, 3, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 6, 3, 6, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 6, 3, 6, 6, 6, 6, 8, 8, 8, 9, 8, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 9, 8, 9, 9, 9, 9, 10, 10, 10, 11, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 11, 10, 11, 11, 11, 11, 2, 2, 2, 2, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 7, 11, 7, 11, 7, 7, 11, 11, 0, 1, 0, 4, 8, 5, 5, 9, 9, 2, 3, 2, 6, 10, 7, 7, 11, 11, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 3, 2, 3, 2, 3, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 9, 8, 9, 9, 9, 9, 10, 10, 10, 11, 10, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 9, 8, 9, 9, 9, 9, 8, 8, 8, 9, 8, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 10, 11, 11, 11, 11, 10, 10, 10, 11, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 11, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 11, 7, 11, 7, 7, 11, 11]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work268435465 : certified 268435465 3 ids268435465 ts268435465 refs268435465 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool105_04L : List (List N) := [[9, 10, 12, 15], [9, 10, 12, 17], [9, 10, 12, 18], [9, 10, 12, 20], [9, 10, 12, 23], [9, 10, 12, 24], [9, 10, 12, 27], [9, 10, 12, 29], [9, 10, 12, 30], [9, 10, 15, 17], [9, 10, 15, 18], [9, 10, 15, 20], [9, 10, 15, 23], [9, 10, 15, 24], [9, 10, 15, 27], [9, 10, 15, 29], [9, 10, 15, 30], [9, 10, 17, 18], [9, 10, 17, 20], [9, 10, 17, 23], [9, 10, 17, 24], [9, 10, 17, 27], [9, 10, 17, 29], [9, 10, 17, 30], [9, 10, 18, 20], [9, 10, 18, 23], [9, 10, 18, 24], [9, 10, 18, 27], [9, 10, 18, 29], [9, 10, 18, 30], [9, 10, 20, 23], [9, 10, 20, 24], [9, 10, 20, 27], [9, 10, 20, 29], [9, 10, 20, 30], [9, 10, 23, 24], [9, 10, 23, 27], [9, 10, 23, 29], [9, 10, 23, 30], [9, 10, 24, 27], [9, 10, 24, 29], [9, 10, 24, 30], [9, 10, 27, 29], [9, 10, 27, 30], [9, 10, 29, 30], [9, 12, 15, 17], [9, 12, 15, 18], [9, 12, 15, 20], [9, 12, 15, 23], [9, 12, 15, 24], [9, 12, 15, 27], [9, 12, 15, 29], [9, 12, 15, 30], [9, 12, 17, 18], [9, 12, 17, 20], [9, 12, 17, 23], [9, 12, 17, 24], [9, 12, 17, 27], [9, 12, 17, 29], [9, 12, 17, 30], [9, 12, 18, 20], [9, 12, 18, 23], [9, 12, 18, 24], [9, 12, 18, 27], [9, 12, 18, 29], [9, 12, 18, 30], [9, 12, 20, 23], [9, 12, 20, 24], [9, 12, 20, 27], [9, 12, 20, 29], [9, 12, 20, 30], [9, 12, 23, 24], [9, 12, 23, 27], [9, 12, 23, 29], [9, 12, 23, 30], [9, 12, 24, 27], [9, 12, 24, 29], [9, 12, 24, 30], [9, 12, 27, 29], [9, 12, 27, 30], [9, 12, 29, 30], [9, 15, 17, 18], [9, 15, 17, 20], [9, 15, 17, 23], [9, 15, 17, 24], [9, 15, 17, 27], [9, 15, 17, 29], [9, 15, 17, 30], [9, 15, 18, 20], [9, 15, 18, 23], [9, 15, 18, 24], [9, 15, 18, 27], [9, 15, 18, 29], [9, 15, 18, 30], [9, 15, 20, 23], [9, 15, 20, 24], [9, 15, 20, 27], [9, 15, 20, 29], [9, 15, 20, 30], [9, 15, 23, 24], [9, 15, 23, 27], [9, 15, 23, 29], [9, 15, 23, 30], [9, 15, 24, 27], [9, 15, 24, 29], [9, 15, 24, 30], [9, 15, 27, 29], [9, 15, 27, 30], [9, 15, 29, 30], [9, 17, 18, 20], [9, 17, 18, 23], [9, 17, 18, 24], [9, 17, 18, 27], [9, 17, 18, 29], [9, 17, 18, 30], [9, 17, 20, 23], [9, 17, 20, 24], [9, 17, 20, 27], [9, 17, 20, 29], [9, 17, 20, 30], [9, 17, 23, 24], [9, 17, 23, 27], [9, 17, 23, 29], [9, 17, 23, 30], [9, 17, 24, 27], [9, 17, 24, 29], [9, 17, 24, 30], [9, 17, 27, 29], [9, 17, 27, 30], [9, 17, 29, 30], [9, 18, 20, 23], [9, 18, 20, 24], [9, 18, 20, 27], [9, 18, 20, 29], [9, 18, 20, 30], [9, 18, 23, 24], [9, 18, 23, 27], [9, 18, 23, 29], [9, 18, 23, 30], [9, 18, 24, 27], [9, 18, 24, 29], [9, 18, 24, 30], [9, 18, 27, 29], [9, 18, 27, 30], [9, 18, 29, 30], [9, 20, 23, 24], [9, 20, 23, 27], [9, 20, 23, 29], [9, 20, 23, 30], [9, 20, 24, 27], [9, 20, 24, 29], [9, 20, 24, 30], [9, 20, 27, 29], [9, 20, 27, 30], [9, 20, 29, 30], [9, 23, 24, 27], [9, 23, 24, 29], [9, 23, 24, 30], [9, 23, 27, 29], [9, 23, 27, 30], [9, 23, 29, 30], [9, 24, 27, 29], [9, 24, 27, 30], [9, 24, 29, 30], [9, 27, 29, 30], [10, 12, 15, 17], [10, 12, 15, 18], [10, 12, 15, 20], [10, 12, 15, 23], [10, 12, 15, 24], [10, 12, 15, 27], [10, 12, 15, 29], [10, 12, 15, 30], [10, 12, 17, 18], [10, 12, 17, 20], [10, 12, 17, 23], [10, 12, 17, 24], [10, 12, 17, 27], [10, 12, 17, 29], [10, 12, 17, 30], [10, 12, 18, 20], [10, 12, 18, 23], [10, 12, 18, 24], [10, 12, 18, 27], [10, 12, 18, 29], [10, 12, 18, 30], [10, 12, 20, 23], [10, 12, 20, 24], [10, 12, 20, 27], [10, 12, 20, 29], [10, 12, 20, 30], [10, 12, 23, 24], [10, 12, 23, 27], [10, 12, 23, 29], [10, 12, 23, 30], [10, 12, 24, 27], [10, 12, 24, 29], [10, 12, 24, 30], [10, 12, 27, 29], [10, 12, 27, 30], [10, 12, 29, 30], [10, 15, 17, 18], [10, 15, 17, 20], [10, 15, 17, 23], [10, 15, 17, 24], [10, 15, 17, 27], [10, 15, 17, 29], [10, 15, 17, 30], [10, 15, 18, 20], [10, 15, 18, 23], [10, 15, 18, 24], [10, 15, 18, 27], [10, 15, 18, 29], [10, 15, 18, 30], [10, 15, 20, 23], [10, 15, 20, 24], [10, 15, 20, 27], [10, 15, 20, 29], [10, 15, 20, 30], [10, 15, 23, 24], [10, 15, 23, 27], [10, 15, 23, 29], [10, 15, 23, 30], [10, 15, 24, 27], [10, 15, 24, 29], [10, 15, 24, 30], [10, 15, 27, 29], [10, 15, 27, 30], [10, 15, 29, 30], [10, 17, 18, 20], [10, 17, 18, 23], [10, 17, 18, 24], [10, 17, 18, 27], [10, 17, 18, 29], [10, 17, 18, 30], [10, 17, 20, 23], [10, 17, 20, 24], [10, 17, 20, 27], [10, 17, 20, 29], [10, 17, 20, 30], [10, 17, 23, 24], [10, 17, 23, 27], [10, 17, 23, 29], [10, 17, 23, 30], [10, 17, 24, 27], [10, 17, 24, 29], [10, 17, 24, 30], [10, 17, 27, 29], [10, 17, 27, 30], [10, 17, 29, 30], [10, 18, 20, 23], [10, 18, 20, 24], [10, 18, 20, 27], [10, 18, 20, 29], [10, 18, 20, 30], [10, 18, 23, 24], [10, 18, 23, 27], [10, 18, 23, 29], [10, 18, 23, 30], [10, 18, 24, 27], [10, 18, 24, 29], [10, 18, 24, 30], [10, 18, 27, 29], [10, 18, 27, 30], [10, 18, 29, 30], [10, 20, 23, 24], [10, 20, 23, 27], [10, 20, 23, 29], [10, 20, 23, 30], [10, 20, 24, 27], [10, 20, 24, 29], [10, 20, 24, 30], [10, 20, 27, 29], [10, 20, 27, 30], [10, 20, 29, 30], [10, 23, 24, 27], [10, 23, 24, 29], [10, 23, 24, 30], [10, 23, 27, 29], [10, 23, 27, 30], [10, 23, 29, 30], [10, 24, 27, 29], [10, 24, 27, 30], [10, 24, 29, 30], [10, 27, 29, 30], [12, 15, 17, 18], [12, 15, 17, 20], [12, 15, 17, 23], [12, 15, 17, 24], [12, 15, 17, 27], [12, 15, 17, 29], [12, 15, 17, 30], [12, 15, 18, 20], [12, 15, 18, 23], [12, 15, 18, 24], [12, 15, 18, 27], [12, 15, 18, 29], [12, 15, 18, 30], [12, 15, 20, 23], [12, 15, 20, 24], [12, 15, 20, 27], [12, 15, 20, 29], [12, 15, 20, 30], [12, 15, 23, 24], [12, 15, 23, 27], [12, 15, 23, 29], [12, 15, 23, 30], [12, 15, 24, 27], [12, 15, 24, 29], [12, 15, 24, 30], [12, 15, 27, 29], [12, 15, 27, 30], [12, 15, 29, 30], [12, 17, 18, 20], [12, 17, 18, 23], [12, 17, 18, 24], [12, 17, 18, 27], [12, 17, 18, 29], [12, 17, 18, 30], [12, 17, 20, 23], [12, 17, 20, 24], [12, 17, 20, 27], [12, 17, 20, 29], [12, 17, 20, 30], [12, 17, 23, 24], [12, 17, 23, 27], [12, 17, 23, 29], [12, 17, 23, 30], [12, 17, 24, 27], [12, 17, 24, 29], [12, 17, 24, 30], [12, 17, 27, 29], [12, 17, 27, 30], [12, 17, 29, 30], [12, 18, 20, 23], [12, 18, 20, 24], [12, 18, 20, 27], [12, 18, 20, 29], [12, 18, 20, 30], [12, 18, 23, 24], [12, 18, 23, 27], [12, 18, 23, 29], [12, 18, 23, 30], [12, 18, 24, 27], [12, 18, 24, 29], [12, 18, 24, 30], [12, 18, 27, 29], [12, 18, 27, 30], [12, 18, 29, 30], [12, 20, 23, 24], [12, 20, 23, 27], [12, 20, 23, 29], [12, 20, 23, 30], [12, 20, 24, 27], [12, 20, 24, 29], [12, 20, 24, 30], [12, 20, 27, 29], [12, 20, 27, 30], [12, 20, 29, 30], [12, 23, 24, 27], [12, 23, 24, 29], [12, 23, 24, 30], [12, 23, 27, 29], [12, 23, 27, 30], [12, 23, 29, 30], [12, 24, 27, 29], [12, 24, 27, 30], [12, 24, 29, 30], [12, 27, 29, 30], [15, 17, 18, 20], [15, 17, 18, 23], [15, 17, 18, 24], [15, 17, 18, 27], [15, 17, 18, 29], [15, 17, 18, 30], [15, 17, 20, 23], [15, 17, 20, 24], [15, 17, 20, 27], [15, 17, 20, 29], [15, 17, 20, 30], [15, 17, 23, 24], [15, 17, 23, 27], [15, 17, 23, 29], [15, 17, 23, 30], [15, 17, 24, 27], [15, 17, 24, 29], [15, 17, 24, 30], [15, 17, 27, 29], [15, 17, 27, 30], [15, 17, 29, 30], [15, 18, 20, 23], [15, 18, 20, 24], [15, 18, 20, 27], [15, 18, 20, 29], [15, 18, 20, 30], [15, 18, 23, 24], [15, 18, 23, 27], [15, 18, 23, 29], [15, 18, 23, 30], [15, 18, 24, 27], [15, 18, 24, 29], [15, 18, 24, 30], [15, 18, 27, 29], [15, 18, 27, 30], [15, 18, 29, 30], [15, 20, 23, 24], [15, 20, 23, 27], [15, 20, 23, 29], [15, 20, 23, 30], [15, 20, 24, 27], [15, 20, 24, 29], [15, 20, 24, 30], [15, 20, 27, 29], [15, 20, 27, 30], [15, 20, 29, 30], [15, 23, 24, 27], [15, 23, 24, 29], [15, 23, 24, 30], [15, 23, 27, 29], [15, 23, 27, 30], [15, 23, 29, 30], [15, 24, 27, 29], [15, 24, 27, 30], [15, 24, 29, 30], [15, 27, 29, 30], [17, 18, 20, 23], [17, 18, 20, 24], [17, 18, 20, 27], [17, 18, 20, 29], [17, 18, 20, 30], [17, 18, 23, 24], [17, 18, 23, 27], [17, 18, 23, 29], [17, 18, 23, 30], [17, 18, 24, 27], [17, 18, 24, 29], [17, 18, 24, 30], [17, 18, 27, 29], [17, 18, 27, 30], [17, 18, 29, 30], [17, 20, 23, 24], [17, 20, 23, 27], [17, 20, 23, 29], [17, 20, 23, 30], [17, 20, 24, 27], [17, 20, 24, 29], [17, 20, 24, 30], [17, 20, 27, 29], [17, 20, 27, 30], [17, 20, 29, 30], [17, 23, 24, 27], [17, 23, 24, 29], [17, 23, 24, 30], [17, 23, 27, 29], [17, 23, 27, 30], [17, 23, 29, 30], [17, 24, 27, 29], [17, 24, 27, 30], [17, 24, 29, 30], [17, 27, 29, 30], [18, 20, 23, 24], [18, 20, 23, 27], [18, 20, 23, 29], [18, 20, 23, 30], [18, 20, 24, 27], [18, 20, 24, 29], [18, 20, 24, 30], [18, 20, 27, 29], [18, 20, 27, 30], [18, 20, 29, 30], [18, 23, 24, 27], [18, 23, 24, 29], [18, 23, 24, 30], [18, 23, 27, 29], [18, 23, 27, 30], [18, 23, 29, 30], [18, 24, 27, 29], [18, 24, 27, 30], [18, 24, 29, 30], [18, 27, 29, 30], [20, 23, 24, 27], [20, 23, 24, 29], [20, 23, 24, 30], [20, 23, 27, 29], [20, 23, 27, 30], [20, 23, 29, 30], [20, 24, 27, 29], [20, 24, 27, 30], [20, 24, 29, 30], [20, 27, 29, 30], [23, 24, 27, 29], [23, 24, 27, 30], [23, 24, 29, 30], [23, 27, 29, 30], [24, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool105_04 : pool 105 false 4 = Pool105_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool105_05L : List (List N) := [[9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20], [9, 10, 12, 15, 23], [9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30], [9, 10, 12, 17, 18], [9, 10, 12, 17, 20], [9, 10, 12, 17, 23], [9, 10, 12, 17, 24], [9, 10, 12, 17, 27], [9, 10, 12, 17, 29], [9, 10, 12, 17, 30], [9, 10, 12, 18, 20], [9, 10, 12, 18, 23], [9, 10, 12, 18, 24], [9, 10, 12, 18, 27], [9, 10, 12, 18, 29], [9, 10, 12, 18, 30], [9, 10, 12, 20, 23], [9, 10, 12, 20, 24], [9, 10, 12, 20, 27], [9, 10, 12, 20, 29], [9, 10, 12, 20, 30], [9, 10, 12, 23, 24], [9, 10, 12, 23, 27], [9, 10, 12, 23, 29], [9, 10, 12, 23, 30], [9, 10, 12, 24, 27], [9, 10, 12, 24, 29], [9, 10, 12, 24, 30], [9, 10, 12, 27, 29], [9, 10, 12, 27, 30], [9, 10, 12, 29, 30], [9, 10, 15, 17, 18], [9, 10, 15, 17, 20], [9, 10, 15, 17, 23], [9, 10, 15, 17, 24], [9, 10, 15, 17, 27], [9, 10, 15, 17, 29], [9, 10, 15, 17, 30], [9, 10, 15, 18, 20], [9, 10, 15, 18, 23], [9, 10, 15, 18, 24], [9, 10, 15, 18, 27], [9, 10, 15, 18, 29], [9, 10, 15, 18, 30], [9, 10, 15, 20, 23], [9, 10, 15, 20, 24], [9, 10, 15, 20, 27], [9, 10, 15, 20, 29], [9, 10, 15, 20, 30], [9, 10, 15, 23, 24], [9, 10, 15, 23, 27], [9, 10, 15, 23, 29], [9, 10, 15, 23, 30], [9, 10, 15, 24, 27], [9, 10, 15, 24, 29], [9, 10, 15, 24, 30], [9, 10, 15, 27, 29], [9, 10, 15, 27, 30], [9, 10, 15, 29, 30], [9, 10, 17, 18, 20], [9, 10, 17, 18, 23], [9, 10, 17, 18, 24], [9, 10, 17, 18, 27], [9, 10, 17, 18, 29], [9, 10, 17, 18, 30], [9, 10, 17, 20, 23], [9, 10, 17, 20, 24], [9, 10, 17, 20, 27], [9, 10, 17, 20, 29], [9, 10, 17, 20, 30], [9, 10, 17, 23, 24], [9, 10, 17, 23, 27], [9, 10, 17, 23, 29], [9, 10, 17, 23, 30], [9, 10, 17, 24, 27], [9, 10, 17, 24, 29], [9, 10, 17, 24, 30], [9, 10, 17, 27, 29], [9, 10, 17, 27, 30], [9, 10, 17, 29, 30], [9, 10, 18, 20, 23], [9, 10, 18, 20, 24], [9, 10, 18, 20, 27], [9, 10, 18, 20, 29], [9, 10, 18, 20, 30], [9, 10, 18, 23, 24], [9, 10, 18, 23, 27], [9, 10, 18, 23, 29], [9, 10, 18, 23, 30], [9, 10, 18, 24, 27], [9, 10, 18, 24, 29], [9, 10, 18, 24, 30], [9, 10, 18, 27, 29], [9, 10, 18, 27, 30], [9, 10, 18, 29, 30], [9, 10, 20, 23, 24], [9, 10, 20, 23, 27], [9, 10, 20, 23, 29], [9, 10, 20, 23, 30], [9, 10, 20, 24, 27], [9, 10, 20, 24, 29], [9, 10, 20, 24, 30], [9, 10, 20, 27, 29], [9, 10, 20, 27, 30], [9, 10, 20, 29, 30], [9, 10, 23, 24, 27], [9, 10, 23, 24, 29], [9, 10, 23, 24, 30], [9, 10, 23, 27, 29], [9, 10, 23, 27, 30], [9, 10, 23, 29, 30], [9, 10, 24, 27, 29], [9, 10, 24, 27, 30], [9, 10, 24, 29, 30], [9, 10, 27, 29, 30], [9, 12, 15, 17, 18], [9, 12, 15, 17, 20], [9, 12, 15, 17, 23], [9, 12, 15, 17, 24], [9, 12, 15, 17, 27], [9, 12, 15, 17, 29], [9, 12, 15, 17, 30], [9, 12, 15, 18, 20], [9, 12, 15, 18, 23], [9, 12, 15, 18, 24], [9, 12, 15, 18, 27], [9, 12, 15, 18, 29], [9, 12, 15, 18, 30], [9, 12, 15, 20, 23], [9, 12, 15, 20, 24], [9, 12, 15, 20, 27], [9, 12, 15, 20, 29], [9, 12, 15, 20, 30], [9, 12, 15, 23, 24], [9, 12, 15, 23, 27], [9, 12, 15, 23, 29], [9, 12, 15, 23, 30], [9, 12, 15, 24, 27], [9, 12, 15, 24, 29], [9, 12, 15, 24, 30], [9, 12, 15, 27, 29], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30], [9, 12, 17, 18, 20], [9, 12, 17, 18, 23], [9, 12, 17, 18, 24], [9, 12, 17, 18, 27], [9, 12, 17, 18, 29], [9, 12, 17, 18, 30], [9, 12, 17, 20, 23], [9, 12, 17, 20, 24], [9, 12, 17, 20, 27], [9, 12, 17, 20, 29], [9, 12, 17, 20, 30], [9, 12, 17, 23, 24], [9, 12, 17, 23, 27], [9, 12, 17, 23, 29], [9, 12, 17, 23, 30], [9, 12, 17, 24, 27], [9, 12, 17, 24, 29], [9, 12, 17, 24, 30], [9, 12, 17, 27, 29], [9, 12, 17, 27, 30], [9, 12, 17, 29, 30], [9, 12, 18, 20, 23], [9, 12, 18, 20, 24], [9, 12, 18, 20, 27], [9, 12, 18, 20, 29], [9, 12, 18, 20, 30], [9, 12, 18, 23, 24], [9, 12, 18, 23, 27], [9, 12, 18, 23, 29], [9, 12, 18, 23, 30], [9, 12, 18, 24, 27], [9, 12, 18, 24, 29], [9, 12, 18, 24, 30], [9, 12, 18, 27, 29], [9, 12, 18, 27, 30], [9, 12, 18, 29, 30], [9, 12, 20, 23, 24], [9, 12, 20, 23, 27], [9, 12, 20, 23, 29], [9, 12, 20, 23, 30], [9, 12, 20, 24, 27], [9, 12, 20, 24, 29], [9, 12, 20, 24, 30], [9, 12, 20, 27, 29], [9, 12, 20, 27, 30], [9, 12, 20, 29, 30], [9, 12, 23, 24, 27], [9, 12, 23, 24, 29], [9, 12, 23, 24, 30], [9, 12, 23, 27, 29], [9, 12, 23, 27, 30], [9, 12, 23, 29, 30], [9, 12, 24, 27, 29], [9, 12, 24, 27, 30], [9, 12, 24, 29, 30], [9, 12, 27, 29, 30], [9, 15, 17, 18, 20], [9, 15, 17, 18, 23], [9, 15, 17, 18, 24], [9, 15, 17, 18, 27], [9, 15, 17, 18, 29], [9, 15, 17, 18, 30], [9, 15, 17, 20, 23], [9, 15, 17, 20, 24], [9, 15, 17, 20, 27], [9, 15, 17, 20, 29], [9, 15, 17, 20, 30], [9, 15, 17, 23, 24], [9, 15, 17, 23, 27], [9, 15, 17, 23, 29], [9, 15, 17, 23, 30], [9, 15, 17, 24, 27], [9, 15, 17, 24, 29], [9, 15, 17, 24, 30], [9, 15, 17, 27, 29], [9, 15, 17, 27, 30], [9, 15, 17, 29, 30], [9, 15, 18, 20, 23], [9, 15, 18, 20, 24], [9, 15, 18, 20, 27], [9, 15, 18, 20, 29], [9, 15, 18, 20, 30], [9, 15, 18, 23, 24], [9, 15, 18, 23, 27], [9, 15, 18, 23, 29], [9, 15, 18, 23, 30], [9, 15, 18, 24, 27], [9, 15, 18, 24, 29], [9, 15, 18, 24, 30], [9, 15, 18, 27, 29], [9, 15, 18, 27, 30], [9, 15, 18, 29, 30], [9, 15, 20, 23, 24], [9, 15, 20, 23, 27], [9, 15, 20, 23, 29], [9, 15, 20, 23, 30], [9, 15, 20, 24, 27], [9, 15, 20, 24, 29], [9, 15, 20, 24, 30], [9, 15, 20, 27, 29], [9, 15, 20, 27, 30], [9, 15, 20, 29, 30], [9, 15, 23, 24, 27], [9, 15, 23, 24, 29], [9, 15, 23, 24, 30], [9, 15, 23, 27, 29], [9, 15, 23, 27, 30], [9, 15, 23, 29, 30], [9, 15, 24, 27, 29], [9, 15, 24, 27, 30], [9, 15, 24, 29, 30], [9, 15, 27, 29, 30], [9, 17, 18, 20, 23], [9, 17, 18, 20, 24], [9, 17, 18, 20, 27], [9, 17, 18, 20, 29], [9, 17, 18, 20, 30], [9, 17, 18, 23, 24], [9, 17, 18, 23, 27], [9, 17, 18, 23, 29], [9, 17, 18, 23, 30], [9, 17, 18, 24, 27], [9, 17, 18, 24, 29], [9, 17, 18, 24, 30], [9, 17, 18, 27, 29], [9, 17, 18, 27, 30], [9, 17, 18, 29, 30], [9, 17, 20, 23, 24], [9, 17, 20, 23, 27], [9, 17, 20, 23, 29], [9, 17, 20, 23, 30], [9, 17, 20, 24, 27], [9, 17, 20, 24, 29], [9, 17, 20, 24, 30], [9, 17, 20, 27, 29], [9, 17, 20, 27, 30], [9, 17, 20, 29, 30], [9, 17, 23, 24, 27], [9, 17, 23, 24, 29], [9, 17, 23, 24, 30], [9, 17, 23, 27, 29], [9, 17, 23, 27, 30], [9, 17, 23, 29, 30], [9, 17, 24, 27, 29], [9, 17, 24, 27, 30], [9, 17, 24, 29, 30], [9, 17, 27, 29, 30], [9, 18, 20, 23, 24], [9, 18, 20, 23, 27], [9, 18, 20, 23, 29], [9, 18, 20, 23, 30], [9, 18, 20, 24, 27], [9, 18, 20, 24, 29], [9, 18, 20, 24, 30], [9, 18, 20, 27, 29], [9, 18, 20, 27, 30], [9, 18, 20, 29, 30], [9, 18, 23, 24, 27], [9, 18, 23, 24, 29], [9, 18, 23, 24, 30], [9, 18, 23, 27, 29], [9, 18, 23, 27, 30], [9, 18, 23, 29, 30], [9, 18, 24, 27, 29], [9, 18, 24, 27, 30], [9, 18, 24, 29, 30], [9, 18, 27, 29, 30], [9, 20, 23, 24, 27], [9, 20, 23, 24, 29], [9, 20, 23, 24, 30], [9, 20, 23, 27, 29], [9, 20, 23, 27, 30], [9, 20, 23, 29, 30], [9, 20, 24, 27, 29], [9, 20, 24, 27, 30], [9, 20, 24, 29, 30], [9, 20, 27, 29, 30], [9, 23, 24, 27, 29], [9, 23, 24, 27, 30], [9, 23, 24, 29, 30], [9, 23, 27, 29, 30], [9, 24, 27, 29, 30], [10, 12, 15, 17, 18], [10, 12, 15, 17, 20], [10, 12, 15, 17, 23], [10, 12, 15, 17, 24], [10, 12, 15, 17, 27], [10, 12, 15, 17, 29], [10, 12, 15, 17, 30], [10, 12, 15, 18, 20], [10, 12, 15, 18, 23], [10, 12, 15, 18, 24], [10, 12, 15, 18, 27], [10, 12, 15, 18, 29], [10, 12, 15, 18, 30], [10, 12, 15, 20, 23], [10, 12, 15, 20, 24], [10, 12, 15, 20, 27], [10, 12, 15, 20, 29], [10, 12, 15, 20, 30], [10, 12, 15, 23, 24], [10, 12, 15, 23, 27], [10, 12, 15, 23, 29], [10, 12, 15, 23, 30], [10, 12, 15, 24, 27], [10, 12, 15, 24, 29], [10, 12, 15, 24, 30], [10, 12, 15, 27, 29], [10, 12, 15, 27, 30], [10, 12, 15, 29, 30], [10, 12, 17, 18, 20], [10, 12, 17, 18, 23], [10, 12, 17, 18, 24], [10, 12, 17, 18, 27], [10, 12, 17, 18, 29], [10, 12, 17, 18, 30], [10, 12, 17, 20, 23], [10, 12, 17, 20, 24], [10, 12, 17, 20, 27], [10, 12, 17, 20, 29], [10, 12, 17, 20, 30], [10, 12, 17, 23, 24], [10, 12, 17, 23, 27], [10, 12, 17, 23, 29], [10, 12, 17, 23, 30], [10, 12, 17, 24, 27], [10, 12, 17, 24, 29], [10, 12, 17, 24, 30], [10, 12, 17, 27, 29], [10, 12, 17, 27, 30], [10, 12, 17, 29, 30], [10, 12, 18, 20, 23], [10, 12, 18, 20, 24], [10, 12, 18, 20, 27], [10, 12, 18, 20, 29], [10, 12, 18, 20, 30], [10, 12, 18, 23, 24], [10, 12, 18, 23, 27], [10, 12, 18, 23, 29], [10, 12, 18, 23, 30], [10, 12, 18, 24, 27], [10, 12, 18, 24, 29], [10, 12, 18, 24, 30], [10, 12, 18, 27, 29], [10, 12, 18, 27, 30], [10, 12, 18, 29, 30], [10, 12, 20, 23, 24], [10, 12, 20, 23, 27], [10, 12, 20, 23, 29], [10, 12, 20, 23, 30], [10, 12, 20, 24, 27], [10, 12, 20, 24, 29], [10, 12, 20, 24, 30], [10, 12, 20, 27, 29], [10, 12, 20, 27, 30], [10, 12, 20, 29, 30], [10, 12, 23, 24, 27], [10, 12, 23, 24, 29], [10, 12, 23, 24, 30], [10, 12, 23, 27, 29], [10, 12, 23, 27, 30], [10, 12, 23, 29, 30], [10, 12, 24, 27, 29], [10, 12, 24, 27, 30], [10, 12, 24, 29, 30], [10, 12, 27, 29, 30], [10, 15, 17, 18, 20], [10, 15, 17, 18, 23], [10, 15, 17, 18, 24], [10, 15, 17, 18, 27], [10, 15, 17, 18, 29], [10, 15, 17, 18, 30], [10, 15, 17, 20, 23], [10, 15, 17, 20, 24], [10, 15, 17, 20, 27], [10, 15, 17, 20, 29], [10, 15, 17, 20, 30], [10, 15, 17, 23, 24], [10, 15, 17, 23, 27], [10, 15, 17, 23, 29], [10, 15, 17, 23, 30], [10, 15, 17, 24, 27], [10, 15, 17, 24, 29], [10, 15, 17, 24, 30], [10, 15, 17, 27, 29], [10, 15, 17, 27, 30], [10, 15, 17, 29, 30], [10, 15, 18, 20, 23], [10, 15, 18, 20, 24], [10, 15, 18, 20, 27], [10, 15, 18, 20, 29], [10, 15, 18, 20, 30], [10, 15, 18, 23, 24], [10, 15, 18, 23, 27], [10, 15, 18, 23, 29], [10, 15, 18, 23, 30], [10, 15, 18, 24, 27], [10, 15, 18, 24, 29], [10, 15, 18, 24, 30], [10, 15, 18, 27, 29], [10, 15, 18, 27, 30], [10, 15, 18, 29, 30], [10, 15, 20, 23, 24], [10, 15, 20, 23, 27], [10, 15, 20, 23, 29], [10, 15, 20, 23, 30], [10, 15, 20, 24, 27], [10, 15, 20, 24, 29], [10, 15, 20, 24, 30], [10, 15, 20, 27, 29], [10, 15, 20, 27, 30], [10, 15, 20, 29, 30], [10, 15, 23, 24, 27], [10, 15, 23, 24, 29], [10, 15, 23, 24, 30], [10, 15, 23, 27, 29], [10, 15, 23, 27, 30], [10, 15, 23, 29, 30], [10, 15, 24, 27, 29], [10, 15, 24, 27, 30], [10, 15, 24, 29, 30], [10, 15, 27, 29, 30], [10, 17, 18, 20, 23], [10, 17, 18, 20, 24], [10, 17, 18, 20, 27], [10, 17, 18, 20, 29], [10, 17, 18, 20, 30], [10, 17, 18, 23, 24], [10, 17, 18, 23, 27], [10, 17, 18, 23, 29], [10, 17, 18, 23, 30], [10, 17, 18, 24, 27], [10, 17, 18, 24, 29], [10, 17, 18, 24, 30], [10, 17, 18, 27, 29], [10, 17, 18, 27, 30], [10, 17, 18, 29, 30], [10, 17, 20, 23, 24], [10, 17, 20, 23, 27], [10, 17, 20, 23, 29], [10, 17, 20, 23, 30], [10, 17, 20, 24, 27], [10, 17, 20, 24, 29], [10, 17, 20, 24, 30], [10, 17, 20, 27, 29], [10, 17, 20, 27, 30], [10, 17, 20, 29, 30], [10, 17, 23, 24, 27], [10, 17, 23, 24, 29], [10, 17, 23, 24, 30], [10, 17, 23, 27, 29], [10, 17, 23, 27, 30], [10, 17, 23, 29, 30], [10, 17, 24, 27, 29], [10, 17, 24, 27, 30], [10, 17, 24, 29, 30], [10, 17, 27, 29, 30], [10, 18, 20, 23, 24], [10, 18, 20, 23, 27], [10, 18, 20, 23, 29], [10, 18, 20, 23, 30], [10, 18, 20, 24, 27], [10, 18, 20, 24, 29], [10, 18, 20, 24, 30], [10, 18, 20, 27, 29], [10, 18, 20, 27, 30], [10, 18, 20, 29, 30], [10, 18, 23, 24, 27], [10, 18, 23, 24, 29], [10, 18, 23, 24, 30], [10, 18, 23, 27, 29], [10, 18, 23, 27, 30], [10, 18, 23, 29, 30], [10, 18, 24, 27, 29], [10, 18, 24, 27, 30], [10, 18, 24, 29, 30], [10, 18, 27, 29, 30], [10, 20, 23, 24, 27], [10, 20, 23, 24, 29], [10, 20, 23, 24, 30], [10, 20, 23, 27, 29], [10, 20, 23, 27, 30], [10, 20, 23, 29, 30], [10, 20, 24, 27, 29], [10, 20, 24, 27, 30], [10, 20, 24, 29, 30], [10, 20, 27, 29, 30], [10, 23, 24, 27, 29], [10, 23, 24, 27, 30], [10, 23, 24, 29, 30], [10, 23, 27, 29, 30], [10, 24, 27, 29, 30], [12, 15, 17, 18, 20], [12, 15, 17, 18, 23], [12, 15, 17, 18, 24], [12, 15, 17, 18, 27], [12, 15, 17, 18, 29], [12, 15, 17, 18, 30], [12, 15, 17, 20, 23], [12, 15, 17, 20, 24], [12, 15, 17, 20, 27], [12, 15, 17, 20, 29], [12, 15, 17, 20, 30], [12, 15, 17, 23, 24], [12, 15, 17, 23, 27], [12, 15, 17, 23, 29], [12, 15, 17, 23, 30], [12, 15, 17, 24, 27], [12, 15, 17, 24, 29], [12, 15, 17, 24, 30], [12, 15, 17, 27, 29], [12, 15, 17, 27, 30], [12, 15, 17, 29, 30], [12, 15, 18, 20, 23], [12, 15, 18, 20, 24], [12, 15, 18, 20, 27], [12, 15, 18, 20, 29], [12, 15, 18, 20, 30], [12, 15, 18, 23, 24], [12, 15, 18, 23, 27], [12, 15, 18, 23, 29], [12, 15, 18, 23, 30], [12, 15, 18, 24, 27], [12, 15, 18, 24, 29], [12, 15, 18, 24, 30], [12, 15, 18, 27, 29], [12, 15, 18, 27, 30], [12, 15, 18, 29, 30], [12, 15, 20, 23, 24], [12, 15, 20, 23, 27], [12, 15, 20, 23, 29], [12, 15, 20, 23, 30], [12, 15, 20, 24, 27], [12, 15, 20, 24, 29], [12, 15, 20, 24, 30], [12, 15, 20, 27, 29], [12, 15, 20, 27, 30], [12, 15, 20, 29, 30], [12, 15, 23, 24, 27], [12, 15, 23, 24, 29], [12, 15, 23, 24, 30], [12, 15, 23, 27, 29], [12, 15, 23, 27, 30], [12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 27, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30], [12, 17, 18, 20, 23], [12, 17, 18, 20, 24], [12, 17, 18, 20, 27], [12, 17, 18, 20, 29], [12, 17, 18, 20, 30], [12, 17, 18, 23, 24], [12, 17, 18, 23, 27], [12, 17, 18, 23, 29], [12, 17, 18, 23, 30], [12, 17, 18, 24, 27], [12, 17, 18, 24, 29], [12, 17, 18, 24, 30], [12, 17, 18, 27, 29], [12, 17, 18, 27, 30], [12, 17, 18, 29, 30], [12, 17, 20, 23, 24], [12, 17, 20, 23, 27], [12, 17, 20, 23, 29], [12, 17, 20, 23, 30], [12, 17, 20, 24, 27], [12, 17, 20, 24, 29], [12, 17, 20, 24, 30], [12, 17, 20, 27, 29], [12, 17, 20, 27, 30], [12, 17, 20, 29, 30], [12, 17, 23, 24, 27], [12, 17, 23, 24, 29], [12, 17, 23, 24, 30], [12, 17, 23, 27, 29], [12, 17, 23, 27, 30], [12, 17, 23, 29, 30], [12, 17, 24, 27, 29], [12, 17, 24, 27, 30], [12, 17, 24, 29, 30], [12, 17, 27, 29, 30], [12, 18, 20, 23, 24], [12, 18, 20, 23, 27], [12, 18, 20, 23, 29], [12, 18, 20, 23, 30], [12, 18, 20, 24, 27], [12, 18, 20, 24, 29], [12, 18, 20, 24, 30], [12, 18, 20, 27, 29], [12, 18, 20, 27, 30], [12, 18, 20, 29, 30], [12, 18, 23, 24, 27], [12, 18, 23, 24, 29], [12, 18, 23, 24, 30], [12, 18, 23, 27, 29], [12, 18, 23, 27, 30], [12, 18, 23, 29, 30], [12, 18, 24, 27, 29], [12, 18, 24, 27, 30], [12, 18, 24, 29, 30], [12, 18, 27, 29, 30], [12, 20, 23, 24, 27], [12, 20, 23, 24, 29], [12, 20, 23, 24, 30], [12, 20, 23, 27, 29], [12, 20, 23, 27, 30], [12, 20, 23, 29, 30], [12, 20, 24, 27, 29], [12, 20, 24, 27, 30], [12, 20, 24, 29, 30], [12, 20, 27, 29, 30], [12, 23, 24, 27, 29], [12, 23, 24, 27, 30], [12, 23, 24, 29, 30], [12, 23, 27, 29, 30], [12, 24, 27, 29, 30], [15, 17, 18, 20, 23], [15, 17, 18, 20, 24], [15, 17, 18, 20, 27], [15, 17, 18, 20, 29], [15, 17, 18, 20, 30], [15, 17, 18, 23, 24], [15, 17, 18, 23, 27], [15, 17, 18, 23, 29], [15, 17, 18, 23, 30], [15, 17, 18, 24, 27], [15, 17, 18, 24, 29], [15, 17, 18, 24, 30], [15, 17, 18, 27, 29], [15, 17, 18, 27, 30], [15, 17, 18, 29, 30], [15, 17, 20, 23, 24], [15, 17, 20, 23, 27], [15, 17, 20, 23, 29], [15, 17, 20, 23, 30], [15, 17, 20, 24, 27], [15, 17, 20, 24, 29], [15, 17, 20, 24, 30], [15, 17, 20, 27, 29], [15, 17, 20, 27, 30], [15, 17, 20, 29, 30], [15, 17, 23, 24, 27], [15, 17, 23, 24, 29], [15, 17, 23, 24, 30], [15, 17, 23, 27, 29], [15, 17, 23, 27, 30], [15, 17, 23, 29, 30], [15, 17, 24, 27, 29], [15, 17, 24, 27, 30], [15, 17, 24, 29, 30], [15, 17, 27, 29, 30], [15, 18, 20, 23, 24], [15, 18, 20, 23, 27], [15, 18, 20, 23, 29], [15, 18, 20, 23, 30], [15, 18, 20, 24, 27], [15, 18, 20, 24, 29], [15, 18, 20, 24, 30], [15, 18, 20, 27, 29], [15, 18, 20, 27, 30], [15, 18, 20, 29, 30], [15, 18, 23, 24, 27], [15, 18, 23, 24, 29], [15, 18, 23, 24, 30], [15, 18, 23, 27, 29], [15, 18, 23, 27, 30], [15, 18, 23, 29, 30], [15, 18, 24, 27, 29], [15, 18, 24, 27, 30], [15, 18, 24, 29, 30], [15, 18, 27, 29, 30], [15, 20, 23, 24, 27], [15, 20, 23, 24, 29], [15, 20, 23, 24, 30], [15, 20, 23, 27, 29], [15, 20, 23, 27, 30], [15, 20, 23, 29, 30], [15, 20, 24, 27, 29], [15, 20, 24, 27, 30], [15, 20, 24, 29, 30], [15, 20, 27, 29, 30], [15, 23, 24, 27, 29], [15, 23, 24, 27, 30], [15, 23, 24, 29, 30], [15, 23, 27, 29, 30], [15, 24, 27, 29, 30], [17, 18, 20, 23, 24], [17, 18, 20, 23, 27], [17, 18, 20, 23, 29], [17, 18, 20, 23, 30], [17, 18, 20, 24, 27], [17, 18, 20, 24, 29], [17, 18, 20, 24, 30], [17, 18, 20, 27, 29], [17, 18, 20, 27, 30], [17, 18, 20, 29, 30], [17, 18, 23, 24, 27], [17, 18, 23, 24, 29], [17, 18, 23, 24, 30], [17, 18, 23, 27, 29], [17, 18, 23, 27, 30], [17, 18, 23, 29, 30], [17, 18, 24, 27, 29], [17, 18, 24, 27, 30], [17, 18, 24, 29, 30], [17, 18, 27, 29, 30], [17, 20, 23, 24, 27], [17, 20, 23, 24, 29], [17, 20, 23, 24, 30], [17, 20, 23, 27, 29], [17, 20, 23, 27, 30], [17, 20, 23, 29, 30], [17, 20, 24, 27, 29], [17, 20, 24, 27, 30], [17, 20, 24, 29, 30], [17, 20, 27, 29, 30], [17, 23, 24, 27, 29], [17, 23, 24, 27, 30], [17, 23, 24, 29, 30], [17, 23, 27, 29, 30], [17, 24, 27, 29, 30], [18, 20, 23, 24, 27], [18, 20, 23, 24, 29], [18, 20, 23, 24, 30], [18, 20, 23, 27, 29], [18, 20, 23, 27, 30], [18, 20, 23, 29, 30], [18, 20, 24, 27, 29], [18, 20, 24, 27, 30], [18, 20, 24, 29, 30], [18, 20, 27, 29, 30], [18, 23, 24, 27, 29], [18, 23, 24, 27, 30], [18, 23, 24, 29, 30], [18, 23, 27, 29, 30], [18, 24, 27, 29, 30], [20, 23, 24, 27, 29], [20, 23, 24, 27, 30], [20, 23, 24, 29, 30], [20, 23, 27, 29, 30], [20, 24, 27, 29, 30], [23, 24, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool105_05 : pool 105 false 5 = Pool105_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool105_14L : List (List N) := [[1, 2, 4, 7]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool105_14 : pool 105 true 4 = Pool105_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool105_15L : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 13], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool105_15 : pool 105 true 5 = Pool105_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids105 : List Nat := [38806, 104086, 33592982, 137110, 138902, 153238, 202390, 661142, 4331158, 33691286, 67245718, 2147620502, 8394646, 8396438, 8459926, 8918678, 41948822, 2155878038, 16783254, 16785046, 16848534, 17307286, 50337430, 2164266646, 134223766, 134225558, 134231702, 134289046, 134747798, 136320662, 167777942, 402658966, 2281707158, 395158, 403094, 33949334, 268830358, 1181590, 1183382, 1189526, 1197718, 34735766, 68290198, 2148664982, 16910230, 16912022, 16918166, 16926358, 16975510, 17434262, 19007126, 21104278, 50464406, 84018838, 285345430, 2164393622, 537003926, 537011862, 537020054, 537069206, 539100822, 541197974, 570558102, 604112534, 805439126, 1073874838, 1073882774, 1073890966, 1073940118, 1075971734, 1078068886, 1107429014, 1140983446, 1342310038, 9439126, 9447062, 42993302, 17827734, 17829526, 17835670, 17893014, 18351766, 19924630, 51381910, 286262934, 2165311126, 135268246, 135270038, 135276182, 135333526, 135792278, 137365142, 168822422, 403703446, 2282751638, 537921430, 537923222, 537929366, 537937558, 537986710, 538445462, 540018326, 542115478, 571475606, 605030038, 806356630, 2685404822, 150996886, 151004822, 151062166, 153093782, 184551062, 419432086, 553650070, 553651862, 553658006, 553666198, 553715350, 554174102, 555746966, 557844118, 587204246, 620758678, 822085270, 2701133462, 1610614678, 1610622614, 1610679958, 1612711574, 1644168854, 1879049878, 151126934, 151134870, 151143062, 184681110, 218235542, 419562134, 1090651030, 1090652822, 1090667158, 1124205206, 1157759638, 3238134422, 151258006, 151265942, 151274134, 184812182, 419693206, 553911190, 553912982, 553919126, 553927318, 553976470, 554435222, 556008086, 558105238, 587465366, 621019798, 822346390, 2701394582, 1610875798, 1610883734, 1610891926, 1644429974, 1879310998, 687866774, 687882902, 687932054, 692060822, 721420950, 754975382, 1224737686, 1224745622, 1224753814, 1224802966, 1226834582, 1228931734, 1258291862, 1291846294, 1493172886, 1761608086, 1795162262, 169622, 16815766, 398998, 8525462, 16914070, 134354582, 1073878678, 25171606, 142612118, 151000726, 671094422, 17172118, 537265814, 17958550, 135399062, 1074923158, 151127702, 553780886, 1090651798, 1610745494, 26216086, 152045206, 554698390, 672138902, 1611662998, 687867542, 1627391638, 687997590, 1224868502, 688128662, 1627652758, 1761608342]
def ts105 : List Nat := [1526406872092677412414377926629525963251170272789184832, 1241972075180451240861570753342027336355133489077076294, 1291214591098612429609995857633520297743032605734388037, 1378293864699329011598606145473369351724265912248353091, 1530804487568174846533248043246226578850134311142214144, 1530900852477891055175872160316646010690936063784440064, 1526455054547535516735689985164735679171571149110297120, 1529451041471011278576686140956149044131415009773801504, 1529306494106436965612749965350519896370212380810463296, 1387233643014898192800282554312399730683396617917747235, 1291359138463186742573932033239149445504235234697724453, 1385783832008018416201096534951902764123875563907109123, 1287009705442547412776373975157658545825672072665811461, 1239072453166691687663198714621033403236091381055801414, 1529451041470651589138000817434821166173696549439606816, 1387233643014538503361597230791071852725678157583552547, 1530804487567815157094562719724898700892415850808019456, 1291359138462827053135246709717821567546516774363529765, 1526455054547175827297004661643407801213852688776102432, 1287009705442187723337688651636330667867953612331616773, 1282371177692399767612258242343581472666985192373030949, 1238831540892041476617953098423656945676368539116048422, 1386992730740607671193722261636351151081392236312184899, 1238831540892401166056638421944984823634086999450243110, 1385494737278869790273224183740644468601470305980434947, 1241827527815876927897634577736398188593930860113740326, 1286720610713398786848501623946400250303266814739140869, 1530900852477531365737186836795318132733217603450245376, 1529306494106077276174064641829192018412493920476268608, 1386992730740247981755036938115023273123673775977990211, 1291214591098252740171310534112192419785314145400193349, 1526406872092317722975692603108198085293451812454990144, 1282515725056974080576194417949210620428187821336365125, 1239072453166331998224513391099705525278372920721606726, 1286720610713039097409816300425072372345548354404946181, 1241972075180091551422885429820699458397415028742881606, 1378293864698969322159920821952041473766547451914158403, 1378245682244111217838608763416831757846146575593046563, 1234578472781118355463019157412585477838607129726355974, 1385783832007658726762411211430574886166157103572914435, 1385494737278510100834538860219316590643751845646240259, 1241827527815517238458949254215070310636212399779545638, 1282515725057333770014879741470538498385906281670559813, 1282371177692759457050943565864909350624703652707225637, 1378245682244470907277294086938159635803865035927241251, 1234578472781478044901704480933913355796325590060550662, 1234482107871761836259080363863493923955523837418328326, 1234482107871402146820395040342166045997805377084133638]
def Block (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Block ids ts l refs) := by
  unfold Block; infer_instance
theorem combine {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Block ids ts l r) (b : Block ids ts k s) : Block ids ts (l ++ k) (r ++ s) := by
  unfold Block
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_0L : List (List N) := [[9, 10, 12, 15], [9, 10, 12, 17], [9, 10, 12, 18], [9, 10, 12, 20], [9, 10, 12, 23], [9, 10, 12, 24], [9, 10, 12, 27], [9, 10, 12, 29], [9, 10, 12, 30], [9, 10, 15, 17], [9, 10, 15, 18], [9, 10, 15, 20], [9, 10, 15, 23], [9, 10, 15, 24], [9, 10, 15, 27], [9, 10, 15, 29], [9, 10, 15, 30], [9, 10, 17, 18], [9, 10, 17, 20], [9, 10, 17, 23], [9, 10, 17, 24], [9, 10, 17, 27], [9, 10, 17, 29], [9, 10, 17, 30], [9, 10, 18, 20], [9, 10, 18, 23], [9, 10, 18, 24], [9, 10, 18, 27], [9, 10, 18, 29], [9, 10, 18, 30], [9, 10, 20, 23], [9, 10, 20, 24], [9, 10, 20, 27], [9, 10, 20, 29], [9, 10, 20, 30], [9, 10, 23, 24], [9, 10, 23, 27], [9, 10, 23, 29], [9, 10, 23, 30], [9, 10, 24, 27], [9, 10, 24, 29], [9, 10, 24, 30], [9, 10, 27, 29], [9, 10, 27, 30], [9, 10, 29, 30], [9, 12, 15, 17], [9, 12, 15, 18], [9, 12, 15, 20], [9, 12, 15, 23], [9, 12, 15, 24], [9, 12, 15, 27], [9, 12, 15, 29], [9, 12, 15, 30], [9, 12, 17, 18], [9, 12, 17, 20], [9, 12, 17, 23], [9, 12, 17, 24], [9, 12, 17, 27], [9, 12, 17, 29], [9, 12, 17, 30], [9, 12, 18, 20], [9, 12, 18, 23], [9, 12, 18, 24], [9, 12, 18, 27], [9, 12, 18, 29], [9, 12, 18, 30], [9, 12, 20, 23], [9, 12, 20, 24], [9, 12, 20, 27], [9, 12, 20, 29]]
def Chop4_0R : List Nat := [0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 4, 5, 4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 6, 7, 6, 6, 6, 7, 6, 6, 7, 6, 6, 6, 0, 0, 8, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 7, 8, 0, 0, 7, 8, 0, 4, 6, 0, 0, 0, 7, 8, 0, 0, 7, 8, 0, 4, 6, 0, 0, 7, 7, 5, 7, 7, 7, 5, 7, 5, 7, 7, 7, 8, 4, 8, 8, 8, 4, 8, 8, 4, 8, 8, 8, 0, 6, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 9, 10, 10, 10, 9, 10, 10, 10, 10, 9, 10, 10, 11, 12, 12, 12, 11, 12, 12, 12, 11, 12, 12, 12, 9, 1, 1, 13, 9, 1, 1, 13, 10, 12, 1, 1, 1, 1, 1, 13, 1, 1, 1, 13, 1, 13, 1, 1, 9, 9, 9, 11, 9, 9, 9, 11, 9, 11, 9, 9, 9, 1, 1, 13, 9, 1, 1, 13, 10, 12, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 12, 13, 13, 13, 12, 13, 13, 13, 13, 12, 13, 13, 7, 9, 9, 7, 14, 15, 15, 14, 15, 14, 14, 15, 5, 5, 5, 5, 16, 16, 16, 16, 16, 5, 16, 16, 9, 9, 9, 9, 17, 17, 17, 17, 17, 9, 17, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 5, 9, 9, 9, 9, 9, 5, 9, 5, 9, 9, 9, 5, 9, 9, 9, 9, 9, 5, 9, 7, 7, 7, 7, 18, 18, 18, 18, 7, 18, 18, 18, 11, 11, 11, 11, 19, 19, 19, 19, 11, 19, 19, 19, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 11, 7, 7, 7, 11, 7, 7, 7, 7, 7, 11, 7, 11, 7, 7, 7, 11, 7, 7, 7, 7, 7, 11, 7, 9, 9, 7, 20, 21, 21, 20, 9, 7, 20, 21, 7, 7, 5, 7, 7, 7, 5, 7, 5, 7, 7, 7, 7, 7, 5, 7, 7, 7, 5, 7, 5, 7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 11, 9, 9, 9, 11, 9, 11, 9, 9, 9, 9, 9, 11, 9, 9, 9, 11, 9, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 9, 9, 7, 7, 9, 9, 7, 9, 7, 7, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 9, 9, 7, 7, 9, 9, 7, 9, 7, 7, 9, 22, 2, 2, 2, 22, 2, 2, 2, 2, 2, 22, 2, 22, 2, 2, 23, 22, 2, 2, 23, 2, 2, 24, 25, 24, 24, 24, 26, 24, 24, 24, 26, 24, 24, 24, 26, 25, 25, 25, 23, 25, 25, 25, 23, 25, 25, 23, 25, 22, 22, 22, 24, 22, 22, 22, 24, 22, 22, 24, 22, 2, 2, 2, 25, 2, 2, 2, 25, 2, 2, 2, 25, 22, 2, 2, 23, 22, 2, 2, 23, 2, 2, 24, 25, 26, 23, 23, 23, 26, 23, 23, 23, 23, 23, 26, 23, 4, 4, 4, 4, 27, 27, 27, 27, 4, 27, 4, 4, 8, 22, 22, 8, 28, 29, 29, 28, 29, 28, 28, 29, 22, 22, 22, 22, 30, 30, 30, 30, 30, 30, 22, 30, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 22, 22, 22, 4, 22, 22, 22, 22, 4, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 4, 22, 22, 22, 4, 22, 22, 22, 22, 4, 22, 22, 8, 8, 8, 8, 31, 31, 31, 31, 8, 31, 31, 31, 8, 22, 22, 8, 32, 33, 33, 32, 22, 32, 8, 33, 8, 4, 8, 8, 8, 4, 8, 8, 4, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 8, 8, 8, 4, 8, 8, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24, 24, 24, 24, 34, 34, 34, 34, 24, 24, 24, 34, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24, 8, 8, 8, 24, 8, 8, 8, 8, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_0 : Block ids105 ts105 (Chop4_0L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_0R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_70L : List (List N) := [[9, 12, 20, 30], [9, 12, 23, 24], [9, 12, 23, 27], [9, 12, 23, 29], [9, 12, 23, 30], [9, 12, 24, 27], [9, 12, 24, 29], [9, 12, 24, 30], [9, 12, 27, 29], [9, 12, 27, 30], [9, 12, 29, 30], [9, 15, 17, 18], [9, 15, 17, 20], [9, 15, 17, 23], [9, 15, 17, 24], [9, 15, 17, 27], [9, 15, 17, 29], [9, 15, 17, 30], [9, 15, 18, 20], [9, 15, 18, 23], [9, 15, 18, 24], [9, 15, 18, 27], [9, 15, 18, 29], [9, 15, 18, 30], [9, 15, 20, 23], [9, 15, 20, 24], [9, 15, 20, 27], [9, 15, 20, 29], [9, 15, 20, 30], [9, 15, 23, 24], [9, 15, 23, 27], [9, 15, 23, 29], [9, 15, 23, 30], [9, 15, 24, 27], [9, 15, 24, 29], [9, 15, 24, 30], [9, 15, 27, 29], [9, 15, 27, 30], [9, 15, 29, 30], [9, 17, 18, 20], [9, 17, 18, 23], [9, 17, 18, 24], [9, 17, 18, 27], [9, 17, 18, 29], [9, 17, 18, 30], [9, 17, 20, 23], [9, 17, 20, 24], [9, 17, 20, 27], [9, 17, 20, 29], [9, 17, 20, 30], [9, 17, 23, 24], [9, 17, 23, 27], [9, 17, 23, 29], [9, 17, 23, 30], [9, 17, 24, 27], [9, 17, 24, 29], [9, 17, 24, 30], [9, 17, 27, 29], [9, 17, 27, 30], [9, 17, 29, 30], [9, 18, 20, 23], [9, 18, 20, 24], [9, 18, 20, 27], [9, 18, 20, 29], [9, 18, 20, 30], [9, 18, 23, 24], [9, 18, 23, 27], [9, 18, 23, 29], [9, 18, 23, 30], [9, 18, 24, 27]]
def Chop4_70R : List Nat := [8, 8, 24, 8, 8, 8, 24, 8, 8, 8, 8, 24, 22, 22, 22, 24, 22, 22, 22, 24, 22, 22, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 22, 22, 22, 24, 22, 22, 24, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 22, 22, 8, 8, 22, 22, 8, 22, 8, 8, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 8, 22, 22, 8, 8, 22, 22, 8, 22, 8, 8, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 10, 10, 10, 10, 15, 15, 15, 15, 10, 15, 10, 10, 2, 2, 2, 2, 29, 29, 29, 29, 2, 2, 29, 2, 2, 1, 2, 1, 30, 35, 30, 35, 30, 35, 30, 35, 2, 10, 2, 2, 2, 10, 2, 2, 2, 10, 2, 2, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 10, 2, 2, 2, 10, 2, 2, 2, 1, 2, 1, 31, 36, 31, 36, 2, 36, 31, 1, 1, 1, 1, 1, 33, 33, 33, 33, 1, 33, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 1, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 25, 25, 25, 21, 21, 21, 21, 25, 25, 21, 25, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 25, 2, 2, 2, 25, 2, 2, 2, 25, 2, 2, 2, 25, 2, 2, 2, 25, 2, 2, 2, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1, 25, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 16, 27, 16, 16, 16, 27, 16, 16, 16, 27, 16, 16, 15, 17, 17, 17, 15, 17, 17, 17, 17, 15, 17, 17, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 27, 15, 15, 15, 27, 15, 15, 15, 15, 15, 27, 15, 27, 15, 15, 15, 27, 15, 15, 15, 15, 15, 27, 15, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 29, 30, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 29, 29, 29, 16, 29, 29, 29, 29, 16, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 16, 29, 29, 29, 16, 29, 29, 29, 29, 16, 29, 29, 30, 17, 30, 30, 30, 17, 30, 30, 30, 17, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 17, 30, 30, 30, 17, 30, 30, 30, 17, 30, 30, 5, 9, 9, 9, 27, 15, 15, 15, 15, 15, 27, 15, 4, 22, 22, 22, 16, 29, 29, 29, 29, 16, 29, 29, 4, 5, 4, 4, 16, 27, 16, 16, 16, 27, 16, 16, 2, 10, 2, 2, 30, 17, 30, 30, 30, 17, 30, 30, 9, 10, 10, 10, 15, 17, 17, 17, 17, 15, 17, 17, 22, 2, 2, 2, 29, 30, 30, 30, 30, 30, 29, 30, 36, 32, 20, 36, 36, 32, 20, 36, 36, 36, 37, 38, 31, 18, 31, 31, 31, 18, 31, 31, 31, 18, 31, 31, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 18, 31, 31, 31, 18, 31, 31, 31, 18, 31, 31, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 33, 33, 33, 19, 33, 33, 33, 33, 19, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 19, 33, 33, 33, 19, 33, 33, 33, 33, 19, 33, 33, 5, 9, 9, 9, 14, 39, 14, 14, 9, 14, 14, 9]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_70 : Block ids105 ts105 (Chop4_70L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_70R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_140L : List (List N) := [[9, 18, 24, 29], [9, 18, 24, 30], [9, 18, 27, 29], [9, 18, 27, 30], [9, 18, 29, 30], [9, 20, 23, 24], [9, 20, 23, 27], [9, 20, 23, 29], [9, 20, 23, 30], [9, 20, 24, 27], [9, 20, 24, 29], [9, 20, 24, 30], [9, 20, 27, 29], [9, 20, 27, 30], [9, 20, 29, 30], [9, 23, 24, 27], [9, 23, 24, 29], [9, 23, 24, 30], [9, 23, 27, 29], [9, 23, 27, 30], [9, 23, 29, 30], [9, 24, 27, 29], [9, 24, 27, 30], [9, 24, 29, 30], [9, 27, 29, 30], [10, 12, 15, 17], [10, 12, 15, 18], [10, 12, 15, 20], [10, 12, 15, 23], [10, 12, 15, 24], [10, 12, 15, 27], [10, 12, 15, 29], [10, 12, 15, 30], [10, 12, 17, 18], [10, 12, 17, 20], [10, 12, 17, 23], [10, 12, 17, 24], [10, 12, 17, 27], [10, 12, 17, 29], [10, 12, 17, 30], [10, 12, 18, 20], [10, 12, 18, 23], [10, 12, 18, 24], [10, 12, 18, 27], [10, 12, 18, 29], [10, 12, 18, 30], [10, 12, 20, 23], [10, 12, 20, 24], [10, 12, 20, 27], [10, 12, 20, 29], [10, 12, 20, 30], [10, 12, 23, 24], [10, 12, 23, 27], [10, 12, 23, 29], [10, 12, 23, 30], [10, 12, 24, 27], [10, 12, 24, 29], [10, 12, 24, 30], [10, 12, 27, 29], [10, 12, 27, 30], [10, 12, 29, 30], [10, 15, 17, 18], [10, 15, 17, 20], [10, 15, 17, 23], [10, 15, 17, 24], [10, 15, 17, 27], [10, 15, 17, 29], [10, 15, 17, 30], [10, 15, 18, 20], [10, 15, 18, 23]]
def Chop4_140R : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 5, 9, 9, 9, 14, 39, 14, 14, 9, 14, 14, 9, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 34, 21, 21, 21, 34, 21, 21, 21, 21, 21, 34, 21, 34, 21, 21, 21, 34, 21, 21, 21, 21, 21, 34, 21, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 22, 22, 22, 28, 28, 40, 28, 22, 28, 28, 22, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 4, 22, 22, 22, 28, 28, 40, 28, 22, 28, 28, 22, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 35, 35, 41, 35, 2, 35, 2, 35, 2, 10, 2, 2, 35, 35, 41, 35, 2, 35, 2, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 4, 10, 2, 2, 4, 10, 2, 2, 2, 9, 22, 2, 5, 9, 9, 9, 5, 9, 9, 9, 9, 9, 5, 9, 4, 22, 22, 22, 4, 22, 22, 22, 22, 4, 22, 22, 2, 10, 2, 2, 2, 10, 2, 2, 2, 10, 2, 2, 3, 42, 43, 3, 3, 42, 43, 3, 3, 3, 44, 45, 3, 42, 3, 3, 3, 42, 3, 3, 3, 3, 3, 42, 44, 44, 43, 44, 44, 44, 43, 44, 44, 44, 44, 43, 45, 45, 46, 45, 45, 45, 46, 45, 45, 45, 46, 45, 3, 3, 44, 3, 3, 3, 44, 3, 3, 3, 44, 3, 42, 42, 45, 42, 42, 42, 45, 42, 42, 42, 42, 45, 43, 46, 43, 43, 43, 46, 43, 43, 43, 43, 43, 46, 3, 42, 43, 3, 3, 42, 43, 3, 3, 3, 44, 45, 6, 6, 6, 6, 14, 14, 14, 14, 14, 6, 6, 6, 0, 0, 0, 0, 28, 28, 28, 28, 28, 0, 0, 0, 0, 3, 0, 3, 30, 35, 30, 35, 30, 3, 0, 35, 0, 6, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 3, 0, 3, 31, 36, 31, 36, 31, 36, 31, 36, 3, 3, 3, 3, 32, 32, 32, 32, 3, 3, 3, 32, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 6, 3, 3, 3, 6, 3, 3, 3, 6, 3, 3, 3, 6, 3, 3, 3, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 44, 44, 44, 44, 20, 20, 20, 20, 44, 44, 44, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 0, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 3, 3, 44, 3, 3, 3, 44, 3, 3, 3, 44, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 3, 3, 44, 3, 3, 3, 44, 3, 3, 3, 44, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 12, 12, 12, 12, 39, 39, 39, 39, 39, 12, 12, 12, 42, 13, 13, 42, 28, 29, 29, 28, 29, 42, 28, 13, 13, 13, 13, 13, 35, 35, 35, 35, 35, 13, 35, 35, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 12, 13, 13, 13, 13, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 13, 13, 13, 12, 13, 13, 13, 13, 12, 13, 13, 42, 42, 42, 42, 36, 36, 36, 36, 36, 36, 36, 42, 42, 13, 13, 42, 32, 33, 33, 32, 33, 32, 32, 33]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_140 : Block ids105 ts105 (Chop4_140L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_140R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_210L : List (List N) := [[10, 15, 18, 24], [10, 15, 18, 27], [10, 15, 18, 29], [10, 15, 18, 30], [10, 15, 20, 23], [10, 15, 20, 24], [10, 15, 20, 27], [10, 15, 20, 29], [10, 15, 20, 30], [10, 15, 23, 24], [10, 15, 23, 27], [10, 15, 23, 29], [10, 15, 23, 30], [10, 15, 24, 27], [10, 15, 24, 29], [10, 15, 24, 30], [10, 15, 27, 29], [10, 15, 27, 30], [10, 15, 29, 30], [10, 17, 18, 20], [10, 17, 18, 23], [10, 17, 18, 24], [10, 17, 18, 27], [10, 17, 18, 29], [10, 17, 18, 30], [10, 17, 20, 23], [10, 17, 20, 24], [10, 17, 20, 27], [10, 17, 20, 29], [10, 17, 20, 30], [10, 17, 23, 24], [10, 17, 23, 27], [10, 17, 23, 29], [10, 17, 23, 30], [10, 17, 24, 27], [10, 17, 24, 29], [10, 17, 24, 30], [10, 17, 27, 29], [10, 17, 27, 30], [10, 17, 29, 30], [10, 18, 20, 23], [10, 18, 20, 24], [10, 18, 20, 27], [10, 18, 20, 29], [10, 18, 20, 30], [10, 18, 23, 24], [10, 18, 23, 27], [10, 18, 23, 29], [10, 18, 23, 30], [10, 18, 24, 27], [10, 18, 24, 29], [10, 18, 24, 30], [10, 18, 27, 29], [10, 18, 27, 30], [10, 18, 29, 30], [10, 20, 23, 24], [10, 20, 23, 27], [10, 20, 23, 29], [10, 20, 23, 30], [10, 20, 24, 27], [10, 20, 24, 29], [10, 20, 24, 30], [10, 20, 27, 29], [10, 20, 27, 30], [10, 20, 29, 30], [10, 23, 24, 27], [10, 23, 24, 29], [10, 23, 24, 30], [10, 23, 27, 29], [10, 23, 27, 30]]
def Chop4_210R : List Nat := [42, 12, 42, 42, 42, 12, 42, 42, 12, 42, 42, 42, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 42, 12, 42, 42, 42, 12, 42, 42, 12, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 45, 45, 45, 45, 47, 47, 47, 47, 45, 45, 47, 45, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 45, 42, 42, 42, 45, 42, 42, 42, 42, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 42, 42, 45, 42, 42, 42, 45, 42, 42, 42, 42, 45, 13, 13, 13, 45, 13, 13, 13, 45, 13, 13, 45, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 45, 13, 13, 13, 45, 13, 13, 45, 13, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 42, 13, 13, 42, 42, 13, 13, 42, 13, 42, 42, 13, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 42, 13, 13, 42, 42, 13, 13, 42, 13, 42, 42, 13, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 18, 14, 18, 18, 18, 14, 18, 18, 14, 18, 18, 18, 39, 19, 19, 19, 39, 19, 19, 19, 39, 19, 19, 19, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 14, 39, 14, 14, 14, 39, 14, 14, 14, 14, 14, 39, 14, 39, 14, 14, 14, 39, 14, 14, 14, 14, 14, 39, 29, 30, 30, 21, 29, 30, 30, 21, 30, 30, 40, 41, 28, 16, 28, 28, 28, 16, 28, 28, 16, 28, 28, 28, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 28, 16, 28, 28, 28, 16, 28, 28, 16, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 35, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 7, 11, 7, 7, 27, 15, 15, 15, 15, 7, 7, 15, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 11, 7, 7, 27, 15, 15, 15, 15, 7, 7, 15, 36, 32, 36, 36, 36, 32, 36, 36, 36, 36, 36, 32, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 36, 36, 36, 18, 36, 36, 36, 18, 36, 36, 36, 18, 36, 36, 36, 18, 36, 36, 36, 18, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 32, 19, 32, 32, 32, 19, 32, 32, 19, 32, 32, 32, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 32, 19, 32, 32, 32, 19, 32, 32, 19, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 7, 11, 7, 7, 14, 39, 14, 14, 14, 14, 14, 39, 6, 7, 6, 6, 18, 14, 18, 18, 14, 18, 18, 18, 6, 3, 3, 3, 18, 36, 36, 36, 18, 36, 36, 36, 11, 12, 12, 12, 39, 19, 19, 19, 39, 19, 19, 19, 42, 12, 42, 42, 32, 19, 32, 32, 19, 32, 32, 32, 3, 42, 3, 3, 36, 32, 36, 36, 36, 36, 36, 32, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 20, 47, 20, 20, 20, 47, 20, 20, 20, 20, 20, 47, 20, 47, 20, 20, 20, 47, 20, 20, 20, 20, 20, 47, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 6, 3, 3, 3, 31, 31, 31, 37, 31, 3, 31, 3, 6, 3, 3, 3, 31, 31, 31, 37, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 42, 12, 42, 42, 33, 33, 33, 38, 33, 42, 42, 33, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 42, 12, 42, 42, 33, 33, 33, 38, 33, 42, 42, 33]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_210 : Block ids105 ts105 (Chop4_210L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_210R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_280L : List (List N) := [[10, 23, 29, 30], [10, 24, 27, 29], [10, 24, 27, 30], [10, 24, 29, 30], [10, 27, 29, 30], [12, 15, 17, 18], [12, 15, 17, 20], [12, 15, 17, 23], [12, 15, 17, 24], [12, 15, 17, 27], [12, 15, 17, 29], [12, 15, 17, 30], [12, 15, 18, 20], [12, 15, 18, 23], [12, 15, 18, 24], [12, 15, 18, 27], [12, 15, 18, 29], [12, 15, 18, 30], [12, 15, 20, 23], [12, 15, 20, 24], [12, 15, 20, 27], [12, 15, 20, 29], [12, 15, 20, 30], [12, 15, 23, 24], [12, 15, 23, 27], [12, 15, 23, 29], [12, 15, 23, 30], [12, 15, 24, 27], [12, 15, 24, 29], [12, 15, 24, 30], [12, 15, 27, 29], [12, 15, 27, 30], [12, 15, 29, 30], [12, 17, 18, 20], [12, 17, 18, 23], [12, 17, 18, 24], [12, 17, 18, 27], [12, 17, 18, 29], [12, 17, 18, 30], [12, 17, 20, 23], [12, 17, 20, 24], [12, 17, 20, 27], [12, 17, 20, 29], [12, 17, 20, 30], [12, 17, 23, 24], [12, 17, 23, 27], [12, 17, 23, 29], [12, 17, 23, 30], [12, 17, 24, 27], [12, 17, 24, 29], [12, 17, 24, 30], [12, 17, 27, 29], [12, 17, 27, 30], [12, 17, 29, 30], [12, 18, 20, 23], [12, 18, 20, 24], [12, 18, 20, 27], [12, 18, 20, 29], [12, 18, 20, 30], [12, 18, 23, 24], [12, 18, 23, 27], [12, 18, 23, 29], [12, 18, 23, 30], [12, 18, 24, 27], [12, 18, 24, 29], [12, 18, 24, 30], [12, 18, 27, 29], [12, 18, 27, 30], [12, 18, 29, 30], [12, 20, 23, 24]]
def Chop4_280R : List Nat := [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 7, 11, 7, 7, 7, 11, 7, 7, 7, 7, 7, 11, 6, 12, 3, 3, 6, 12, 3, 3, 7, 3, 3, 42, 6, 3, 3, 3, 6, 3, 3, 3, 6, 3, 3, 3, 42, 12, 42, 42, 42, 12, 42, 42, 12, 42, 42, 42, 43, 23, 23, 43, 14, 15, 15, 14, 15, 14, 43, 23, 26, 26, 26, 26, 40, 40, 40, 40, 40, 40, 40, 26, 23, 23, 23, 23, 41, 41, 41, 41, 41, 41, 23, 41, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 23, 23, 23, 26, 23, 23, 23, 23, 23, 26, 23, 26, 23, 23, 23, 26, 23, 23, 23, 23, 23, 26, 23, 43, 43, 43, 43, 37, 37, 37, 37, 37, 37, 37, 43, 46, 46, 46, 46, 38, 38, 38, 38, 38, 38, 46, 38, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 43, 46, 43, 43, 43, 46, 43, 43, 43, 43, 43, 46, 43, 46, 43, 43, 43, 46, 43, 43, 43, 43, 43, 46, 43, 23, 23, 43, 20, 21, 21, 20, 21, 20, 20, 21, 43, 43, 26, 43, 43, 43, 26, 43, 26, 43, 43, 43, 43, 43, 26, 43, 43, 43, 26, 43, 26, 43, 43, 43, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 23, 23, 23, 46, 23, 23, 23, 46, 23, 46, 23, 23, 23, 23, 23, 46, 23, 23, 23, 46, 23, 46, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 43, 23, 23, 43, 43, 23, 23, 43, 23, 43, 43, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 43, 23, 23, 43, 43, 23, 23, 43, 23, 43, 43, 23, 31, 31, 28, 31, 31, 31, 28, 31, 28, 31, 31, 31, 15, 35, 35, 33, 15, 35, 35, 33, 17, 19, 35, 35, 14, 14, 27, 14, 14, 14, 27, 14, 27, 14, 14, 14, 14, 14, 27, 14, 14, 14, 27, 14, 27, 14, 14, 14, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 40, 40, 40, 34, 40, 40, 40, 34, 40, 40, 40, 34, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 40, 28, 28, 28, 40, 28, 28, 28, 28, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 28, 28, 40, 28, 28, 28, 40, 28, 28, 28, 28, 40, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 41, 30, 30, 30, 41, 30, 30, 30, 41, 30, 30, 30, 41, 30, 30, 30, 41, 30, 30, 30, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 29, 29, 29, 29, 8, 8, 29, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 8, 8, 24, 8, 16, 29, 29, 29, 29, 8, 8, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 37, 37, 20, 37, 37, 37, 20, 37, 37, 37, 37, 20, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 38, 32, 32, 32, 38, 32, 32, 32, 32, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 32, 32, 38, 32, 32, 32, 38, 32, 32, 32, 32, 38, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 18, 36, 36, 36, 0, 36, 0, 36, 0, 0, 0, 44, 18, 36, 36, 36, 0, 36, 0, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 20, 20, 34, 20, 20, 20, 34, 20, 34, 20, 20, 20]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_280 : Block ids105 ts105 (Chop4_280L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_280R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_350L : List (List N) := [[12, 20, 23, 27], [12, 20, 23, 29], [12, 20, 23, 30], [12, 20, 24, 27], [12, 20, 24, 29], [12, 20, 24, 30], [12, 20, 27, 29], [12, 20, 27, 30], [12, 20, 29, 30], [12, 23, 24, 27], [12, 23, 24, 29], [12, 23, 24, 30], [12, 23, 27, 29], [12, 23, 27, 30], [12, 23, 29, 30], [12, 24, 27, 29], [12, 24, 27, 30], [12, 24, 29, 30], [12, 27, 29, 30], [15, 17, 18, 20], [15, 17, 18, 23], [15, 17, 18, 24], [15, 17, 18, 27], [15, 17, 18, 29], [15, 17, 18, 30], [15, 17, 20, 23], [15, 17, 20, 24], [15, 17, 20, 27], [15, 17, 20, 29], [15, 17, 20, 30], [15, 17, 23, 24], [15, 17, 23, 27], [15, 17, 23, 29], [15, 17, 23, 30], [15, 17, 24, 27], [15, 17, 24, 29], [15, 17, 24, 30], [15, 17, 27, 29], [15, 17, 27, 30], [15, 17, 29, 30], [15, 18, 20, 23], [15, 18, 20, 24], [15, 18, 20, 27], [15, 18, 20, 29], [15, 18, 20, 30], [15, 18, 23, 24], [15, 18, 23, 27], [15, 18, 23, 29], [15, 18, 23, 30], [15, 18, 24, 27], [15, 18, 24, 29], [15, 18, 24, 30], [15, 18, 27, 29], [15, 18, 27, 30], [15, 18, 29, 30], [15, 20, 23, 24], [15, 20, 23, 27], [15, 20, 23, 29], [15, 20, 23, 30], [15, 20, 24, 27], [15, 20, 24, 29], [15, 20, 24, 30], [15, 20, 27, 29], [15, 20, 27, 30], [15, 20, 29, 30], [15, 23, 24, 27], [15, 23, 24, 29], [15, 23, 24, 30], [15, 23, 27, 29], [15, 23, 27, 30]]
def Chop4_350R : List Nat := [20, 20, 34, 20, 20, 20, 34, 20, 34, 20, 20, 20, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 8, 0, 31, 31, 28, 31, 28, 31, 31, 31, 8, 8, 24, 8, 28, 28, 40, 28, 28, 28, 28, 40, 0, 0, 0, 44, 31, 31, 31, 37, 31, 31, 31, 37, 24, 24, 24, 26, 40, 40, 40, 34, 40, 40, 40, 34, 44, 44, 43, 44, 37, 37, 20, 37, 37, 37, 37, 20, 43, 43, 26, 43, 20, 20, 34, 20, 34, 20, 20, 20, 43, 43, 26, 43, 21, 21, 21, 47, 21, 43, 43, 21, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 43, 43, 26, 43, 21, 21, 21, 47, 21, 43, 43, 21, 8, 8, 24, 8, 8, 8, 24, 8, 8, 8, 8, 24, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 0, 44, 0, 0, 24, 44, 0, 0, 24, 44, 8, 0, 0, 43, 43, 43, 26, 43, 43, 43, 26, 43, 26, 43, 43, 43, 31, 14, 28, 31, 31, 14, 28, 31, 16, 18, 31, 31, 35, 35, 35, 33, 35, 35, 35, 33, 35, 33, 35, 35, 15, 15, 15, 39, 15, 15, 15, 39, 15, 39, 15, 15, 15, 15, 15, 39, 15, 15, 15, 39, 15, 39, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 21, 41, 41, 41, 21, 41, 41, 21, 41, 29, 29, 29, 40, 29, 29, 29, 40, 29, 29, 40, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 40, 29, 29, 29, 40, 29, 29, 40, 29, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 35, 35, 41, 35, 35, 35, 41, 35, 35, 35, 41, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 35, 35, 41, 35, 35, 35, 41, 35, 35, 35, 41, 35, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 1, 1, 25, 1, 30, 17, 30, 30, 30, 1, 30, 1, 1, 1, 25, 1, 30, 17, 30, 30, 30, 1, 30, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 38, 38, 47, 38, 38, 38, 47, 38, 38, 38, 47, 38, 36, 36, 37, 36, 36, 36, 37, 36, 36, 36, 37, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 36, 36, 37, 36, 36, 36, 37, 36, 36, 36, 37, 36, 33, 33, 33, 38, 33, 33, 33, 38, 33, 33, 38, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 38, 33, 33, 33, 38, 33, 33, 38, 33, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 13, 13, 13, 45, 32, 19, 32, 32, 13, 32, 32, 13, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 45, 32, 19, 32, 32, 13, 32, 32, 13, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 21, 21, 21, 47, 21, 21, 21, 47, 21, 47, 21, 21, 21, 21, 21, 47, 21, 21, 21, 47, 21, 47, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 23, 23, 23, 46, 20, 20, 34, 20, 23, 20, 20, 23, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 23, 23, 23, 46, 20, 20, 34, 20, 23, 20, 20, 23, 1, 1, 1, 13, 35, 35, 35, 33, 35, 33, 35, 35, 25, 25, 25, 23, 41, 41, 41, 21, 41, 41, 21, 41, 45, 45, 46, 45, 38, 38, 47, 38, 38, 38, 47, 38, 1, 1, 25, 1, 35, 35, 41, 35, 35, 35, 41, 35, 13, 13, 13, 45, 33, 33, 33, 38, 33, 33, 38, 33]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_350 : Block ids105 ts105 (Chop4_350L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_350R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_420L : List (List N) := [[15, 23, 29, 30], [15, 24, 27, 29], [15, 24, 27, 30], [15, 24, 29, 30], [15, 27, 29, 30], [17, 18, 20, 23], [17, 18, 20, 24], [17, 18, 20, 27], [17, 18, 20, 29], [17, 18, 20, 30], [17, 18, 23, 24], [17, 18, 23, 27], [17, 18, 23, 29], [17, 18, 23, 30], [17, 18, 24, 27], [17, 18, 24, 29], [17, 18, 24, 30], [17, 18, 27, 29], [17, 18, 27, 30], [17, 18, 29, 30], [17, 20, 23, 24], [17, 20, 23, 27], [17, 20, 23, 29], [17, 20, 23, 30], [17, 20, 24, 27], [17, 20, 24, 29], [17, 20, 24, 30], [17, 20, 27, 29], [17, 20, 27, 30], [17, 20, 29, 30], [17, 23, 24, 27], [17, 23, 24, 29], [17, 23, 24, 30], [17, 23, 27, 29], [17, 23, 27, 30], [17, 23, 29, 30], [17, 24, 27, 29], [17, 24, 27, 30], [17, 24, 29, 30], [17, 27, 29, 30], [18, 20, 23, 24], [18, 20, 23, 27], [18, 20, 23, 29], [18, 20, 23, 30], [18, 20, 24, 27], [18, 20, 24, 29], [18, 20, 24, 30], [18, 20, 27, 29], [18, 20, 27, 30], [18, 20, 29, 30], [18, 23, 24, 27], [18, 23, 24, 29], [18, 23, 24, 30], [18, 23, 27, 29], [18, 23, 27, 30], [18, 23, 29, 30], [18, 24, 27, 29], [18, 24, 27, 30], [18, 24, 29, 30], [18, 27, 29, 30], [20, 23, 24, 27], [20, 23, 24, 29], [20, 23, 24, 30], [20, 23, 27, 29], [20, 23, 27, 30], [20, 23, 29, 30], [20, 24, 27, 29], [20, 24, 27, 30], [20, 24, 29, 30], [20, 27, 29, 30]]
def Chop4_420R : List Nat := [23, 23, 23, 46, 21, 21, 21, 47, 21, 47, 21, 21, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1, 25, 1, 13, 13, 13, 45, 13, 13, 13, 45, 13, 13, 45, 13, 23, 23, 23, 46, 23, 23, 23, 46, 23, 46, 23, 23, 1, 1, 25, 45, 1, 1, 25, 45, 1, 13, 23, 1, 31, 35, 30, 36, 31, 35, 30, 36, 30, 36, 31, 35, 31, 14, 28, 31, 31, 14, 28, 31, 16, 18, 31, 31, 14, 14, 27, 14, 14, 14, 27, 14, 27, 14, 14, 14, 28, 16, 28, 28, 28, 16, 28, 28, 16, 28, 28, 28, 31, 18, 31, 31, 31, 18, 31, 31, 31, 18, 31, 31, 15, 15, 15, 39, 15, 15, 15, 39, 15, 39, 15, 15, 15, 35, 35, 33, 15, 35, 35, 33, 17, 19, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 17, 35, 35, 35, 19, 33, 33, 33, 19, 33, 33, 33, 33, 19, 33, 33, 14, 15, 15, 14, 14, 15, 15, 14, 15, 14, 14, 15, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 14, 15, 15, 14, 14, 15, 15, 14, 15, 14, 14, 15, 29, 29, 29, 40, 29, 29, 29, 40, 29, 29, 40, 29, 30, 30, 30, 41, 30, 30, 30, 41, 30, 30, 30, 41, 29, 30, 30, 21, 29, 30, 30, 21, 30, 30, 40, 41, 34, 21, 21, 21, 34, 21, 21, 21, 21, 21, 34, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 28, 29, 29, 28, 28, 29, 29, 28, 29, 28, 28, 29, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 29, 29, 28, 28, 29, 29, 28, 29, 28, 28, 29, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 30, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 16, 17, 30, 30, 16, 17, 30, 30, 30, 15, 29, 30, 27, 15, 15, 15, 27, 15, 15, 15, 15, 15, 27, 15, 16, 29, 29, 29, 16, 29, 29, 29, 29, 16, 29, 29, 30, 17, 30, 30, 30, 17, 30, 30, 30, 17, 30, 30, 36, 36, 37, 36, 36, 36, 37, 36, 36, 36, 37, 36, 32, 32, 38, 32, 32, 32, 38, 32, 32, 32, 32, 38, 20, 47, 20, 20, 20, 47, 20, 20, 20, 20, 20, 47, 36, 32, 20, 36, 36, 32, 20, 36, 36, 36, 37, 38, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 32, 33, 33, 32, 32, 33, 33, 32, 33, 32, 32, 33, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 32, 33, 33, 32, 32, 33, 33, 32, 33, 32, 32, 33, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 14, 39, 14, 14, 14, 39, 14, 14, 14, 14, 14, 39, 18, 19, 36, 36, 18, 19, 36, 36, 14, 36, 36, 32, 18, 36, 36, 36, 18, 36, 36, 36, 18, 36, 36, 36, 32, 19, 32, 32, 32, 19, 32, 32, 19, 32, 32, 32, 20, 21, 21, 20, 20, 21, 21, 20, 21, 20, 20, 21, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 20, 21, 21, 20, 20, 21, 21, 20, 21, 20, 20, 21, 28, 28, 40, 28, 28, 28, 40, 28, 28, 28, 28, 40, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 31, 37, 31, 31, 40, 37, 31, 31, 40, 37, 28, 31, 31, 20, 20, 20, 34, 20, 20, 20, 34, 20, 34, 20, 20, 20]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_420 : Block ids105 ts105 (Chop4_420L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_420R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop4_490L : List (List N) := [[23, 24, 27, 29], [23, 24, 27, 30], [23, 24, 29, 30], [23, 27, 29, 30], [24, 27, 29, 30]]
def Chop4_490R : List Nat := [35, 35, 41, 35, 35, 35, 41, 35, 35, 35, 41, 35, 33, 33, 33, 38, 33, 33, 33, 38, 33, 33, 38, 33, 21, 21, 21, 47, 21, 21, 21, 47, 21, 47, 21, 21, 35, 35, 41, 38, 35, 35, 41, 38, 35, 33, 21, 35, 0, 1, 2, 3, 31, 35, 30, 36, 30, 36, 31, 35]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_490 : Block ids105 ts105 (Chop4_490L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_490R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Chop5_0L : List (List N) := [[9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20], [9, 10, 12, 15, 23], [9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30], [9, 10, 12, 17, 18], [9, 10, 12, 17, 20], [9, 10, 12, 17, 23], [9, 10, 12, 17, 24], [9, 10, 12, 17, 27], [9, 10, 12, 17, 29], [9, 10, 12, 17, 30], [9, 10, 12, 18, 20], [9, 10, 12, 18, 23], [9, 10, 12, 18, 24], [9, 10, 12, 18, 27], [9, 10, 12, 18, 29], [9, 10, 12, 18, 30], [9, 10, 12, 20, 23], [9, 10, 12, 20, 24], [9, 10, 12, 20, 27], [9, 10, 12, 20, 29], [9, 10, 12, 20, 30], [9, 10, 12, 23, 24], [9, 10, 12, 23, 27], [9, 10, 12, 23, 29], [9, 10, 12, 23, 30], [9, 10, 12, 24, 27], [9, 10, 12, 24, 29], [9, 10, 12, 24, 30], [9, 10, 12, 27, 29], [9, 10, 12, 27, 30], [9, 10, 12, 29, 30], [9, 10, 15, 17, 18], [9, 10, 15, 17, 20], [9, 10, 15, 17, 23], [9, 10, 15, 17, 24], [9, 10, 15, 17, 27], [9, 10, 15, 17, 29], [9, 10, 15, 17, 30], [9, 10, 15, 18, 20], [9, 10, 15, 18, 23], [9, 10, 15, 18, 24], [9, 10, 15, 18, 27], [9, 10, 15, 18, 29], [9, 10, 15, 18, 30], [9, 10, 15, 20, 23], [9, 10, 15, 20, 24], [9, 10, 15, 20, 27], [9, 10, 15, 20, 29], [9, 10, 15, 20, 30], [9, 10, 15, 23, 24], [9, 10, 15, 23, 27], [9, 10, 15, 23, 29], [9, 10, 15, 23, 30], [9, 10, 15, 24, 27], [9, 10, 15, 24, 29], [9, 10, 15, 24, 30], [9, 10, 15, 27, 29], [9, 10, 15, 27, 30], [9, 10, 15, 29, 30], [9, 10, 17, 18, 20], [9, 10, 17, 18, 23], [9, 10, 17, 18, 24], [9, 10, 17, 18, 27], [9, 10, 17, 18, 29], [9, 10, 17, 18, 30], [9, 10, 17, 20, 23], [9, 10, 17, 20, 24], [9, 10, 17, 20, 27], [9, 10, 17, 20, 29], [9, 10, 17, 20, 30], [9, 10, 17, 23, 24], [9, 10, 17, 23, 27], [9, 10, 17, 23, 29], [9, 10, 17, 23, 30], [9, 10, 17, 24, 27], [9, 10, 17, 24, 29], [9, 10, 17, 24, 30], [9, 10, 17, 27, 29], [9, 10, 17, 27, 30], [9, 10, 17, 29, 30], [9, 10, 18, 20, 23], [9, 10, 18, 20, 24], [9, 10, 18, 20, 27], [9, 10, 18, 20, 29], [9, 10, 18, 20, 30], [9, 10, 18, 23, 24], [9, 10, 18, 23, 27], [9, 10, 18, 23, 29], [9, 10, 18, 23, 30], [9, 10, 18, 24, 27], [9, 10, 18, 24, 29], [9, 10, 18, 24, 30], [9, 10, 18, 27, 29], [9, 10, 18, 27, 30], [9, 10, 18, 29, 30], [9, 10, 20, 23, 24], [9, 10, 20, 23, 27], [9, 10, 20, 23, 29], [9, 10, 20, 23, 30], [9, 10, 20, 24, 27], [9, 10, 20, 24, 29], [9, 10, 20, 24, 30], [9, 10, 20, 27, 29], [9, 10, 20, 27, 30], [9, 10, 20, 29, 30], [9, 10, 23, 24, 27], [9, 10, 23, 24, 29], [9, 10, 23, 24, 30], [9, 10, 23, 27, 29], [9, 10, 23, 27, 30], [9, 10, 23, 29, 30], [9, 10, 24, 27, 29], [9, 10, 24, 27, 30], [9, 10, 24, 29, 30], [9, 10, 27, 29, 30], [9, 12, 15, 17, 18], [9, 12, 15, 17, 20], [9, 12, 15, 17, 23], [9, 12, 15, 17, 24], [9, 12, 15, 17, 27], [9, 12, 15, 17, 29], [9, 12, 15, 17, 30], [9, 12, 15, 18, 20], [9, 12, 15, 18, 23], [9, 12, 15, 18, 24], [9, 12, 15, 18, 27], [9, 12, 15, 18, 29], [9, 12, 15, 18, 30], [9, 12, 15, 20, 23], [9, 12, 15, 20, 24], [9, 12, 15, 20, 27], [9, 12, 15, 20, 29], [9, 12, 15, 20, 30], [9, 12, 15, 23, 24], [9, 12, 15, 23, 27], [9, 12, 15, 23, 29], [9, 12, 15, 23, 30], [9, 12, 15, 24, 27], [9, 12, 15, 24, 29], [9, 12, 15, 24, 30], [9, 12, 15, 27, 29], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30], [9, 12, 17, 18, 20], [9, 12, 17, 18, 23], [9, 12, 17, 18, 24], [9, 12, 17, 18, 27], [9, 12, 17, 18, 29], [9, 12, 17, 18, 30], [9, 12, 17, 20, 23], [9, 12, 17, 20, 24], [9, 12, 17, 20, 27], [9, 12, 17, 20, 29], [9, 12, 17, 20, 30], [9, 12, 17, 23, 24], [9, 12, 17, 23, 27], [9, 12, 17, 23, 29], [9, 12, 17, 23, 30], [9, 12, 17, 24, 27], [9, 12, 17, 24, 29], [9, 12, 17, 24, 30], [9, 12, 17, 27, 29], [9, 12, 17, 27, 30], [9, 12, 17, 29, 30], [9, 12, 18, 20, 23], [9, 12, 18, 20, 24], [9, 12, 18, 20, 27], [9, 12, 18, 20, 29], [9, 12, 18, 20, 30], [9, 12, 18, 23, 24], [9, 12, 18, 23, 27], [9, 12, 18, 23, 29], [9, 12, 18, 23, 30], [9, 12, 18, 24, 27], [9, 12, 18, 24, 29], [9, 12, 18, 24, 30], [9, 12, 18, 27, 29], [9, 12, 18, 27, 30], [9, 12, 18, 29, 30], [9, 12, 20, 23, 24], [9, 12, 20, 23, 27], [9, 12, 20, 23, 29], [9, 12, 20, 23, 30], [9, 12, 20, 24, 27], [9, 12, 20, 24, 29], [9, 12, 20, 24, 30], [9, 12, 20, 27, 29], [9, 12, 20, 27, 30], [9, 12, 20, 29, 30], [9, 12, 23, 24, 27], [9, 12, 23, 24, 29], [9, 12, 23, 24, 30], [9, 12, 23, 27, 29], [9, 12, 23, 27, 30], [9, 12, 23, 29, 30], [9, 12, 24, 27, 29], [9, 12, 24, 27, 30], [9, 12, 24, 29, 30], [9, 12, 27, 29, 30], [9, 15, 17, 18, 20], [9, 15, 17, 18, 23], [9, 15, 17, 18, 24], [9, 15, 17, 18, 27], [9, 15, 17, 18, 29], [9, 15, 17, 18, 30], [9, 15, 17, 20, 23], [9, 15, 17, 20, 24], [9, 15, 17, 20, 27], [9, 15, 17, 20, 29], [9, 15, 17, 20, 30], [9, 15, 17, 23, 24], [9, 15, 17, 23, 27], [9, 15, 17, 23, 29], [9, 15, 17, 23, 30], [9, 15, 17, 24, 27], [9, 15, 17, 24, 29], [9, 15, 17, 24, 30], [9, 15, 17, 27, 29], [9, 15, 17, 27, 30], [9, 15, 17, 29, 30], [9, 15, 18, 20, 23], [9, 15, 18, 20, 24], [9, 15, 18, 20, 27], [9, 15, 18, 20, 29], [9, 15, 18, 20, 30], [9, 15, 18, 23, 24], [9, 15, 18, 23, 27], [9, 15, 18, 23, 29], [9, 15, 18, 23, 30], [9, 15, 18, 24, 27], [9, 15, 18, 24, 29], [9, 15, 18, 24, 30], [9, 15, 18, 27, 29], [9, 15, 18, 27, 30], [9, 15, 18, 29, 30], [9, 15, 20, 23, 24], [9, 15, 20, 23, 27], [9, 15, 20, 23, 29], [9, 15, 20, 23, 30], [9, 15, 20, 24, 27], [9, 15, 20, 24, 29], [9, 15, 20, 24, 30], [9, 15, 20, 27, 29], [9, 15, 20, 27, 30], [9, 15, 20, 29, 30], [9, 15, 23, 24, 27], [9, 15, 23, 24, 29], [9, 15, 23, 24, 30], [9, 15, 23, 27, 29], [9, 15, 23, 27, 30], [9, 15, 23, 29, 30], [9, 15, 24, 27, 29], [9, 15, 24, 27, 30], [9, 15, 24, 29, 30], [9, 15, 27, 29, 30], [9, 17, 18, 20, 23], [9, 17, 18, 20, 24], [9, 17, 18, 20, 27], [9, 17, 18, 20, 29], [9, 17, 18, 20, 30], [9, 17, 18, 23, 24], [9, 17, 18, 23, 27], [9, 17, 18, 23, 29], [9, 17, 18, 23, 30], [9, 17, 18, 24, 27], [9, 17, 18, 24, 29], [9, 17, 18, 24, 30], [9, 17, 18, 27, 29], [9, 17, 18, 27, 30], [9, 17, 18, 29, 30], [9, 17, 20, 23, 24], [9, 17, 20, 23, 27], [9, 17, 20, 23, 29], [9, 17, 20, 23, 30], [9, 17, 20, 24, 27], [9, 17, 20, 24, 29], [9, 17, 20, 24, 30], [9, 17, 20, 27, 29], [9, 17, 20, 27, 30], [9, 17, 20, 29, 30], [9, 17, 23, 24, 27], [9, 17, 23, 24, 29], [9, 17, 23, 24, 30], [9, 17, 23, 27, 29], [9, 17, 23, 27, 30], [9, 17, 23, 29, 30], [9, 17, 24, 27, 29], [9, 17, 24, 27, 30], [9, 17, 24, 29, 30], [9, 17, 27, 29, 30], [9, 18, 20, 23, 24], [9, 18, 20, 23, 27], [9, 18, 20, 23, 29], [9, 18, 20, 23, 30], [9, 18, 20, 24, 27], [9, 18, 20, 24, 29], [9, 18, 20, 24, 30], [9, 18, 20, 27, 29], [9, 18, 20, 27, 30], [9, 18, 20, 29, 30], [9, 18, 23, 24, 27], [9, 18, 23, 24, 29], [9, 18, 23, 24, 30], [9, 18, 23, 27, 29], [9, 18, 23, 27, 30], [9, 18, 23, 29, 30], [9, 18, 24, 27, 29], [9, 18, 24, 27, 30], [9, 18, 24, 29, 30], [9, 18, 27, 29, 30], [9, 20, 23, 24, 27], [9, 20, 23, 24, 29], [9, 20, 23, 24, 30], [9, 20, 23, 27, 29], [9, 20, 23, 27, 30], [9, 20, 23, 29, 30], [9, 20, 24, 27, 29], [9, 20, 24, 27, 30], [9, 20, 24, 29, 30], [9, 20, 27, 29, 30], [9, 23, 24, 27, 29], [9, 23, 24, 27, 30], [9, 23, 24, 29, 30], [9, 23, 27, 29, 30], [9, 24, 27, 29, 30], [10, 12, 15, 17, 18], [10, 12, 15, 17, 20], [10, 12, 15, 17, 23], [10, 12, 15, 17, 24], [10, 12, 15, 17, 27], [10, 12, 15, 17, 29], [10, 12, 15, 17, 30], [10, 12, 15, 18, 20], [10, 12, 15, 18, 23], [10, 12, 15, 18, 24], [10, 12, 15, 18, 27], [10, 12, 15, 18, 29], [10, 12, 15, 18, 30], [10, 12, 15, 20, 23], [10, 12, 15, 20, 24], [10, 12, 15, 20, 27], [10, 12, 15, 20, 29], [10, 12, 15, 20, 30], [10, 12, 15, 23, 24], [10, 12, 15, 23, 27], [10, 12, 15, 23, 29], [10, 12, 15, 23, 30], [10, 12, 15, 24, 27], [10, 12, 15, 24, 29], [10, 12, 15, 24, 30], [10, 12, 15, 27, 29], [10, 12, 15, 27, 30], [10, 12, 15, 29, 30], [10, 12, 17, 18, 20], [10, 12, 17, 18, 23], [10, 12, 17, 18, 24], [10, 12, 17, 18, 27], [10, 12, 17, 18, 29], [10, 12, 17, 18, 30], [10, 12, 17, 20, 23], [10, 12, 17, 20, 24], [10, 12, 17, 20, 27], [10, 12, 17, 20, 29], [10, 12, 17, 20, 30], [10, 12, 17, 23, 24], [10, 12, 17, 23, 27], [10, 12, 17, 23, 29], [10, 12, 17, 23, 30], [10, 12, 17, 24, 27], [10, 12, 17, 24, 29], [10, 12, 17, 24, 30], [10, 12, 17, 27, 29], [10, 12, 17, 27, 30], [10, 12, 17, 29, 30], [10, 12, 18, 20, 23], [10, 12, 18, 20, 24], [10, 12, 18, 20, 27], [10, 12, 18, 20, 29], [10, 12, 18, 20, 30], [10, 12, 18, 23, 24], [10, 12, 18, 23, 27], [10, 12, 18, 23, 29], [10, 12, 18, 23, 30], [10, 12, 18, 24, 27], [10, 12, 18, 24, 29], [10, 12, 18, 24, 30], [10, 12, 18, 27, 29], [10, 12, 18, 27, 30], [10, 12, 18, 29, 30], [10, 12, 20, 23, 24], [10, 12, 20, 23, 27], [10, 12, 20, 23, 29], [10, 12, 20, 23, 30], [10, 12, 20, 24, 27], [10, 12, 20, 24, 29], [10, 12, 20, 24, 30], [10, 12, 20, 27, 29], [10, 12, 20, 27, 30], [10, 12, 20, 29, 30], [10, 12, 23, 24, 27], [10, 12, 23, 24, 29], [10, 12, 23, 24, 30], [10, 12, 23, 27, 29], [10, 12, 23, 27, 30], [10, 12, 23, 29, 30], [10, 12, 24, 27, 29], [10, 12, 24, 27, 30], [10, 12, 24, 29, 30], [10, 12, 27, 29, 30], [10, 15, 17, 18, 20], [10, 15, 17, 18, 23], [10, 15, 17, 18, 24], [10, 15, 17, 18, 27], [10, 15, 17, 18, 29], [10, 15, 17, 18, 30], [10, 15, 17, 20, 23], [10, 15, 17, 20, 24], [10, 15, 17, 20, 27], [10, 15, 17, 20, 29], [10, 15, 17, 20, 30], [10, 15, 17, 23, 24], [10, 15, 17, 23, 27], [10, 15, 17, 23, 29], [10, 15, 17, 23, 30], [10, 15, 17, 24, 27], [10, 15, 17, 24, 29], [10, 15, 17, 24, 30], [10, 15, 17, 27, 29], [10, 15, 17, 27, 30], [10, 15, 17, 29, 30], [10, 15, 18, 20, 23], [10, 15, 18, 20, 24], [10, 15, 18, 20, 27], [10, 15, 18, 20, 29], [10, 15, 18, 20, 30], [10, 15, 18, 23, 24], [10, 15, 18, 23, 27], [10, 15, 18, 23, 29], [10, 15, 18, 23, 30], [10, 15, 18, 24, 27], [10, 15, 18, 24, 29], [10, 15, 18, 24, 30], [10, 15, 18, 27, 29], [10, 15, 18, 27, 30], [10, 15, 18, 29, 30], [10, 15, 20, 23, 24], [10, 15, 20, 23, 27], [10, 15, 20, 23, 29], [10, 15, 20, 23, 30], [10, 15, 20, 24, 27], [10, 15, 20, 24, 29], [10, 15, 20, 24, 30], [10, 15, 20, 27, 29], [10, 15, 20, 27, 30], [10, 15, 20, 29, 30], [10, 15, 23, 24, 27], [10, 15, 23, 24, 29], [10, 15, 23, 24, 30], [10, 15, 23, 27, 29], [10, 15, 23, 27, 30], [10, 15, 23, 29, 30], [10, 15, 24, 27, 29], [10, 15, 24, 27, 30], [10, 15, 24, 29, 30], [10, 15, 27, 29, 30], [10, 17, 18, 20, 23], [10, 17, 18, 20, 24], [10, 17, 18, 20, 27], [10, 17, 18, 20, 29], [10, 17, 18, 20, 30], [10, 17, 18, 23, 24], [10, 17, 18, 23, 27], [10, 17, 18, 23, 29], [10, 17, 18, 23, 30], [10, 17, 18, 24, 27], [10, 17, 18, 24, 29], [10, 17, 18, 24, 30], [10, 17, 18, 27, 29], [10, 17, 18, 27, 30], [10, 17, 18, 29, 30], [10, 17, 20, 23, 24], [10, 17, 20, 23, 27], [10, 17, 20, 23, 29], [10, 17, 20, 23, 30], [10, 17, 20, 24, 27], [10, 17, 20, 24, 29], [10, 17, 20, 24, 30], [10, 17, 20, 27, 29], [10, 17, 20, 27, 30], [10, 17, 20, 29, 30], [10, 17, 23, 24, 27], [10, 17, 23, 24, 29], [10, 17, 23, 24, 30], [10, 17, 23, 27, 29], [10, 17, 23, 27, 30], [10, 17, 23, 29, 30], [10, 17, 24, 27, 29], [10, 17, 24, 27, 30], [10, 17, 24, 29, 30], [10, 17, 27, 29, 30], [10, 18, 20, 23, 24], [10, 18, 20, 23, 27], [10, 18, 20, 23, 29], [10, 18, 20, 23, 30], [10, 18, 20, 24, 27], [10, 18, 20, 24, 29], [10, 18, 20, 24, 30], [10, 18, 20, 27, 29], [10, 18, 20, 27, 30], [10, 18, 20, 29, 30], [10, 18, 23, 24, 27], [10, 18, 23, 24, 29], [10, 18, 23, 24, 30], [10, 18, 23, 27, 29], [10, 18, 23, 27, 30], [10, 18, 23, 29, 30], [10, 18, 24, 27, 29], [10, 18, 24, 27, 30], [10, 18, 24, 29, 30], [10, 18, 27, 29, 30], [10, 20, 23, 24, 27], [10, 20, 23, 24, 29], [10, 20, 23, 24, 30], [10, 20, 23, 27, 29], [10, 20, 23, 27, 30], [10, 20, 23, 29, 30], [10, 20, 24, 27, 29], [10, 20, 24, 27, 30], [10, 20, 24, 29, 30], [10, 20, 27, 29, 30], [10, 23, 24, 27, 29], [10, 23, 24, 27, 30], [10, 23, 24, 29, 30], [10, 23, 27, 29, 30], [10, 24, 27, 29, 30], [12, 15, 17, 18, 20], [12, 15, 17, 18, 23], [12, 15, 17, 18, 24], [12, 15, 17, 18, 27], [12, 15, 17, 18, 29], [12, 15, 17, 18, 30], [12, 15, 17, 20, 23], [12, 15, 17, 20, 24], [12, 15, 17, 20, 27], [12, 15, 17, 20, 29], [12, 15, 17, 20, 30], [12, 15, 17, 23, 24], [12, 15, 17, 23, 27], [12, 15, 17, 23, 29], [12, 15, 17, 23, 30], [12, 15, 17, 24, 27], [12, 15, 17, 24, 29], [12, 15, 17, 24, 30], [12, 15, 17, 27, 29], [12, 15, 17, 27, 30], [12, 15, 17, 29, 30], [12, 15, 18, 20, 23], [12, 15, 18, 20, 24], [12, 15, 18, 20, 27], [12, 15, 18, 20, 29], [12, 15, 18, 20, 30], [12, 15, 18, 23, 24], [12, 15, 18, 23, 27], [12, 15, 18, 23, 29], [12, 15, 18, 23, 30], [12, 15, 18, 24, 27], [12, 15, 18, 24, 29], [12, 15, 18, 24, 30], [12, 15, 18, 27, 29], [12, 15, 18, 27, 30], [12, 15, 18, 29, 30], [12, 15, 20, 23, 24], [12, 15, 20, 23, 27], [12, 15, 20, 23, 29], [12, 15, 20, 23, 30], [12, 15, 20, 24, 27], [12, 15, 20, 24, 29], [12, 15, 20, 24, 30], [12, 15, 20, 27, 29], [12, 15, 20, 27, 30], [12, 15, 20, 29, 30], [12, 15, 23, 24, 27], [12, 15, 23, 24, 29], [12, 15, 23, 24, 30], [12, 15, 23, 27, 29], [12, 15, 23, 27, 30], [12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 27, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30], [12, 17, 18, 20, 23], [12, 17, 18, 20, 24], [12, 17, 18, 20, 27], [12, 17, 18, 20, 29], [12, 17, 18, 20, 30], [12, 17, 18, 23, 24], [12, 17, 18, 23, 27], [12, 17, 18, 23, 29], [12, 17, 18, 23, 30], [12, 17, 18, 24, 27], [12, 17, 18, 24, 29], [12, 17, 18, 24, 30], [12, 17, 18, 27, 29], [12, 17, 18, 27, 30], [12, 17, 18, 29, 30], [12, 17, 20, 23, 24], [12, 17, 20, 23, 27], [12, 17, 20, 23, 29], [12, 17, 20, 23, 30], [12, 17, 20, 24, 27], [12, 17, 20, 24, 29], [12, 17, 20, 24, 30], [12, 17, 20, 27, 29], [12, 17, 20, 27, 30], [12, 17, 20, 29, 30], [12, 17, 23, 24, 27], [12, 17, 23, 24, 29], [12, 17, 23, 24, 30], [12, 17, 23, 27, 29], [12, 17, 23, 27, 30], [12, 17, 23, 29, 30], [12, 17, 24, 27, 29], [12, 17, 24, 27, 30], [12, 17, 24, 29, 30], [12, 17, 27, 29, 30], [12, 18, 20, 23, 24], [12, 18, 20, 23, 27], [12, 18, 20, 23, 29], [12, 18, 20, 23, 30], [12, 18, 20, 24, 27], [12, 18, 20, 24, 29], [12, 18, 20, 24, 30], [12, 18, 20, 27, 29], [12, 18, 20, 27, 30], [12, 18, 20, 29, 30], [12, 18, 23, 24, 27], [12, 18, 23, 24, 29], [12, 18, 23, 24, 30], [12, 18, 23, 27, 29], [12, 18, 23, 27, 30], [12, 18, 23, 29, 30], [12, 18, 24, 27, 29], [12, 18, 24, 27, 30], [12, 18, 24, 29, 30], [12, 18, 27, 29, 30], [12, 20, 23, 24, 27], [12, 20, 23, 24, 29], [12, 20, 23, 24, 30], [12, 20, 23, 27, 29], [12, 20, 23, 27, 30], [12, 20, 23, 29, 30], [12, 20, 24, 27, 29], [12, 20, 24, 27, 30], [12, 20, 24, 29, 30], [12, 20, 27, 29, 30], [12, 23, 24, 27, 29], [12, 23, 24, 27, 30], [12, 23, 24, 29, 30], [12, 23, 27, 29, 30], [12, 24, 27, 29, 30], [15, 17, 18, 20, 23], [15, 17, 18, 20, 24], [15, 17, 18, 20, 27], [15, 17, 18, 20, 29], [15, 17, 18, 20, 30], [15, 17, 18, 23, 24], [15, 17, 18, 23, 27], [15, 17, 18, 23, 29], [15, 17, 18, 23, 30], [15, 17, 18, 24, 27], [15, 17, 18, 24, 29], [15, 17, 18, 24, 30], [15, 17, 18, 27, 29], [15, 17, 18, 27, 30], [15, 17, 18, 29, 30], [15, 17, 20, 23, 24], [15, 17, 20, 23, 27], [15, 17, 20, 23, 29], [15, 17, 20, 23, 30], [15, 17, 20, 24, 27], [15, 17, 20, 24, 29], [15, 17, 20, 24, 30], [15, 17, 20, 27, 29], [15, 17, 20, 27, 30], [15, 17, 20, 29, 30], [15, 17, 23, 24, 27], [15, 17, 23, 24, 29], [15, 17, 23, 24, 30], [15, 17, 23, 27, 29], [15, 17, 23, 27, 30], [15, 17, 23, 29, 30], [15, 17, 24, 27, 29], [15, 17, 24, 27, 30], [15, 17, 24, 29, 30], [15, 17, 27, 29, 30], [15, 18, 20, 23, 24], [15, 18, 20, 23, 27], [15, 18, 20, 23, 29], [15, 18, 20, 23, 30], [15, 18, 20, 24, 27], [15, 18, 20, 24, 29], [15, 18, 20, 24, 30], [15, 18, 20, 27, 29], [15, 18, 20, 27, 30], [15, 18, 20, 29, 30], [15, 18, 23, 24, 27], [15, 18, 23, 24, 29], [15, 18, 23, 24, 30], [15, 18, 23, 27, 29], [15, 18, 23, 27, 30], [15, 18, 23, 29, 30], [15, 18, 24, 27, 29], [15, 18, 24, 27, 30], [15, 18, 24, 29, 30], [15, 18, 27, 29, 30], [15, 20, 23, 24, 27], [15, 20, 23, 24, 29], [15, 20, 23, 24, 30], [15, 20, 23, 27, 29], [15, 20, 23, 27, 30], [15, 20, 23, 29, 30], [15, 20, 24, 27, 29], [15, 20, 24, 27, 30], [15, 20, 24, 29, 30], [15, 20, 27, 29, 30], [15, 23, 24, 27, 29], [15, 23, 24, 27, 30], [15, 23, 24, 29, 30], [15, 23, 27, 29, 30], [15, 24, 27, 29, 30], [17, 18, 20, 23, 24], [17, 18, 20, 23, 27], [17, 18, 20, 23, 29], [17, 18, 20, 23, 30], [17, 18, 20, 24, 27], [17, 18, 20, 24, 29], [17, 18, 20, 24, 30], [17, 18, 20, 27, 29], [17, 18, 20, 27, 30], [17, 18, 20, 29, 30], [17, 18, 23, 24, 27], [17, 18, 23, 24, 29], [17, 18, 23, 24, 30], [17, 18, 23, 27, 29], [17, 18, 23, 27, 30], [17, 18, 23, 29, 30], [17, 18, 24, 27, 29], [17, 18, 24, 27, 30], [17, 18, 24, 29, 30], [17, 18, 27, 29, 30], [17, 20, 23, 24, 27], [17, 20, 23, 24, 29], [17, 20, 23, 24, 30], [17, 20, 23, 27, 29], [17, 20, 23, 27, 30], [17, 20, 23, 29, 30], [17, 20, 24, 27, 29], [17, 20, 24, 27, 30], [17, 20, 24, 29, 30], [17, 20, 27, 29, 30], [17, 23, 24, 27, 29], [17, 23, 24, 27, 30], [17, 23, 24, 29, 30], [17, 23, 27, 29, 30], [17, 24, 27, 29, 30], [18, 20, 23, 24, 27], [18, 20, 23, 24, 29], [18, 20, 23, 24, 30], [18, 20, 23, 27, 29], [18, 20, 23, 27, 30], [18, 20, 23, 29, 30], [18, 20, 24, 27, 29], [18, 20, 24, 27, 30], [18, 20, 24, 29, 30], [18, 20, 27, 29, 30], [18, 23, 24, 27, 29], [18, 23, 24, 27, 30], [18, 23, 24, 29, 30], [18, 23, 27, 29, 30], [18, 24, 27, 29, 30], [20, 23, 24, 27, 29], [20, 23, 24, 27, 30], [20, 23, 24, 29, 30], [20, 23, 27, 29, 30], [20, 24, 27, 29, 30], [23, 24, 27, 29, 30]]
def Chop5_0R : List Nat := [2, 3, 0, 1, 0, 1, 2, 3, 7, 8, 4, 4, 5, 4, 4, 0, 6, 6, 7, 6, 6, 0, 0, 0, 8, 0, 0, 7, 8, 0, 7, 8, 0, 4, 6, 0, 9, 10, 1, 9, 10, 10, 10, 12, 13, 11, 12, 12, 12, 1, 9, 1, 1, 13, 1, 1, 1, 13, 9, 10, 12, 1, 13, 1, 14, 15, 14, 15, 15, 14, 30, 16, 5, 16, 16, 9, 17, 17, 17, 9, 5, 5, 9, 9, 9, 36, 18, 7, 18, 18, 11, 19, 19, 19, 7, 7, 7, 11, 11, 7, 7, 9, 21, 20, 7, 5, 7, 5, 7, 7, 9, 9, 11, 9, 11, 9, 9, 7, 7, 9, 2, 22, 2, 22, 2, 2, 2, 24, 25, 22, 2, 2, 23, 23, 24, 24, 24, 26, 25, 25, 25, 23, 2, 22, 24, 2, 25, 23, 28, 17, 4, 27, 4, 4, 29, 28, 29, 29, 28, 22, 30, 30, 30, 4, 22, 4, 22, 22, 22, 37, 31, 31, 8, 31, 8, 33, 22, 32, 4, 8, 8, 4, 8, 8, 24, 24, 24, 34, 8, 8, 8, 24, 8, 24, 22, 22, 24, 22, 22, 24, 22, 8, 8, 22, 16, 35, 15, 10, 10, 10, 30, 29, 2, 2, 2, 30, 35, 30, 35, 10, 2, 2, 2, 10, 2, 38, 31, 1, 2, 36, 1, 1, 1, 33, 10, 10, 1, 1, 1, 1, 25, 25, 25, 21, 2, 2, 2, 2, 25, 25, 1, 25, 1, 1, 1, 25, 2, 1, 2, 1, 30, 16, 27, 16, 16, 15, 17, 17, 17, 15, 27, 27, 15, 15, 15, 29, 30, 30, 30, 16, 29, 16, 29, 29, 29, 17, 30, 30, 30, 17, 30, 30, 15, 29, 30, 36, 32, 20, 36, 18, 31, 31, 31, 18, 31, 19, 33, 19, 33, 33, 33, 9, 14, 14, 9, 21, 34, 34, 21, 21, 21, 22, 28, 28, 22, 2, 35, 2, 35, 2, 3, 44, 45, 3, 42, 43, 3, 3, 42, 3, 42, 3, 3, 43, 44, 44, 43, 44, 45, 45, 46, 45, 3, 44, 3, 45, 42, 43, 31, 19, 6, 14, 6, 6, 40, 0, 0, 28, 0, 0, 35, 30, 3, 6, 0, 0, 0, 6, 0, 36, 31, 36, 31, 36, 3, 32, 3, 3, 6, 6, 3, 3, 3, 3, 44, 44, 20, 44, 0, 0, 0, 0, 44, 44, 3, 44, 3, 3, 3, 44, 0, 3, 0, 3, 18, 33, 39, 12, 12, 12, 41, 28, 13, 29, 42, 35, 35, 35, 13, 12, 13, 12, 13, 13, 13, 32, 36, 42, 36, 36, 32, 33, 33, 32, 12, 42, 42, 12, 42, 42, 45, 45, 47, 45, 42, 42, 42, 45, 42, 45, 13, 13, 45, 13, 13, 45, 13, 42, 42, 13, 36, 18, 14, 18, 18, 39, 19, 19, 19, 14, 14, 14, 39, 39, 14, 29, 30, 30, 21, 16, 28, 28, 16, 28, 28, 17, 17, 35, 35, 35, 35, 15, 7, 7, 15, 36, 32, 36, 36, 18, 18, 36, 36, 36, 36, 19, 32, 32, 19, 32, 32, 14, 36, 36, 32, 20, 20, 20, 47, 47, 20, 31, 3, 31, 3, 33, 42, 42, 33, 3, 31, 35, 14, 15, 23, 43, 21, 40, 40, 40, 26, 41, 41, 41, 23, 23, 26, 26, 23, 23, 23, 20, 37, 37, 43, 37, 38, 38, 46, 38, 43, 43, 43, 46, 46, 43, 20, 21, 21, 20, 43, 26, 43, 26, 43, 43, 23, 23, 46, 23, 46, 23, 23, 43, 43, 23, 31, 31, 31, 28, 31, 15, 35, 35, 33, 14, 27, 14, 27, 14, 14, 40, 40, 40, 34, 28, 28, 28, 40, 28, 40, 30, 30, 30, 30, 41, 41, 29, 8, 8, 29, 37, 37, 20, 37, 31, 31, 31, 31, 37, 37, 32, 32, 32, 38, 32, 38, 0, 36, 0, 36, 20, 34, 20, 34, 20, 20, 28, 31, 31, 20, 21, 43, 43, 21, 0, 35, 31, 14, 28, 31, 35, 35, 35, 33, 15, 15, 39, 15, 39, 15, 41, 41, 41, 21, 29, 29, 40, 29, 29, 40, 35, 41, 35, 35, 35, 41, 30, 1, 30, 1, 38, 38, 47, 38, 36, 37, 36, 36, 36, 37, 33, 33, 38, 33, 33, 38, 13, 32, 32, 13, 21, 21, 47, 21, 47, 21, 23, 20, 20, 23, 35, 33, 21, 35, 1, 31, 35, 30, 36, 14, 28, 31, 16, 18, 31, 15, 17, 19, 35, 33, 35, 15, 14, 14, 15, 30, 29, 40, 30, 41, 21, 29, 28, 28, 29, 30, 35, 30, 35, 30, 36, 37, 36, 38, 32, 20, 31, 36, 31, 36, 33, 32, 32, 33, 36, 21, 20, 20, 21, 31, 35]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop5_0 : Block ids105 ts105 (Chop5_0L.flatMap fun l => Pool105_14L.map (l ++ ·)) Chop5_0R := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def refs105 := Chop4_0R ++ Chop4_70R ++ Chop4_140R ++ Chop4_210R ++ Chop4_280R ++ Chop4_350R ++ Chop4_420R ++ Chop4_490R ++ Chop5_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work105 : certified 105 4 ids105 ts105 refs105 := by
  have l4 : Pool105_04L = Chop4_0L ++ Chop4_70L ++ Chop4_140L ++ Chop4_210L ++ Chop4_280L ++ Chop4_350L ++ Chop4_420L ++ Chop4_490L := by decide +kernel
  have l5 : Pool105_05L = Chop5_0L := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids105 ts105 (menu 105 4) refs105
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool105_04,Pool105_05,Pool105_14,Pool105_15,l4,l5,List.flatMap_append,refs105,List.append_assoc]
  exact (combine Chop4_0 (combine Chop4_70 (combine Chop4_140 (combine Chop4_210 (combine Chop4_280 (combine Chop4_350 (combine Chop4_420 (combine Chop4_490 Chop5_0))))))))
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool278_04L : List (List N) := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool278_04 : pool 278 false 4 = Pool278_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool278_05L : List (List N) := [[0, 3, 5, 10, 12], [0, 3, 6, 9, 12], [0, 5, 6, 9, 10]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool278_05 : pool 278 false 5 = Pool278_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool278_14L : List (List N) := [[7, 11, 13, 14], [7, 11, 13, 16], [7, 11, 13, 19], [7, 11, 13, 21], [7, 11, 13, 22], [7, 11, 13, 25], [7, 11, 13, 26], [7, 11, 13, 28], [7, 11, 13, 31], [7, 11, 14, 16], [7, 11, 14, 19], [7, 11, 14, 21], [7, 11, 14, 22], [7, 11, 14, 25], [7, 11, 14, 26], [7, 11, 14, 28], [7, 11, 14, 31], [7, 11, 16, 19], [7, 11, 16, 21], [7, 11, 16, 22], [7, 11, 16, 25], [7, 11, 16, 26], [7, 11, 16, 28], [7, 11, 16, 31], [7, 11, 19, 21], [7, 11, 19, 22], [7, 11, 19, 25], [7, 11, 19, 26], [7, 11, 19, 28], [7, 11, 19, 31], [7, 11, 21, 22], [7, 11, 21, 25], [7, 11, 21, 26], [7, 11, 21, 28], [7, 11, 21, 31], [7, 11, 22, 25], [7, 11, 22, 26], [7, 11, 22, 28], [7, 11, 22, 31], [7, 11, 25, 26], [7, 11, 25, 28], [7, 11, 25, 31], [7, 11, 26, 28], [7, 11, 26, 31], [7, 11, 28, 31], [7, 13, 14, 16], [7, 13, 14, 19], [7, 13, 14, 21], [7, 13, 14, 22], [7, 13, 14, 25], [7, 13, 14, 26], [7, 13, 14, 28], [7, 13, 14, 31], [7, 13, 16, 19], [7, 13, 16, 21], [7, 13, 16, 22], [7, 13, 16, 25], [7, 13, 16, 26], [7, 13, 16, 28], [7, 13, 16, 31], [7, 13, 19, 21], [7, 13, 19, 22], [7, 13, 19, 25], [7, 13, 19, 26], [7, 13, 19, 28], [7, 13, 19, 31], [7, 13, 21, 22], [7, 13, 21, 25], [7, 13, 21, 26], [7, 13, 21, 28], [7, 13, 21, 31], [7, 13, 22, 25], [7, 13, 22, 26], [7, 13, 22, 28], [7, 13, 22, 31], [7, 13, 25, 26], [7, 13, 25, 28], [7, 13, 25, 31], [7, 13, 26, 28], [7, 13, 26, 31], [7, 13, 28, 31], [7, 14, 16, 19], [7, 14, 16, 21], [7, 14, 16, 22], [7, 14, 16, 25], [7, 14, 16, 26], [7, 14, 16, 28], [7, 14, 16, 31], [7, 14, 19, 21], [7, 14, 19, 22], [7, 14, 19, 25], [7, 14, 19, 26], [7, 14, 19, 28], [7, 14, 19, 31], [7, 14, 21, 22], [7, 14, 21, 25], [7, 14, 21, 26], [7, 14, 21, 28], [7, 14, 21, 31], [7, 14, 22, 25], [7, 14, 22, 26], [7, 14, 22, 28], [7, 14, 22, 31], [7, 14, 25, 26], [7, 14, 25, 28], [7, 14, 25, 31], [7, 14, 26, 28], [7, 14, 26, 31], [7, 14, 28, 31], [7, 16, 19, 21], [7, 16, 19, 22], [7, 16, 19, 25], [7, 16, 19, 26], [7, 16, 19, 28], [7, 16, 19, 31], [7, 16, 21, 22], [7, 16, 21, 25], [7, 16, 21, 26], [7, 16, 21, 28], [7, 16, 21, 31], [7, 16, 22, 25], [7, 16, 22, 26], [7, 16, 22, 28], [7, 16, 22, 31], [7, 16, 25, 26], [7, 16, 25, 28], [7, 16, 25, 31], [7, 16, 26, 28], [7, 16, 26, 31], [7, 16, 28, 31], [7, 19, 21, 22], [7, 19, 21, 25], [7, 19, 21, 26], [7, 19, 21, 28], [7, 19, 21, 31], [7, 19, 22, 25], [7, 19, 22, 26], [7, 19, 22, 28], [7, 19, 22, 31], [7, 19, 25, 26], [7, 19, 25, 28], [7, 19, 25, 31], [7, 19, 26, 28], [7, 19, 26, 31], [7, 19, 28, 31], [7, 21, 22, 25], [7, 21, 22, 26], [7, 21, 22, 28], [7, 21, 22, 31], [7, 21, 25, 26], [7, 21, 25, 28], [7, 21, 25, 31], [7, 21, 26, 28], [7, 21, 26, 31], [7, 21, 28, 31], [7, 22, 25, 26], [7, 22, 25, 28], [7, 22, 25, 31], [7, 22, 26, 28], [7, 22, 26, 31], [7, 22, 28, 31], [7, 25, 26, 28], [7, 25, 26, 31], [7, 25, 28, 31], [7, 26, 28, 31], [11, 13, 14, 16], [11, 13, 14, 19], [11, 13, 14, 21], [11, 13, 14, 22], [11, 13, 14, 25], [11, 13, 14, 26], [11, 13, 14, 28], [11, 13, 14, 31], [11, 13, 16, 19], [11, 13, 16, 21], [11, 13, 16, 22], [11, 13, 16, 25], [11, 13, 16, 26], [11, 13, 16, 28], [11, 13, 16, 31], [11, 13, 19, 21], [11, 13, 19, 22], [11, 13, 19, 25], [11, 13, 19, 26], [11, 13, 19, 28], [11, 13, 19, 31], [11, 13, 21, 22], [11, 13, 21, 25], [11, 13, 21, 26], [11, 13, 21, 28], [11, 13, 21, 31], [11, 13, 22, 25], [11, 13, 22, 26], [11, 13, 22, 28], [11, 13, 22, 31], [11, 13, 25, 26], [11, 13, 25, 28], [11, 13, 25, 31], [11, 13, 26, 28], [11, 13, 26, 31], [11, 13, 28, 31], [11, 14, 16, 19], [11, 14, 16, 21], [11, 14, 16, 22], [11, 14, 16, 25], [11, 14, 16, 26], [11, 14, 16, 28], [11, 14, 16, 31], [11, 14, 19, 21], [11, 14, 19, 22], [11, 14, 19, 25], [11, 14, 19, 26], [11, 14, 19, 28], [11, 14, 19, 31], [11, 14, 21, 22], [11, 14, 21, 25], [11, 14, 21, 26], [11, 14, 21, 28], [11, 14, 21, 31], [11, 14, 22, 25], [11, 14, 22, 26], [11, 14, 22, 28], [11, 14, 22, 31], [11, 14, 25, 26], [11, 14, 25, 28], [11, 14, 25, 31], [11, 14, 26, 28], [11, 14, 26, 31], [11, 14, 28, 31], [11, 16, 19, 21], [11, 16, 19, 22], [11, 16, 19, 25], [11, 16, 19, 26], [11, 16, 19, 28], [11, 16, 19, 31], [11, 16, 21, 22], [11, 16, 21, 25], [11, 16, 21, 26], [11, 16, 21, 28], [11, 16, 21, 31], [11, 16, 22, 25], [11, 16, 22, 26], [11, 16, 22, 28], [11, 16, 22, 31], [11, 16, 25, 26], [11, 16, 25, 28], [11, 16, 25, 31], [11, 16, 26, 28], [11, 16, 26, 31], [11, 16, 28, 31], [11, 19, 21, 22], [11, 19, 21, 25], [11, 19, 21, 26], [11, 19, 21, 28], [11, 19, 21, 31], [11, 19, 22, 25], [11, 19, 22, 26], [11, 19, 22, 28], [11, 19, 22, 31], [11, 19, 25, 26], [11, 19, 25, 28], [11, 19, 25, 31], [11, 19, 26, 28], [11, 19, 26, 31], [11, 19, 28, 31], [11, 21, 22, 25], [11, 21, 22, 26], [11, 21, 22, 28], [11, 21, 22, 31], [11, 21, 25, 26], [11, 21, 25, 28], [11, 21, 25, 31], [11, 21, 26, 28], [11, 21, 26, 31], [11, 21, 28, 31], [11, 22, 25, 26], [11, 22, 25, 28], [11, 22, 25, 31], [11, 22, 26, 28], [11, 22, 26, 31], [11, 22, 28, 31], [11, 25, 26, 28], [11, 25, 26, 31], [11, 25, 28, 31], [11, 26, 28, 31], [13, 14, 16, 19], [13, 14, 16, 21], [13, 14, 16, 22], [13, 14, 16, 25], [13, 14, 16, 26], [13, 14, 16, 28], [13, 14, 16, 31], [13, 14, 19, 21], [13, 14, 19, 22], [13, 14, 19, 25], [13, 14, 19, 26], [13, 14, 19, 28], [13, 14, 19, 31], [13, 14, 21, 22], [13, 14, 21, 25], [13, 14, 21, 26], [13, 14, 21, 28], [13, 14, 21, 31], [13, 14, 22, 25], [13, 14, 22, 26], [13, 14, 22, 28], [13, 14, 22, 31], [13, 14, 25, 26], [13, 14, 25, 28], [13, 14, 25, 31], [13, 14, 26, 28], [13, 14, 26, 31], [13, 14, 28, 31], [13, 16, 19, 21], [13, 16, 19, 22], [13, 16, 19, 25], [13, 16, 19, 26], [13, 16, 19, 28], [13, 16, 19, 31], [13, 16, 21, 22], [13, 16, 21, 25], [13, 16, 21, 26], [13, 16, 21, 28], [13, 16, 21, 31], [13, 16, 22, 25], [13, 16, 22, 26], [13, 16, 22, 28], [13, 16, 22, 31], [13, 16, 25, 26], [13, 16, 25, 28], [13, 16, 25, 31], [13, 16, 26, 28], [13, 16, 26, 31], [13, 16, 28, 31], [13, 19, 21, 22], [13, 19, 21, 25], [13, 19, 21, 26], [13, 19, 21, 28], [13, 19, 21, 31], [13, 19, 22, 25], [13, 19, 22, 26], [13, 19, 22, 28], [13, 19, 22, 31], [13, 19, 25, 26], [13, 19, 25, 28], [13, 19, 25, 31], [13, 19, 26, 28], [13, 19, 26, 31], [13, 19, 28, 31], [13, 21, 22, 25], [13, 21, 22, 26], [13, 21, 22, 28], [13, 21, 22, 31], [13, 21, 25, 26], [13, 21, 25, 28], [13, 21, 25, 31], [13, 21, 26, 28], [13, 21, 26, 31], [13, 21, 28, 31], [13, 22, 25, 26], [13, 22, 25, 28], [13, 22, 25, 31], [13, 22, 26, 28], [13, 22, 26, 31], [13, 22, 28, 31], [13, 25, 26, 28], [13, 25, 26, 31], [13, 25, 28, 31], [13, 26, 28, 31], [14, 16, 19, 21], [14, 16, 19, 22], [14, 16, 19, 25], [14, 16, 19, 26], [14, 16, 19, 28], [14, 16, 19, 31], [14, 16, 21, 22], [14, 16, 21, 25], [14, 16, 21, 26], [14, 16, 21, 28], [14, 16, 21, 31], [14, 16, 22, 25], [14, 16, 22, 26], [14, 16, 22, 28], [14, 16, 22, 31], [14, 16, 25, 26], [14, 16, 25, 28], [14, 16, 25, 31], [14, 16, 26, 28], [14, 16, 26, 31], [14, 16, 28, 31], [14, 19, 21, 22], [14, 19, 21, 25], [14, 19, 21, 26], [14, 19, 21, 28], [14, 19, 21, 31], [14, 19, 22, 25], [14, 19, 22, 26], [14, 19, 22, 28], [14, 19, 22, 31], [14, 19, 25, 26], [14, 19, 25, 28], [14, 19, 25, 31], [14, 19, 26, 28], [14, 19, 26, 31], [14, 19, 28, 31], [14, 21, 22, 25], [14, 21, 22, 26], [14, 21, 22, 28], [14, 21, 22, 31], [14, 21, 25, 26], [14, 21, 25, 28], [14, 21, 25, 31], [14, 21, 26, 28], [14, 21, 26, 31], [14, 21, 28, 31], [14, 22, 25, 26], [14, 22, 25, 28], [14, 22, 25, 31], [14, 22, 26, 28], [14, 22, 26, 31], [14, 22, 28, 31], [14, 25, 26, 28], [14, 25, 26, 31], [14, 25, 28, 31], [14, 26, 28, 31], [16, 19, 21, 22], [16, 19, 21, 25], [16, 19, 21, 26], [16, 19, 21, 28], [16, 19, 21, 31], [16, 19, 22, 25], [16, 19, 22, 26], [16, 19, 22, 28], [16, 19, 22, 31], [16, 19, 25, 26], [16, 19, 25, 28], [16, 19, 25, 31], [16, 19, 26, 28], [16, 19, 26, 31], [16, 19, 28, 31], [16, 21, 22, 25], [16, 21, 22, 26], [16, 21, 22, 28], [16, 21, 22, 31], [16, 21, 25, 26], [16, 21, 25, 28], [16, 21, 25, 31], [16, 21, 26, 28], [16, 21, 26, 31], [16, 21, 28, 31], [16, 22, 25, 26], [16, 22, 25, 28], [16, 22, 25, 31], [16, 22, 26, 28], [16, 22, 26, 31], [16, 22, 28, 31], [16, 25, 26, 28], [16, 25, 26, 31], [16, 25, 28, 31], [16, 26, 28, 31], [19, 21, 22, 25], [19, 21, 22, 26], [19, 21, 22, 28], [19, 21, 22, 31], [19, 21, 25, 26], [19, 21, 25, 28], [19, 21, 25, 31], [19, 21, 26, 28], [19, 21, 26, 31], [19, 21, 28, 31], [19, 22, 25, 26], [19, 22, 25, 28], [19, 22, 25, 31], [19, 22, 26, 28], [19, 22, 26, 31], [19, 22, 28, 31], [19, 25, 26, 28], [19, 25, 26, 31], [19, 25, 28, 31], [19, 26, 28, 31], [21, 22, 25, 26], [21, 22, 25, 28], [21, 22, 25, 31], [21, 22, 26, 28], [21, 22, 26, 31], [21, 22, 28, 31], [21, 25, 26, 28], [21, 25, 26, 31], [21, 25, 28, 31], [21, 26, 28, 31], [22, 25, 26, 28], [22, 25, 26, 31], [22, 25, 28, 31], [22, 26, 28, 31], [25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool278_14 : pool 278 true 4 = Pool278_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool278_15L : List (List N) := [[7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 14, 31], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 21], [7, 11, 16, 19, 22], [7, 11, 16, 19, 25], [7, 11, 16, 19, 26], [7, 11, 16, 19, 28], [7, 11, 16, 19, 31], [7, 11, 16, 21, 22], [7, 11, 16, 21, 25], [7, 11, 16, 21, 26], [7, 11, 16, 21, 28], [7, 11, 16, 21, 31], [7, 11, 16, 22, 25], [7, 11, 16, 22, 26], [7, 11, 16, 22, 28], [7, 11, 16, 22, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 28], [7, 11, 16, 25, 31], [7, 11, 16, 26, 28], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 22], [7, 11, 19, 21, 25], [7, 11, 19, 21, 26], [7, 11, 19, 21, 28], [7, 11, 19, 21, 31], [7, 11, 19, 22, 25], [7, 11, 19, 22, 26], [7, 11, 19, 22, 28], [7, 11, 19, 22, 31], [7, 11, 19, 25, 26], [7, 11, 19, 25, 28], [7, 11, 19, 25, 31], [7, 11, 19, 26, 28], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 25], [7, 11, 21, 22, 26], [7, 11, 21, 22, 28], [7, 11, 21, 22, 31], [7, 11, 21, 25, 26], [7, 11, 21, 25, 28], [7, 11, 21, 25, 31], [7, 11, 21, 26, 28], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 26], [7, 11, 22, 25, 28], [7, 11, 22, 25, 31], [7, 11, 22, 26, 28], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 28], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 21], [7, 13, 16, 19, 22], [7, 13, 16, 19, 25], [7, 13, 16, 19, 26], [7, 13, 16, 19, 28], [7, 13, 16, 19, 31], [7, 13, 16, 21, 22], [7, 13, 16, 21, 25], [7, 13, 16, 21, 26], [7, 13, 16, 21, 28], [7, 13, 16, 21, 31], [7, 13, 16, 22, 25], [7, 13, 16, 22, 26], [7, 13, 16, 22, 28], [7, 13, 16, 22, 31], [7, 13, 16, 25, 26], [7, 13, 16, 25, 28], [7, 13, 16, 25, 31], [7, 13, 16, 26, 28], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 22], [7, 13, 19, 21, 25], [7, 13, 19, 21, 26], [7, 13, 19, 21, 28], [7, 13, 19, 21, 31], [7, 13, 19, 22, 25], [7, 13, 19, 22, 26], [7, 13, 19, 22, 28], [7, 13, 19, 22, 31], [7, 13, 19, 25, 26], [7, 13, 19, 25, 28], [7, 13, 19, 25, 31], [7, 13, 19, 26, 28], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 25], [7, 13, 21, 22, 26], [7, 13, 21, 22, 28], [7, 13, 21, 22, 31], [7, 13, 21, 25, 26], [7, 13, 21, 25, 28], [7, 13, 21, 25, 31], [7, 13, 21, 26, 28], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 26], [7, 13, 22, 25, 28], [7, 13, 22, 25, 31], [7, 13, 22, 26, 28], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 28], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 21], [7, 14, 16, 19, 22], [7, 14, 16, 19, 25], [7, 14, 16, 19, 26], [7, 14, 16, 19, 28], [7, 14, 16, 19, 31], [7, 14, 16, 21, 22], [7, 14, 16, 21, 25], [7, 14, 16, 21, 26], [7, 14, 16, 21, 28], [7, 14, 16, 21, 31], [7, 14, 16, 22, 25], [7, 14, 16, 22, 26], [7, 14, 16, 22, 28], [7, 14, 16, 22, 31], [7, 14, 16, 25, 26], [7, 14, 16, 25, 28], [7, 14, 16, 25, 31], [7, 14, 16, 26, 28], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 22], [7, 14, 19, 21, 25], [7, 14, 19, 21, 26], [7, 14, 19, 21, 28], [7, 14, 19, 21, 31], [7, 14, 19, 22, 25], [7, 14, 19, 22, 26], [7, 14, 19, 22, 28], [7, 14, 19, 22, 31], [7, 14, 19, 25, 26], [7, 14, 19, 25, 28], [7, 14, 19, 25, 31], [7, 14, 19, 26, 28], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 25], [7, 14, 21, 22, 26], [7, 14, 21, 22, 28], [7, 14, 21, 22, 31], [7, 14, 21, 25, 26], [7, 14, 21, 25, 28], [7, 14, 21, 25, 31], [7, 14, 21, 26, 28], [7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 26], [7, 14, 22, 25, 28], [7, 14, 22, 25, 31], [7, 14, 22, 26, 28], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 28], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [7, 16, 19, 21, 22], [7, 16, 19, 21, 25], [7, 16, 19, 21, 26], [7, 16, 19, 21, 28], [7, 16, 19, 21, 31], [7, 16, 19, 22, 25], [7, 16, 19, 22, 26], [7, 16, 19, 22, 28], [7, 16, 19, 22, 31], [7, 16, 19, 25, 26], [7, 16, 19, 25, 28], [7, 16, 19, 25, 31], [7, 16, 19, 26, 28], [7, 16, 19, 26, 31], [7, 16, 19, 28, 31], [7, 16, 21, 22, 25], [7, 16, 21, 22, 26], [7, 16, 21, 22, 28], [7, 16, 21, 22, 31], [7, 16, 21, 25, 26], [7, 16, 21, 25, 28], [7, 16, 21, 25, 31], [7, 16, 21, 26, 28], [7, 16, 21, 26, 31], [7, 16, 21, 28, 31], [7, 16, 22, 25, 26], [7, 16, 22, 25, 28], [7, 16, 22, 25, 31], [7, 16, 22, 26, 28], [7, 16, 22, 26, 31], [7, 16, 22, 28, 31], [7, 16, 25, 26, 28], [7, 16, 25, 26, 31], [7, 16, 25, 28, 31], [7, 16, 26, 28, 31], [7, 19, 21, 22, 25], [7, 19, 21, 22, 26], [7, 19, 21, 22, 28], [7, 19, 21, 22, 31], [7, 19, 21, 25, 26], [7, 19, 21, 25, 28], [7, 19, 21, 25, 31], [7, 19, 21, 26, 28], [7, 19, 21, 26, 31], [7, 19, 21, 28, 31], [7, 19, 22, 25, 26], [7, 19, 22, 25, 28], [7, 19, 22, 25, 31], [7, 19, 22, 26, 28], [7, 19, 22, 26, 31], [7, 19, 22, 28, 31], [7, 19, 25, 26, 28], [7, 19, 25, 26, 31], [7, 19, 25, 28, 31], [7, 19, 26, 28, 31], [7, 21, 22, 25, 26], [7, 21, 22, 25, 28], [7, 21, 22, 25, 31], [7, 21, 22, 26, 28], [7, 21, 22, 26, 31], [7, 21, 22, 28, 31], [7, 21, 25, 26, 28], [7, 21, 25, 26, 31], [7, 21, 25, 28, 31], [7, 21, 26, 28, 31], [7, 22, 25, 26, 28], [7, 22, 25, 26, 31], [7, 22, 25, 28, 31], [7, 22, 26, 28, 31], [7, 25, 26, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31], [11, 13, 14, 28, 31], [11, 13, 16, 19, 21], [11, 13, 16, 19, 22], [11, 13, 16, 19, 25], [11, 13, 16, 19, 26], [11, 13, 16, 19, 28], [11, 13, 16, 19, 31], [11, 13, 16, 21, 22], [11, 13, 16, 21, 25], [11, 13, 16, 21, 26], [11, 13, 16, 21, 28], [11, 13, 16, 21, 31], [11, 13, 16, 22, 25], [11, 13, 16, 22, 26], [11, 13, 16, 22, 28], [11, 13, 16, 22, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 28], [11, 13, 16, 25, 31], [11, 13, 16, 26, 28], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 22], [11, 13, 19, 21, 25], [11, 13, 19, 21, 26], [11, 13, 19, 21, 28], [11, 13, 19, 21, 31], [11, 13, 19, 22, 25], [11, 13, 19, 22, 26], [11, 13, 19, 22, 28], [11, 13, 19, 22, 31], [11, 13, 19, 25, 26], [11, 13, 19, 25, 28], [11, 13, 19, 25, 31], [11, 13, 19, 26, 28], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 25], [11, 13, 21, 22, 26], [11, 13, 21, 22, 28], [11, 13, 21, 22, 31], [11, 13, 21, 25, 26], [11, 13, 21, 25, 28], [11, 13, 21, 25, 31], [11, 13, 21, 26, 28], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 26], [11, 13, 22, 25, 28], [11, 13, 22, 25, 31], [11, 13, 22, 26, 28], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 28], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 21], [11, 14, 16, 19, 22], [11, 14, 16, 19, 25], [11, 14, 16, 19, 26], [11, 14, 16, 19, 28], [11, 14, 16, 19, 31], [11, 14, 16, 21, 22], [11, 14, 16, 21, 25], [11, 14, 16, 21, 26], [11, 14, 16, 21, 28], [11, 14, 16, 21, 31], [11, 14, 16, 22, 25], [11, 14, 16, 22, 26], [11, 14, 16, 22, 28], [11, 14, 16, 22, 31], [11, 14, 16, 25, 26], [11, 14, 16, 25, 28], [11, 14, 16, 25, 31], [11, 14, 16, 26, 28], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 22], [11, 14, 19, 21, 25], [11, 14, 19, 21, 26], [11, 14, 19, 21, 28], [11, 14, 19, 21, 31], [11, 14, 19, 22, 25], [11, 14, 19, 22, 26], [11, 14, 19, 22, 28], [11, 14, 19, 22, 31], [11, 14, 19, 25, 26], [11, 14, 19, 25, 28], [11, 14, 19, 25, 31], [11, 14, 19, 26, 28], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 25], [11, 14, 21, 22, 26], [11, 14, 21, 22, 28], [11, 14, 21, 22, 31], [11, 14, 21, 25, 26], [11, 14, 21, 25, 28], [11, 14, 21, 25, 31], [11, 14, 21, 26, 28], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 26], [11, 14, 22, 25, 28], [11, 14, 22, 25, 31], [11, 14, 22, 26, 28], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 28], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [11, 16, 19, 21, 22], [11, 16, 19, 21, 25], [11, 16, 19, 21, 26], [11, 16, 19, 21, 28], [11, 16, 19, 21, 31], [11, 16, 19, 22, 25], [11, 16, 19, 22, 26], [11, 16, 19, 22, 28], [11, 16, 19, 22, 31], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 25, 31], [11, 16, 19, 26, 28], [11, 16, 19, 26, 31], [11, 16, 19, 28, 31], [11, 16, 21, 22, 25], [11, 16, 21, 22, 26], [11, 16, 21, 22, 28], [11, 16, 21, 22, 31], [11, 16, 21, 25, 26], [11, 16, 21, 25, 28], [11, 16, 21, 25, 31], [11, 16, 21, 26, 28], [11, 16, 21, 26, 31], [11, 16, 21, 28, 31], [11, 16, 22, 25, 26], [11, 16, 22, 25, 28], [11, 16, 22, 25, 31], [11, 16, 22, 26, 28], [11, 16, 22, 26, 31], [11, 16, 22, 28, 31], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 21, 22, 25], [11, 19, 21, 22, 26], [11, 19, 21, 22, 28], [11, 19, 21, 22, 31], [11, 19, 21, 25, 26], [11, 19, 21, 25, 28], [11, 19, 21, 25, 31], [11, 19, 21, 26, 28], [11, 19, 21, 26, 31], [11, 19, 21, 28, 31], [11, 19, 22, 25, 26], [11, 19, 22, 25, 28], [11, 19, 22, 25, 31], [11, 19, 22, 26, 28], [11, 19, 22, 26, 31], [11, 19, 22, 28, 31], [11, 19, 25, 26, 28], [11, 19, 25, 26, 31], [11, 19, 25, 28, 31], [11, 19, 26, 28, 31], [11, 21, 22, 25, 26], [11, 21, 22, 25, 28], [11, 21, 22, 25, 31], [11, 21, 22, 26, 28], [11, 21, 22, 26, 31], [11, 21, 22, 28, 31], [11, 21, 25, 26, 28], [11, 21, 25, 26, 31], [11, 21, 25, 28, 31], [11, 21, 26, 28, 31], [11, 22, 25, 26, 28], [11, 22, 25, 26, 31], [11, 22, 25, 28, 31], [11, 22, 26, 28, 31], [11, 25, 26, 28, 31], [13, 14, 16, 19, 21], [13, 14, 16, 19, 22], [13, 14, 16, 19, 25], [13, 14, 16, 19, 26], [13, 14, 16, 19, 28], [13, 14, 16, 19, 31], [13, 14, 16, 21, 22], [13, 14, 16, 21, 25], [13, 14, 16, 21, 26], [13, 14, 16, 21, 28], [13, 14, 16, 21, 31], [13, 14, 16, 22, 25], [13, 14, 16, 22, 26], [13, 14, 16, 22, 28], [13, 14, 16, 22, 31], [13, 14, 16, 25, 26], [13, 14, 16, 25, 28], [13, 14, 16, 25, 31], [13, 14, 16, 26, 28], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 22], [13, 14, 19, 21, 25], [13, 14, 19, 21, 26], [13, 14, 19, 21, 28], [13, 14, 19, 21, 31], [13, 14, 19, 22, 25], [13, 14, 19, 22, 26], [13, 14, 19, 22, 28], [13, 14, 19, 22, 31], [13, 14, 19, 25, 26], [13, 14, 19, 25, 28], [13, 14, 19, 25, 31], [13, 14, 19, 26, 28], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 25], [13, 14, 21, 22, 26], [13, 14, 21, 22, 28], [13, 14, 21, 22, 31], [13, 14, 21, 25, 26], [13, 14, 21, 25, 28], [13, 14, 21, 25, 31], [13, 14, 21, 26, 28], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 26], [13, 14, 22, 25, 28], [13, 14, 22, 25, 31], [13, 14, 22, 26, 28], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 28], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31], [13, 16, 19, 21, 22], [13, 16, 19, 21, 25], [13, 16, 19, 21, 26], [13, 16, 19, 21, 28], [13, 16, 19, 21, 31], [13, 16, 19, 22, 25], [13, 16, 19, 22, 26], [13, 16, 19, 22, 28], [13, 16, 19, 22, 31], [13, 16, 19, 25, 26], [13, 16, 19, 25, 28], [13, 16, 19, 25, 31], [13, 16, 19, 26, 28], [13, 16, 19, 26, 31], [13, 16, 19, 28, 31], [13, 16, 21, 22, 25], [13, 16, 21, 22, 26], [13, 16, 21, 22, 28], [13, 16, 21, 22, 31], [13, 16, 21, 25, 26], [13, 16, 21, 25, 28], [13, 16, 21, 25, 31], [13, 16, 21, 26, 28], [13, 16, 21, 26, 31], [13, 16, 21, 28, 31], [13, 16, 22, 25, 26], [13, 16, 22, 25, 28], [13, 16, 22, 25, 31], [13, 16, 22, 26, 28], [13, 16, 22, 26, 31], [13, 16, 22, 28, 31], [13, 16, 25, 26, 28], [13, 16, 25, 26, 31], [13, 16, 25, 28, 31], [13, 16, 26, 28, 31], [13, 19, 21, 22, 25], [13, 19, 21, 22, 26], [13, 19, 21, 22, 28], [13, 19, 21, 22, 31], [13, 19, 21, 25, 26], [13, 19, 21, 25, 28], [13, 19, 21, 25, 31], [13, 19, 21, 26, 28], [13, 19, 21, 26, 31], [13, 19, 21, 28, 31], [13, 19, 22, 25, 26], [13, 19, 22, 25, 28], [13, 19, 22, 25, 31], [13, 19, 22, 26, 28], [13, 19, 22, 26, 31], [13, 19, 22, 28, 31], [13, 19, 25, 26, 28], [13, 19, 25, 26, 31], [13, 19, 25, 28, 31], [13, 19, 26, 28, 31], [13, 21, 22, 25, 26], [13, 21, 22, 25, 28], [13, 21, 22, 25, 31], [13, 21, 22, 26, 28], [13, 21, 22, 26, 31], [13, 21, 22, 28, 31], [13, 21, 25, 26, 28], [13, 21, 25, 26, 31], [13, 21, 25, 28, 31], [13, 21, 26, 28, 31], [13, 22, 25, 26, 28], [13, 22, 25, 26, 31], [13, 22, 25, 28, 31], [13, 22, 26, 28, 31], [13, 25, 26, 28, 31], [14, 16, 19, 21, 22], [14, 16, 19, 21, 25], [14, 16, 19, 21, 26], [14, 16, 19, 21, 28], [14, 16, 19, 21, 31], [14, 16, 19, 22, 25], [14, 16, 19, 22, 26], [14, 16, 19, 22, 28], [14, 16, 19, 22, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 28], [14, 16, 19, 25, 31], [14, 16, 19, 26, 28], [14, 16, 19, 26, 31], [14, 16, 19, 28, 31], [14, 16, 21, 22, 25], [14, 16, 21, 22, 26], [14, 16, 21, 22, 28], [14, 16, 21, 22, 31], [14, 16, 21, 25, 26], [14, 16, 21, 25, 28], [14, 16, 21, 25, 31], [14, 16, 21, 26, 28], [14, 16, 21, 26, 31], [14, 16, 21, 28, 31], [14, 16, 22, 25, 26], [14, 16, 22, 25, 28], [14, 16, 22, 25, 31], [14, 16, 22, 26, 28], [14, 16, 22, 26, 31], [14, 16, 22, 28, 31], [14, 16, 25, 26, 28], [14, 16, 25, 26, 31], [14, 16, 25, 28, 31], [14, 16, 26, 28, 31], [14, 19, 21, 22, 25], [14, 19, 21, 22, 26], [14, 19, 21, 22, 28], [14, 19, 21, 22, 31], [14, 19, 21, 25, 26], [14, 19, 21, 25, 28], [14, 19, 21, 25, 31], [14, 19, 21, 26, 28], [14, 19, 21, 26, 31], [14, 19, 21, 28, 31], [14, 19, 22, 25, 26], [14, 19, 22, 25, 28], [14, 19, 22, 25, 31], [14, 19, 22, 26, 28], [14, 19, 22, 26, 31], [14, 19, 22, 28, 31], [14, 19, 25, 26, 28], [14, 19, 25, 26, 31], [14, 19, 25, 28, 31], [14, 19, 26, 28, 31], [14, 21, 22, 25, 26], [14, 21, 22, 25, 28], [14, 21, 22, 25, 31], [14, 21, 22, 26, 28], [14, 21, 22, 26, 31], [14, 21, 22, 28, 31], [14, 21, 25, 26, 28], [14, 21, 25, 26, 31], [14, 21, 25, 28, 31], [14, 21, 26, 28, 31], [14, 22, 25, 26, 28], [14, 22, 25, 26, 31], [14, 22, 25, 28, 31], [14, 22, 26, 28, 31], [14, 25, 26, 28, 31], [16, 19, 21, 22, 25], [16, 19, 21, 22, 26], [16, 19, 21, 22, 28], [16, 19, 21, 22, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 28], [16, 19, 21, 25, 31], [16, 19, 21, 26, 28], [16, 19, 21, 26, 31], [16, 19, 21, 28, 31], [16, 19, 22, 25, 26], [16, 19, 22, 25, 28], [16, 19, 22, 25, 31], [16, 19, 22, 26, 28], [16, 19, 22, 26, 31], [16, 19, 22, 28, 31], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 22, 25, 26], [16, 21, 22, 25, 28], [16, 21, 22, 25, 31], [16, 21, 22, 26, 28], [16, 21, 22, 26, 31], [16, 21, 22, 28, 31], [16, 21, 25, 26, 28], [16, 21, 25, 26, 31], [16, 21, 25, 28, 31], [16, 21, 26, 28, 31], [16, 22, 25, 26, 28], [16, 22, 25, 26, 31], [16, 22, 25, 28, 31], [16, 22, 26, 28, 31], [16, 25, 26, 28, 31], [19, 21, 22, 25, 26], [19, 21, 22, 25, 28], [19, 21, 22, 25, 31], [19, 21, 22, 26, 28], [19, 21, 22, 26, 31], [19, 21, 22, 28, 31], [19, 21, 25, 26, 28], [19, 21, 25, 26, 31], [19, 21, 25, 28, 31], [19, 21, 26, 28, 31], [19, 22, 25, 26, 28], [19, 22, 25, 26, 31], [19, 22, 25, 28, 31], [19, 22, 26, 28, 31], [19, 25, 26, 28, 31], [21, 22, 25, 26, 28], [21, 22, 25, 26, 31], [21, 22, 25, 28, 31], [21, 22, 26, 28, 31], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool278_15 : pool 278 true 5 = Pool278_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids278 : List Nat := [31913, 81065, 539817, 4209833, 33569961, 67124393, 2147499177, 597161, 2170025, 4267177, 268508329, 2147556521, 2628777, 4725929, 268967081, 2148015273, 6298793, 35658921, 69213353, 270539945, 2149588137, 37756073, 272637097, 2151685289, 2415926441, 611497, 4281513, 33641641, 2147570857, 2643113, 4740265, 34100393, 67654825, 268981417, 2148029609, 37770409, 2151699625, 2181059753, 2692265, 4789417, 34149545, 67703977, 269030569, 2148078761, 37819561, 71373993, 2151748777, 100734121, 2181108905, 335615145, 2214663337, 6821033, 36181161, 69735593, 2150110377, 38278313, 71832745, 273159337, 2152207529, 101192873, 302519465, 2181567657, 336073897, 2215122089, 2416448681, 104862889, 2185237673, 339743913, 2218792105, 369104041, 2248152233, 2483033257, 6886441, 36246569, 69801001, 2150175785, 38343721, 273224745, 2152272937, 2416514089, 2185303081, 40375337, 73929769, 2154304553, 2183664681, 338170921, 2217219113, 306713641, 2185761833, 2420642857]
def ts278 : List Nat := [1520318203320140384167945075361832742283725033223752288, 1530804487568174846533248043246226578850134311142214144, 1530900852477891055175872160316646010690936063784440064, 1526454771676790405945561622923781056994180492885000992, 1529450852890514538049933899462179296013154572290267168, 1526117494492783675696377213177313045551374358637200192, 1529113575706507807800749489715711284570348438042466368, 1520414568229856592810569192432252174124526785865978208, 1526117447347659490564689152803820608521809249266319968, 1530804204697429735743119681005271956672743654916918016, 1530900663897394314649119918822676262572675626300905728, 1526455054547535516735689985164735679171571149110297120, 1529451041471011278576686140956149044131415009773801504, 1520318250465264569299633135735325179313290142594632512, 1520414709665229148205633373552729485213222113978620224, 1529113434271135252405685308595233973481653109929824352, 1526406542076808116492561504015078904044214507193008480, 1530611474877997318457871446864433092991140149632455424, 1530611569168245688721247567611417967050270368374217216, 1520462797829838882263569311340954327074492771557970720, 1520462892120087252526945432087939201133622990299732512, 1529306494106436965612749965350519896370212380810463296, 1526406872092677412414377926629525963251170272789184832, 1529306164090567669690933542736072837163256615214286944]
def refs278 : List Nat := [0, 1, 2, 1, 1, 1, 2, 1, 1, 3, 4, 4, 3, 3, 3, 3, 3, 4, 2, 2, 4, 4, 4, 4, 2, 2, 4, 4, 4, 4, 2, 2, 4, 2, 2, 4, 4, 2, 2, 4, 4, 4, 4, 4, 4, 5, 6, 6, 5, 5, 5, 5, 5, 1, 6, 1, 6, 6, 6, 6, 1, 1, 1, 1, 6, 1, 1, 6, 6, 6, 6, 6, 1, 6, 1, 6, 6, 6, 6, 6, 6, 2, 1, 0, 0, 7, 0, 0, 1, 2, 2, 7, 0, 2, 1, 1, 7, 0, 1, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 0, 7, 0, 0, 0, 7, 0, 0, 4, 6, 5, 5, 3, 5, 5, 6, 4, 4, 3, 5, 4, 6, 6, 6, 5, 6, 5, 3, 5, 5, 3, 5, 5, 5, 3, 5, 3, 7, 7, 3, 7, 7, 7, 3, 3, 3, 3, 7, 3, 7, 3, 7, 7, 7, 7, 7, 7, 7, 3, 7, 3, 7, 7, 7, 4, 4, 4, 3, 4, 4, 4, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 3, 4, 4, 3, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 5, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 6, 6, 6, 5, 5, 6, 6, 6, 6, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 5, 5, 6, 5, 5, 6, 5, 5, 5, 6, 6, 5, 6, 6, 5, 6, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 7, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 7, 7, 0, 7, 7, 0, 7, 7, 7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 1, 1, 4, 6, 1, 4, 3, 0, 2, 3, 5, 4, 7, 3, 0, 6, 7, 5, 1, 6, 5, 6, 0, 7, 5, 7, 0, 0, 0, 7, 0, 0, 3, 5, 0, 1, 2, 1, 1, 4, 6, 1, 0, 4, 6, 3, 0, 4, 7, 3, 0, 3, 3, 5, 7, 7, 5, 6, 0, 7, 5, 5, 6, 5, 0, 0, 7, 0, 0, 0, 8, 9, 10, 9, 10, 9, 9, 9, 9, 11, 12, 11, 11, 12, 11, 11, 11, 12, 12, 12, 10, 10, 12, 12, 12, 12, 10, 10, 12, 12, 12, 10, 12, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 12, 13, 14, 13, 14, 13, 13, 13, 13, 12, 8, 11, 15, 8, 8, 8, 12, 11, 15, 12, 8, 12, 11, 15, 8, 8, 8, 15, 11, 8, 11, 15, 8, 15, 8, 8, 8, 11, 11, 14, 14, 14, 14, 14, 11, 11, 11, 11, 14, 11, 11, 11, 14, 14, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 11, 12, 12, 12, 12, 11, 12, 11, 11, 11, 11, 11, 11, 11, 12, 11, 12, 11, 11, 11, 11, 12, 12, 12, 12, 12, 11, 11, 11, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 12, 11, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 11, 11, 8, 15, 8, 8, 15, 8, 8, 8, 9, 15, 15, 15, 9, 15, 15, 9, 9, 9, 9, 15, 9, 15, 15, 15, 15, 15, 15, 9, 15, 15, 9, 15, 15, 15, 9, 15, 10, 13, 14, 9, 13, 13, 13, 10, 14, 9, 10, 13, 10, 14, 9, 13, 13, 13, 14, 14, 13, 14, 9, 13, 9, 13, 13, 13, 10, 10, 9, 10, 10, 10, 10, 9, 9, 9, 9, 9, 10, 9, 10, 9, 9, 9, 9, 9, 9, 10, 9, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 10, 10, 10, 9, 10, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 9, 9, 8, 8, 13, 8, 13, 8, 8, 8, 13, 8, 13, 8, 8, 13, 8, 8, 8, 8, 8, 13, 13, 13, 8, 8, 8, 13, 13, 8, 15, 8, 15, 15, 8, 15, 8, 15, 8, 8, 8, 15, 8, 8, 8, 15, 8, 15, 8, 8, 8, 8, 15, 15, 8, 15, 15, 8, 8, 8, 15, 15, 15, 8, 15, 8, 15, 8, 8, 8, 15, 8, 15, 8, 8, 8, 15, 8, 15, 8, 8, 8, 8, 15, 8, 8, 14, 14, 13, 14, 13, 14, 14, 13, 13, 13, 13, 14, 14, 13, 14, 13, 13, 13, 13, 13, 13, 14, 13, 14, 13, 14, 14, 14, 14, 14, 13, 13, 13, 13, 14, 13, 14, 14, 13, 14, 13, 13, 13, 13, 13, 13, 14, 13, 14, 13, 14, 13, 13, 13, 13, 13, 11, 9, 12, 8, 12, 12, 11, 14, 11, 9, 15, 9, 13, 10, 8, 15, 14, 13, 11, 15, 8, 15, 8, 8, 8, 14, 8, 15, 13, 14, 13, 8, 9, 8, 13, 12, 11, 11, 11, 9, 15, 9, 8, 12, 8, 10, 8, 12, 14, 11, 14, 9, 9, 15, 13, 15, 8, 15, 13, 14, 13, 8, 15, 8, 8, 13, 14, 8, 13, 8, 16, 17, 17, 18, 18, 17, 17, 17, 17, 19, 19, 20, 20, 19, 19, 19, 19, 16, 21, 22, 23, 16, 16, 16, 21, 22, 23, 16, 16, 16, 22, 23, 16, 21, 21, 23, 16, 22, 22, 16, 23, 23, 16, 16, 16, 22, 22, 21, 22, 21, 22, 22, 22, 21, 21, 21, 18, 21, 18, 21, 21, 21, 18, 21, 21, 21, 21, 18, 21, 18, 21, 21, 21, 21, 21, 18, 18, 18, 18, 21, 18, 22, 22, 22, 22, 20, 20, 22, 22, 22, 22, 20, 22, 22, 22, 22, 22, 22, 22, 22, 20, 20, 22, 20, 20, 22, 20, 20, 20, 21, 22, 21, 22, 22, 22, 22, 21, 21, 21, 21, 22, 22, 22, 22, 22, 21, 21, 22, 22, 22, 22, 21, 21, 21, 21, 22, 22, 22, 22, 22, 21, 21, 22, 22, 22, 21, 22, 22, 22, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 21, 22, 16, 16, 23, 16, 23, 16, 16, 16, 23, 17, 23, 23, 23, 17, 23, 17, 23, 23, 23, 23, 23, 17, 17, 23, 17, 17, 23, 23, 17, 23, 23, 17, 23, 23, 23, 17, 16, 16, 19, 16, 16, 19, 16, 16, 19, 16, 16, 16, 16, 19, 16, 16, 19, 16, 16, 19, 19, 19, 16, 16, 16, 19, 16, 19, 23, 16, 23, 16, 16, 16, 16, 23, 16, 23, 23, 23, 16, 16, 16, 16, 23, 23, 16, 16, 16, 16, 23, 16, 23, 23, 23, 16, 16, 16, 16, 23, 23, 16, 16, 16, 23, 16, 16, 16, 23, 23, 23, 16, 16, 23, 16, 23, 23, 16, 16, 16, 16, 16, 23, 16, 19, 18, 20, 17, 19, 19, 19, 18, 20, 17, 19, 19, 19, 20, 17, 19, 18, 18, 20, 19, 20, 20, 19, 17, 17, 19, 19, 19, 18, 18, 17, 17, 17, 17, 18, 17, 18, 18, 18, 17, 17, 18, 18, 17, 17, 17, 17, 17, 17, 18, 17, 18, 18, 18, 17, 17, 18, 18, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 17, 17, 17, 18, 18, 18, 17, 17, 17, 17, 17, 18, 17, 17, 17, 17, 20, 20, 19, 19, 19, 19, 20, 19, 19, 20, 20, 20, 19, 20, 20, 19, 19, 19, 19, 19, 19, 20, 19, 19, 20, 20, 20, 19, 20, 20, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 19, 19, 19, 19, 19, 20, 19, 20, 20, 19, 19, 20, 19, 19, 19, 19, 22, 17, 16, 21, 21, 23, 19, 22, 22, 16, 23, 23, 16, 16, 16, 21, 22, 22, 22, 23, 17, 17, 19, 16, 18, 16, 20, 23, 19, 19, 20, 16, 16, 17, 19, 21, 22, 22, 22, 23, 17, 17, 16, 16, 21, 16, 23, 23, 19, 19, 22, 16, 16, 23, 16, 16, 18, 21, 20, 22, 22, 17, 23, 17, 19, 19, 16, 20, 19, 16]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work278 : certified 278 4 ids278 ts278 refs278 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool278_04,Pool278_05,Pool278_14,Pool278_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids22.map (fun h => (22,h)) ++ (ids8201.map (fun h => (8201,h)) ++ (ids268435465.map (fun h => (268435465,h)) ++ (ids105.map (fun h => (105,h)) ++ (ids278.map (fun h => (278,h)) ++ ([])))))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([22, 8201, 268435465, 105, 278] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact False.elim ((by decide : 1 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 9 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 129 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 2147483649 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · refine ⟨_,_,_,work22,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work8201,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work268435465,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨_,_,_,work278,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work105,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · exact False.elim ((by decide : 32790 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 16777238 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 134217750 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 24585 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 2105353 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 268443657 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
    · exact False.elim ((by decide : 2415919113 ∉ ([22, 8201, 268435465, 105, 278] : List Nat)) subd)
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([22, 8201, 268435465, 105, 278] : List Nat)) (hd : D ∈ charts (count u x))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
