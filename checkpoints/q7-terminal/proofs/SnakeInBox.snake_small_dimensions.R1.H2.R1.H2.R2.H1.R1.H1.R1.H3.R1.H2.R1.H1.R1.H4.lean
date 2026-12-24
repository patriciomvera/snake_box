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
def b0 : List Entry := [(32790,27113,16,0x4184c2251a28144e140c270b83868a9340c2b0b838e0d1918628d1a5c26861766dc1834d0b1332d0a9415468d4b5c2a8617274db830719166850aa214c8d19644c909a50a954b365b40fc2fcf9d36e0c1c6850b0a355191660509312ac49a112c4c91),(32790,76265,10,0x4f99127526859f1a3c50e56acfcb9e6d72c5617c68f53a967da56c2650897e74e372a45b937e6df9e2e59214187ef44a4d0b1438a8d2f3eb8f2e1839112),(32790,535017,14,0x17efdf770aa6d7c2c8b125428d417225c91326cb9d890abdfa37e0b9126ccb522d081d6870ad62ed8b1228b862e147979f),(32790,4205033,18,0x13a54ea93df1f38799103490a0c8906c59c2a6f0b2266cd576e5d895624ccd030c0811a3468d8bee4eb93661a1c6468c952745a15644c8212224a5ea8c881a58712145c7862f3e3910a),(32790,33565161,14,0x5fbf7ef44bcd0b145830e42cea6f0b2264950a3474d978512bdfa3b3cde16870ab322c881b64689d62ed8b1424b862e147979f),(32790,67119593,14,0x5fbf7ddd1accc9372cd4a1566449c17225c91326ce97890abd7daa7b0b438c489564409d62ed8b1228b852e187979f),(32790,2147494377,10,0x52a54984440f2b0ae1c30c34285989126427566cb1e661f963f09c2e592141966ca112469d262408db2665d1b7460f2a1c69112),(32790,2147551721,12,0x4f8552d5c7169c9b3274c3234b8f16587092e143a0d4b371c59746cd1e30c4cad3a5561c22b072d1235214),(32790,2148010473,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2149583337,28,0x44a53a6d19b46d32344de1e7260e9942444af1a3910a24d0b3420527ac1cb068c),(32790,2181040617,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2415921641,12,0x4f856ad3b70c881382e44b92264d98a8c88322c6971e24b850e8366cbb70c481384e853a2468d98a8c48312a6569d22b44ac1c35214),(32790,92393,8,0x41851143079186f608c27ec3c8c37d84613ef0eb42a72a3c8c37d44613ee8db226e0e1aa4f230df49184fb936c49b838e0d193052a54b16f36d8c26cc3234598936264aac3890a0c254a944a8b0e0cb1775758c274c3438906142cc4ab1324d51a4448511a346144a4d0b2a345140c1512a2c3832c5ed9e6309e30d0e241851916646910a24549a93284889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(32790,551145,12,0x54a906a30a10330a810619122c258912a420c9a8c4ab120648c295519166440d12a0c11122120c0a42444ac1071214),(32790,33581289,16,0x10a241a10270a81026954a5c2c8617c78b383071895422550834c499119329342ca8d08687120c282a544a8b0e0ca2d0ab02251916644c4323488512),(32790,600297,30,0x4f890afd7837ddba34e4c9b12d48953b58bb62c48a2e18b850eb365091132a95598d0e241852b952c8890ab668cbf36fcbbf3abc71f),(32790,4270313,10,0x4f991274cb4fcdbc307151a3c50441934a9d4f7b5f09c7e79f9d2eecd9a625589332468d3a6fcd972bbd09e1aafceb72a5c9c83084889836ad3f367951a50608a81221214187e25a997de1d5e7ce185c7951a28a842e1839112),(32790,33630441,30,0x13e54e950ae2428e8c1210f8e0c354e977ba784b5b344d11214fcbbf3afcd9f8512bdfafb62de12acc89b64689d62ed8b1424bcfae18b850e),(32790,67184873,30,0x13e242af5f6795c3336a9ec220eb122d0e152758bb62c48a2e14b860eb365089234ead7a6d891628c4a91b64ccbf36fcebf2ebc71f),(32790,2147559657,10,0x4499329342ca8d0838520d07938683cac341e661e283f09c346641850204c9a552970b1f85f1e2ce0c1c6254d312666c52624cca830b0e2a34210892290a0c89329342c715085468a2e1839112),(32790,2631913,14,0x5fbf7dbbadaf860b922e44992c5ce9b8512fca774b64615224c887468db72ed8b1424b862e147979f),(32790,4729065,28,0x44a30a94c5439508342a428a060422144908922d0ab4205254f8326a312ac481923418483041091127d11214b042428b070c),(32790,34089193,27,0x13ddc2bf79b5cec2b061c2ec8b3a3c4950a343a74eacd9f972c88924283053f3cbc71f),(32790,67643625,30,0x13ecd942444db32fcebf2efcd9f8512fd7d9b4b0b42054dd62ed8b1424bcfae18b850e),(32790,268970217,26,0x42a93afecb9d84bdf746eb173cbcf8e4830a322cc8812993eb7cb1984b567e5df163c7d21418a842224a870a),(32790,2148018409,28,0x11255061250896264890ad42c7e12cf0f18444852c10b070ca34a428422442214dcbd03049a1622d0ab42090614),(32790,37759209,10,0x4f993a977ba785f9726fcdaa3478441a551895274aa7dc2185f1e7060e1a6255893214a931264151a10468508138482122a0409485061f894a634384151a28a842e1839112),(32790,71313641,14,0x10afdfcdb5f0b3266cbc49953c461a34591320a4ca12224448b2a230887861a10385170c3c4a644bf7fed57c25da153a50e2a10b862e3c2979f),(32790,2151688425,18,0x4e952aa3220b0e083490a0c8906551644d91035468b2264149910264617918442112c0811292aa3220696085871214183910a),(32790,100673769,12,0x152a54610a8610c2a040a30c89166244a909f2ab7cb1584b567e5df163c8890a5820fac1c71214),(32790,2181048553,10,0x52a54984483204a81030c3428598912642654a95103ccc2c48952c4287081f84852a163f0967479c10307121418a842a1c69112),(32790,335554793,9,0x51a345842610270a81028c3428559122642542917dc9d726cc5fbee4e9b5c786125e7c74ca0c2b08cbf7dc9d36b8f2f3eb860e44485291065091),(32790,2214602985,12,0x152a54610614814a040930c89166244a90954283cac26103cac341e561304111214b042c1c71214),(32790,2148075753,12,0x13e4c29551916344909112b042c38b850e95064d46254c9114b042c38b072d1235214),(32790,2149648617,12,0x4f852aa322c69608587092e143aa498372e4af6ea308a624cf185a748995820b2c38b072d1235214),(32790,2181105897,12,0x13e4dca18270985c7961c12b042e143a55ca9ed0c612a6169d587052c1cb042d1235214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(32790,2415986921,12,0x4f8526551a35bee17c3f50be1305d71e6458a99644cd21222560824b850e832a4d2a557de17c3ed0be1305cb2d3ac4a9a624cca2242960822b072d1235214),(32790,2150107369,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2181564649,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2416445673,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,2153777385,12,0x4f852aa322069608587092e143a0c9a8c4819582161c22b072d1235214),(32790,2183137513,12,0x54a90a7c1a572e3a3c6169d34c49915a256081ab870a6448b109eb072c1a71214),(32790,2216691945,20,0x4c98bc70da53a64da2a4ca1222442f1a3910a24d0b34207120c),(32790,2418018537,13,0x13a6449cfa93420889165468f14522440a92b045d32b4ead123178e),(32790,2248149225,12,0x152a5461068610c2a040930c89166244a909eb072c1a71214),(32790,2449475817,12,0x4f852aa3220c8b2e3c6960824b850e832aa54ab4b85d0c3ed0be13068bb12640b5d2ab4ea2242960822b44ac1c35214),(32790,92521,30,0x13efdf76eb63e16c7070b648f8449575b1f0b12acc9112709d0a7448d417225c913274dd2a50aa5f79d530bc3874a372ae8d8a266aa54897de6d2c2e8d1b78746372654e56284a9546e55f1c6c50d3726d89162e1ecd942248dab488512a7db09e1275d895624c898aef8b5d2a72bbe2d6c9be3868cbf3afcdaf0efcb9f),(32790,551273,31,0x112a54a9baa66162448162b56ad4a8d9e1e6448b3c3041e992275ad4f7757096624189922f4e953832bd1a573ec16c261f1e35728186c789211245a102d4a8dcf70570987a74cdca061a9d22885126841a162b5da166854e241852cd942248dab488512b668cbf36fcf3f3a5d787),(32790,33581417,24,0x10a95283490289c2d0a1612c4893217e9d2a8c4ab838c0a10236c99f746dd1e342a238a8c8b10b57eabf2f74a9f7874dbc3c70638a2d0a9ca0458102946a322d40a11644d9103488512),(32790,2147510633,16,0x10613089468a0513850309c2e0e1a2a4d030ac2e0e383464618a34695b766cd342c4ccb42a50551a352ebd3a719166850aa214c8d19644c909a50a954bcf8f1c6850b0a355191660509312ac49a112c4c91),(32790,2147559785,10,0x14a94fdca1f0b72e1e25ab4e2e393a64d986870a2e18b8f0e2c4e7ceacdaa51f96470fd4ad84ca11244e372adc9972c90a0cb36508923338b8cc232c1c32e8dba30783aa1c69112),(32790,2148018537,20,0x4cb971ed16841a912b05c897244c9d310abecf2586e51b6e8d996a44eba3069a102b58bb62c4970a3cbc38ea34a7576e5d7871c885503049a1622d0ab4207120c),(32790,2151688553,14,0x10a251a361c41ef0630b93624c98687191a2a4ec58c2cab09c355db9762558933340c2112468b42ac89b02240a54b569dc17224c9b644d81130c8d10485161c5c78612b54a944b5460b91265a1530d0e146244813368892a34b8f2e1829787),(32790,2181048681,20,0x4cb971eb87583b0aa1469a916840a9d310abd8706191064689d62ed8b125c28f2f0e3a8d29d5ec9d7c25d7871c885503049a1622d0ab4207120c),(32790,2214603113,12,0x54a951841848185615c3850930c89166244a909f3ab7cb1584b22242acd942248d4ba56c1032f0ebc30783ac1c71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(32790,616553,30,0x4fbf7ddb638585d127429d183505c917224c9b3b52a44beee4b6a9385091126bdc55c2c489936f0c2c10f0e8c2a72942997de1d389063a30a843a3628d562452a44ab76d42050403060a020406c6290895820db624f8d3c30648bc3a30e372ad8a162e1ecd942444dcb890614a9ef6ae12b320d2f2986106020103018102836314d891662548a9122120c2862bbe2d74a9cb668cbf36fceaf0efcb9f),(32790,33646697,29,0x13efdf76f363e16c70b0bad8f85b587c2d0a1c1459e6c7c2c8b122709d0a7448d1b3cf6a44a3aba8e122dc9bc30b043c3c30b51bf4a171abb85d18542051a6648d93aa4520c7879a162872a44ad7aff19b785d18582110a36d48b2266893c3c30e372cd4a152e1ed5a4428953aec8b12b64cd3f36fcf2f0efcb9f),(32790,2147575913,8,0x10614450c1e461bd823087b363646136d0abc3a72cd4e9184eb226e8db8386ad52f1184f312ae4eb126e4db838e0d193052a54b6ecdb234c4c96624caac3890a0c254a944a8b0e0cbaf4eb438906142cc4ab1324d51a4448511a346144a8b0e0cbcf8f343890614645991a251292a34d0b14444940c14549a93284889),(32790,2648169,16,0x10a2416120c2810264d8587151a5060431328449119329342ca8d08687120c282a544a8b0e0c516149912d0e2418c0c1464584323488512),(32790,34105449,29,0x13efdf76d8e1617449d0a3478dbd8952fbbf9d6f09a36f0f161945a10aa4520c2872a54895af323449e1e18708372cd4a352254b87b569112156cd3f3cfcdbf2ebc39f),(32790,268986473,25,0x41a1628484830a221468930a50abd75e1cff0ba186dbb367cba41828d342cd0a949488532344885f95dd0561156cd1f7275c9b30a4409a922942a57dc9db67dc9b2c28d502462ca48c38594e1302120c28c4ab12084491),(32790,2148034665,8,0x112a54830aa322c4940a12c489520b0e0c83468b42a41499130a9526840b2a34294506040c2214490892290614),(32790,100690025,27,0x3b9f7efbad8f85b1c4c2f063c2870f1da352ebd3ad0e146e588372acc933225c393b97120c295ef16ba54e3f3cfceaf0efcb9f),(32790,2181064809,16,0x4289058485020c09a55295e7c78b1c6254d31268449119329342ca8d086871a154830a0a956aa3838c0a18766c43234c8b322688512),(32790,2148083817,12,0x152a4faedcb87950991234b042e14b8f0e2c5654fa56a858ac262c7b71585e1d32f0c1e2d5bec96c25ab54b2e8ddd32f0e952ef8b1ead950b612ce8f18341d11214b042c1c71214),(32790,2151753833,8,0x13e14482a2bd9cdb2309b6a758992b3ae4612f675748c27591a666d899625599726608d1a3637613c3bb6c613765a9d666cb98687191a2a4d499424449424b062a143a0ce853a559e29230997461d1b644cd1e485090ca51273eb2f0ebc3070f14a8b0e24283189962549aa348890a23468d76e5ca93526509112bc707),(32790,2181113961,10,0x14a94fdd61f0cc687120c295cab72e1e6446850e2a10b862e3c38b13993ea5458c1f0b72e54b566d47e591c245b956e4cb96ad4aa372a4cbba30f8b1e381d21418a842a1c69112),(32790,2214668393,30,0x13e744994a651e1e230a11246c1978604342a4d1126858e141551f6ef0f85b972c565599284491e2e2b099444853c30f0eac1071214181e242af5e66d53d8443438549d62ed8b2f0e48a2e14b860e),(32790,2150115433,16,0x10a7c498d0e1482c241850204c9b2ecdaa34a0c0862650892290a0c0f129342ca8d145c3070a952a228b0a4c89687181828b06085e1c7323488512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(32790,2152212585,28,0x44a30a94c5439508342a428a060422144908922d0ab420527ca8326a312ac481923418483041091128890a58203a428b070c),(32790,2181572713,26,0x5b855275cf9b3b09c483073a3c519167461910253ae50e1b430903890a3a30a840c7479112543851b),(32790,2215127145,9,0x51a312cf74138540830ecd8c6850a90b732e242832ad16840a5d2a71c9d7260da91065091),(32790,2416453737,10,0x13e24ca549a1620a8d0829420d08198540812424d46255890334acbb36c4ca8304151a10844914850607894a9342c415085468a2e1839112),(32790,2185242729,16,0x10a54a8945a156044a2c18217871cc8d32264a24c98a840e6871a15293e0b090a0418134aa7080f8785d0c25dc185420e312a6989342248875c39214188890a),(32790,2218797161,28,0x44a30a9499d65e1d7860f2a1c21899262a428a060422144908922d0ab420527ca832693126c48192342840ac242418128890a58203a428b070c),(32790,2248157289,12,0x54a951842a18430a81028c3224598912a4254fa143056131c20561ad42c5612cf0f18201d11214b042c1c71214),(32790,2483038313,19,0x41a345842610270a81028c342855912216e8fbc21859122174ab93ae4c29106cc899352ce0c29858202c36706d8c26d50e145a81230f4ea41851895624042112c4c91),(32790,11241,28,0x1128d29d8590e11c8851268588b42ad08149f3a53e347ab36a54fe856c245f9b34dc9972d59f977c58f222428fa428b070c),(32790,19433,28,0x44a34a6eb84384ee1643846d0308851268588b42ad08149f56a5d62648116b537855c259890235aa51f5507099624482214dc9926e59f9e2e56a7d6ad85f972cf4abc3c74fa428b068c),(32790,2147486697,28,0x44a34a74dd708709d5e347221449a1622d0ab420527ac1cb068c),(32790,2147501033,26,0x10a8d4b9842f613d5db976854e241940c1464588b226c88129f12952a3630858c26189922d0a936870b52a3c200e17060cb42ac48936871a162052e5c7460f2428b0e2d3a306a224a858a),(32790,27369,18,0x4aa352450309061464588b226c881a88a30201c3408b02060a54a8c8b105871214182110a),(32790,76521,14,0x5fbf7ef44bcd0b145830e42bd9ae7615830e322cc89925428d1d365e144af7ebecf0385a1c2acc89b64689d62ed8b1424b862e147979f),(32790,535273,20,0x132628858100e1a045810246150a10bcf8ea34a42810885503049a1622d0ab4207120c),(32790,4205289,26,0x42a33a55458704242832fdf7478de70af84baf3e388b226c881299418510a184890906121418a842224a870a),(32790,33565417,18,0x12a528898100e1a045810286160c10bcf8ea3524281090650305191622c89b2206910a),(32790,67119849,20,0x4c98a216151185810246150a10bcf8ea34a42810885503049a1622d0ab4207120c),(32790,2147494633,18,0x12a5288985e4616040a18583040ea3524281090650305191622c89b2206910a),(32790,84713,28,0x1126cfad3143c302110a24f0f3f2e7ced76f457341c2f4e99d615f091265d79f1ad0b342a527c2955aa7ca8387ece1c245f9b644cabf3a5d9167c78d12b549f163d5af167c78d222520c0a5820fa428b068c),(32790,543465,8,0x44510b0201c3408b02048c52a4d0b10444951a14527d4a952bb72e58a905870fa428b068c),(32790,2116329,18,0x12a8d49140c24185191622c89b2206a228c08070d022c08182952a322c4161c485160d182110a),(32790,4213481,28,0x44a3367fdac385e1e3e76fdf7878eeb0af84baf3e348b42ad08149f0a55e7c78d12a0c28850c244848308890a3eb042428b068c),(32790,33573609,18,0x12a8d49090650305191622c89b22069444c08070d022c08143152a322c4161c485160d182110a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(32790,67128041,22,0x44a951820103850281c2a040a30c4895644884fbcf8f1f5834e0c99768dfd617b09eaa5c89d6855a105e7c6a418d0e14),(32790,268454633,13,0x5fbf7df52aad8a372acc8936c48b427429d123478d9789468d1afaae0e12ed0b32244cc90afac2a61d61770b132c891662409d52e468bd32d08352254a2d187579f),(32790,2147502825,18,0x12a8d49140c24185191622c89b2206a228c08070d022c08182952a322c4161c485160d182110a),(32790,2147551977,12,0x4f852aa2c38c8b1a582092e143a55c5a7561c906111214b042c1c35214),(32790,2148010729,20,0x13262f1a3a8d290a042214dcbd03049a1622d0ab4207120c),(32790,2149583593,12,0x152a429f7169d90616081ab870a6448b109eb06ac1c71214),(32790,2151680745,8,0x11274298a26bc3a60e125e3474c9949a1038a8d22243550e14527ac1ab070c),(32790,2181040873,20,0x4c98bc68ea34a42810885503049a1622d0ab4207120c),(32790,2214595305,20,0x4c98bc68ea34a42810885503049a1622d0ab4207120c),(32790,2415921897,12,0x13e550614428612242418444852c103614aa8c8b32206960824b06ae1439214),(32790,2147566313,8,0x429f1144a96e8d9a305160c1b1144c9af0e9c3052a54a3baa0e1b56b3541c2e4e9b30d8f173362160bc30b6c61366189922c8d15644cb2c3890a0c5e345929f12952a3ba60e1b56ab341c2e4e9b30d8f173362dc2db184d9862648b438d0a932ca8d14444960c1aa858a),(32790,2148025065,8,0x4288a30201c3408b02060a4fa95191620b0e24282d60d184a7c4a549a16205160c1aa8d2224a858a),(32790,2151695081,18,0x4a94a26449af0e947040e18a96a8b832c89b02261f1e2090a2c383178d102e8d48952c31325560818724281090614a979d1e3940a1822c89b2206910a),(32790,2181055209,18,0x4a94a26449af0e943862a54645882c3890a0c5e3440ba3524281090650305191622c89b2206910a),(32790,2214609641,20,0x132628858100e1a0458102462952a3630858c26189922d0a932d729517065a1526c08987c79a16208890a5e2c40da34a42810885503049a1622d0ab4207120c),(32790,27497,16,0x42608080e140a070a060385c1c3430c51a5478401c2e0c194831a1c34d0b136854a0aa352251e10070b8306461c6459a142a8853234c8992a50a954e21430b83071a142c28d54645981424c4cb12ac4991),(32790,2147494761,7,0x13a14a9d5191048519163c6890c89329342cd081c29429546254991608140e140c070b83868c52a553e856c2f8f1c3459895624c8904850622242978e),(32790,2147502953,22,0x42894a920503858912642a5460b200e17478c31225485e7c78e1a194a652a3630858c26189922d0a931a906343869a10282a8d4a912dbb36c4cac1a30e15b0d0e5030d8bb42a508b226c882214c8d12),(32790,92777,29,0x4fbf7df3cd8f85e1c2c2f2c3e179d1f0b42a5051379b1f0b22648b447831e143909d0a7448d1e37468d4754070dfbcecd1b7878e241851b96324ea54897f5ce1c26de1e18dc9963954a11a5528bd32709372cd4a3726d48952e1ed5a4428953ad92c9e12c4ebb22cc8992af78b3d2a70d3f3cfcdaf0efcb9f),(32790,551529,20,0x131442c08070d022c0812314a9342c4151a4448508a34a42810885503049a1622d0ab4207120c),(32790,4221545,8,0x10a228c08070d022c08182952a51408070b830658912ac89905871214184a952404070d1408070b83065a1528c14184850631224c82a348890a),(32790,33581673,18,0x129444c08070d022c08143152a322c4161c4850608a3524281090650305191622c89b2206910a),(32790,67136105,20,0x4c510b0a88c2c0812314a951b1842c6130c4c916854996a5450201c2e0c19685589126d0b104448508a34a42810885503049a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(32790,2147510889,18,0x129444c08070d022c08143152a322c4161c4850608a3524281090650305191622c89b2206910a),(32790,2147560041,18,0x4a94a225eaed0ab226d8b96d9e230b62c7ac388c2f0f1c5e1ca18583040e9d3aa4a5820e242830f576f3ae0e19e15f0912a5d7871cc8b32266910a),(32790,2148018793,20,0x4c98a2160403868116040918542840ea34a42810885503049a1622d0ab4207120c),(32790,2151688809,26,0x10a8cea9296083890a0c8921408a060a54587121418bc38e22c89b2204a7cca0c28850c2448483090a0c54203a224a870a),(32790,2181048937,18,0x4a94a2260403868116040a18583040ea3524281090650305191622c89b2206910a),(32790,2214603369,20,0x132628858544616040918542840ea34a42810885503049a1622d0ab4207120c),(32790,2147568233,28,0x449b3e628a4a8d222429e1810f0f073b5dbceb83867857c2449975e1c6b42cd0a949f0a554acd61547c245e1d7460f51fb8070b83067ece1c246cf1b3384cba36f0eba3078b95644d916344a956ad4aa372a4cb9e35f50b61b543656158a1f0b72e4cdbe3478b222520c0a58203a428b068c),(32790,2148026985,8,0x44510b0201c3408b02048c52a4d0b10444951a1452a54a93ebb72e1cb1520b0e2428b068c),(32790,2149599849,18,0x129444c08070d022c0814313ea54645882c3890a075834608a3524281090650305191622c89b2206910a),(32790,2151697001,18,0x12945a7c7961c19130201c3408b02052a517065913604482428b0e0c30228d48952c31325560818724281090614a979d1e3940a1822c89b2206910a),(32790,2181057129,18,0x4a51130201c3408b02050c54a8c8b1058712145834608a3524281090650305191622c89b2206910a),(32790,2214611561,28,0x44a34a4281140c221449a1622d0ab420527c2a97a854de11f0956c5d91322f0c1e2d528f080385c1832c4895644d916204a850815848222520c0a58203a428b068c),(32790,2415938153,18,0x4a51130201c3408b02050c4fa946a6f08f85b972a459132d6ab517065811644cb987c799162090a075834608a3524281090650305191622c89b2206910a),(32790,141801,31,0x4e9d59b52a4c1640cc2e0e1820fcd9a6e4cb964851112182a552664d1121532a352a90a0c7c70d3f3afcdbf2e7978e),(32790,149993,21,0x449ed6a6ea9984b3d38766d6ce1570b72649b967e79f9b12fce973f72ed2a8384cad127961c5e7d69d1a32652b961e993b40c126841a165e7c6a418d0e14),(32790,2147617257,28,0x44a53a6cdd708709d12bc68e44289342cd0ab420527ac1cb068c),(32790,2147631593,18,0x12a6c99b52a32205ad3c3cf0c1c3a65214196ade10b1859102661499566c4af1a2ea5cdb07b09eaedcbb42a71913483281828c88322c6910a),(32790,157929,16,0x109844a10070c812a040c31329342ca8d084831a1c282a544a8b0e0cb55da15a65cdb03051913645842214c8d12),(32790,207081,31,0x13a7566d4aa38d2d87ea16c261f9d38dcaaa10fcd9a6e4cb964851112182a552664d1121532a352a90a0c7c70d3f3afcdbf2e7978e),(32790,665833,26,0x10aa4e918544611140c0e4830a322cc88129f324db766ccd060424181290a0c5420fa224a870a),(32790,4335849,10,0x13e64ea512634385082a3478452a95db972a4d850803864095020c10485061f894a634384151a28a842e1839112),(32790,33695977,16,0x10a230a10070c2813844a8106064c98a840e4831a1c282a54ab6ecdb226c8b085e7c72214c8d12),(32790,67250409,12,0x54a8c21206158570e502051864488169f2ab7cb1584b567e5df163c8890a5820fac1c71214),(32790,2147625193,10,0x14a9308881e5615c394081861a14205a6506042b50b1f84b3a3c6121418a842a1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(32790,215273,28,0x449b367d6afac29e17e6c9bd3249e1e3f54b9d135efedaaf84f553a5d79f1ad0b342a524cf852ab7d9c384bb226c8b3e3c68956acfcb9ea215b0be3c59112906051f12b042428b068c),(32790,674025,28,0x44a52146109184488a06110a24d0b342ad0814933e14aa8c8b3220689506042418444851f12b042428b068c),(32790,2246889,28,0x11294851842461122281844289342cd0814933e14aa8c8b3220689506041112906051f12b042428b068c),(32790,4344041,23,0x13efdf7d135797c2d0a945830e427429d123478dc4aad4a945a316893a366cdb96bea21c2a0418bc68e3f3cfcda428304af1afce9f),(32790,33704169,28,0x449f261242c32be849c2f8f1a254424e114256083eb068ca52146109184488a06110a24d08342c90614),(32790,67258601,28,0x449f26a5e7c78b35fa1570bf3c5cadb09385e993a256083eb068ca5230a88c22110aa0609342ad08342c90614),(32790,268585193,10,0x52a4c2250815854081861a14205a4c990e6fba3c6d69d197dd1e746cc195e7c6cca213308cbf7dd1e36a4cad3abcfad18344aa1069112),(32790,2147633385,28,0x1124c2785865546441916344a884fc2284ac10b068ca52146109184488442a81824d08342c90614),(32790,2147682537,12,0x4f852aa322c69608587092e143aa49a9eaa0e12ab4e995820b2c38b072d1235214),(32790,2148141289,12,0x152a30854200e1902570e502051864488169eb072c1a71214),(32790,2149714153,28,0x44a52146109184488a06110a24d08342c527ac1cb068c),(32790,2151811305,28,0x1126cc9bf6b0e17878e8e133a94c5420d22242978e1ad0ab420527ac1cb068c),(32790,2181171433,28,0x11294851842461122110aa0609342cd0ab420527ac1cb068c),(32790,2214725865,12,0x54a8c21508158570e502051864488169eb072c1a71214),(32790,2416052457,12,0x4f852aa3220c8b2e3c6960824b850e9352a7a80385912205ae955a74cac10b072d1235214),(32790,2147696873,11,0x4d93266d485537541c39960e1a66cb95644d91a24a85163ab0e083290a0c852a654a8d6d855c2773857c25d9132a7121418c8b2b3669488526492b142578d),(32790,2148155625,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,2151825641,11,0x4d930a6c9a88100e170608193ab0e125428424283214c95630a21c261910526559b3490a0c522092b142578d),(32790,2181185769,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,2214740201,12,0x152a30854200e190254081461912205a4cf8566c5b0a18481dbb442ae12af0e98566d49924ac50b12b042c1a71214),(32790,158057,19,0x10a7b3a4b265617e78b3b346e74cac3dce9e134dcb372afcd973ecefdf4ca1f0ba3478e9ba552eb43954e9420dcb372a5d79f0e2aa58b5b616613c7191aa06120c28c8b322088512),(32790,2147625321,16,0x1098449f4aa3838696407c34aa372ae0e1a6e4cb960eb870c31329342ca8d0e4831a1c282a557ce75f0975e1d913645872214c8d12),(32790,2147633513,21,0x449ed6b2a60f86b3c3c7096ea8f84b1da95295ab6e0c98442a99b646891038dcb37265c3d46b3aa0e15e1cb965a2561c5a7468c994ae587a64ed03049a1068586a418d0e14),(32790,223337,29,0x4fbf7df3cd8f85e4c7c24de6c7c2c89b62848b447831e143909d0a7448d1e3752a44bfae6b61a649b9336f0c2c10f0f0c2c72a94a912b5ebf4d91336f4ca214b043c306893c3c30e372cd4a152e1ed5a4428953664ebb226c8b12aef4ade2c70d3f3cfcdaf0efcb9f),(32790,682089,16,0x44610a8401c3204a81028c4aa8c8b2c382110a646890c995ebaf0e7ee5d7064c553a5da15685842418d0e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(32790,4352105,16,0x10a230a10070c812a0418193295a793430be7e7cd9ebbaba0e13ae0ca81261a1526a8d08687120c282a55ab59bcde17e7cf1b896f36c1c26dc19502561c18c0a1810c89b23488512),(32790,33712233,16,0x10a230a10070c2813844a8106065298d0e2a109061a6858a0a956ad3b7e7cf1ba8e0e30286191610c89b23488512),(32790,67266665,16,0x44610a840ac2a040a3152a57aebc39fbfee6ae13f233850c225e183b4cd972a8852c1071916644c90c995ebaf0e7eedc7e78fd53a5da15685842418d0e14),(32790,2147641449,16,0x4288c28401c3204a8106064ca4d0b2a3421a1c4830a0a9512a2c3832f3e3cd0e24185191310c8d322c88512),(32790,2147690601,8,0x10a24eaf5ef3c40387685ec224f34385591a27b4e761ac78bdaaed0ab62ec8998687191a6c78b2f0e38a4e95519163479214587160e184a9529fba63e16e5c3932c8892a34a870a),(32790,2148149353,10,0x14a930894205615c394081861a14205a64fa0c0856a16070c81259d1e301d21418a842a1c69112),(32790,2151819369,16,0x10a54a895db9768559136870a2c18217871cc8d12893262a1039a1c293d850803864095020c075c39214188890a),(32790,2181179497,16,0x10a230a10070c2813844a8106064c98a840e4831a1c282a54ab51160c6050c3b36c89b22c2072214c8d12),(32790,2214733929,12,0x54a8c21206158570e50205186448816953eb5cf1584f7cb158683020f0c1e2c1d11214b042c1c71214),(32790,2147698793,28,0x1126cd9fac23e1aa5c3893b5f59d7c25d7871ad0b342a527c9852aa42a8f87ece1c3b670e13d4cd972ac89b22c6895109587ea21c34423e1a551b95265df163c69112906050958203a428b068c),(32790,2148157545,28,0x1127c9852aa3220c8b1a2541810906111214256080eb068ca52146109184488442a81824d08342c90614),(32790,2149730409,28,0x11294851842461122110aa06093420d0b149f2614aa8c88322c689506042418444850958203a428b068c),(32790,2151827561,16,0x10a230a10070c812a0418193262040386e52d53070939d7070973a61f1e546948910bc38d687120c6854a0a956adb83261de6d8385489334cb9b10c8d322688512),(32790,2181187689,16,0x4288c28401c3204a8106065298a842418d0e1a6858a0a956aa3838c0a18766d913645842214c8d12),(32790,2214742121,12,0x152a30a90a840ac2a040a2a61912205a4cfb10a04e12142a54f61570952c4b8850c242a5b0a18483d2a74cc2fa8870bc3c4a40a7874c0712b042c1a71214),(32790,2416068713,16,0x10a230a10070c812a0418194a652afacebe12ed0a935e1c6aa1069a164830a0a956a249706560d50246302861f1e64584323488512),(32790,8399337,26,0x10a8d4db3c309422c88322cc89929f3a63e387ab362d51f1c7c58f242830fa224a870a),(32790,2155874793,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,8415465,9,0x1468d1553430b428c89102a4e14aa2c883226689449945a156840e14a0c12142120c0c44485291065091),(32790,8464617,14,0x5fbf7a25e6858a2c1872151a645913746092a146a0b912e48993a6e144acd8b1424b862e147979f),(32790,8923369,28,0x44a34b6d70c2488b420d0b342a5254facd8b527c69f163c7d11214b042428b070c),(32790,12593385,8,0x10614e88a28186040a0e955161c6440d2428b070c254a931204d51a444950e14468d1a2aa6861685191220549a93284889),(32790,41953513,10,0x52a4ce92c9a185a142c6d891264264facd8b547c59f1c3c7d21418a842a1c69112),(32790,75507945,28,0x44a5476d70c24493420d0b342a5254facd8b52b902b0bc3041f163c7d11214b042428b070c),(32790,2155882729,10,0x14a933834964d0c2d0a16126d891264265061250896264890acd8b3a3c6121418a842a1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(32790,2155940073,12,0x4f852aa322c69608587092e143a0c9a8c4a99582161c22b072d1235214),(32790,2156398825,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,2157971689,28,0x44a53a6cca2a4c8842444af1a3910a24d0b3420527ac1cb068c),(32790,2189428969,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,2424309993,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,8415593,19,0x1059c2a3453409c2d0a152149340ac2e4c107668c8a37468d4bcd0e563c519162a8853234659102426a5db349a16a048c1caa74a312ac482112c4c91),(32790,2155882857,10,0x14a933a4b268616850b1b62449909f3ab362c90a0cb365089234e9312046d9332e8dba30783aa1c69112),(32790,8480873,21,0x106235a2aa6161553270a8102aa5e6469e1e7a7ce322c489cea9f855307c2a44077a7de9c327464ca30a92a342af323558f221449a1626a4c88687120c28264c2b79d4461b766254645961c18d4a1d3e60d53364a92a348890a10c49b13284491),(32790,8939625,12,0x152a54595430b224c48902c560c9a8c48312a648c295519166440d12a0c11122120c0a42444ac1071214),(32790,41969769,28,0x11214aa8c8b322068950a4da83c3078b1161064093149b527c68f16624d089224111214b040ca5476d70c246b1e44289342cd0ab42090614),(32790,2155898985,9,0x1468d1553430b428c89102a4e14aa2c883226689449945a156840e14a0c12142120c0c44485291065091),(32790,2155948137,22,0x10a54a89475ce7c245a15644da1c28b06085e1c732344a24c98a840e6870a4eb1f85b5cb0f84f075c39214188890a),(32790,2156406889,12,0x54a8d60d4595430b2245849d6244a90953e83092844b132448566c59e1e301d11214b042c1c71214),(32790,2160076905,25,0x10654a8545913644091a1d32644a2d0ab42050e0ea0c08483090a0c44485291026954d73c309444289312ac49b12084491),(32790,2189437033,22,0x4288da758fc372c3e10eb871e193262a103920c6870a0a952ad5aa8d8a3e3878c3b36c89b2202072214c8d12),(32790,2222991465,28,0x112951db5c309124d08342cd0a949f28a1c1c32693126c4819234143e1128890a58203a428b070c),(32790,16787945,28,0x1128d2685a81222d0ab420527ce94f8d1eacda97cd2d85f9b34dc9972d59f977c58f222428fa428b070c),(32790,2164263401,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,16804073,9,0x51a2c28b42a519122642542a2c89b22048d4c8945a156840a1c90305291065091),(32790,16853225,10,0x4f9d59b52a753e696c271b9522fcd9a6e4cb96485065367650897e7589962548937e6df973c7e944bcd0e142cbcfae3ca8d2e1839112),(32790,17311977,28,0x44a349a16a0488b42ad081495064d46255890324640914b042428b070c),(32790,20981993,9,0x1468b0a2d0a946448990950a551644d910344874ca4c2634385082a348890e90305291065091),(32790,50342121,26,0x10a8d4645a81422c89b2204a7cc834aa312a4e950b2185f1e2cc4ab12641214232048c5420fa224a870a),(32790,83896553,28,0x1128d2685a81222d0ab4205254983498936240899444a40914b042428b070c),(32790,2164271337,26,0x4299064d26241893324640918a842a1c2a8d4a0508b220c8b322688512),(32790,2164328681,12,0x4f855252c10c8d2e3c5961c24b850e83524ac10c4cad3a5561c22b072d1235214),(32790,2164787433,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,2166360297,28,0x112951834662910a4699124e81124d08342c527ac1cb068c),(32790,2197817577,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,2432698601,25,0x1067cc852a8b220c899a24b850c52207291a26954a05093120c4ab12684491),(32790,16804201,16,0x105851a34bb4d0c2ecd9a32d0b136854a51a353d550c2f4e9c442991a6459a142a6591324269528553e590c2f8f1c1469a142d51916605092112c4cb12ac4991)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(32790,2164271465,10,0x4f893293420d0b1c2941810a551895274a954f96430be3c70d313259895624c8211245214181e252a4d08165468a2e1839112),(32790,16869481,8,0x105442a952de6d9184db234c4c96624caac3890a12194a944a8b0e0cbbaba4613ad0e241850b312ac4c93546911214468d1851292a34d0b145030544a8b0e0cbdb3c4613cd0e241851916646910a24549a93284889),(32790,17328233,12,0x152a5460c89312240b158326a3120c4a99230a5546459910344909190284ac1071214),(32790,50358377,18,0x129444a346f60f1184f3438c8b152745a15644c82122504d4a8c881658712141822a51a044a3220c8b32266910a),(32790,2164287593,9,0x51a2c28b42a519122642542a2c89b22048d4c8945a156840a1c90305291065091),(32790,2164336745,10,0x13e64ea5126343850b1e5468456a551b95265db5cb0f84f51a553ea16c2a843e3c70d116e55b932e59214181e94498a84343850b2e3ca8d2e1839112),(32790,2164795497,28,0x4495064d46241895324640914b042c1c328d2a0488b420d0b342a90614),(32790,2168465513,26,0x42a35225494b042c1c70615a0508b220c899299064d26241893324640918a842224a870a),(32790,2197825641,26,0x10a7cc834aa312a4e950819868590c2f8f1c2cc4ab126408a4292048c54203aa1c2aa51a044a3220c8b322688512),(32790,2231380073,28,0x4495064d46241895324640914b042c1c328d2a0488b420d0b342a90614),(32790,134228457,14,0x5fbf7af425429912345a26b62f85a166854a2c1870e978512bdfa3b3c9e164689b420d489d6870ad62ed8b1424b862e147979f),(32790,2281703913,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,134242793,17,0x4b93498904449893322a157af9aa5e1b18305e130c8d1d6265a142cc4815a65ebb22cc4ab32ec4813254a931204d112546852f3e2d089),(32790,2281710057,26,0x10a8cb9d51916485062f1c2d08922c8832264a7aa1ca858a),(32790,134244585,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346230a2c8992506063428548293284889),(32790,134293737,14,0x5fbf7af42644950a345a251bdc6abe134f0c19aa45a166854a2c1870e978512bdf995f6793c2c8d136a4441d6870ad62ed8b1424b862e147979f),(32790,134752489,28,0x1128d290a28181088512685908922d0ab4205254f8326a312ac481923418483041091127d11214b042428b070c),(32790,136325353,26,0x42a352bce483178e3e51916a65d08922c8832264a7cc832693126c4819234184830410911290a0c5420fa224a870a),(32790,138422505,16,0x42952a251685581128b06085e7c73234c8992893262a1039a1c6854a4f82c242810604d492b04313271895422489f5c39214188890a),(32790,167782633,26,0x429f32b36a9f7ab617e74e372a5cb547c59f1c3c90a0c5420faa1c2aa4ea35e99722c89af3e3920c28c8b322088512),(32790,201337065,12,0x152a54610614814a040930c89166244a90953eb7cb1584b567e5df163c7d11214b042c1c71214),(32790,402663657,26,0x42993eb7cb1984b567e5df163c7d21418a842a1c2aa4ea35e99722c89af3e3920c28c8b322088512),(32790,2281711849,26,0x10a64193498936240c91a14207e12084889485062a10a870aa93a8e785f848b2263920c28c8b322088512),(32790,2281769193,12,0x4f8552a4a6468b2c105561c24b850e8352a496264aac105961c22b072d1235214),(32790,2282227945,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,2283800809,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2315258089,12,0x152a54610a0c812a040a30c89166244a909eb072c1a71214),(32790,2550139113,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(32790,134308073,9,0x13e542a32991a2649499114e8d26e58a9767528d6a2787dad3c271f9d5220ca41851b966e54b93444851f8546532344c92932a442b142d091),(32790,134766825,12,0x152a41a8c2840cc2a04186448b096244a9093064d4625589032445caa15d08612120c0aa30a532344882932ac50b42444ac1071214),(32790,136339689,26,0x42a32ebb22d4cbaf3e2d08922c8832264a7c989329342cd081c2942ba10c24121418848895420fa224a858a),(32790,167796969,26,0x42a32ebb22d4cbaf3e2d08922c8832264a7c989328b42ad081c295d04e118848895420fa224a858a),(32790,402677993,9,0x4f954615164409135264451a7469372c54b906747dad3c265f9d6e54b93444851fa30a8b220489a932a442b142d091),(32790,2281726185,25,0x10694bcef2f08b442893120c499195126516855a103852ba0fc23111214a442122a4589),(32790,2281775337,10,0x4f832693126a8d312a6550822ac48b894a62a10d0e16546971e28a85ae1839112),(32790,2282234089,26,0x42a93a5caa2a4c8842444af163920c28c8b32204a7aa16a870a),(32790,2283806953,26,0x10a8d4979e05e11684494645a99722c8832264a7aa1ca858a),(32790,2285904105,26,0x42a32e74aa8b0e08485062f1c2d08922c89b2204a7aa16a870a),(32790,2315264233,26,0x42a32e5674978442f1c2d08922c8832264a7aa1ca858a),(32790,2348818665,10,0x4f832693126c48312a6550822ac48b893293420d0b2e3c7150828a85ae1839112),(32790,2550145257,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,134244713,9,0x1468d14d0270b2244da142a42150a349a162a518545502b0b93a55c1c7068c52a3c2686126d0e383069a166854a1015468d4b17b0798c279c9d30d0e146458ab2344e8d4655430bd3ae0c1c6459a142ac89b2344110a2465091),(32790,2281711977,26,0x429f3ab36a951a590c2e0c1038dca972c90a0c9942e40cc241214194a271721846342841f1638e8c1e0ea870aa93a8e7855848b2263920c28c8b322088512),(32790,2281726313,11,0x106157af63060bc26191a6265a142cc4815a65ebb22cc4ab32ec4813254a931204d1125468511a30a8b220489a122a4cab1425787),(32790,134309993,19,0x1061339d33f0d4a332970ca7878d53c275c18347148832906146e59b950f528cea2787d9d3c271f9d5220ca41851b966e557873e5c54aa312a2c3832c5ed9e6309e30d0e2418519162aa4c88646910a24264c2a512a2c3832c5dd5d6309d30d0e241850b2a342aa57aebc39f28c8b332e8851262544313284491),(32790,134768745,8,0x112a54830aa322c4940a12c489520b0e0c83468b42a41499130a9526840b2a34294506040c2214490892290614),(32790,136341609,8,0x10a9528906931264540918d0a1620a8d0a83468b226414991312a546440b2c38314506040c2418510892288512),(32790,167798889,16,0x10a241a10270a81026a54a4d2c8617c79c1834c4996422560838c4a91193292a34d0b08687120c282a544a8b0e0ca2d0ab0225191364584323488512),(32790,402679913,8,0x4185130b08c2c0814a952c678318589330c8d313258ad464598952090a0c254a931264151a4448511a346242a2c8992502863428548293284889),(32790,2281728105,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346230a2c8992506063428548293284889),(32790,2281777257,26,0x10a74e9551214587040c3d5f39d7c25d7871cc89b22c4a64fa9516307c2dcb952d5be696c25ab54a4dc9952ef8b1eadf50b612ce8f18381d21418a842224a870a),(32790,2282236009,28,0x1128d290a28181088512685908922d0ab420527ca8326a312ac481923418483041091128890a58203a428b070c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(32790,2283808873,26,0x429f320c9a4c49b120648d06120c1042444a428315080ea870aa93abb72ec89af0e3920c28c8b322088512),(32790,2285906025,10,0x13e24c994951a684041c29420b0906140812424d2624d8903352a312a4161c10844914850607893292a34d081c5420a2e1839112),(32790,2315266153,16,0x42952a251685581128b06085e1c73234c89b22c4a24c98a840e6871a15293e0b090a04181352a52696430be3ce0c1a624d6082c7189542248875c39214188890a),(32790,2348820585,28,0x1128d290a28181088512685908922d0ab420527ca930693126c48113342840ac242418128890a58203a428b070c),(32790,2550147177,26,0x429f320c9a4c49b120648d0a103309042444a428315080ea870aa93a8d7c275f09722c89af0e3920c28c8b322088512),(32790,2281791593,11,0x106157af124e659187360bc26161c64684313231a142c56997aec8b312accb93252692a34c49a22465508144615194c8d1324a4ca122a442b1425787),(32790,2282250345,9,0x13e14aa32991a20a4c8825422574218540818426516855a1039468b42a414991090614444850785465323441499522092b142d091),(32790,2283823209,26,0x42a35e5a112bc587645a99722c8832264a7c989329342cd081c2942ba10c241214188488954203a224a858a),(32790,2315280489,26,0x42a32ebb22d4cbaf0e2d08922c8832264a7c989328b42ad081c295d04e1188488954203a224a858a),(32790,2550161513,25,0x1067ca8942860ac3469342c54d18a5c568617060d342cd0a90295d0661188890a52203a91626a52979e05e11688512624d20c28c4ab12084491),(32790,15785,6,0x13eb567e5cf1f4c59214444930e),(32790,23977,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2147491241,6,0x52ad4aa7172185c183868f104851316444930e),(32790,2147505577,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,31913,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,81065,6,0x13eb567e5cf262c90a22247d30e),(32790,539817,6,0x13eb567e5cf262c8891f485130e),(32790,4209833,14,0x10a241935db97625589332a045030c0811a3468d8646a4185220c952745a15644c821222579f2849306),(32790,33569961,6,0x13eb567e5cf1f4c59214444930e),(32790,67124393,6,0x13eb567e5cf262c8891f485130e),(32790,2147499177,14,0x42891ac6179d84c3438c8d363cc88162849306),(32790,89257,6,0x52ad520cfb320c2932b4ea91035b9f12c48952e4d3164851112),(32790,548009,6,0x152954a4c1c18624481c34553164449214),(32790,2120873,6,0x14a954a4c1c18624481c344d3164851112),(32790,4218025,18,0x44a3067d1a35db972ac8d133ea468933264d76e5d79f1ac4ab12665408422681823068b42ac898960618112051106),(32790,33578153,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,67132585,6,0x14aa41a9418487020c1038258912a4d3164449214),(32790,268459177,6,0x14aa41a5418487020c1034258912a4d3164851112),(32790,2147507369,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2147556521,6,0x4fad4aa41b320c2932b4ea910258912a4cba62c90a22243530e),(32790,2148015273,6,0x13ea52a94983830c48903868aa62c3530e4449214),(32790,2149588137,6,0x13e952a94983830c489038689a62c3530e4851112),(32790,2151685289,6,0x4f832693126c4819514aa312a4e93834c499030208d06120c1052210911290a22243530e),(32790,2181045417,6,0x52ad4aa7172185c183868f104851316444930e),(32790,2214599849,6,0x52acfa95cf21858912670f104449316485130e),(32790,2415926441,6,0x52acfa95cf21858912668f104851316444930e),(32790,2147570857,11,0x49832544d7274c192222cab3720c2932848a9102578d),(32790,2148029609,6,0x152954a4c1c18624481c34553164449214),(32790,2151699625,11,0x499b260a872608993a22cc830848a932acda9102578d),(32790,2181059753,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2214614185,6,0x14aa41a9418487020c1038258912a4d3164449214),(32790,32041,6,0x13eb567e78b9f4c592144449307),(32790,2147499305,6,0x4f4c39307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(32790,2147507497,7,0x428d128d8687191aa061a1522c89b62ec88142c49306),(32790,97321,6,0x13eb567e78ba62c90a22247d307),(32790,556073,6,0x13eb567e78ba62c8891f4851307),(32790,4226089,6,0x13e852a8c4a93234ebb12a46aaa9a184ab1224ed7d3b584d3f36fcf17207d2144449307),(32790,33586217,6,0x13eb567e78b9f4c592144449307),(32790,67140649,6,0x13eb567e78ba62c8891f4851307),(32790,2147515433,7,0x10a246a385e3e122c89b62ec88162849306),(32790,2147564585,6,0x4f4c39307),(32790,2148023337,6,0x4f4c39307),(32790,2151693353,6,0x4f4c39307),(32790,2181053481,6,0x4f4c39307),(32790,2214607913,6,0x4f4c39307),(32790,2147572777,6,0x13eb52a90689d5c2b4ea910258912a4cba62c90a222435307),(32790,2148031529,6,0x14ab379d7430b12254b9044493164851307),(32790,2149604393,6,0x14ab379d7430b1224cb9048513164449307),(32790,2151701545,6,0x13e0d2a8c4a93aedcbb12ac4990236641842454995a754881290a222435307),(32790,2181061673,7,0x428d128e088f85a1522c89b62ec88142c49306),(32790,2214616105,7,0x10a246a3f603e122c89b62ec88363c58a125e35306),(32790,2415942697,7,0x112146a3f603e122c89b62ec88363c589145e35306),(32790,1060265,6,0x4ea5327be3e70d1e4449316483130e),(32790,1068457,6,0x52a54a0b0997579f5a746b838e0c9812c4890344d3164831112),(32790,2148535721,6,0x132652a54983830c4890344d316383530e4831112),(32790,1074601,6,0x52a505852a2aa6861bb79e750c278eb73e5cab838e0c9a302589126411124c5920c),(32790,2148541865,6,0x13e652a54983830c4890344d316382d30e4831112),(32790,2148550057,6,0x14a9526106659b8e8f1b5a746b83825c1930c48904830d134c59112),(32790,1076393,6,0x14a9526131c087071c1930c48904830d134c59112),(32790,1125545,18,0x46891af2f3eb0e3234b8f161839106),(32790,1584297,6,0x4f9d4a63e38693163c8891f483130e),(32790,3157161,6,0x4f9d4a63e38693163c7d112483130e),(32790,5254313,6,0x13264e9f6a9382061f9b7c68f9e3888908483130e),(32790,34614441,18,0x46891af2f3eb0e3234b8f161839106),(32790,68168873,6,0x13e64ca54983830c48902698b08387d30e444920c),(32790,269495465,6,0x13e652a54983830c4890344d316107d30e4831112),(32790,2148543657,6,0x4ca53a92079185c1834788262c21112483130e),(32790,1133737,6,0x52a5367cd66fcb9db665d9b3e84889832545dbde3c4613c75c1c30218992366fdfb2e8c1e2e6d69d526509112bcf8d344d316444920c),(32790,1592489,6,0x52a4c2428108449198e043838e0c982069316444920c),(32790,3165353,6,0x14a941a4c263838e041834258912641316444920c),(32790,5262505,25,0x4485064d858706cdd702309d583445030c4ab126c48119f46c32344e8d0aa185e9d2ac89903f20c291a848a9102490c833693126c480d233148852344a22490606),(32790,34622633,6,0x52a54984c7021c1c30c4890344d20c4c59112),(32790,68177065,6,0x52a50584ca342a8615a74aa9323663838a468830258912641316444920c),(32790,269503657,6,0x14a941614a651a15430ad3a554991ae041a302589126411124c5920c),(32790,2148551849,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148601001,6,0x13264c8349438306931622a4488383530e444920c),(32790,2149059753,22,0x44851a4d890604ac10b0e3234b068e2431306),(32790,2150632617,6,0x4c9906952624c8262c45489108890d483130e),(32790,2152729769,6,0x13264e98a293820e0d18522441e388890d483130e),(32790,2182089897,6,0x4c9906952624c8262c45489108890d483130e),(32790,2215644329,6,0x4c9906952624c8262c45489108890d483130e),(32790,2416970921,6,0x4c9906952624c8262c45489108890d483130e),(32790,1139881,12,0x10a34fb706fc9cdd6f0ac3821c993b4cb915624d8bb7064c9cd6230b93064411a2d4aa12225f9e7e5df9d36bc59f64699132c49206),(32790,1598633,6,0x52a4c2428108449198e043838e0c9820693164831112),(32790,3171497,6,0x14a941a4c263838e041834258912641316444920c),(32790,5268649,21,0x419ed69c4b745910343110624dc9bf365e8d76e5c9bf36f4c9d3f46ceeaa786cccbef0f1c9031488305ce93526579f566c5899326928b0b0e0ca06093120218935e7c5a112c4c91),(32790,34628777,6,0x52a54984c7021c1c30c48904830d134c59112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(32790,68183209,12,0x428d464d8587045797273c08c221c9d36bc59fd73c30976254cd0308449164419132c49206),(32790,269509801,12,0x428d46c58b72d78b3f9e046136c4a8832844d0304591064699132c49206),(32790,2148557993,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148607145,6,0x13e64c8349438306931622a4488382d30e444920c),(32790,2149065897,22,0x44851a4d890604ac10b0e3234bc58e2431306),(32790,2150638761,6,0x4f9906952624c8262c454891088924182d30e),(32790,2152735913,6,0x13274c9ea293820e0d1852245883c71112483130e),(32790,2182096041,22,0x44851adbb36c8d3226bc58e2431306),(32790,2215650473,6,0x4f9906952624c8262c454891088924182d30e),(32790,2416977065,6,0x4f9906952624c8262c45489108890b4c3920c),(32790,2148615337,11,0x1364c193375748c2b0e3930c4a9d32444240c32659566e41852650914818629102578d),(32790,2149074089,6,0x52a4c2428108449198e043838e0c982069316444920c),(32790,2150646953,6,0x52a54984c7071c08306989126411124c5920c),(32790,2152744105,17,0x1264af16369449b275c08c220ed8582161c5a746b72ec4a8c441a81824c48312665089),(32790,2182104233,6,0x52a54984c7021c1c30c4890344d20c4c59112),(32790,2215658665,6,0x14a941613e8d0aa1854882aa4cad3a3662910a468b3025891204d316444920c),(32790,2416985257,6,0x52a54a0b0a3328550c2b4ea91635c082ae0c9812c4890344d3164831112),(32790,1076521,6,0x13e952a5da6861624485b32ecd9a267d3164449307),(32790,2148543785,6,0x4f4c1d30e),(32790,2148551977,6,0x13e95282c28b59d5430975a74aa932604b1224c8262c8890d4831307),(32790,2148558121,6,0x14a94fa5da6861624485b32ecd8b344d3164449307),(32790,1141801,6,0x4fa5499d762548f73b585f9e2e9065b32ecd9a2698b22247d307),(32790,1600553,6,0x13e952612140842258992331c087071c193040d262c90622247d307),(32790,3173417,6,0x52a50693098e0e381060d09624499044493164831307),(32790,5270569,29,0x46890aff8f0f85e1c3d468b2204ea91a3460db6469c9b126483522dc9952e4862f3e1e7d3b5db49e1344df9b4449f9e4831f973e98386),(32790,34630697,6,0x13e952b6ecd9a267d3164449307),(32790,68185129,6,0x13e95261068aa9a185b972b6dc9b3224c3122409a62c90622247d307),(32790,269511721,6,0x13e952a5da6861624485b32ecd9a267d3164449307),(32790,2148559913,6,0x52a54984c7021c1c7064c31224120c344d3164449307),(32790,2148609065,6,0x4f4c1d30e),(32790,2149067817,6,0x4f4c1d30e),(32790,2150640681,6,0x4f4c1d30e),(32790,2152737833,6,0x4f4c1d30e),(32790,2182097961,6,0x4f4c1d30e),(32790,2215652393,6,0x4f4c1d30e),(32790,2416978985,6,0x4f4c1d30e),(32790,2148617257,7,0x11214683264cdd481f0b930e4dd52e7589532208d1dd51f0b72e5509112c8d32265892f1a31306),(32790,2149076009,6,0x4fa54984850210892331c087071c193040d262c8890d4831307),(32790,2150648873,6,0x4fa54a9416131c1c5221499302589120689a62c3520c4449307),(32790,2152746025,6,0x13e0c9a4c49b12065452a581a461c1d2309d7070d3132c4a93a4e0d312640c0823468d16b3aa8612eb4e9526414995221091128890d4831307),(32790,2182106153,6,0x13e952a50584c5221c1c302589120689a62c353074831112),(32790,2215660585,6,0x13e95282c28d0aa1854882aa4cad3a604b122409a62c35307444920c),(32790,2416987177,6,0x13e95282c28d0aa184aad3aa4c9852204b1224c8262c8890d4831307),(32790,2148623401,6,0x13e95293d9646110cfb9d3c25d091136ccbb36689a62c9060b4449307),(32790,2149082153,6,0x4fa54984850210892331c087071c193040d262c9060b4449307),(32790,2150655017,6,0x4fa54a9769a185891216ccbb36689a62c9060b4449307),(32790,2152752169,6,0x4f8325452a5816461766cd13a4e0d312640c08a4c483126648d1b34684d0c240c2910acd935265091129060b4449307),(32790,2182112297,6,0x14a94fb6ecd8b344d3164449307),(32790,2215666729,6,0x13e95283da6861566c4b122409a62c9060b4449307),(32790,2416993321,6,0x14a94fa5da6861624485b32ecd8b344d3164449307),(32790,1321385,6,0x13920c442930e),(32790,1329577,6,0x4d9b3e9b326fcbbf367cea12226fdfbf06bd762549915a24e9b3d7af6d65584e1aac78baf3e3510a4c5920c),(32790,2148796841,6,0x13910a483130e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(32790,2148811177,6,0x4b9f468cba2d76550c25d69d2a6c99052650911a266d1a2cf64d0c25d59b264149942444af1a2d316483110a),(32790,1337513,6,0x4895226517041c193860d2122260a8a17b6788c279c1c706989920608d1617b6790c279c1c7068c1052650911221316483110a),(32790,1386665,6,0x13920c442930e),(32790,1845417,6,0x13920c442930e),(32790,5515433,6,0x13920c442930e),(32790,34875561,6,0x13920c442930e),(32790,68429993,6,0x13910a483130e),(32790,2148804777,6,0x13920c442930e),(32790,1394857,13,0x17efdfbb12b262c1960c39069b126454893278d978906428bdb3c4613d79c1a7878e262ce4c9810885110cb462d127579f),(32790,1853609,9,0x1468b06b65b550c2fcf9b2f3e6796a18463d387d68d3a608159f32158b6ecd9a6042418149030c5220fa91a65091),(32790,3426473,29,0x4f8906428a15db97624dc1c20604262c885110cb462d12366c98319b164818899194d99342444bf2efcf3f36bc69f),(32790,5523625,6,0x4d99367d198f4e153e7549942444099105450b6ed89336e0d313240c111132fca917dd1b3068f1c5a7548812bcf8d483110a),(32790,34883753,6,0x4f837efd63c5d69d1321450aedcbb12ac4990302108922366cc99369b326fcdbf2e7441c42444af1a7d316442920c),(32790,68438185,6,0x13664d9f4663d3854f9d526509110264415142f3e3ce0e313240c11117efd62e7969d52204af3e35316483110a),(32790,269764777,29,0x13e24190a286b6118589520604262c885110cb462d12364c19b19b164818611334d99342444bf3cfcdbf2ebc69f),(32790,2148812969,6,0x48992a45198e0e10424549930686899b05450aedcbb12ac49b13240c111b326d160e0c1042454993a7148d122120c4c5910a),(32790,2148862121,6,0x13910a483130e),(32790,2149320873,6,0x13910a483130e),(32790,2150893737,6,0x13910a483130e),(32790,2152990889,6,0x13910a483130e),(32790,2182351017,6,0x13910a483130e),(32790,2215905449,6,0x13910a483130e),(32790,2417232041,6,0x13920c442930e),(32790,2148876457,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2149335209,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2153005225,6,0x12e7ca52206899b3148812bc68b483110a),(32790,2182365353,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2215919785,11,0x112149542158914326cc52204a4181978d),(32790,1337641,6,0x13ebd766d5f9d36c4895276aa9dac269f9b7e78ba62c90622147d307),(32790,2148804905,6,0x4f4c1d30e),(32790,2148813097,7,0x448d09b2c50f856307c2f8e1a3d466a11354e916e55b932e28b0c5e35306),(32790,1402921,6,0x13ebd766d5f9d36c4895276b69dac269f9b7e78ba62c90622147d307),(32790,1861673,6,0x4faf05accb5534ae134fcf087a71f9b7a64e8990a2831206189910844912b6b69dac269f9b7e78ba62c7d20c4429307),(32790,5531689,6,0x13e0c85142bceb9184bb12ac499030208ca9132f3e3c70c1aa3468aa9a185b972a4c8293221091127d20c4429307),(32790,34891817,6,0x13ebd766d5f9d36c4895276b69dac269f9b7e78ba62c90622147d307),(32790,68446249,6,0x13ebd76acdf9b3ac4895277369dcc271f9d7e78ba21498b24187d307),(32790,2148821033,23,0x468d0a251d73bf0916e55b931828b07da73f0a62c98386),(32790,2148870185,6,0x4f4c1d30e),(32790,2149328937,6,0x4f4c1d30e),(32790,2152998953,6,0x4f4c1d30e),(32790,2182359081,6,0x4f4c1d30e),(32790,2215913513,6,0x4f4c1d30e),(32790,2148878377,6,0x4f91228d16bb4eae12eb4e9526a4c9842444c1515ebb12a4f69c8c25cc11522440d48313164429307),(32790,2149337129,7,0x428d137587c3268b0906082122260cdaa748a81221b952ebc68c2c29306),(32790,2150909993,6,0x4f834644a9945c103868c29104d4991321450aedcbb12640c0842248a62c35307442920c),(32790,2153007145,6,0x4f912a45198e0e10424549930684c15142bb72ec4ab126c4c903045489103520c4429307),(32790,2182367273,21,0x11a146dd61f0b72e585079f0646149185890104665d38b4ea910246a41898b221498386),(32790,2215921705,23,0x11a2428d466d53a844916e55b932c2978d181e7ccfb69f09cdaa9f0881a983d63c885241898b06),(32790,2417248297,6,0x4f8321450af3ae4612ec499030208d1a3eaa8612a414995a7548842444a62c3520c4429307),(16777238,33622505,26,0x5cb890a0c84e853a2479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(16777238,268503529,27,0x5884e893a146a0b922e4499),(16777238,100665833,9,0x50b145a153852254b952d409c2c89165a34e951932e51b932f79dc33cfad1e38f342c4ceb42ac090d4830a383841091),(16777238,301992425,27,0x58a50a95a897205615c3861e6850b0a62449d1b4edabf3afcb9f3c885322c55814644d811244213a14e891a),(16777238,100729321,12,0x152a5cb8eb06619f53ac6116b87ae143a7d2f31845ad1eb44ac1c367f6c1985f9b16fc7be1cf469f3c74b15bb7b4595c37f8d1bc26db932e58ad4ab36afdc2385b932e3d089225ab4eadef09616e4cb8f442897bc6984b153ef0f3c3ab072c1a71214),(16777238,2181104105,30,0x5888f0a3c187213a24e851a),(16777238,101188073,16,0x44a972a658a1859122c758912a32e4c8372642aedcb8400440000000000637e6df973e2948b5a3c71e68598121234eb42ac08a41851c1c),(16777238,302514665,16,0x10a944b56ae79bc3bdcb617e5cf9b9c3d70e3c31a142c2a0ca892ad54b58bcde1c6f570bf2e7cd955c3cf322c3948d182c4b022c0a221449c1a),(16777238,369099241,12,0x142854a92f36d8c26d5b0a9785858bc2eb05e15a34f1d1f9b6c6137bb05e1dd8330af1cbc68f3f9b05e1a66db9f2e2cb31265510a4224911830b8409c3c20661543858aa35daf16ab84e9f9f3f8a97c2385f16af847fbc2b865f1697845bf3cfcdbf1e74f976458ab226885129f56e955a74fad1eb072916344c2a55db7172d84f1f9f3f8a57c2345f172f847fdc2d865f1717845bf3afcdbf1e78f97fb85b0ae3c398952cc498a42258122241214),(16777238,2248147433,12,0x54a906e54b5d430b2245968d3a258912a4285093526d4fbd3f0bc3c598931ef0e9558385ac1a8852112488b82071214),(16777238,369101033,8,0x4185126615118476149184694a9526cf9c11100000000000018df9b3c7da973abf754fc3bda7e13adcb9f1e598932ab072c1a90a0c2512652a4b75a4dc277ba53c34b67e1de9370bf3a7cd8fef5a70b3365cb312a4c6aa1c5111250305118512651a352a7615db547613c77ba93c35367e1dea570bf3a7cd8fef6ab0b3365cab22c4c7291a5092122a06281425c10),(16777238,2516582633,8,0x10614b76cc99b89330a88c23b0a48c234a54a8af36cbc26f73cbc39b67e13799e5e1a66cb8f2cc4995583960d485060b25124d2a52f76cdc2ccb9bdd33f0d6d9f84df7a9f8599b2e3cb312a4d50e1aa8594444940c144614495468cbddb3b0b32e6f74cfc35b67e137dec7e1666cb8f2ac8b135234729165092122a06281425c10),(16777238,33630569,26,0x5cb89061484e853a2479c1c),(16777238,67185001,29,0x5888f0a3c18720b922e4499),(16777238,100673897,21,0x112854a17de1e766ee9f78758932270954b909030ac2b870a64498913c59c1c2032c3420d0e14),(16777238,335554921,17,0x58a566cbb75b5b0bf2e7ce9b2cc4ab028c49b02442954afde14e13f9e14e12e9062214e4e946255c9b24c49b12065089),(16777238,34146665,26,0x5cb890a0c84e893a1479c1c),(16777238,269027689,27,0x5884e893a146a0b922e4499),(16777238,35719529,26,0x5cb890a0c84e853a2479c1c),(16777238,69273961,29,0x5888f063c28720b922e4499),(16777238,100731241,12,0x152a5cb93d387b583308f9e9c3ae1ef8f8e9e9c3ad1ef4fac1c369bb36dcfb726d8935225cf1d2c56eded16570df766db932e58ad4ab57ee11c2dc9912e5bde15c35bde12c2dc9926e58b953ef0f3c3ab072c1a71214),(16777238,302057833,10,0x14ad52b4db0561616130d74e1da1528b862e1e3a7fac1585f9d1a9c3bf1ef871faaeb6c613ad8a372acc8b73e5cf16364efdebf1e9dfd5d4709d6e548b7261cb961f4e97ddf184b17b64cfba36e8f2a1c69112),(16777238,2181106025,30,0x5888f0a3c187213a24e851a),(16777238,2415987049,27,0x5884e893a146a0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(16777238,101189993,12,0x152a5c838da4e15a3449d6244a90a142a549b7dd9bdd6570b72e7c7a214b073c3c844ac1af0e962a488b82071214),(16777238,302516585,10,0x14ad52896ae6cac2b871e18d0a163642850994a7774a385d1b68547ba3c586aa1c9062112508b82069112),(16777238,102762857,12,0x152a5c8571e74ac372c5617e5cf9d9c3d70e14799122c42850a93afbb37f7a8e13ef0e8f5835089442960e78799132c449382071214),(16777238,304089449,16,0x42a56a9698a185a142c6d891262ad4a8969dd74e1d70f7e5cf9b1838f322cc0a3226c08a21449c1a),(16777238,337643881,17,0x162959776746d6c2fcb9d3e6cb3028c49b0244295fbf1efbcba585b163c1c7979b36a7bd9987deeac238b2428307dd1a7d10a7275c9b24c49b12065089),(16777238,369101161,22,0x42a14294dd5d6309da58370eb4b184e8dd67630b70e5d20c42258952644a44e162b0f171584f7dc2d8571e1c31a14202a8d48935854cc3530ae11c3d858cc2eb06619e9c3bf1e7cf54c2d86a758c2f8f9e1c769615c33d3877a7d68f3ab070dce7630b70e5c615c18470b42a5108922c89a214c8812),(16777238,2248149353,12,0x54b9520dae938568d12c48953a42850a936a7de9f84b3c3c3d60e2af0eac1a8852112488b82071214),(16777238,2449475945,18,0x58b4ecdb226c0890a35276151d8472418e8f146459d1b22c89b2206910a),(16777238,2248212841,12,0x5ca972a41b5d630ad1a269b6c2d84dc9758330d4eb18470b954bcc6116b070d442893126844b52e44b1e2a766c9830aa7dc23859132def0961f78d3096624ca92ef8bb0ab362888b1f57de15c25509112b073c3cb06bc3a71214),(16777238,103285097,16,0x112a42b972e79dc395cb617e5cf9d9c3d70e3c299122c320c29932e5cc5e7708880080800888008637e6d3877e5cf9d5c3cf342c3948b1a284b022c09241851c1c),(16777238,338166121,17,0x58bf7e3df7d41b146c48b4b5e2d70a1c783971f26e8db62cfb93ae4d99930a4c4b366b3e7e7cf64eb7874c96c2fcb9f2c7558f36a870c1a285b028c09313241089),(16777238,369623401,9,0x50a14673cc2584f3091d876612c2787342c5520c4428a1285138409c3c20561583868caf56b3ce8f853bf1e7cf1d0fc4ebe199c123e1e2b2708f1dc143e1e2c1f08ee2b2b0af1c3c6f15b784d872ed0b342a906149f6cfab1ea87291aacd8b1512a718ab878c6dc2778c55c2b4e8d2ac8b0c44298142441091),(16777238,2248671593,12,0x54a906e636bb8568d3a258912a4285093526d4b7f7ade136f0f161ef0e9558385ac1a8852112488b82071214),(16777238,2449998185,12,0x142854a96191a2c54911854ad5ab9e6f09b5c38f16152ad54b58bcde136559163c3910a60449383441214),(16777238,2516582761,21,0x106850a32bb613c2db076179b6309e363adcca983b0ab1e3948d362f69d8c2dc397483110a64589922913de15c3c5aee13b7569d1a31a142026954892dd9bed82f0e6db184d8bce7630b70e5c616c184b0b42c5110a24c49a112c4811),(16777238,369109097,8,0x142841a346bceaa73b08e8e3cba79cf8f5950f8470f6e5c3dbbb3aca8ec239f8f3a6db973ec8b15262520c4428a12a10a9529ebc7a7a4f1f08f6e5c3bd3b6e70082800200800282637e74f5339f847ef48f8439b6e5cf9662549aa1c9060a2912a549ebc7a7a4f1f08f6e5c3bb377670088800800800888637e6cf5339f847ef48f8439d6e5cf96624caac1c330a48c29061444289211245c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(16777238,369625193,8,0x418513bc08c38364613652a549ebf73c7c2dcb871f6cfbb9f3b67e11f5c3b72e7cd962ab072c1a90a0c2512652ee9470d2da384db42a586aa1c5140c44485118512651eea4b0d4da584db42c547291a5140c24848a81425c10),(16777238,371198057,12,0x162441934b458ac3a5c5613c5989358386a2244454295597389c3f1c4e13f1ed5c9c2bcf871e5eba70ef2e4e1ef6270bf367cbae1e79916644d60d1c4a8409c342056158386a2242909112420c2a939644fc3f2c8e13f1f344fc2dcf872e3e7a70ef227e1eee470bf367c7b62e799132cb072c1a488b820a05281221214),(16777238,2516584553,9,0x58910a551a7daa4e1b5d2709d2ec8b15766d9135834724284864499328dbabf7ade1d9e6f09e2f7bade15a3ceb42c6c9b42a38694ee8430d0da184da4283111214421449946dd1a9b570d4eb784eb32ec8b15364c7291a5093820a06281421091),(16777238,33620969,26,0x5cb890a0c84e893a1479c1c),(16777238,67175401,29,0x588932e4ca2f280e166c89362e589bd2af4f8d3c38a54b93ed2c1c22cf3d3f347bd1a5521418e4db9226623c28f061c),(16777238,100664297,20,0x5885328dcb931d341c379a0e13ea85ae1e34e9e68589b42a3853024c0890a34a76109d8473c3c885126859e1d22d0ab4207120c),(16777238,335545321,22,0x42a142958626499129128e4803849d385b5b0d5e615b09d3e6edd9d615b0bf3c74fc2daf873856c2fcf3f3a7cdfd0ad8571e1c5d895624c88c7065a14202a8d8a95f085fc2d8f393a7db1728c4ab936648b226c8812),(16777238,100729577,20,0x12264c98b6fcb36bcfae3ca858f1cf0e8d382a65c990ae6ca11876201c2d4895ac5db163c4950a1c746b8382120c),(16777238,335610601,8,0x42893a54c9cf9b163cbcf8d163e8d1b2a900e1388070bc40384f6e40384f9d665cdb22c549c2891861488c2d0b15854230b22cc4a932238a4a573e8e7097848bb267cdddb3673b61c2cc991367e69d1e90a2c1a2d60e184a6445b3e8eb09b848bd2a7cedbb366deb5c3858952644e9f966c79444486aa16a87281829c19),(16777238,369099497,8,0x4289468ce7880709e388070ec40384f0ed88070976458a93c21230912942a5494af384bc26ed855c39db0e12f34e8f5834596624caac1c45214184a844a54a62dd613709dae14f0eb5c384bcb363c6aa165989526a871422889281829c10),(16777238,33622889,26,0x5cb890a0c84e853a2479c1c),(16777238,67177321,20,0x58b932e4ca3da60e1ef50709726e4d8e3cf4fbd2a35c913a66cddbab67426958453c3cbc70f3e35a1522f0eb8327120c),(16777238,268503913,27,0x58854a95a78a070c4beb87b62e5170c1c79d9f2c4c54ab546ab32e4de541c3b3c0e12feaa0e17e5df8f3ed5a146c5cb153c3910a24e4eb9226613a14e891a),(16777238,100666217,20,0x1628dcb93214c4cd070ea68384bae1e3450e3c75a1626d0ab024c0890a34a75509d8472214f0f126859e1d22d0ab4207120c),(16777238,301992809,18,0x58a35275509d8472418508ba3cc8b32266a544a369dda6d5070bf2e78f9b2ac89ac1a3073234c0a30224110a),(16777238,335547241,25,0x50a1468f698386fbca8384f3b3ee4e9bef6070b3365d9162a4d20c4428a12a5526615438476109b846b93a90614625510a24c49b93645c10),(16777238,33637225,30,0x5888f0a3c187213a24e851a),(16777238,67191657,12,0x5cb152d301c2f46957244c9db366ed6a95a9b1265ca92bc58fac1af0f1b22e0cbc3a71214),(16777238,100680553,20,0x58a37265c7cf260e17e5cf9e1a75a1626d0ab024c0890a34abfd84384feb84384ba214f0f126859e1d22d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(16777238,335561577,25,0x142851a37df1eed30709fbef8f3b3ee4e9bd99070b53accd97483110a2ac8b13284a9548544b0d7c217f0b63c7cb6784384ba4185110a24e4eb936c4ab12645c10),(16777238,34145129,26,0x5cb890a0c84e893a1479c1c),(16777238,67699561,20,0x5cb132e4cbfa9a0e12f5e3975e1d78b5c287bd2af4f8d3ce4d8e7244c9db376144dc235a1522e0cbc3a7120c),(16777238,269026153,10,0x58b54ad55c5507095aad8bb42a51c9d3c59c913666cdbb33a644ae1470b52a5068fad942b612c90a0c3a7dd1e543950b22e8db83269112),(16777238,37815145,30,0x5888f063c287213a14e891a),(16777238,71369577,12,0x162e54b96bc0e17a7cf3d1a55c913a66cddbbf690e13eb073c3c5560d22f0eb83271214),(16777238,100729705,29,0x449972630103858341c2b878ad98070b62c88512d61630b52a4469e1cf0e14a952e42615070d796ac5bf367d3879ab468f22d8bb2264ae601c3742c6123387ae1c8890a3c54b3c3890a0c),(16777238,2181104489,30,0x5888f0a3c187213a24e851a),(16777238,335610729,25,0x51a7c2a0e17274dd3b7c160e117c320e17a74fa2144a968a8385a142dc660e125ef00e13ee4e9b2e5784c1c3c260e1a9b280e129c620e12bdf00e13e5d10a645895f9fc1a0e11a5f8ac1c23dd8b7275d9f364ebd3af57885fc2d8f142c48fdfb7763af0e3458fa50b89e1c2dc38a2dc670e1247cbb93ac4ab936c4991),(16777238,2214658921,20,0x132c4cb946e3ca0387b4c1c2d8b963d6c5b9364de957244e8d323aeadb345b44dc359992665c9bc3c44d8f1af0eb832d0b342a7120c),(16777238,101188457,16,0x42a8c8b30284a25cb9326574e1f5341c25da16685550b5c3c70d3c7581129531401c2c489548506222429c1c),(16777238,302515049,18,0x16224ab552562583845ae1e54f322c3863022c0a10a93975f8f7ed74ec27578d5e2c397fbb3b09f746c78e747920c28c8b32206910a),(16777238,336069481,16,0x1668d988eb60e1b55070bf2e7e68f773db1c1c21d60e16b47bd3e3461d6850a9ba90a2650ad872ba1c27b2856c2b8f0e1828b312ac0a302445c19),(16777238,104858473,12,0x152a5cb8f9e741c2b06ae1e3ad541c2f46bf2e7cf1d6244a90a15284eb614b08f787910a583989324b06bc3a548b82071214),(16777238,339739497,10,0x112858a4c49992345a1570658112052851c9007093af3c2be12f4eaf308f84e9bb75c2de137661757c3f6b0e17e78f9dce11f0ab1e6d50e165c3b12ac499170648242831112),(16777238,369099625,12,0x50a1521612c35e1615c36c2c617a34e9f8581f087ce1630972cc49954428911e10070d1e15070f138386df0583845e6d8384db73e1cbb22c559134428942a5c42b61e27870f10ad86e85ec279b9f0e5f8856c2b8f0e6254b3126298122241214),(16777238,2248147817,20,0x58a371edc79d0709e1a75a1626d0ab024c0890a34a76109d8472214f0f126859e1d22d0ab4207120c),(16777238,2483028841,25,0x142851a339f1eed3070faa8385c9d37dec0e1666cb8e2ac8b13483110a284a954958425e1170a8961c213b0b63c587393ae4da4185110a24c4ab12645c10),(16777238,100731497,12,0x588552e54b93d3879a3d60d3a559136c5cf1624b07281422556a162b096787911214b072c1071214),(16777238,302058089,8,0x44854ad52996abbcd8f843ad7e75f8f3e6da151ad8b965438f13152ad5a79b230ec71185f8f3f58bb62c78d8e442891494b07281431c1a),(16777238,335612521,10,0x16264c88b68a668385c9b26f4ab92276bd7aed0a96271cbaf0ebcf8f28386d050386884ac246b7d42d84b2c1ab8f2e1e392141866644a346cd67930709e6859a973a549dd5b3c26e15e1c79fd61470eb0a9875ca1c2589d52e769342cc49b52ed4e9522506aa1ce0ca81821112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(16777238,369101417,8,0x10a24c9d3b6788c2d8b1e1e36a201c35424612238a50a9527a76e5c3db0ab873b61c25e69d1e598932ab072c1a45214184a844994a957b6b7584dc276784dc2fce8f367d3c268f861747c27579f1e1f59e1c2dc3972cc4a931aa871422889281829c10),(16777238,100745833,12,0x162a548572e4fb6a2f08b4e1db173d3479d58359132458aa81422fddbf1eb5fb5b4b09b4429b9324dcb072e547d4ad5bef52c2dc9922e56f163eb06bc3cf0eac1071214),(16777238,335626857,25,0x122542ab46a322c4cbab54b070985838568d3a3dae6a8384bbb26e4e9b2a90a1216329d1a54e7ce683846c71edc3b93a6db9f2c54bb3989880e14cd070ea98385a957a7ce941b4260e1185eb281c2ec59b268890aa72a455485060b442895f8f6eeaf1a2c38f95dc25e1174af44a27870b70efc78c6c50f16444851f2ee4eb936c4ab12645c08),(16777238,369115753,8,0x10a251508070d74c8070cf3480708d9c80708f762cd9f20707087d88070972ac8b13c21230912942a54af7bd855c33ea84bc22df8f3a78fa7b611f08f0f9cf0e16e1cb96624caac1a45214184a844a54abdeee14f0cfae13708d7e3cd9e3e9eb847c23c3eb3c385b872e5989526a859422889281829c10),(16777238,101253737,8,0x11265c85b244616c5891e5428714b952154b93d3879a3d60d3ad8b952458f2c1c90a281431c1c),(16777238,302580329,8,0x42b56a656d9b846cb1e7950e36a85a8182a55a9512d6c91185b163c5160c1c6c5a21449c1a),(16777238,336134761,20,0x48996262dbfa9a0e12ee48bd2ae4dbd3e76fdfd6b070977245e953ab8f2f3f2cd8f44486aa166470a853a54c9cf9b163cbcf8d163d2201c30a446123f1c4616c78b0e25316cfa30a26e122f4a9f3b6ecd1ae1470917a54e9f966c7a2243550b5438538322120c),(16777238,104923753,12,0x58a97254eb5e2f09e16b074d1e7560d2aa0508953e7fd40f8439fbada308f7879112583453c3ab072c1071214),(16777238,339804777,10,0x58893262d50d070bd2ae489dfab9f0ae3cbc38f542c70d29474a01c2572a01c24e9d10af87ea21c3442f613c7dc9d2ee4db12ac49919f78fae1eb06aa16b8f0e485061989327ce78d1f09e0f66de55c384991966c7b8323550e542ca281821112),(16777238,369164905,10,0x4c89316b068386160dc244ed73b1857871e3550b283a8601c3442c61233e8607c21d60d5c3d50b1c90a0c89327f068f843f1583878ae1c24659b1e3550b28a87281821112),(16777238,2248213097,8,0x10a644b9b3c4616c58f141d72e5af3b84f2c1c7560d485061298a87281829c1c),(16777238,2483094121,29,0x16214498f5d201c2d48951d3a54e9de2309e5e1c58f38d230d9391857875e2c78e1a5255ae97845cd1eb072c1a3094c893e73c68f84f07b36eb85dc2c4a93232cd8f288892a163550e503050895d960e1174fb4c1c24d11214e4db810e4899),(16777238,369623657,10,0x58404070cc98b6ba70fa9a0e12e76b9c1c2bc38f6859a15542c70d294200e14850644a99510e12cc4a8c6050890a112652851370d70a3847b42a586aa1ca859422e08281821112),(16777238,373293673,10,0x58894200e1af4423e10f3c2be1a211f0dd443847872ff510e15c787312ac499119328ccc8d070e55838478d542c9b42a398114830a10894294c854370d70a98478d542d89526a871128e08281821112),(16777238,2516583017,22,0x42b113ea16c3750f613d7971e1c31a14211285298b6174dc277bae1c32cd8f1aa85b12a4c894704150e503040ab1461204c35252b85b2f09bf6d870cd3a3d60d165560e198424614830a11644d10a10c8812),(16777238,33653225,26,0x5cb890a0c84e893a1479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(16777238,100696553,16,0x112a41b93568d3a258912a320cc8532e5167ad69e12ed0b4b364ceb42a3948b14344b024c08a41851c1c),(16777238,100761833,12,0x1624cabada308a58384ac1a724dcb975a5e13cb071d16b06ac38a05281221214),(16777238,369131753,9,0x162442952a8b5b552f0e76ab84d97645a69d2ac898e52345a4284864499328b3ad3370eb5a784e97685a59b26d0a8e522c694ae8430db4218548d1690a0c44485108512551a2bb64cec3b567613758b9e6458a931ca46a9165093820a06281421091),(16777238,33655145,26,0x5cb890a0c84e853a2479c1c),(16777238,268536169,27,0x5884e893a146a0b922e4499),(16777238,100698473,12,0x54a9720cd5a3449d6244a90a142a54befacae13f1db872eb072214b06a112f0f3c3a598932a488b82071214),(16777238,302025065,12,0x50a162a322c68911854ad4e5c38f16150655ab5b2709b644d60d1c2581144289383441214),(16777238,34177385,26,0x5cb890a0c84e893a1479c1c),(16777238,269058409,27,0x5884e853a246a0b912e4899),(16777238,100761961,12,0x54a972e5b3b186e9d8c2b072d12353878edc3973c74b15a976ac76e1cb9f2d7ab476e1cb9fd16570c76e1cb962ab072c1af0f3c3a71214),(16777238,2181136745,30,0x5888f0a3c187213a24e851a),(16777238,101220713,7,0x278952a546e58a90a951b962ae081c1962e5cdb51f09e3ac09342cc08b42a428ea88f848b42ad081c4830a17),(16777238,302547305,10,0x52a512d4e5c38f0c6850b10a1429495baa26e13ae8d8d542d50e7479a152c906211244a382069112),(16777238,369131881,19,0x106850a33b6798c27976cc1d84f0e2a9062214c8b14250b8ad3c32cdf7c278559b16299122026a4dd5d6309d5bab06e13a3520c28c4aa112c4811),(16777238,2248180073,12,0x50a152a49579b65e1362d10a624cabc3ab06a11270911b9520cd5a344b12254eb83841214),(16777238,100763753,8,0x44b9320eb49b85a9522a448d3a520c2a952e5cbad9f0a70eb071e5835a973a598932a488a814a04a42831c1c),(16777238,302090345,8,0x10a52e896b69cec29c3d62e6db16287960c1c4a65aba93709e44486aa1ca06281229c1a),(16777238,369133673,13,0x449162151995d3878e71a3e178d1f09ed5d1f09d6e7c3971cd0b136854530248489013056eb49b85a953a45c105224414b12ab5cb1584b4e3c8890a583921420b040c),(16777238,101285993,12,0x58932aeb68c22960e42444ac1a724dcb975a5e13cb071d16b06ac38a05281221214),(16777238,302612585,8,0x10a4daadb3709b1aa85a818a048a95055ca38b230ac1838d9152245a21449c1a),(16777238,369197161,11,0x106448935ae616c25a71e54386a4288890c15095f199785993364950a1046655b58570959a7521418a46a122a4409),(16777238,2248245353,8,0x41852ddb3266d5e6d9785993362c94c543940c14466291aa06281425c1c),(16777238,369655913,13,0x16244a522c4c4ad95cb612d38f2c1c3244caedeb5c7c21cbf75cf87bac7c21cfcb363948b6859a1542444a4185111214422415baa26e16a54e9128b062912e0808),(16777238,2516615273,11,0x419122c49adf5cb612d38f2a1c35214444880c15095e6d97859933649c105428411b132afb6ab84acd3a90a0c523509120a4409),(16777238,167838185,26,0x5cb890a0c84e893a1479c1c),(16777238,402719209,9,0x51b3628c26759d1e6a51b962e299122668e95953e6da5c79112183a58f14a45b834e4ea91a65091),(16777238,234881513,20,0x1628b3b9320dcdb54f09e1234e9768589b42ac093022428cd5b4a75871b8472214f0f12685878d4225e1d22d0ab4207120c),(16777238,436208105,10,0x14a944b54ae4d0c2c48939c3d70e3c31a142c42850994a752ad64f0eb59f85b9f2e4da15542c7ba3c586aa1c9062112508b82069112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(16777238,503316713,19,0x5883099a68098664cad74f0df5a784fb42cd0acb1ea458e1a5284d0c290a0c2e2991212c48908352160a1185916253294fad33f0eb59f84b8fdd3370ef5a7847b72e7d50b2c3550e44485241851895231214ca33eb4cfc3b567e12e3f74cec3bd69e11edcb9f522d9162a3948d2484894503140a12e0808),(16777238,167840105,26,0x5cb890a0c84e853a2479c1c),(16777238,402721129,9,0x58a3668c26759d1e6e59a942e299122674a9a85499d2badcfb72a58b93152ad4d89576795c3eecae13e56b176c58a0faad76795c3eecae13ed8b172a90a2e1e30f0e44289393aa46b83465091),(16777238,234883433,12,0x54a972a5c836a04e15a3449e6448b1d6244a90a142a54cd6570d32ec49ac1cf0f2c1af0e962a488b82071214),(16777238,436210025,10,0x52a5069339d3430b428dc3972c258912642850a53294ea564f0c76e1cb8f7478b0d543920c62549a112508b82069112),(16777238,167846249,26,0x5cb89061484e893a1479c1c),(16777238,201400681,29,0x5882e44b9226623c18f0a1c),(16777238,402727273,25,0x41a52b3a4bc22d10a24c4991954a95a6755b956c50b9e2d2c7b93a4d11214a45a12225c1a),(16777238,234889577,12,0x54b9520d4b90ae40cc2b870a3cc891612c48953a42850a953dcd5c34cb9678758932a488b82071214),(16777238,436216169,10,0x52a5069339d3430b428dc3972c258912642850a54a756b27863b70e5c7ba3c5950e62549a418a85a112508b82069112),(16777238,469770601,9,0x1468d9a2cdd4d0c2dcfb72c5d9122675a142a42850a346558aa787ddacc25d20c1ca45a21574fb93a4da162a509382065091),(16777238,234946921,12,0x152e54b93d387b5d6308f9e9c3ac1cb478d9e9c3be1cfc7bd1a7ff9d8c2dc3df1edc9b624d48b73e5cf163a567cd9cf944e17f3f87c7c21cb8b1424fddbf7a3b70e58b95ab523b70e58bf0fab863b70e5ca9f1ef0f2c1cf0eac1a71214),(16777238,436273513,10,0x52b5499b0b278663099b86e613c23c6d74e1d70f7c7c724185108962548c4b9e630ae1c31b956c51b9f2e4cf169f3a7d6fb85b096485068c3f260c4bd5a3af0e5cff15ad878d6bc25da152c538babc23088d96247aa16e8f2a1c69112),(16777238,2315321705,30,0x5884e893a146a23c28f061c),(16777238,2550202729,9,0x51b3628c26759d1e6a51b962e299122668e95953e6da5c79112183a58f14a45b834e4ea91a65091),(16777238,235405673,16,0x44a972a658a1859122c758912a32e4c8372642ade770d74e1df973ea458a5a3c71e68598121234eb42ac08a41851c1c),(16777238,436732265,18,0x162a5a95120cac552f0e369784eae1ea468b123071e2ac8b3028c0890a939749838587612236b50ec359c4e1b2b3b08d2a84889aa73b0af0ebcfaf1a2c78e4831d1e28c8b32206910a),(16777238,236978537,12,0x152e54b90ae74cc305e74ac372c5617e5cfdd497845b126456891b387ae1c28f322458e90a142a66b2385e1ea65d9132c488b82071214),(16777238,438305129,10,0x52a5069629a185a142c258912642850a52694ead64f0c76e1cb8f7478b2a1c3520c542d08926508b82069112),(16777238,471859561,25,0x1069449b9e06e11a52a4b562efe6fad84fcacee2f08b5c38f0f2c90a0c72769974428931264685099466d6a27876ad4c25c7b93ac8b13522c7291a9061444289212225c10),(16777238,503316841,19,0x106850a32984cec3b309e13c3a654c27847291a2f69d8c2dc397483110a6458a9425099f15a7866709998462a1cac7a91a2cb8a6448809a94a149613370eac2784e8d994b09e11aa870bd67630b70e5c516c18530b22c4920c28c4aa112c4811),(16777238,2382365033,12,0x152a5ca9720daea18568d12799122c758912a42850a953dcd5c2f0ed32ec49962a488b82071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(16777238,2583691625,10,0x52a512d52793430b1224e70f5c38f0c6850b10a1426529d4ab593c3f6b5e12e4da15542c7ba3c586aa1c9062112508b82069112),(16777238,503318633,12,0x589106949aeb143e10f9ce561cca1f0e7715847b73e1cbb12ab070d2cc49a22444542a32abaa48f843e7393873247c39da4e11edcf872ec8b2c1a38ab2264a8d2d28430962b426861268890a4244490830aa549e9c3e739f873547c39da3e13a1c7d32e598932ab072c1a488b820a05281221214),(16777238,503324777,19,0x106c42675a64e19942666118a870b2e29912212a144a3626761dac4f09edac3b0d63c5d9162a50938203948b502940c1026c54854a756b27847cf4e1eead3c23cf4e8edc38f6c78b96543950b15828461645910a2490614625442112c4811),(16777238,2650800233,19,0x5883099a68098664c9d74f0d698f843b42cd0acb1ea458e1a5284d0c290a0c2e2991212c48908352160a1185916253294fae73f08fdd31f0b72e1d50b2c3550e44485241851895231214ca33eb9cfc23f74c7c2dcb87522d9162a3948d2484894503140a12e0808),(16777238,33625513,6,0x14aa3838693164851112),(16777238,67179945,6,0x152b59b2848897874f38328891c4c59214),(16777238,100668841,6,0x54a8e0e104c59214),(16777238,335549865,18,0x1123578d787363c7db1768559132c51106),(16777238,100734121,6,0x54ad4ab54838dd46112c48952e4e70f4c39c083c8891c4c59214),(16777238,335615145,6,0x14aa56acf930e3cdcf972a4d2144449316),(16777238,369104041,18,0x1123578d787363c7db1768559132c51106),(16777238,33627433,6,0x14aa3838693164851112),(16777238,67181865,6,0x152b59b2844917874f38328891c4c59214),(16777238,268508457,6,0x14ab59b284491746cf383290a1a4c59112),(16777238,100670761,6,0x54a8e0e104c59214),(16777238,301997353,6,0x52a4e0d104c59112),(16777238,335551785,6,0x15ab5d3bd84bce1e7931648511124c39307),(16777238,33641769,6,0x14aa3838693164851112),(16777238,67196201,6,0x152b59b2848897874f38328891c4c59214),(16777238,100685097,6,0x54a8e0e104c59214),(16777238,335566121,18,0x448d193d7bcd8f1f68559131e1db172c51106),(16777238,34149673,6,0x152938348891c4c59214),(16777238,67704105,6,0x152b59b2848897874f38328891c4c59214),(16777238,269030697,6,0x14ab59b284889746cf383290a1a4c59112),(16777238,37819689,6,0x4f9f3e934bc2a448d167ed5c7070d4e3d1cb8f48511124c39307),(16777238,71374121,25,0x5c8d1ae424ef1c3e150e1f0b72a7cbdd5e3579f1e48f0e0e9031482e48b91275c1c),(16777238,100734249,22,0x10a2468cc1c3e16c787362e1da1c2849306),(16777238,2181109033,6,0x14aa3838693164851112),(16777238,335615273,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,2214663465,6,0x152b59b2848897874f38328891c4c59214),(16777238,101193001,6,0x54a8e0e104c59214),(16777238,302519593,6,0x52a4e0d104449316),(16777238,336074025,6,0x56ad74ef612e7931648511124c39307),(16777238,104863017,6,0x50b951f5c9ef469d3e5670f3ce0e10444930e4c1d214),(16777238,339744041,6,0x1420d1a3a648612a4c4d7b39cebe1365d895624d08922987260ee0c904851112),(16777238,369104169,14,0x10a246f983b0b63c598102849306),(16777238,2248152361,6,0x54a8e0e104c59214),(16777238,2483033385,6,0x567c7931648511124c39307),(16777238,100736041,6,0x152b52a93d30e6e7ca938e3d3072e8891c4851316),(16777238,302062633,6,0x14ab52a93d30e6e7ca938e3d3072e90a1a4449316),(16777238,335617065,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,369105961,6,0x15ab5d3bd84bce1e7931648511124c39307),(16777238,100750377,6,0x54ad5a954c5e570bc3adcfb122549973c8891c4851316),(16777238,335631401,6,0x15ab52a8f9b9f2a4cba60e793164851112),(16777238,369120297,18,0x448d193d7bcd8f1f68559131e1db172c51106),(16777238,101258281,6,0x152a56ad3ee9cdc23530e7874f471e5d3072a8891c4851316),(16777238,302584873,7,0x468512327b4d9c3e136bcf8f6c7991a6c5cb142439306),(16777238,336139305,6,0x56ad74ef612e793164c393074851112),(16777238,104928297,6,0x4f9f3d6d47a55e9c3aa448d167ee57cae9f093fae9f09f7020e4e3d1cb8f44492144c39307),(16777238,339809321,7,0x10a2465c9de387c291c3e16e4cf973d26cdb5d185488332cda1222578d5e2c78e2849306),(16777238,369169449,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,2248217641,6,0x54ad5ae9dec25d3079c3d30e3c8891c4851316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(16777238,2483098665,6,0x159f261c793164851112),(16777238,369628201,6,0x56ad74ef612e7931648511124c39307),(16777238,373298217,6,0x1420d7933ae5e1171c797625589323474a10c2572a10c24d09112987260ee04104851112),(16777238,2516587561,6,0x567c7931648511124c39307),(16777238,34669993,6,0x4ca498b38347130e444920c),(16777238,68224425,25,0x17235cbb19f163e7960d1c9030c82e48b91275c1c),(16777238,101713321,6,0x4ca498b38207130e444920c),(16777238,303039913,6,0x52a4e081a4c59112),(16777238,336594345,6,0x1329528366756f2184f4b1e6d48b12c489370648262c8890d483130e),(16777238,370148521,6,0x4ca498b38202130e444920c),(16777238,34671913,6,0x4ca498b38347130e444920c),(16777238,68226345,29,0x5882e48b9126624c9d793167a7c7bc3c3530e0cf061c),(16777238,269552937,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101715241,6,0x4ca498b38207130e444920c),(16777238,303041833,6,0x52a4e081a4c59112),(16777238,336596265,6,0x14a65283667d17a54fa60eb479d12c48931ae0c904c5930e4831112),(16777238,34678057,6,0x4ca498b38347130e4831112),(16777238,68232489,29,0x5882e48b9126624ead1cb8f7879316444930e4c1dc190cf061c),(16777238,269559081,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101721385,6,0x4ca498b38207130e4831112),(16777238,303047977,6,0x52a4e081a4c59112),(16777238,336602409,6,0x14a941a366cde7c7ab409c2ec59f3a6ca8962449b832413164c393074831112),(16777238,34686249,6,0x52b932e52af5de953fb4ef617e7cba60ee8d933a34f3838693164831112),(16777238,68240681,27,0x162cd942444c4a55a8c19f1c7a60ef46892acc8bf3e5de1e26889262c19e0c3a720b922e4499),(16777238,269567273,27,0x58854a4cf963c4bb16e8f3b3e4d3164c1c33a246a0b922e4499),(16777238,101729577,6,0x52b8fa65caef4abf2e7469f3ce0e104c5920c4c1d112),(16777238,303056169,6,0x52a4e081a4c59112),(16777238,336610601,7,0x428d62251ae9f0307c2bc68f3fae78612ec4ab93ae4da1124591318659102c49306),(16777238,101778729,6,0x4c994a74ff78370bc3a7cf56e2e9f09e8e5c7a60e4c6a62c8891c4c3920c),(16777238,2182153513,6,0x4ca498b38347130e444920c),(16777238,336659753,6,0x4ca53ab472e3df4f78d2f0a9122ee9dec23cf9e2635316444930e4831307),(16777238,2215707945,6,0x1326529d5a3971f66ca12225e1d3ce0c931a7130e48313164449307),(16777238,102237481,6,0x4ca498b2224e081c4c3920c),(16777238,303564073,18,0x46b0c88323459106),(16777238,337118505,6,0x14a641b35ea976254e91b33d48b5a3cea122253071ae0c904c591124c3920c),(16777238,103810345,6,0x4ca498b38207130e444920c),(16777238,305136937,6,0x52a4e081a4c59112),(16777238,338691369,6,0x52994a0d99e983cb1ea459b12c48931ae0c904c5930e4831112),(16777238,105907497,6,0x13284ca53ebc72e3d6fb39b847bd3a7d895263508922e081c4c39307444920c),(16777238,307234089,6,0x1327d2697854891706952afdce9e1766cf9a62549d762558932046ab52a848ad3aa45898e5c7a2243530e4831307),(16777238,340788521,6,0x13273e9ef1a5e1522459f3d4a8586264893835d895624c8d95a7509112e0c908e5c78d444930e4831307),(16777238,370148649,6,0x14a652833eb9d0c23d48b4c1c4b1224c6904c5930e4831112),(16777238,2249196841,6,0x4ca498b38207130e444920c),(16777238,2450523433,6,0x52a4e081a4c59112),(16777238,2484077865,6,0x1327568e5c7be3c98b22243530e4831307),(16777238,370150441,6,0x4ca498b38202130e444920c),(16777238,370156585,6,0x4ca498b38202130e4831112),(16777238,370164777,6,0x14a44ca53fb4d0c3f56861ade4309e367eb9d0c23c9a9163509112e04104c59307444920c),(16777238,2517632041,6,0x4ca498b38202130e444920c),(134217750,34081257,26,0x5fbf7ef42bcc8b1254287445eb072c1a31bb42cd0a94385c79d84e853a2479d9f),(134217750,2148010473,24,0x5b84e893a146a0b922e4499),(134217750,100665833,12,0x54a9529e58a1849b224598912a427af1f368faa9384aa12226afaa9f84abf2e3e9546b350892255f9724f8b3f1e79d933f42a4f5e3de9f2a46c107861e1e3ab072c1a71214),(134217750,2181040617,10,0x14a95aa56a2308158570e787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,101188073,20,0x4c997efdbbe9370a9122cf1d972e8383179c6e1aafcb9eacfcbbf3c75a166854822248488a12ec59fb6bc5af3e3c70da34b0491c249a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(134217750,2181562857,24,0x16e14ab4e2a322cc0a1088f0a2c1870f0e254a0d48969e1e187189560508ab1241112142e13a24e851a),(134217750,2248147433,28,0x44a34b0491c2cc992685908922d0ab420524c1853673c3c76a54dd53f0ef69f84efb99f85a9d2e58ad8606080f254ac4d7874c10444958f14ec991172a151b139e1e304093b26ac78b9ebc7ab162909112b072c1a90a0c),(134217750,34089193,30,0x5b954aad26840a572afcebf2e59112153c73f1e7e13a24e851a),(134217750,67643625,29,0x16e74eadbdeb612c8890c14fcf4f1cfcbbf1e7e0b922e4499),(134217750,2148018409,24,0x5b84e893a146a0b922e4499),(134217750,100673769,12,0x152a54a796286126c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2181048553,20,0x4c990a7dac183f0b02062a3c8c2e8c1a1e4950a1c228d2aedcbb32649a1622d0ab4207120c),(134217750,2214602985,20,0x4c990a7d4791870a8fc262a3c8c2c0c101e4950a1c228d2aedcbb32649a1622d0ab4207120c),(134217750,101189865,12,0x54a9532c50c2c89166244a90932a8289c22960e12b06ac1071214),(134217750,302516457,30,0x5b953652c103278d1d4aad26840a572af8716444853f3afcbbf1e7e13a24e851a),(134217750,2181564649,10,0x52b54ad44a1b630a810f0e0c3cd0a16304265ca1df08612071214747862a1ce8c2a1069112),(134217750,2416445673,24,0x5b84e893a146a0b922e4499),(134217750,102762729,12,0x152a42a7962861274eddc7e75f9e3e5d89322299122c424caa0a2708a583909112b06ac1071214),(134217750,2183137513,10,0x52a506d44a4d0b1490314083025891204e9d29126e3a3cb0e0d485063a304150842248bb2669112),(134217750,2216691945,10,0x53b74989032460d1b312634385240c5020c101349890ae5999742248bb324d112),(134217750,369101033,23,0x5ba34e0cda33af54ec23910a2090a0cba344b72c48acdf6f3708d42248bf3cfcebf1e7e0c2993225fd6f770b52a76fae3cb4e8f28386d06120c10485064c543948d503040a12ecfb324cc893),(134217750,2248149225,12,0x152a54a796286126c89166244a90932a8289c22960e12b06ac1071214),(134217750,2449475817,22,0x42a56a930894308615020618685189120789d3a54f85d0c2e8c176255a142045d93342adb226c8d12),(134217750,2248155369,12,0x152a54a796286126c89166244a9095268289c226941a54ef5d0c37d0be130ac7972cc4a9120ec9ab122d11214b072c1071214),(134217750,2516582633,11,0x418522228a06181028224ca58386d4a937774bc2d4b9ddcf230e0c1f84c7b99f85a9d2e3cb15b0c0c10583960d1090a0c254a4cca54ef5d0c3430be1305cb312a90a0c543958f1a415084448511854664aa34ef5d0c3430be1305d9162aac78e48506291a4148824848ab1425d93),(134217750,34089321,24,0x5bb56910a24e2a7ac2b84ad26859812284223c18f0a1c7e753877e3df973c7e13a14e891a),(134217750,67643753,9,0x16ecd1b2e18549c2d0a1030fcf3d38fcb953a7efdfbf1ee5c4830a50a2d0a94b040e39301c79e2ee4ebb3e65091),(134217750,2148018537,24,0x5b84e893a146a0b922e4499),(134217750,100673897,16,0x44a9529e58a1849b224598912b62fd5ab4bef56c259812624cb91ba54fbc3af0f2c1c60e0c994615d7a75d9f14c8913a4c49b02445a16685472418d0e14),(134217750,2181048681,10,0x14a95aa56a2206158570e787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,2214603113,17,0x5bb2e2cc47831e143a70c3120cc913a552e7185384e2418e4e946255c9824c48312665089),(134217750,34146665,24,0x38b76ad22242a23c28f061e3e7213a24e851a),(134217750,2148075881,24,0x5b84e893a146a0b922e4499),(134217750,100731241,12,0x54b952e5be31570b122dcb937e7cf163a55c18b17e6ce60a2708a1357d615c255f971eec99f787960e787560d3071214),(134217750,2181106025,24,0xe2dda88f0a3c187ad447851e0c3c88512267213a14e891a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(134217750,36178281,24,0x5b854ad6ec1585f977c39f1c3c5854ab4e2a3028c8b107e3df1c3c3910a247e13a14e891a),(134217750,69732713,24,0x5bb36509112e2a6ec2d84b566049a16284223c28f061c4e1df977e79f8f3a7e0b922e4499),(134217750,2150107497,24,0x5b84e893a146a0b922e4499),(134217750,101189993,12,0x54a9532c50c2c89166244a909f3d3d46e59b957e74b873ebefdcd9f84f5ad9f84e87abef6ae12afcbbf3cfce9f1eb072c1a71214),(134217750,302516585,30,0x5b9f36154a8d589120552147c5892e1430755af49a106c48b14ba546bf3a9c3bf2efc79f84e853a24ecf9a),(134217750,2181564777,10,0x52a512d5cd958570e3c31a142c42e4c4830a50a4d0b14b040e3a3ce8c2a1c69112),(134217750,2416445801,24,0x5b84e893a146a0b922e4499),(134217750,102762857,23,0x5b830a852a0e0c3438d8f162911862c21871409c2b069c3032f6d8bd84f3438d0b1420284b322cc913b97121419367d29c885126e583a428b070cba34e3f3afcf3f1eec99f),(134217750,2183137641,10,0x14a95aa58ac861898b0861787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,2216692073,17,0x5ba572a2428326cdf783f08f5839214197469c726110a24e4eb120664d9716622c18f0a1d38618901ac4cb3244d089),(134217750,369101161,23,0x5ba34e0fb39386e8d12dc3b72c48acdf693708d42248bf1efcf3f3a7e0c28941c18b176fecf3184f0dd5d6309d30d0b342a40a5061532610c25b1610c254c10485060a12ecfb324cc893),(134217750,2248149353,16,0x112a54a796286126c89166244ad8ab07d549c224ad2f9b5b096624d81262548bc3cb073c3ab0698383264ca306155edd4f09db9decf613ddeaee13a5c50964489d2624d81222d0b342a386a418d0e14),(134217750,2449475945,16,0x5b830a944b4f205615c38f0c6850b0a64484b1224e158746053224ec99a),(134217750,101196137,12,0x152a54cb1430b224598912a42fdbbd7e1548edc39564409172cac50b1f2ab7cb1584b222429d8b3f5285ff78bb08f2374f95b041e187874f2c1c71214),(134217750,2181570921,24,0x5b852ad38a8c8b30284223c28b061c3c38952835295a88f061e2c7189560508ab1241112142e13a24e851a),(134217750,2215125353,9,0x16ee5c4830a51ba56c1038e4eb930668c2a352259b2f0e981871a146458a9220ac529322d091),(134217750,2248155497,21,0x44a9529e58a1849b224598912176850a9f70b616a5cb3126488d820f0c3c3cb071d383265ca573679dc27510aac5c9342c79c18684072418d0e14),(134217750,2248212841,20,0x4c9972e4b976de754c3c64ee12dc62f616858aa224848931426fa4dc2a448b96b852d12bc58f3c75c181c36c4c9b37e609c2ac5891e3a74ef582b0ab16287fb6318470d7879e1d30d0b342a7120c),(134217750,103285097,12,0x54a90adb6b8fce97cae2b0ae1c78fdecae7b09e767d58f543858a6448b109f3dd8b3f6e141a97ed751c276fb62ef0e9e2d61818204492b14ac48b93eda4e112ec5bf3afcf1f1eb072c1a71214),(134217750,2183659881,10,0x5bb54a944b573cc617870c0c68508163cac7aa1cac48b997121419429342c52c1038e8c3a3ca872a1669112),(134217750,2217214313,9,0x5bb93120c29425d0f784b0b42c507a2144ac1038e4eb930a4699b2f68c2b3118147830c122070ea91aac529322d091),(134217750,369623401,11,0x418512a54bf7eff16bb8568d1e78ef13978638f6e1cb962a326f183b84ef1853846a41851c18b0c0c10257e7cfa5e1f0871a7958f5439112144615f9f3ea747c21c71d563d48d24848ab1425d9f),(134217750,2248671593,28,0x1127cf4f066f7c0f85e183a4614eef81f0bc307892122ac5092e1c5af92d9e4e1121e0c2a95379cfc35c3c76e1cb962b6181820488ab14ac48b1eb072c1a328d2c124709242248b42cd0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(134217750,2449998185,10,0x5b834ad44b573cc613ca870c6050c1022ac48ba1424cba5f708e16854b3a3c3d50e1a9061442248d820e8c2a1669112),(134217750,2250244457,28,0x44a5460ca97f1c4e1fac3b08df78db0bc3af0c1e1e3999712ec593c12470b3264510a24d0b3420524c1853673c3c76a7dc23870611c2638b91c2f0c1e2d61818203c952b135e1d3041112563c53b26445ca8546c4e7878c1024ec9ab1e2e79e513847ab162909112b072c1a90a0c),(134217750,2516582761,11,0x418512a54f78570f0e9786d9ddc23f8a4bc2b478d3bc6e3e10fc673e16e1cb962a3267185584771853846a41851c18b0c0c10254ac52894e6bd3b3b0be1a581f0871a5d895563d50e185981430411121446151b1462539cf8f4ec2f86a607c21c717645958f52346156050c1024848ab1425d93),(134217750,34105449,30,0x5ba9edeae12b72657a4d0836245bdbdec2d0b15106120c295df16ba54e270efc7bf3afcb9f84e853a24ecf9a),(134217750,2148034665,24,0x5b84e893a146a0b922e4499),(134217750,100690025,23,0x5b830a851a4d0b154830a20513866343890614211285c7a75a156870828305140c10284b324cc893b97120c29edf3e1393c3bf1efcf3f3aec99f),(134217750,2181064809,24,0x16e0caa0a2708a8512d6d83d84f322c5191024a052818204d26649890224e13a14e891a),(134217750,36186217,30,0x5b950aa7bb5f84a3e2c4875299eef76118f871644485270efcbbf1f74e3f3a7e13a24e851a),(134217750,69740649,29,0x16e65ee9d84754ddd5b096485064efaf3b08eadf6eb612c90a2c1c30e270efcbbf1efcf1f82e48b912ecf99),(134217750,2150115433,24,0x5b84e893a146a0b922e4499),(134217750,38283369,12,0x54a90585081385408312a52c1c2110a64689096244a90956ad3c3c628719218483a306911214b072c1071214),(134217750,2152212585,24,0x5b84e853a246a0b922e4499),(134217750,101197929,12,0x54a9532c50c2c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,302524521,30,0x5bab5e93420d89162974abf3a9c3bf1efcb9f84e893a14ecf9a),(134217750,2181572713,10,0x52b54ad44a1b630a810f0e0c3cd0a16304265ca1df08612071214747862a1ce8c2a1069112),(134217750,336078953,29,0x16e74eacd8b222490a0c155bebcec290614bc5873f3c9c3bf1efcb9f82e44b922ecf99),(134217750,2215127145,9,0x51a312cd0d93854083031a142a42e4c4830a51f7be3090ba54e393ae4c291065091),(134217750,2416453737,24,0x5b84e893a146a0b922e4499),(134217750,102770793,23,0x16e14189329342cd081c9949a166840e2a1c20a50a10270904851408182453322cc913b9712141974e3f3afc7bf3cec99f),(134217750,2183145577,12,0x54a90ae7b431854087468c3d3a299122c4255db5438750c240d3c307511214b072c1071214),(134217750,2216700009,29,0xf6dd988f0a3c1862cc47831e1430844b120cc91126720b912e4899),(134217750,104867945,23,0x16e14199128b42ad08143941810906121419126516855a1038a8714503040914cc933224ee5c485064e9df7a561582060abc38e3f3cfcebf1eec99f),(134217750,2185242729,17,0x5b854a45cfb84309c747950e485063a3041508152145458712141821d18644110a246a93120ecd33244d089),(134217750,2218797161,9,0x51a30ace5413854083029912204e9d1912ae393ab0e0e48506393041488442893b2665091),(134217750,369109097,16,0x41a70b8409c34304e1316141810ecf8a27469dbbafce9f2ec8b34285510a644c909b74e97dead85f9e6850b3f3a5ea322cc0a123ec4aa112c4991),(134217750,2248157289,12,0x152a54a796286126c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2449483881,10,0x14a941b54304e15020c096244813a74a4708198550e485063a30a842112408bb2669112),(134217750,2483038313,10,0x14edd26240c918365eb12a748d1b34304e15020c1042444bb324d112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(134217750,369625193,29,0x4483abade16a548bd75b270dfb5d6f08f6a5da10105665fbfabade16a54b9e1cb47a9103509112520bd937ed75bc23da976240415957de6cac27911214b072d1eb040d236bade15a344a4283277dd9d84756fbb5b096485063f3c9c3bf2efc79f),(134217750,2449999977,10,0x52b54a250db18540818d0a163042650ef843090485062a1ce8c2a1069112),(134217750,106956905,12,0x1520d3cb143093a76ee3f3cfce9f2e8853226484dba771f9e7e74bdcb8fcf1d606091f422589322424caa0a2708a583909112b06ac1071214),(134217750,2187331689,10,0x52a506d4498d0e1490314083025891204e9d29126e3a3cb0e0d485063a304150842248bb2669112),(134217750,371198057,23,0x16e0c2893265fa5b62f6120d8b1e8ebc38f1c3662a1ca468829431a10c241214502060a12cc8b3244e6cda73bef4ec23910a248488919746bf3afcf3f1eec99f),(134217750,2250246249,12,0x152a42a7962861274e4b681585b60ac26160e1bc368615060421125d89322299122c424caa0a2708a583909112b06ac1071214),(134217750,2451572841,22,0x42a56a9698a185a14624481e274e953e34430ba305da142045d93342adb226c8d12),(134217750,2485127273,9,0x53a34647bc2185214523461072614884429c9d324acbdb332f758c23968f30a442d1834ebb324d091),(134217750,2516584553,24,0x106160db185810664c95289436c6150206302841c44ef0630945030431204d112144615189436c6150206302841c44ef0630945030432204c953ee8630a8104d1121484889),(134217750,2248171625,11,0x10614890e3dc18c2f0e9c48518103032aa48c352a312a4161c4850608254e95f3af8589520a84179e1d58f4448511854e8df3af8591620a44179e1d58f24848ab1425d93),(134217750,2250252393,12,0x54a90ae7b4318540830f4e8a6448b109576870ea18483c307511214b072c1071214),(134217750,2252349545,28,0x1128d285265afdcf1f0871ea87332e2053b164f0491c2cc99242248b42ad081495260d2a6def5c7c21cbb12aac79022ec98ba0a270ab162511214b072c1090a0c),(134217750,2516590697,16,0x41b70b8409c34304e131614181029912270a553be75f0c4be75f0b22c31a142a5e7871cac7b226494885628589b70a9d2893ae661bcc1f087563d50e18d0a162ea840aa8c8b302849e9d62545a112c4991),(134217750,34081513,26,0x17efdfbd0af322c4950a1d11bb42cd0a949ab068c385c79d84e893a1479d9f),(134217750,67635945,12,0x54a9532401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,2148010729,26,0x10ac28b0b0e0c10e8c32204ac5999442861485062a1c4483a30a84222429d99),(134217750,100666089,12,0x54a9529e2803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,2181040873,12,0x152a54a78a00e126c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2214595305,12,0x54a9529e4803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,101188329,12,0x54a9531401c2c89166244a9095438a10c241112583641814b042c1c71214),(134217750,2181563113,12,0x54a9531401c2c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2215117545,12,0x152a54c90070b224598912a42550614428612241112583641814b042c1c71214),(134217750,2248147689,12,0x54a9529e2803849b224598912a42550e2843090444a41814b042c1c71214),(134217750,34081641,24,0x5bb56910a24e2a356244ad26859812284223c18f0a1c7e753877e5df8f3c7e13a14e891a),(134217750,67636073,12,0x54a9532401c2c89166244a909f7eeb4fc2787d9bb66a7d0b184b3c3c618902a45d993f3ea7d6ad85f972cf4abc3c7e68f3ab06ac1c71214),(134217750,2148010857,24,0x5ba9531541c25485c993169a103858341c2c08125c2878d1c7920c294a8faa8385a142a49c1038e4eb9226613a14e891a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(134217750,100666217,12,0x152a54a78a00e126c89166244a909f3d3d46e59b957e74b87764cfdfbad3f09eabedaae12afcbbf3c7e69d1eb06ac1c71214),(134217750,2181041001,18,0x16e8d49d5427611c9063a3c5191622c883a306ad4ab4e2a3c28719163c38c3220c8d33224d10a),(134217750,2214595433,25,0x14e8d1a752c383070bb22cd0a15204a954b9c610e138906393a5189572609312045d93),(134217750,101188457,20,0x13262dbf6ce34bc2a850b3cbabfc71b84b270ea858a7e5de957e78f9db6bc5af3e3c68ea34a1491c249a1622d0ab4207120c),(134217750,2181563241,12,0x54a9531401c2c89166244a909529d8b356ad3c307ab4fad63f08f542cb3a3c6911214b06ac1c71214),(134217750,2215117673,20,0x13262d74d070d1e0d070b93040ceb09b848d16841e996a44a9db7727341c2e4898a35da1620e48bd2a763975e1ccaf163c68ea34b0852c249a1622d0ab4207120c),(134217750,2248147817,21,0x44a9529e2803849b22459891213e7a7a5e963e144289372c5c3bb262ed541c3edb0e1223e7ceadf5ab612c8890a78785cd1e7560d5838e0c9972851b9b3c0e13cccbb22c4c9352275c18684072418d0e14),(134217750,34089577,10,0x52b54a24850206342858c10997eea0fc23dd9f747862a1ce8c2a1069112),(134217750,67644009,12,0x152a54c90070b224598912a42550a102b090444a41814b042c1c71214),(134217750,2148018793,18,0x5bb52aa604038520c28e0e382021c913066cd8516161c182191022e8c3b326910a),(134217750,100674153,12,0x54a9529e2803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,2181048937,12,0x152a54a78a00e126c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2214603369,12,0x54a9529e4803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,34097769,12,0x152a54c50070b224598912a42542a8c8b3220e8c12356a8714218481a444a41814b06ac1071214),(134217750,67652201,21,0x44a9532401c2c8916624485fb77d53c1c23d891325ecd9a21630b120608bb327edbd32f4f9d5835608383294ca92230a214209342cd082418d0e14),(134217750,2148026985,10,0x16ed52a0a070b81041c913066cd8b1f428616850e3a3c4150822e8c3b3269112),(134217750,100682345,31,0x14e8d3a353d541c271f9d7e799166850a97204a953a5f42b617e79a142cc4a972152a44a979f1e3831b972c5642810906503052a322cc4ab0284110a2445d93),(134217750,2181057129,10,0x53a54ae4c4830a3a30a845e38e8f163446952896a4281060634285883b344d112),(134217750,2214611561,25,0x14e8d1894ea7080385c18385d91618d0a154428812a5524281090614625510a72609312045d93),(134217750,34146921,24,0x16ed5a444853898b46ca583940a18226ad1af061c7e753877e5df8f3c7e13a24e851a),(134217750,67701353,13,0x449931442a8d230d4c1185c993a48c2a142072daf7f65cdc278bd75e1df973e3edbd32f4f9d6859a153852a549572c3d327641814b04162ab072428b0e0c),(134217750,2148076137,10,0x16ed52b5571541c256ab62ed0ab43851c9d3c59c913066cccb15a8856c25921438e8f0c543950822e8c3b3269112),(134217750,100731497,20,0x13264c5153046130a850e1a228d7857eeec6838469ebdc6a0e178615081cf0f1d14cc917767c9d2aeecfb32e4e1491c2cc99222d0b342a7120c),(134217750,2181106281,10,0x14a9d299442b61485062a10e8f16543889aa56ad3898a8728182223428f061c3c60b3b344d112),(134217750,2214660713,20,0x1326289909b608c35100e17244cd4403859912648698542840ea345d99275f5857c25eb597861e1d3cc4cb324ccb9322d0b342a7120c),(134217750,36178537,30,0x16e7cd94b042e143072d95edc6e114b070c1a9c3bf1efcebf2e7e13a24e851a),(134217750,69732969,12,0x54a90b2a10c320c30ca143091506040a6448b109542840ac241112906052c1cb06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(134217750,2150107753,18,0x16ed4aa98100e14830a3838e08087244c19b3621448c22191022e8c3b326910a),(134217750,38275689,30,0x5b9f3652c10b850c1cb655cf1b8561c14b070c1afcea70efc7bf2e7e13a14e891a),(134217750,71830121,12,0x152a59c5507099b36ed541c2fcbbf1ef469f318a00e17260c9d6244a909542840ac241112583641814b042c1c71214),(134217750,2152204905,10,0x16ed5298e0e4818e04107244c19b362c650a185a14384150822e8c3b3269112),(134217750,101190249,12,0x54a9531401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,302516841,30,0x16e6cf94b042e143862daa90a5d2ab070c1a9c3bf2efc7bf3a7e13a24e851a),(134217750,2181565033,10,0x52a512d485020c0c6850b109943ba10c24121418a843a3ce8c2a1c69112),(134217750,336071273,29,0x10adce5df5a76158352141839f8f7e78fc85022870803848242831c98767dc91324add66d3af0e4830a164e1df977e3df9e3f438401c241c98767dc91328890a),(134217750,2215119465,12,0x54a9532401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,2416446057,26,0x10acd85151916485060864408ba304acd899442861485062a1c4150822e8c222429d99),(134217750,102763113,12,0x152a42614428612320c30e2143091506040a6448b109542840ac241112906052c1cb06ac1071214),(134217750,2183137897,26,0x42a74a6510a18521418a872a10e8c10222a8d4c21470946459d1822c88221449d93),(134217750,2216692329,28,0x112951a2ecc93c214b0b3264510a24d0b342052550a102b090906111214b042c1c90a0c),(134217750,104860265,12,0x152a53a76ee3f3cfce9f2e4b1401c2c89136244a909542840ac241112583641814b042c1c71214),(134217750,2185235049,12,0x54a94f1401c24edb234c89926244a90956a8714218481a444a41814b042c1c71214),(134217750,2218789481,17,0x5ba5530852c25189572609312066a42b10b0a613166c6b0918441dbb8426e11af0e98382920c665ca312ac483324c4c93),(134217750,369101417,22,0x10a9d2a76fe856c2fcf1f2ec4ab428408d0a2d0a94c90070b42842fd4bfac2ee13a518956240f332e45d9f262a8dba913d855c36c2b617e79e8d3a31b972bf610e16c78a1f22c882214c8992),(134217750,2248149609,20,0x4c98a2154c1185810246150a103a8d26d2470b32649a1622d0ab4207120c),(134217750,2449476201,18,0x5bb4e25304038560c1c20c3220cc893a35242810906146459d1822c8832266910a),(134217750,2483030633,25,0x53a3469c4e10070faa8385c9d3031a142ec8b104428a92a55242810e4c24185110a24c4ab12045d93),(134217750,101196393,12,0x152a54c50070b224598912a42550e2843090444a41814b042c1c71214),(134217750,2181571177,12,0x54a9531401c2c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2215125609,12,0x54a9532401c2c89166244a9095418510a184890444a41814b042c1c71214),(134217750,2248155753,12,0x54a9529e2803849b224598912a42550e2843090444a41814b042c1c71214),(134217750,101204585,12,0x54a9531401c2c89166244a90950afdf7878edfbb7f6b5ec2d8b172af0c1e9a747bb3e485d0e2843090444a41814b06ac1071214),(134217750,2181579369,8,0x10ad4ab4faa3220d8a1688f0a2c1870f0b30a2a322090a2c3831d18344adaa16a8d0a),(134217750,2215133801,12,0x152a54c90070b224598912a42542b166cdb0bb858953a44859a21630b02045e1d30ecc9217418510a184890444a41814b06ac1071214),(134217750,2248163945,12,0x54a9529e2803849b224598912a42542a352a5ef61570bc3af0c362e78b1523529f0803868541c2f0e982ec4895645883b26485d0e2843090444a41814b06ac1071214),(134217750,101253737,15,0x5b950a54e7118560c104978d5e1c756cab5b096444853f3cfcebf2e7e157bf5efc49ab468c3a55b143c5a3979532eac3934e8c10bc72f1a1c93b3eac50b),(134217750,2181628521,8,0x5b852a25ad92230b62c78a2c183892a142e14a50e8c2c183893b16a851a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(134217750,2215182953,8,0x1114429939e1e38da4461a922308b488070b922ec5b83867e388c2d8f343858712316e6587060e2a1c6550b1452a549f0a76ef1785b173c4950a177655b59f8453b166669d1eb06962ab072428b0e0c),(134217750,2248213097,13,0x11264c50c1016138d230b6c11858201c2cc8931f5304611648c2a143842db7e9a0e1f6137091273bd78dc27978e562858f9132956fb8d7097268892a163855810f0c3c3c75a166854e149572e5d43d84f1d485161c906052c1cb040c),(134217750,103285353,12,0x54a90b1401c39510e1ca1430a8302088a6448b1095438a10c241112906052c1cb06ac1071214),(134217750,2183660137,10,0x5b99418510a184890485062a1ce8c2a106ad4c543a40c30a842a342d112),(134217750,2217214569,12,0x54a90b2a10c320c30ca143091542d41810299122c42550614428612241112906052c1cb06ac1071214),(134217750,105382505,20,0x4c98a2642612230b02048698542840ea376144dc2366ad1bf428e17e79f971eec59fd614709d22d0ab4207120c),(134217750,2185757289,24,0x16e14a95130488c2c0814583040e253150e9031508142e13a24e851a),(134217750,2219311721,13,0x449931442c12230b02048c2a14384515b0a26e1f61370991fac28e17264e916855a10385255c9061f1e5871214444852c1cb040c),(134217750,369623657,12,0x4a950afdae9784edf5c7a69d1eecf92583470ba1c508612088948302a5429f7eeb5ec27a69d1eecf92173eeb6bc23d50b14b072c1a21214),(134217750,2248671849,12,0x54a9531401c2c89166244a9095438a10c241112583641814b042c1c71214),(134217750,2449998441,8,0x42956a544c18230b0205160c1c605a894b070c7461d8b344adaa16a8d0a),(134217750,2483552873,17,0x5b856145985d2309d583521418230858c262a322cc4ab030c0a102532c510a1852142120c0c5439112542050ba933d84dc2378848c22120c28c4ab93ac483930ec599),(134217750,2250244713,12,0x54a9098510a1848c830c38850c24550b506040a6448b1095438a10c241112906052c1cb06ac1071214),(134217750,2252341865,13,0x449931442c18230b02048c2a1438451f61370fdac385e1e7860e916855a10385255c4851f1e5872418444852c1cb040c),(134217750,2516583017,13,0x445b6fd341c3ec26e1224e57a6918442f1cac50b1f74ad1a2e840e1753070eae8384bb42c2991220ec593d6177091a34a54ab080708e10885126859d8b6a5c9b420d48953a52550e28430904851112906052c1cb040c),(134217750,34085097,30,0x16e6d56bbc8ae1285509112b655f71b8454f1c246bf3afcbbf1e7e13a24e851a),(134217750,2148014313,24,0x5b84e893a146a0b922e4499),(134217750,100669673,23,0x16e8d3833970e44284b72c48acd5a3508922fcf3f3afc79f830a830a24430942120c4f5e3d50e523440a12ecfb324cc893),(134217750,2181044457,10,0x14a941b5214083025891204e9d2a6dd7404c2d0a162ec4aaa10e8c1042248bb2669112),(134217750,101191913,15,0x16e4d5ded5709542444caadbdcb612c8890a5e386bf3cfcebf2e7e0c2932978e1aa30204c340a30206041222ecfab14ac48b),(134217750,2181566697,10,0x5b934185122184a10746109154384aa106ad49be8370ab1e34c2a10a8d2b122d112),(134217750,2248151273,9,0x16e14a96be8ef69f84ab32ec880e1ea4688254185122184a1090627af1ea87291a21112144e14aa34ef5cec2c8b17203958f523548824ec9ab142d091),(134217750,34085225,10,0x5aa54ad5bb8a130be1c7cf342858818bf7af38b0985a14b040e161eecfba3ce8c2a1c69112),(134217750,2148014441,24,0x5b84e893a146a0b922e4499),(134217750,100669801,9,0x53a34edd1a9eaa26138fceb22cd0a153e5c812bf7e6ad1a747c2a1469342c54a30a99202612d8a02612a62eeb23b84eb438d0b342a5080a6648bbb3e4d091),(134217750,2181044585,18,0x16ea51c24470dc6a75a1c6a5caba30844917478a322cc881ab569c547850e186440f322cc8d33224d10a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(134217750,101192041,11,0x418552a54bf7f82c4c3c5a2611ef46bc3078edf6c79a9d2e70b15c24470e122585a162b40c14a8c4ad838c0c30284094fbf7526e13c3558f54385119f7eda8ec27472b1ea46ab1425d9f),(134217750,2181566825,10,0x5b834ad52a96a6ad1af0eab1ea871e38598956050c1022ac48b97064d0a57488e16855a1c2c52e404c3c5d2612960e101a447d061c48861284109112e8c2a1ce8f2a1669112),(134217750,2248151401,11,0x14e0d1a34ea589db3c2613d51c2611ca4698385da146458815563d10a124a152a54ea589baba2613b49a2611aa8718385da146254816563c554a953d544c3f2c261e0b130dd689847bc30f871e7a34efb98985a9d2e58a9cc24470e122585a162b40c14a8c8b312ac0a1044289211245d93),(134217750,34093161,30,0x16e14aafede7612af8b0e254a95cb0985a1420f8716444853f3a9c3bf1efcb9f84e893a14ecf9a),(134217750,67647593,17,0x5bb3664ce5c3ab36c245b0b02050b2224a870a4e1df8f7e784187e5ce9fbf52eeb22f85a1638e4c146240bb12ae4ebb3e65089),(134217750,2148022377,24,0x5b84e893a146a0b922e4499),(134217750,100677737,18,0x5ba752a54baf4e9c2c564281140c14a8c8b312ac0a1042248ce5c39f8f7e78b9fa352fed23d85a1c3c519162aecfb32ec8833224d10a),(134217750,2181052521,10,0x14a941b5214083025891204e9d2a4b202616850b3a3ca873a304150842248bb2669112),(134217750,2214606953,17,0x5ba94a42810885127260a312ac4819b365ed46241e143860eb12ac4cb3244d089),(134217750,34150505,30,0x16e6cfaad71915c250aa122384adab8aa6e12a848891afcea70efcbbf1e7e13a14e891a),(134217750,2148079721,24,0x5b84e853a246a0b912e4899),(134217750,100735081,23,0x16e9d1833970e44284b70edcb15253568d42248bf3cfcebf1e7e0c2a99502612d448a61e289309cca893096298d13e16e1db962b20c4fbad3f08f543948d506040a12ecfb324cc893),(134217750,2181109865,18,0x5b832ad5a95531544c2564798c2f0e14523471e665d91630204b3224ea70e0984e41a34ee353ad0e172a26428108449128e8c3a3cc8b32266910a),(134217750,36182121,30,0x5b950aa6d21d84a3e38f8b121d4a7ef71b846be1c59112149c3bf1efcebf2e7e13a24e851a),(134217750,69736553,29,0x5b9d3eb36de45b0942c8890d14ba4d9906109112a840a1cfcf270efc7bf2e7e0b912e4899),(134217750,2150111337,24,0x5b84e893a146a0b912e4899),(134217750,101193833,7,0xd8e2616c7130b6b8986a64d8985912205aa62d898589120dcb152e3fb1c4c3d8e2617e5c79f91b1f0c8d8f8646d7c376475bc275a1c6c78b5e91e6f09e6871a9d6858a971fdc83e1ee41f0bf2e3cf94),(134217750,302520425,30,0x5b9b3eab5f64570942a8488e12b6aa12374a891a9c3bf2efc7bf3a7e13a24e851a),(134217750,2181568617,26,0x42a963b908c2228e1223848b42a71d1e28c8b3a30c8812a14ac343858a7680986f3438d0b1420a873a3ca843a308890a),(134217750,2416449641,24,0x5b84e893a146a0b922e4499),(134217750,102766697,23,0x16e9c19cb8722142494d5a3508922fcf3f1efce9f830a86342184848313eeb4fc23d50e523440a12ecfb324cc893),(134217750,2183141481,10,0x52a506d485020c096244813a74a92c80985d1e6850b2a10e8c1042248bb2669112),(134217750,2216695913,9,0x1468c2b3214083029912204e9d1a729bae809876917c25038e727548d2ec8b2910e4c10442893b2665091),(134217750,369105001,23,0x16e8d3833fd9cec2384dd1adc3b72c48acd5a3508922fc7bf3cfce9f830a871421848483142c10506040a12ecfb324cc893),(134217750,2248153193,10,0x53a54e9546d0130d0d8985c083071a142c5d89520844918343ba10c242418a1df086120a0c2a1ca46881352958ee423088c246309868719972c518956241089224d112),(134217750,2449479785,10,0x14a941b5214083025891204e9d2a74b8404c2d0a162ec4aba30a841042248bb2669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(134217750,101199977,15,0x16e5c98359b5d22d84a1644488aa1c205556bec8ae12974e1542444bf3cfcbbf3a7e0c2955e4613b184c3120563975e1c728c29230b0206041222ecfab14ac48b),(134217750,2181574761,26,0x12e4aa102a14aa12a4388c2e8f0e6458a3220e8c0825428409c241d18543911254205212225d8b),(134217750,2215129193,9,0x16e550614488612841c9844485291066ccabe83b0ab1e38c2910a4cab142d091),(134217750,2248159337,11,0x41852a460c0985810303a9204c2224281140c302050952a74aa4eb8986f1c4c21ce342858bb12a4158f54395084448511852a8d3be73b097213c3ab1e3948824848ab1425d93),(134217750,101257321,15,0x16e0c2932978e1aa2edf608130b8409852204c2d8b1e38d4a172aea2461b48130b52854ed3391857875e3869810488ab14ac48b932e4dd39b8578710bc70a1b55ae322b84a1542444bf3cfcebf2eec59f),(134217750,2181632105,10,0x5b836a4d0c1b846ab1e608aa10ac48b935a8584c25af7144984e6544984b14746109112a842a1ce8f2a1669112),(134217750,2248216681,9,0x5b85532a04c25b1a04c2568913c3448a61e289309c2f9512612d8d12612a524189f6d67e11ea87291aa0c08152a5caab8daae12accbb22d34e8e1ea468844289138529751a7b247616c58b953c3958f523548824ec9ab142d091),(134217750,103288937,8,0x4197094608918581030485c9976fdb8dc2fce9f1ea870d542c511b72e55b39d857877e7870f9f75b5e11ea870a3ea46a122a4589),(134217750,2183663721,18,0x4ab52a0e08918581022a4488302e5caa12a4388c239d1e6458a2122c883a30204bb166910a),(134217750,2217218153,9,0x5b95431a10c241c984449c9d52345291066cd9b687709d5234c2910a4cab142d091),(134217750,369627241,11,0x418521c302061460c11858103020949bf73c6e13ca872b1e35508144655fb5d3b09d1cac7a91aa442b1425d9f),(134217750,2248675433,8,0x4197094778118581030485cb93736261ba46f0949c7950e1a3d112542c511970a55ad8986d91bc25269d1c487cfadb3f08f543911214a46a122a4589),(134217750,2450002025,10,0x16e0d2b54302616050c2a10408ab122e4d0e2843090746109112a842a1669112),(134217750,2250248297,9,0x5b852a5caa93c87e1b641f08728c8b332f34e8e1ea46b22020950c684309090627db59f847aa1ca4688444851385465536eb9c3e10ec8b171cac7a91a4148824ec9ab142d091),(134217750,2516586601,9,0x16e14a972a8fb6ab859972b34e8e1ea46b22020950e2843090906285820a0c084448513854652ea7b3c7612ec8b1e1cac7a91a4148824ec9ab142d091),(134217750,34113769,12,0x152a41a8c31a10c2a04186448b096244a90932ada09c2284ac10b072c1a71214),(134217750,2148042985,24,0x5b84e893a146a0b922e4499),(134217750,100698345,12,0x54a9529e58a1849b224598912a424d5b5527095424669d12b06ac1071214),(134217750,2181073129,20,0x4c98b60d2e9b85a9522754891a228d2aedcbb32649a1622d0ab4207120c),(134217750,101220585,12,0x152a41a99628616448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,2181595369,30,0x16e542947164615831489104874c9c31508562550e142e13a14e891a),(134217750,2248179945,12,0x54a906a53cb1430936448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,34113897,10,0x16a952896a72e1c786342858818bd7a834296081c2cecfba3ce8c2a1c69112),(134217750,2148043113,24,0x5b84e893a146a0b922e4499),(134217750,100698473,7,0x27b746a52d731f09228dcb3f3a45b953f46a5dd5d1f09d6871b9f28dcb106e559926644997),(134217750,2181073257,18,0x16ea4e5c39d1e4830a322cc881ab569c547850e186440f322cc8d33224d10a),(134217750,101220713,16,0x44a9532c50c2c89166244ad8bf2655651384509762d60e3ef0f2c1af0e98383264cb976ba70efcb9f3d7aba70efcb9faef3abe12efcf9e3a386b42cd0aa418d0e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(134217750,2181595497,14,0x4288ba55ac183b0b020605ba3478a54a95191620b06955871214184adaa16a8d0a),(134217750,2248180073,12,0x152a41a94f2c50c24d9122c258912a424c18552a7de9787db8bc27beb4bc2f0f1d2c56c303040952a5f5cb612c411129c7853b26445d5f6d57095424669d12b072c1a71214),(134217750,34121833,10,0x16ed5298f8e4e18f87163c7ef5f8f7debab0f85a1438dca9d0e5cb2a1ce8f3b3e69112),(134217750,67676265,28,0x112556b962b0969c7911214b072c10328d290a0450308851242248b42cd0ab42090614),(134217750,2148051049,24,0x5b84e893a146a0b922e4499),(134217750,100706409,12,0x54a9529e58a1849b224598912a42556b962b096444a71e14b072c1071214),(134217750,2181081193,12,0x54a9529aa9a185b9726c89166244a90956ab7d72d84b1a444a71e14b072c1071214),(134217750,2214635625,12,0x152a54a6aa68616e5c9b224598912a42556b962b096444a71e14b072c1071214),(134217750,34179177,10,0x5bb54a63e393863e1cfcb963c7ef5fbd132b96c231a14385cb2a1ce8f3b3e69112),(134217750,2148108393,24,0x5b84e853a246a0b912e4899),(134217750,100763753,7,0x27b746a6a88f84a372cfce916e54fd4830a64c9871a3e1d8d1f09ed4e1f0bc3c7470d393150e523440a12906146e599926e559916e7c997),(134217750,2181138537,12,0x54a90ad4e5c38f5c7461d1e342adb226c8d122c564cab682708a583a69d12b06ac1071214),(134217750,36210793,20,0x4c98b661c6918550a1c754891a2295ab4f0c1e9cb873a3c6910a24d0b34207120c),(134217750,69765225,20,0x13264c38d230a912a85081c3694e95b24461786041e5db247613c3910a24d0b34207120c),(134217750,2150140009,24,0x5b84e893a146a0b912e4899),(134217750,101222505,12,0x152a54cb1430b224598912a424caa0a2708a583a69d12b06ac1071214),(134217750,302549097,10,0x5bb54a2526840a4e18f87163c7ef5f8f32e587c290a0c5421d180e5cb2a1ce8f3b3e69112),(134217750,2181597289,10,0x14a944b56a72e1c78c0c6850b109943bb90c24121418a873a30e8f2a1069112),(134217750,2416478313,24,0x5b84e893a146a0b922e4499),(134217750,102795369,28,0x1124caa0a2708a12b042c1cb068ca5460d74e1dd9f665c493c12470b3264510a24d0b342090614),(134217750,2183170153,20,0x4c98b6974dc2754891a2295ab4f0f18913970e747843a306910a24d0b34207120c),(134217750,2216724585,9,0x51a30acc498d0e1490314083029912204e9d1915252c1c7191648506393041488442893b2665091),(134217750,369133673,31,0x14e9d7af1243831eceae1b675b0bf3c7560e583440c6850b312055387442908924463d1a5535cc7c2509372c45b950efcf3f3a5dd93),(134217750,2248181865,12,0x54a9529e58a1849b224598912a424d5b5527095424669d12b06ac1071214),(134217750,2449508457,26,0x10a8c85151916485060842248b220e8c12a74a471721852145438610746150842248a22429d93),(134217750,101228649,12,0x152a54cb1430b224598912a425566d1ee587c21cb96444a71e14b072c1071214),(134217750,2181603433,30,0x16e542947164615831489104874c9c315085439589142e13a14e891a),(134217750,2215157865,28,0x112556fae5b0969c7911214b072c10328d290a0450308851242248b42cd0ab42090614),(134217750,2248188009,12,0x54a9529e58a1849b224598912a42556fae5b096444a71e14b072c1071214),(134217750,101285993,13,0x1120add51370b52a748db9533dacdc2f4e9c14a441f522c494b9224d48352e4e5438f166a5c895767c58a5a24eb830b042c3890a0c),(134217750,2181660777,30,0x16e54294716461522560c104874c9c3150e5421589142e13a24e851a),(134217750,2248245353,12,0x152a53a76e438313aa5e19dd2f09d583960d108850b4224911c67570b1224d3878edc3972c564cabada308a583a69d12b06ac1071214),(134217750,103317609,20,0x4c98b661c6918550a1c754891a22948c184b098e12230ce5c39e1e302110a24d0b34207120c),(134217750,2183692393,30,0x16e542947164615831489104874c9c31508562550e142e13a14e891a),(134217750,2217246825,29,0x16e4c192696461542960c10446cc9a3148d522158a122e0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(134217750,369655913,13,0x4188b759cdc29c3d52ed4a9d292655e6d72c6e18f72c3e10e74ba2245a71e14b073b3e2d6084850611b72a8383112ba10c2326574e1fdacdc2fce971cd0b342a90614208890a4244fa910a4589),(134217750,2248704105,12,0x152a41a99628616448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,2450030697,14,0x42956a51c5918560c522441e172e52e747960c1025d8b344adaa16a8d0a),(134217750,2250276969,20,0x13264c38d230aa14a44881c3694a5d236388c221e183c3a8e0923848bb262d10a24d0b34207120c),(134217750,2516615273,16,0x106dc2e2b430d743184c58506040a64489c2992a8fb6ab8669d2a90a0e18a46b226494885628589b70a9d28927eb96c338f2a1c346342858baa102aa322cc0a12625508916c4991),(134217750,50858217,12,0x54a95183122c89102c56549902452c10b072c1a71214),(134217750,2164787433,9,0x51b74583224d0a10345664a902862910ecd291a65091),(134217750,117442793,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,2197817577,12,0x54a8c2a322c498912a424ca583a40a12b06ac1071214),(134217750,2264924393,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,50858345,18,0x4ab56ebd49979c6e11a906147c71f9d2a9c3bf2ef8b3f1e7cf0ea946f3b3ed0e3a3c5681128c8b32206910a),(134217750,2164787561,9,0x146dd160c89342840d1599128b420d0a943955ad06042d4aa8d8b2c3838f221448b9548506393aecd291a65091),(134217750,117442921,12,0x152a5460c89312240b159f3d3d46e59b957e74b87764cfdb5f7ed3c7c276a372cdcab3225c393abeb8ae12afcbbf3cfce9f1eb072c1a71214),(134217750,2197817705,18,0x5ba94681128c88322c6a55a8346a6d83d85a1c4830a1564404b32e799161cc8d33224d10a),(134217750,117965161,20,0x4c997efdbf29370a9122cf1d972ee52aafcbb42a41f163d46b3f2ed0b107e79e953a8892122284bb167edaf16bcf8f1c368d2a0488b420d0b342a7120c),(134217750,2198339945,28,0x449529d9a176ed4d7874f2b1eac48b933eb3c9c23c4aa166911214b072c1a32951a04493420d0b342a90614),(134217750,2264924521,12,0x54a95183224c48902c567cf4f066eae8f85a953a468c2a339e407c2788372c48aa122ac5092e1dd931726d3c9c2260c2a953dc15c385ab617878ec76e1cb962b519166254812764c8ab14ac48b1eb072c1a71214),(134217750,50866281,10,0x52a4c2d54b6f8f9c3cc4a916850b10997eea0fc23dd9f747a40918a872a1069112),(134217750,84420713,12,0x152a5460c89312240b1595260d46241895226640914b042c1c71214),(134217750,2164795497,10,0x52a4c2db13245a142c42649766640918a872a1069112),(134217750,117450857,12,0x152a30a8c8b126244a90950695462549d081584822244640914b072c1071214),(134217750,2197825641,10,0x52a4c29342c51891204e9d2994a8590c2e8f16485062a1c4150842248bb2669112),(134217750,2231380073,12,0x152a30a8c8b126244a9095260d46255890226640914b072c1071214),(134217750,117966953,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,319293545,10,0x52a4c2d5baafcebf2e7cf312a45a142c42649bf7d69d1eecfba3c3640918a872a1069112),(134217750,2198341737,12,0x54a95183122c89102c56549902452c10b072c1a71214),(134217750,2433222761,9,0x51b74583428c8910345654c903052910ecd291a65091),(134217750,119539817,12,0x54a8c29dbb8fcebf3c7cbb12645912205a4ca90284ac10b072c1a71214),(134217750,2199914601,12,0x54a8c2942a16430aa10a873a3c28d312645912205a549902452c10b072c1a71214),(134217750,2233469033,12,0x152a30b6c4cb12645912205a4ca90284ac10b072c1a71214),(134217750,385878121,9,0x14edd3a34627aaa185f9d18d0a106e58aa2145cf92851264cbf7f5a1dc2d4a9d2f7d71e5a7478e1b3150e523441490a040c155ea5fbfb60f613c7520c28c8815645910a665c93b3e4d091),(134217750,2264926313,12,0x54a95183224c48902c564ca90284ac10b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(134217750,2466252905,10,0x52a56a93068518912078b13a74a97cb2185a142ce8f2a1c408bb2669112),(134217750,2264932457,20,0x132628976e151c0e230e0f1184f332ec8b15644091342447a9162550a103a8d2a0488b420d0b342a7120c),(134217750,2533359721,19,0x4b83264c4978284619cf230e040f843b32e598951ea871458306b12021112222a14a972a2519cf230e040f843b32ec8b1528b060e1ea46b2202094499328d26858afb421868750c275a16685480e1b3150e523441490a040c44485212225d8b),(134217750,570951913,12,0x54a90aa62aa1858912a299122c42549b6827089583511214b072c1071214),(134217750,604506345,12,0x152a42a992a8616244a8a6448b109526da0ac22560d14b072c1071214),(134217750,2684881129,24,0x5b82e48b9126613a24e851a),(134217750,637536489,12,0x152a42a94f1550c24d8912a299122c42549a0a27089583511214b072c1071214),(134217750,2717911273,12,0x152a416b529b224dc9962e2589120564cab682708a583a68f12b042c1a71214),(134217750,2751465705,12,0x54a8d6a536e4d9122c5d89120564cab682b08a583a68f12b042c1a71214),(134217750,2785018089,28,0x1128d7a4cc913aa5c8b42ad0b3420524cf94ac50b9a3c4ac1ab072c1090a0c),(134217750,570952041,10,0x16a952896adf8c2d85e1c7e5cf9e18d0a162062fdebd41a14b040e161eecfba3ca873a3069112),(134217750,604506473,20,0x13262da345a1520848a93226dc1b9ad26e16254f3930c48115224caf3e3c68ea5475c12c245a1524d0b34207120c),(134217750,2684881257,24,0x5b82e44b9226613a14e891a),(134217750,637536617,28,0x1127cf4f51b956e59f9e2e1dd933f06d6cfc34eb7d6ad84b221449f977e78fd46255890767d99226466891eb06ac1c328d7aeec99faa5c8b42ad0b342090614),(134217750,2717911401,18,0x16ea4e5d470a8ec24478e747920c28c8b32206a55ab4e2a3c2870c3220799161cc8d33224d10a),(134217750,2751465833,9,0x51a3668c26b3aa8616e1db962ed0a0a64488182a4e9d1a3c2a8616850ab9304148d442893b2665091),(134217750,638058857,12,0x54a90aa62aa1858912a299122c427cf767c5c9830aa54b56570c76e1cbdd6ab85b173c54b58606081222ecfab142e6891eb06ac1c71214),(134217750,2718433641,12,0x152a42a98aa8616244a8a6448b109529d8b356ad3c307ab4fb563f08f542cb3a3c6911214b06ac1c71214),(134217750,2751988073,20,0x4c98b65c9837171e7261890226452f163eda932a45891a3a951d704b091685510a24d0b34207120c),(134217750,2785018217,28,0x1128d7a4cc913aa5da1642248b420d0a94930614f9dc163e17860f07a952d595c3f676e12f75aae16c5cf162b61818203c952b14a7fcb0f843bc3c58c10444958f14ec991173e7cee2d1f0bc30783ab142e68f12b072c1a90a0c),(134217750,570959977,12,0x54a906a62aa1859122c25891205655ab4f0f18a1c38861747883a306911214b072c1071214),(134217750,604514409,12,0x152a41a992a8616448b09624481595260d46255890226685081584848302511214b072c1071214),(134217750,2684889193,24,0x5b82e44b9226613a24e851a),(134217750,637544553,12,0x54a90aa53c55430936244a8a6448b109542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2717919337,12,0x152a42a94f1550c24d8912a299122c4255ab4f0f18a1c38861747883a306911214b072c1071214),(134217750,2751473769,17,0x5b8526cc49949a1638a87145030c312020533244e94851518954850608726110a24c48312665089),(134217750,570968169,12,0x54a906a62aa1859122c2589120564ca8551916644091ab682708a424668f12b042c1a71214),(134217750,604522601,12,0x152a54c95430b122559122c424d9b6827098a1c5a86120e4c199a3d09112b06ac1071214),(134217750,2684897385,24,0x5b82e48b9126613a14e891a),(134217750,637552745,12,0x54a9529e2aa1849b122559122c424d0a1827098b50270db41384c109a3d09112b06ac1071214),(134217750,2717927529,19,0x41a50a94461214083031a142c2885ab4fa23c28f061c30799164428909a4c48332445d9a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(134217750,2751481961,12,0x54a9529e4aa1849b122559122c424d9b6827098a1c5a86120e4c199a3d09112b06ac1071214),(134217750,638060649,12,0x152a42a98aa8616244a8a6448b1095268289c22560d14b072c1071214),(134217750,839387241,10,0x14ad52b56e250c158540818f871f3cd0a16304265fbd42e590c2412142c3dd9f747862a1ce8c2a1069112),(134217750,2718435433,12,0x54a90aa62aa1858912a299122c42549b6827089583511214b072c1071214),(134217750,872941673,9,0x5ba3668c4a18570a81031a142a6081f99438b50c24121418a46b930a443b3e65091),(134217750,2751989865,12,0x152a42a992a8616244a8a6448b109526da0ac22560d14b072c1071214),(134217750,2953316457,24,0x5b82e48b9126613a24e851a),(134217750,639633513,12,0x152a42a7962861274eddca185b0a81061f9e3e5d89322299122c424caa0a2708a583909112b042c1a71214),(134217750,2720008297,20,0x4c990a652691854891a4950a1c2295ab4f0f1891c38461747843a306910a24d0b34207120c),(134217750,2753562729,9,0x51a30acc498d0e1490314083029912204e9d1912aa322cb0e0e48506393041488442893b2665091),(134217750,641730665,12,0x54a8d60d3b7728615c2a04187e78f92c55430b2244c4976244a9095268289c22560d14b072c1071214),(134217750,2722105449,12,0x152a416b4edb2344b1550c2c89132e258912a42549b6827089583511214b072c1071214),(134217750,2755659881,9,0x1468d1c95430b428c89102a4e9d19146d550c25548d48506393041488442893b2665091),(134217750,905971817,18,0x5ba722549583470c88a28186040a4f4e1eb7d6ad84b3f3c3d214583560e182108923397549369c4e112b069048516081978b0e7e79f8f2e7ea51bfb3cae13cecf9528c8b332ec8833224d10a),(134217750,2785020009,20,0x1326429949a46152246925428708a545b491c2cc991685510a24d0b34207120c),(134217750,2986346601,22,0x42a56a930894308615020618685189120789d3a54f8d50c2e8c312a5da142045d93342adb226c8d12),(134217750,3019901033,17,0x16e149b3124e0c1b846b0205140c3020533244e95490a0424188851424c483930c4ab12665089),(134217750,2785026153,12,0x152a42a94f1550c24d8912a299122c42549a0a27089a506953e35430eb42d85e1e30ac7b12a5cb1120ec9ab122d11214b072c1071214),(134217750,2785034345,12,0x54a90aa53c55430936244a8a6448b10932a8289c22a8c2a746d550c36d0ae13054bb22c4883b26ac50b9a3d09112b06ac1071214),(134217750,3053453417,9,0x5b852a5c49546754fc36aa3e10eccbb22c559101c5268c1ea4688251264ca0e0c579d7370976859a152179a3e10ff573e15c797871e386cc543948d105283090608281090a0c444851385328d194d675d5c36aa3e10e5d916563c7152090a0c523548824ec9ab142d091),(134217750,34086057,6,0x52ad4985462548ba3040f3b3e693164449214),(134217750,67640489,6,0x52ad5ae797c2fcf979c3cf104851316444930e),(134217750,2148015273,24,0x16e1567479316485033a246a0b922e4499),(134217750,100670633,14,0x10a344a38227616c79b1768548b220519132c49306),(134217750,2181045417,6,0x52a4ecd134c59112),(134217750,2214599849,6,0x52ad5a95cf21858912078ba4284d316444930e),(134217750,101192873,6,0x52ad52b5cf2f85f9f2e70f261c412144c59112),(134217750,2181567657,6,0x52a55985462548ba307883b16693164449214),(134217750,2215122089,6,0x15ab5cf2f84f174c5930e4851112),(134217750,2248152233,6,0x14ab52b9e430b12240f24284d316444930e),(134217750,34086185,6,0x14ab4f767e70f3c90a1a4c591124c39307),(134217750,67640617,6,0x52ad3eb3f3c7e38f2e413164c393074851112),(134217750,2148015401,6,0x52a55985942248ba307883b32693164449214),(134217750,100670761,6,0x14ab4f767e38f2e90a134c591124c39307),(134217750,2181045545,6,0x52a4ecd134c59112),(134217750,2214599977,14,0x10a344a3f6076122c88363c519132c49306),(134217750,101193001,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181567785,6,0x52a552a587060e1534413164449214),(134217750,2215122217,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2248152361,14,0x10a344b6ba32f0e3c5b63c519132c49306),(134217750,34094121,6,0x529ebc7bb3e693164c393074449214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(134217750,67648553,6,0x52ad3eb3f3c7e38f2e413164c393074851112),(134217750,2148023337,6,0x52a55985942248ba307883b32693164449214),(134217750,100678697,6,0x529ebc7bb3e4d3164c393074449214),(134217750,2181053481,6,0x52a4ecd134c59112),(134217750,2214607913,14,0x10a344a3f6076122c88363c519132c49306),(134217750,34102313,7,0x112342a38223e122d0ab62ec88122c51306),(134217750,67656745,6,0x152a5282c243810604b12240e154c593074449214),(134217750,2148031529,24,0x16e1567479316485033a246a0b922e4499),(134217750,100686889,6,0x52ad4aa633a184ab12240ba4284d3164449307),(134217750,2181061673,6,0x52a4ecd134c59112),(134217750,2214616105,6,0x14ab52ad3bc8616244f471e40ba4284d3164449307),(134217750,34151465,6,0x14ab4f4c1e70f4c39d9f3c693164851112),(134217750,67705897,6,0x15a7d67e78fc71e5d3164c393074851112),(134217750,2148080681,6,0x14ab59b2848897460f3b32691124c59214),(134217750,100736041,7,0x11a242b69e32f1c3cfb226d8b922859306),(134217750,2181110825,6,0x52a4ecd134449316),(134217750,2214665257,6,0x52ad5ae9dec27a38f2e90a134c591124c39307),(134217750,36183081,7,0x10a246b75db173ec8d162849306),(134217750,69737513,7,0x10a246bed8f573ed8b962849306),(134217750,2150112297,7,0x10a246aed8b962849306),(134217750,38280233,6,0x16e7dd39f8479ab54ad4f5b214881235f8f7e74f1030ecd1f4c393074449214),(134217750,71834665,29,0x5b8c9c3cfa8f4e3d2a352144c393070cfcf3f2efc79f82e48b912ecf99),(134217750,2152209449,9,0x59a36e4381068818b5622586870a10522110624ecd393065091),(134217750,101194793,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,302521385,7,0x10a2468d6d72f1ed8f1f6468b0e2849306),(134217750,2181569577,7,0x10a344ddb1f0b62e5191a2c49306),(134217750,336075817,14,0x10a246bed8bde3ed8f162849306),(134217750,2215124009,6,0x14aa569d7430a60e5d8912a411124c59214),(134217750,2416450601,24,0x16e0b922e4499855921474793160ce891a),(134217750,102767657,6,0x14ab4f8e3cbbb3e4d3164c393074851112),(134217750,2183142441,6,0x52a4ecd134c59112),(134217750,2216696873,7,0x11a144a3be03e122c88362e519132459306),(134217750,104864809,19,0x429f74e7e11e987260e1a3418c9efcd3abc68f1c259970ecc8a20c49d9f),(134217750,2185239593,7,0x42891adaea3f6076122c880f7478d51ae559976469910664498e2849306),(134217750,2218794025,6,0x50a55189526460b0a3227af1ea46882ae4c98136d8936264890444930e4c1d214),(134217750,369105961,14,0x10a246b779b1e3ec89962849306),(134217750,2248154153,14,0x10a344f9b3b0b63c519132c49306),(134217750,2449480745,6,0x52a4ecd134c59112),(134217750,2483035177,14,0x10a246bcd8f162849306),(134217750,101200937,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181575721,6,0x529ebc7bb16693164c393074449214),(134217750,2215130153,6,0x14aa569d7430a60e5d8912a411124c59214),(134217750,2248160297,6,0x529ebc7bb164d3164c393074449214),(134217750,101209129,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181583913,22,0x10a25aa2d0ad02261b1e6440a323449306),(134217750,2215138345,6,0x15ab4ef2f84f174c593074851112),(134217750,2248168489,7,0x44851a9e088f85a1560408b62ec89962451306),(134217750,101258281,7,0x10a3448c9efaf3e3db1e6c5cb141c49306),(134217750,2181633065,6,0x14ab4f4c1e70f4c38f3b16693164851112),(134217750,2215187497,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2248217641,6,0x15a7d2764c5ce1e7931648511124c39307),(134217750,103289897,7,0x10a246bed8f573ed8b962849306),(134217750,2183664681,7,0x10a246aed8b962849306),(134217750,2217219113,7,0x112342aed8b922c51306),(134217750,105387049,6,0x4f9eec59fbf56e9d5c255f9d762cfce3d1cb8f444930e4c1d214),(134217750,2185761833,6,0x5b9f74e7e11e6ad4f78d2f0a9123670f3cecd0b4c393074851112),(134217750,2219316265,6,0x13ee9cfc23e0c95126c9a59186e9c8c23ce8d30208cf523558f12ecc8b4c393074851112),(134217750,369628201,14,0x10a246bed8bde3ed8f162849306),(134217750,2248676393,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2450002985,6,0x56ad3bcbe13c5d31648511124c39307),(134217750,2483557417,14,0x112342bcd8f122c51306),(134217750,2250249257,6,0x14ab4f8e3cbbb164d3164c393074851112),(134217750,2252346409,6,0x53a54dbb12a5c8119f74e7e11eec5934c393074851112),(134217750,2516587561,14,0x10a246bcd8f162849306),(134217750,35130537,18,0x11a344b1850c6130b040c1cc88323459106),(134217750,68684969,6,0x4c993292870614892020e0d4c391124c5920c),(134217750,2149059753,18,0x468d12c49583640930b040c1cc88323459106),(134217750,101715113,16,0x428cc8b129932658706041c1a987241888906),(134217750,2182089897,18,0x46b6c8d322659106),(134217750,2215644329,6,0x4c994a0d262408934c591125224688483130e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(134217750,102237353,6,0x13264ca561c182020e0d4c391124c5920c),(134217750,2182612137,6,0x4ca53262870614891070d262c8890d4c3920c),(134217750,2216166569,6,0x4c99314527040c291220e0d4c391124c5920c),(134217750,2249196713,16,0x428cc8b129932658706041c1a987241888906),(134217750,35130665,6,0x14a7d78e5c7bb3e693164c39307444920c),(134217750,68685097,6,0x4c994add9b2844917a74fd87060c904c58e0d4c39307444920c),(134217750,2149059881,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101715241,6,0x14a7d78e5c7bb3e4d3164c39307444920c),(134217750,2182090025,6,0x52a4ecd134c59112),(134217750,2215644457,6,0x132652a5668bd2a7589120ecc934c58e0d4c39307444920c),(134217750,102237481,15,0x468d6d79f5e2c707995eb3f3c7e3974c591121a906261c98386),(134217750,2182612265,6,0x132652a561c1820ec59a4c58e0d4c39307444920c),(134217750,2216166697,6,0x132652b706bb72ec4a9152245d87060c904c58e0d4c39307444920c),(134217750,2249196841,6,0x14a7d69de3f09e8e5c7a60eec5934c591124c3920c),(134217750,35138601,7,0x44851a35b9ebc79f6468b0e2431306),(134217750,68693033,6,0x4c994b8408c2e0c10109839c4c591124c3920c),(134217750,2149067817,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101723177,7,0x44851a35b9ebc79f644cb0e2431306),(134217750,2182097961,6,0x52a4ecd134c59112),(134217750,2215652393,6,0x4c994a930706189120ecc934c5841c4c39307444920c),(134217750,35146793,6,0x52af7f69d7c27a38f2e983bb3e69316444920c),(134217750,68701225,25,0x17efdf8d09b122d1d3070c7879782e48b91275d9f),(134217750,2149076009,6,0x52a4c2ca1124663810e0e1820983bb3269316444920c),(134217750,101731369,19,0x10a3322c4abdfda77b09e8e3cba62c983a22419d9f),(134217750,2182106153,6,0x52a4ecd134c59112),(134217750,2215660585,7,0x112146b746ec95820e58582161c1ac4ab930e4ea1124591032c89962431306),(134217750,35195945,22,0x10a25b8d193af1e39b970e7c6323449306),(134217750,68750377,6,0x13264c5166dbd3e75c1930a4488383530e4c1d1124c5920c),(134217750,2149125161,6,0x14a64c5131c1c30a448d10906261c693164449307),(134217750,101780521,7,0x1123428d6d3af1edcb9f644cb121c31306),(134217750,2182155305,6,0x52a4ecd134c59112),(134217750,2215709737,6,0x5299320d7625599722a448d10906261c4d3164449307),(134217750,37227561,22,0x11215b8d5db970e7d91a2431306),(134217750,70781993,6,0x13264ca4a1c185224808383530e4c1d1124c5920c),(134217750,2151156777,8,0x11232c1c32628996dc1a7064e1852246a61c90606),(134217750,39324713,6,0x13264c5149c107068c291288908383530e4c1d20c),(134217750,72879145,6,0x13264c5166dbd3e75c1930a44884c1ce0d4c3920c),(134217750,2153253929,6,0x4c993145b7069c1930a44884c1ce0d4c3920c),(134217750,102239273,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,303565865,18,0x11a3448d61c18582070c644191a2c1d106),(134217750,2182614057,6,0x52994b8408c2e0c1010983a61c9061a4c59112),(134217750,337120297,6,0x132641516ecd77e5de953a7dc993098b11522440d4c39307444920c),(134217750,2216168489,6,0x13264ca4a1c185224808383530e4c1d1124c5920c),(134217750,2417495081,18,0x468d12358c2863098582070c644191a2c1d106),(134217750,103812137,7,0x1121468d6d3af1edcb9f644cb0e2431306),(134217750,2184186921,18,0x46b6c8d322659106),(134217750,2217741353,6,0x132641a5498902698b2224454891a2120c4c39307),(134217750,105909289,6,0x13264c51070a48c2e081130a44884c1ce0d4c3920c),(134217750,2186284073,6,0x13264c5149c107068c291220e0d4c39307444920c),(134217750,2219838505,6,0x4c98a26599d39e4611ef0f1d7064e185224688483130e4449307),(134217750,370150441,6,0x14af3e3cecf934c5930e444920c),(134217750,2249198633,6,0x13264ca54ac3830409a62c20e0d4c39307444920c),(134217750,2450525225,6,0x52a4ecd134c59112),(134217750,2484079657,7,0x1123428d793ae1ed8b9e644cb121c31306),(134217750,102245417,6,0x132652b0e0c10109839c4c591124c3920c),(134217750,2182620201,6,0x529ebc7a60eec59a4c591124c3920c),(134217750,2216174633,6,0x4c994b8408c2e0c10109839c4c591124c3920c),(134217750,2249204777,6,0x529ebc7a60eec5934c591124c3920c),(134217750,102253609,7,0x10a344a3baa3e16e5cac9936161c1a2e4ddc1d2309d767d61c16b0688422681822319102c49306),(134217750,2182628393,6,0x14a94992a1c18103584c7071c08308488920ec59a4c59307444920c),(134217750,2216182825,6,0x52ad5de550c2c48953cde75d0c2c48958e3cba418413164449307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(134217750,2249212969,6,0x14a941615d54d0c2567d13a1854881b1c797302589120983bb164d316444920c),(134217750,102302761,15,0x1121468d1adaf16bcf8e0e5890caf59f9e3f1cba60e98b222490606),(134217750,2182677545,6,0x4ca53265870604260e70d222498b0d4c3920c),(134217750,2216231977,6,0x13264c51667568e5c7bc3c75c1930a44884c1ce222498b0d4c3920c),(134217750,2249262121,6,0x529f5a778fc27a3971e9873b164d3164449307),(134217750,104334377,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,2184709161,7,0x428d5edc6bce1f0af1e39b1e165d91a2c49306),(134217750,2218263593,6,0x4c99320a8a4e08184c588a91220e0d4c39307444920c),(134217750,106431529,6,0x4c99320a8c0d230e1391847b820608a9122130738351124c3920c),(134217750,2186806313,6,0x13264c5149c107068c291288908383530e4c1d20c),(134217750,2220360745,6,0x13264c51660c9c11230bd2ae080b2275c1930a44884c1ce0d4c3920c),(134217750,370672681,6,0x132641a55e75c8c25d8952098b11522440d4c39307444920c),(134217750,2249720873,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,2451047465,16,0x10a3322c4a652b0e0c1a4c584261c983a41888906),(134217750,2484601897,6,0x4ead1cb8f7c7930e4c1d1124c5920c),(134217750,2251293737,6,0x14a7d69de3f09e8e5c7a60e9872418ec5934c59112),(134217750,2253390889,6,0x13264c82a294b9cf2308f762c9b820608a9122130738351124c3920c),(134217750,2517632041,7,0x1123428d793ae1ed8b9e644cb121c31306),(134217750,34082529,17,0x42a952254b75db973e706323458accb15db976855d9f6459d1e3471408a06120c295191662558142049083),(134217750,2148011745,3,0x16e8d998e0e4818e0418206a95a98e0e4818e041820ecd194449091),(134217750,100667105,3,0x14d1124245193),(134217750,2181041889,3,0x14d0914449193),(134217750,101189345,12,0x54a906a658a184b22248c5836244a909f3dd8b3f75b4611f20c2c10b072c1a71214),(134217750,2181564129,3,0x5b89469342c56b4c5021d183cdcbb42cd0ab43840a506121c083041214188489a444918b),(134217750,2248148705,3,0x5b462d193),(134217750,34082657,3,0x1428d26858a9488c2a54595430e33a184b962b69e1e7068e18195dbd27668f976859a152841091461d112),(134217750,2148011873,26,0x1668c1b346254c96430ba3c586342854eb8380d9122062158b3535c11c2d0a946459d1e3a71d1864409210645d99),(134217750,100667233,3,0x14d1124245193),(134217750,2181042017,3,0x14d0914449193),(134217750,101189473,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2181564257,3,0x16e8446152a658a184b157070c0c21469342c56bb72ed0b342ad0e104830a230e8489a444918b),(134217750,2248148833,3,0x5b462d193),(134217750,34090593,3,0x50a349a162a52230916a95ba8b2a8612afcb9f2c79c1a5870418195dbd27668f976859a152841091461d112),(134217750,67645025,3,0x1428d26858a9488c2451b2eb6861a8b2a8612cfcb9f3a55c195870418195dbd17664f976859a152841112461d091),(134217750,2148019809,3,0x5ba3666383920638106081aa56a6383920638106083b34651874449091),(134217750,100675169,3,0x14d1124245193),(134217750,2181049953,3,0x14d0914449193),(134217750,2214604385,3,0x14d1124245193),(134217750,34147937,3,0x16ed529eb6adca9b84a8c7e746be1cfcb967e3cf1fbf7e7b7c675f0957c5871e2f5ebe58cf84b158e5c7bb3e691874449091),(134217750,2148077153,3,0x5bb346cd66d94eb612e5ab352ed0b147478e95306ad52b555ae33ab84b95aad8bb42a51c9d3c58c3b34651124245187),(134217750,100732513,3,0x14d1124245193),(134217750,2181107297,3,0x14d0914449193),(134217750,36179553,3,0x14ad5bb54b1590c2d0a167e5cf1f3042fd7bf74e7e17c38f161edefcf7c38f168e3cbbb3e691874449091),(134217750,69733985,29,0x43836d3bf1efcb9f7264887a36ecd6df25b0967e78c3f1efcb9f214184c502120c6870a107261d9f3288921228c383),(134217750,2150108769,3,0x5ba3666383920638106081aa56a6383920638106083b34651874449091),(134217750,101191265,12,0x152a41a99628612c889036244a909f3fba07c28c1873f75b4611f20c2c10b072c1a71214),(134217750,302517857,3,0x50a349a162a51844914ad4f583670f5838f16706840c315e937767cd176859a1528411124245187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(134217750,2181566049,3,0x50a349a162a52230915316d0c255c1a5870418195db976859a152841091461d112),(134217750,2416447073,3,0x50a349a162a52230916dc1a7064418195db976859a1528411874449091),(134217750,102764129,3,0x14d0914449193),(134217750,2183138913,3,0x14d0914449193),(134217750,2216693345,3,0x14d1124245193),(134217750,369102433,3,0x14d1124245193),(134217750,2248150625,3,0x14d1124245193),(134217750,2449477217,3,0x14d0914449193),(134217750,101197409,7,0x4383093df74b1f0b52a74bcc51128146040c08bd7ea372a90a32205cb4e3c3178e1eecf92222d183),(134217750,2181572193,3,0x16e851a4d0b1528c224870206383862bb72ed0b342a50821228c39a444918b),(134217750,2215126625,3,0x16e851a4d0b1528c224870206383862bb72ed0b342a50822248c399424518b),(134217750,2248156769,3,0x5b462d193),(134217750,101254753,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2181629537,3,0x5b9f3d71c6898662810e8c3e2c51f1c3cb060e1b56be55cf84b14c6b9f0958e5c7a1228c3a2246918b),(134217750,2248214113,3,0x5b462d193),(134217750,103286369,3,0x16e7cf5cb5f9d3cb060e1b5ab9d6c259f9e7e5c7a122889230e7d18b),(134217750,2183661153,3,0x16e7cf5cb5d38dc2f8e1d3cb060e1b4296f5cf84b14c6b9f0908e5c79a4449187424518b),(134217750,2217215585,7,0x4383093a258f8572c7c2c8b302840bccbb6642c1060e242934e8c5e3978d1e488bb322d183),(134217750,369624673,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2248672865,3,0x4f9ed9c6e1583070dae76f08f4449091461d18b),(134217750,2449999457,3,0x16e251a4d0b15aedcbb42cd0a9029418487020c1048506230e8489a444918b),(134217750,2250245729,3,0x5b462d193),(134217750,2516584033,3,0x5b462d193),(134217750,34343649,28,0x1128c2b5b608e13d315085439d1e34d0b0a420e81822d08342a52541b57505613d3d78f767dd1e344560d440e41814b042c1c90a0c),(134217750,2148272865,10,0x41b762654a16430ba3c59895485062a1c41d185420d58b552660f1185a1638906146254f2a1c21c986241d9a3245103),(134217750,100928225,3,0x51a34edd4f554309c6e59f9d3e5da142a4110a4245193),(134217750,2181303009,3,0x16e8d16112554a1643096747873810e0e0c30d0a102a6910a4245193),(134217750,2214857441,3,0x51a34e8c46142a8617021c9d7070c0c68508172a885194245193),(134217750,2248409825,3,0x5b464d18b),(134217750,34343777,3,0x16ed4aaed7654ec2906147e74abe2cfcbbf1e38f1f9f7efd53af85f162e78757bf7ebceb2b85a142c78e958e5c7bb3e69187424510a),(134217750,67898209,7,0x10a0db4f76f347c235f9d6e54bccb4a1f08c5e35f9d7e79f975e3879fa97eef1ae184e17767dc9d28c4ab930c48192229183),(134217750,2148272993,3,0x5bb346cd18951b4eb2184b9674786342854eb83840c1ab52ad4498b6acea9b84ac72e3c6bc3852a54c55430902a90a2c3831c9d3c38c3b34651874429091),(134217750,100928353,3,0x5ba74675539d8473f3c8853f1e8c3bf3a54b9f4245193),(134217750,2181303137,7,0x10e0c24f52c5adb01f09e6858e5030518901eecd0a6255997224d183),(134217750,2214857569,3,0x51a34e8b09d5430b93a61a14211c797461ca994245193),(134217750,101450593,3,0x5b972aab598d0e241850abf3afcbaf1a387a30e7d091462d10a),(134217750,2181825377,7,0x10e1414f32f347c236a54a9c203e10000000000c00080c6f0f3c3a6160d38588546e598902a90a0c2e4550e546958f142d183),(134217750,2215379809,3,0x4a976e255a35da16207664ea9b85e9d1ad0e15296ce7e158346472e65091461c78e442918b),(134217750,2248409953,3,0x5b464d18b),(134217750,34351713,3,0x12ad4ab56ef388c2fc79f3cb060e30227dfbfb4ebe17c58b9e1cbefd77c58f472e387bb3e6910a4245187),(134217750,67906145,24,0x106dc287124281032830205038a3ee4c91b7668ce5d7aa761485060e7e3df9e7a71f972a74fdfbf1c7977275d9f328c3a21484883),(134217750,2148280929,3,0x5bb346cd18943a86170706342854eb81040c1ab52a8d4f70230a41851c1c2ae4eb82020c3b3465187424510a),(134217750,100936289,3,0x53b746e5c4830a3f3d74e3f3afc7a30e54f974245193),(134217750,2181311073,3,0x5ba34e8c46144e8617021c1c3031a14208c3972a6910a4245193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(134217750,2214865505,3,0x51a34e8b09d5430b93a61a142088517461ca994245193),(134217750,34359905,24,0x42836e1c4a0c081490a040c0e7c8ba342adcab555acd5a3520c2855f9d7e5df8f3c20fdfbf1cb8f7479d9f348c3a12288503),(134217750,67914337,29,0x10a0db869df977e3c39f726488ab7468c4b55430bf2ef468c6850a907e3cfc850228302090a0c7261d9f328c3a12288503),(134217750,2148289121,3,0x16ecd199528590c25921418e0e3a3ce0410306ad4ab5530788c2906147070f382020c3b3465187424510a),(134217750,100944481,3,0x53b7468ceaa185a142055f9d461cf974245193),(134217750,2181319265,3,0x5ba34e8c46144e8617021c1c3031a14208c3972a8851a4245193),(134217750,2214873697,3,0x1468d3a2c27550c2e4e986850817461ca994245193),(134217750,101452385,12,0x54a905854595430e33a184b964429187300d8912056543834143e1b682b08f22b0687906110314b042c1c71214),(134217750,302778977,24,0x10615b87128302052428103039f7468511b72ad4a89b1c4617c59f8f28b060e3c20fdfbf1cb8f7479d9f348c3a21484883),(134217750,2181827169,12,0x152a30835316d0c3de2861345918744281986244815950e0d0d9587ba07c36d07e11ee8f1a22b0687440e41814b042c1c71214),(134217750,2416708193,7,0x42836ec4cb343a8613ac4aa4283150e20a843a306ac5aa983c4614830a312a7950e10c483930ecd192229183),(134217750,103025249,3,0x16e9ce5d71f9d58712141839f9e7e3d1872e8851f4245193),(134217750,2183400033,3,0x14e8b79d7430b428588471e5d1874245193),(134217750,2216954465,3,0x1469d16f3ae8616850b108e3cba30e885194245193),(134217750,105122401,3,0x5ba7468ceaa185a1420fc7a30efce952e8851f4245193),(134217750,2185497185,3,0x14e8b79d7430b428548471e5d1874245193),(134217750,2219051617,3,0x1468d3a33ae86168508471e8c3972a885194245193),(134217750,369363553,3,0x16e9d19beceae1485065d1afcebf1e8c3954428b9f4245193),(134217750,2248411745,3,0x51a74676d0c2d0a108e3d1872e5510a4245193),(134217750,2449738337,3,0x5ba34e8c46144e8617020c0c68508471e8c3972a6910a4245193),(134217750,2483292769,3,0x1468d3a2c27550c2e4e9868508471e88517461ca994245193),(134217750,2248417889,3,0x5b464d18b),(134217750,2248426081,3,0x5b464d18b),(134217750,2516845153,3,0x5b464d18b),(24585,37366,19,0x4b977dfddbd43181fc24199234dcb332265b952e7d71e5a74509a126ac0a9384aad3a265630158453b346599720cc933226d18b),(24585,102646,25,0x136f48975e9817c25d193162170a3cf4fbd38f4a9d950efbfc5f030b3225cfdf665dd9f36b8f135a7452916a4409),(24585,2134262,29,0x1264d16245193404150a1622f489762aa48c26bca4bc2e4d98464d010162170a3cf4fbd3865689),(24585,33591542,24,0x40a72656341384509462c9b024c08909736750f2947091b851e1c3c8c99d40405a814a0488),(24585,268472566,11,0x53a7029cdd512f0b52a74baa14a448860409119136753634db491c2e8d122ae4c91be5df9f3c7501010ac52b126d193),(24585,39286,27,0x43a74d11c0c268e0617225c9d32c08122376ecda77b66d2c2e8d1e6e589392224a99bd7af51d5b470917a64e372a58d5f3c76ede6e59d9a32dcabf3cfce9f2e1e859b2b449dab8c0ae12ac0a18aeecfd22c6abbb3f44abb346483324cc8a30eccb93),(24585,561526,9,0x176edd9d0df247c2dcb87562c53e3c7ce15872efbfbd7787dcc2e0c1c34dcb372a5cfae3c2a855bbc63061385289520e48b9306c3a9166569d),(24585,104566,9,0x176edd9ce12061a0903098502053e3c7ce159171e38501878700c268a1c5c78553ab77bc40c27cbd12a4dc91726cc29106569d),(24585,563318,10,0x17af5e9b03470ac2d0a1050204bd3a7ce168122e3cbbc62e616044cb42a50e2d3a26e495a25c193ac0a38386082a106971e),(24585,2136182,24,0x1029c9bba624e138b4e89a26518726c093028c08909b3a831a0cc91372648dc28f0e1e3a8082814a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(24585,33593462,24,0x409d36a54f29630be3458adc28f0e1d3ca04a814229d5915b2c56c25971e14b449da2549b022c0a302480410),(24585,268474486,20,0x409b3a1d0695de9f665cab62c49a577c7cb332ed4a9127469b52e575511c2d4a91464c39eb179e9f5c78caa34a0c0a3b42ed89d75f1f3c68a915a75499506140a1222448b36a9f19638499a6048cb022b8f2d3a284b03080410),(24585,2147522678,8,0x14285087618d488f85a972aa851a9bad28e16a54ea91264394664c9119b3aa50a9418491c2cc9927c68b117a64adc28f0e1e3aa05281261010),(24585,626806,25,0x136f48975e7817c25d187162170a3cf4fbd38f4a9d950ee3c70a030f0e0184d14397e87c0c27dc9b30b8f075a7452916a4409),(24585,2658422,17,0x406336858511230aa1468a3d38e4c1d5224c889122e3c6050e2d3ab8f2b16284b03080410),(24585,34115702,30,0x12a54db141e1439e52c617870c230e750105224588bb225d4aa95309440405885a24ebe3ef8e3e2c6970a),(24585,268996726,31,0x13604e94f8d1e86feb7c7c26eedeef87f0bb36e0c1a6e58cb72a5c3ab16b8f0a213a53e34a459e502840993268b122f4aa0202c42d12f4c9d),(24585,2148044918,24,0x409736754a153c611c2f8d1622f4c95b851e1c3c745a814a048891264cdb4acdae3c7551a322c555bba62ae13944c955a744b024c08b02880410),(24585,104806,29,0x43a74d8b688f85e9f2a44dd162469de6e5af9e6e7cdb52254b87af5ef526448d3d38f8f163f5ef587061f1a3cf4e167a7cad9664599b2e8c393bd5eba30e4edff55384d7f8d385991277cd975c28f3d3ef4e3d2a65689),(24585,2136422,24,0x1028506289a2617225c9d726ccb3264495ebd3a9dec9f5b0b72e7c9ba36e890a2c6aeddf18530be2cf8d1f3370e9ebd766d471386976f93849ba36e890a127dc197874d342cf0f1c28129dab4b851ead962b612cccb9ba8e0e522c69187a2649b0228023028c0910),(24585,33593702,17,0x40630e8526858a50491130a270985d0a7478d184911f0b52ed4eb42c509072b4285ab4b851ebf5da953b6cf9a666cc146649187665c984b56970a3d538c96c2f8f16b070d3030c092008c0a10),(24585,268474726,27,0x10e9d380c511c4c29223e16858a15a4d1f0b912e4e9908c08122376ecda779e6d2c2e8d1e6e589392224a99bd7a75375b470b93245d1214dca96357cf1dbb79b967669f9e32dcabf3a7cb87a166cad1276ae2c2b84ab02862bbb3f48b1aaeecfd12aecd19401083324cc8a30eccb93),(24585,627046,31,0x1367437f5be3e13776edeb0e0c1a6e58c9c6e54b87562c54abaf8e2932acd8b5c29f1a3c264d99cac53f3c6d8917a545ad12f4c9d),(24585,2658662,29,0x126cd962c0811313abfeeb785f1c7c68b5f2efcf9e5628da30e2ef4bb5e525e1315525e135628b92241c987668da30e2d70a3cf4fbd3865689),(24585,34115942,30,0x12ad5a64e1f1c2cc08182537fa5bc2fcf9d5624da30e2eecbaf4cebe12e8c38b5a24ebe3ef8e3e2c6970a),(24585,268996966,9,0x176ec3dc91f0b72e1e759b2e18103045f1a3cac52b362cf95872efbfbd52a200843b7d4c3618182050d372cdca973eb8f0aa12b1acac22ac1a20e4c39226c3a9166569d),(24585,2148045158,7,0x12e6c9977a85ce3193094401083922e4c1a7a7171e3664e8a9d2a5dda17689520e48b93065f1c3668f40b97181828f1c289c2e0d383262ee32398581832c08b42a50e10b976f342c54a3ca08922617264898bb7a870e23848b83068cb42cd0a9438808045c7852d3a2518b),(24585,2723942,17,0x319b225a25918550a16e4dbd3821c983b2ad5ce1c4709c34b8f2d3ae4db9302948b5220499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(24585,34181222,26,0x13aec897529914c25100416216893af8fbe38f8b1e93021dce1c2709cbf43e4e13ee8d985a743845c784aa16a840a),(24585,269062246,31,0x4d813a53e347a1bfadf1f09bbb7bb7c4c3dbea6128ecd9a6e58cb72a5c3ab16b8f0a093a53e34a459e50284099326cce5429f9e36c48bd2a2c42d12f4c9d),(24585,39410,2,0x13a9527c58d1e4449193404110a),(24585,561650,2,0x12e5509739d1e3660d202088909462d10a),(24585,626930,2,0x12918b402110a),(24585,563570,2,0x4ea142ecda0e48893370ebc3860a230e8891e404110a),(24585,628850,2,0x12274a9175f1f7c70c1a3cb4e89402110a),(24585,629090,2,0x13ad5a70edf1f3935c897274c9b3152a914c251f1c7c58d230e80222247910a),(24585,38326,25,0x4dbd2e1d5afff93612c51991277cb9baffd2be12e8c98b5c18f3d3ef4e3d2a761d5bb42ae3033858186e58a106648fb3365e862a81859972544815a0e4c3324c483336449ad3aa4589),(24585,103606,17,0x10e6b1a7aa25e12ee4d99935ef4d023857063c59a977a7de9c10f4c953b6ecd088184c29107d59b5a75499122e5df7f597067c58f1f66499975a744a316ccd93),(24585,2135222,24,0x1029c9c68270d1322518b26c093028c08909b265b936668b1234dc9b7244ca3262cea020a0488),(24585,4232374,25,0x1026d46851e9c7a54ea912221cdaedcbbd3ef4e3d2a754891726edd9d8b8361706033e3c7ce512ac48ad3a2518b2680410),(24585,33592502,16,0x12645360491936044c0b8756addb58b44e134ccdb42c718182ec0914a256ab32ec0a312ac0911274e9b02445193566c5ad3a25008),(24585,67146934,27,0x439b268b1a1cb08e17a70c3528548a020228c8726100820f4ab92264eab122e856acb831ea45883324ccbb3228c593),(24585,268473526,9,0x5dbb66cc0502181030461ef5ab8599766449ab166cf95810eaddab8b2a616060a372ccc91f666cbd12ac489320a45a9106569d),(24585,562486,22,0x13aec38f6ffa4bc266f9b2e2e5ff33784da3161d6893af8fbe38f8d1e8736bde7a70adeedf2f0bb3669e997a71e953f4329e0c241b146c48b9dbafeeb72a5cfab36a4cad3a245ae3c98386),(24585,105526,26,0x13af5e9afdf183c34df712c2e8c120eeccbb266e1cef8d8599b269c39712f4e9f390e932244d3072c1a357bb4edfeba585e957460c92be6ce977c7df1c464c3ae0cf8b1e),(24585,2137142,24,0x1029c9c6827089a26518726c093028c08909b46859666c9230e4d8d0f14470bc3851992461c991a1e52a6128e48b83864ea020a0488),(24585,4234294,19,0x47bf5ef3d3854ebfaafaa3612acc8bb326e4d4685101010b44bd32f4e3d2a74fae3c1a85ab56ecbf3a7eaf996385c1c3b44a9960517064020f18a46883324ccdb3225d187),(24585,268475446,26,0x13af56acd1fbea258599336f4e956040a12873b4361666d992269c3973f0e850bf93ed613eccd98665c8d220c89134c1cb068d5e9d2a7598142240ddba7029488c2a448874618102265d1b245df1f464c3ae0cf8b1e),(24585,627766,7,0x1264cd977bf808c279e9f7a71c983674c88bb76ebfdeb7f09b6e5df1e3e70adab16df1f387ae38d0184e5d7c7df1c3c6b1ac0c2e489bc68030b922e4d985220cad3a2518b),(24585,2659382,17,0x1018cda0a2246128f4e393075489322245c79597067c58f1c60518125a744b03080410),(24585,4756534,25,0x409b51a147a71e953aa44889b0e75fbbbbee617060e572a7d3970d76ebe3e728b122557063c1d48b1326bb72ef4fbd38f4aa30e2d6893a80410),(24585,34116662,28,0x13a35b766df1f7c6918b0ef8b1e8736bb7a194ebe120d89362858bbd2af4f9d817dff73bf84b9f566c82d3aa4409175ab4065438491c245c18342181028493974c5918b0eb8f06)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(24585,67671094,24,0x102b565c783522cc0a3022c09109b265b936663c69d41b146c48f162f7a8b122f4abd327e8317a548bc28e0c9c5c783230e2cea020a0488),(24585,268997686,31,0x4d810e756b55981430fcd97b156895605181132c0c127c69f163d5ab3028493164e5d71e0c1ecd96044c2932acda30e2c843b3418ef5a385b972a4501036a0c29321d48b10264c9a2c48bd2a808230e2c43d32b449d),(24585,2148045878,17,0x409ac686a89184a3930664d48f7a850dd12f0ba366091a5c783230ed4b966a51e9c16f4c953b62cd6da384da9167169d5061499122245c79597067c58f1c604969d60504a010c0c10),(24585,2724902,17,0xc66c89689646116e4dbd3821c983b021ceb16df1f3975f1f7c70d1e4c18384726d48b72614885a74499),(24585,4822054,25,0x1360439d76ebe3e728daa46995d7c7df1c3449c9b72608953c98307522c2291026f4468524c76e5d18716804045c18f3d3ef4e3d2ab449d),(24585,269063206,6,0x408736f5ea57ebf1a1184ab628e8c3b326db172468b59af564508c3230a617668c142cfcb9b6245e957a64f9d52245d6697b7914c27ca944e5d3160e22b5eacca1f73a585d9b168041a247cba42898b260e1171e),(24585,40370,2,0x13a9527c68b1e44491934041106),(24585,562610,2,0x4ea142edda135c892254cdc3af0e1828791124041106),(24585,627890,2,0x4e935ab346ef8f9cb38d04e13144cb52254b94baf8fbe38f8d165a744a2248c5a01079106),(24585,564530,2,0x4e8d423b62e511122c79010461d106),(24585,629810,8,0x10a1de84caf3ee2585c187a74e1a247d3975c793160e19002),(24585,630050,2,0x1191874011106),(24585,1073779126,23,0x43a74d8a268186dbe88184f896a74ad2681869440c2d4a9d5224cb020488cdbefcf9d5629589362e5cbb342ee303f84fd12a4199232cc8ad3a284a316ccd93),(24585,1073844406,27,0x4e875b2996c259997664999126ac58a952e1d95061499664569d26244489b4ebff02385c992a46f97a6c5c997a548bf2e7cea3262158916b8506),(24585,1075876022,8,0x50a0c61d28918550a16a4499664c892973675162469b922e4d990c7519316a05281261010),(24585,1077973174,18,0x1021b29b324761a921b0865428ea912685cb96a0509462d99b2622448b8f0e3028c08ad3a284a010c0c10),(24585,1107333302,24,0x40a72656341384509462c9b024c0890973a6d0a342e147a70a9263e528e17a70a91464ce8640405a814a0488),(24585,1140887734,24,0x1029ca93950561122918b26c08b024425ce9b458d4c2385e9c2a468bd2ae48993a8c98640405a812a0508),(24585,1342214326,24,0x409736751634ffe51c2f4f9b6a5ca91a6e48b9366431d464c5a814a0488a726555c6857095605169d142518b26c09302280410),(24585,1073781046,23,0x43a11aeff94184eb72adcf96b53c0d6134b8506666c83324cc8939d4a9d2a7598142240d9a65024561214e86c90184a3a30c0811746cd12bb4ffd66c246f9b3adcab73e58523269c307),(24585,1074303286,28,0x136edd87bbe4e16e5c3bfb33a77c6c2dcb065629187305d59b167cac379425d048a030f0e0184d125c185393647881cc240a4a70a030d048a0309228e48ae0c29c1a726dc10301d48b32264d7b2dedfeb8185c103459e14317cd977a7d1877a545ad12f4c9d),(24585,1073846326,18,0x10e72450186453a6892061bae220613975c480c271b9f6e58a99225dd1b5a744ba306a048dc2ca6812c258ea812a8d08155d9539154096110e8c1b5c28d154e5d3160c1e3d9b2b449dab5de9f3b44a99664570a666c3230eccb93),(24585,1074305078,17,0x409ac686b4a384a3930668545913b0f8887853070c59e9c5028c3528d4bbd3254ed8b15388e1386940a506169d52644889122e3c38c0a2d3a284a010c0c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(24585,1075877942,20,0x40a1418d289b869511c2f4e1d5224cb3264494db8f0e1d50294093022448b34e89332c08ae0cb4eb024284a010c0c10),(24585,1077975094,20,0x40a1419439923b0d4d2586a491c34a44615224c9b4e5c3075428d3326488cdb8f0e1d50294093022448b34f2c4ac348d512a4d81232c08ad3a284a010c0c10),(24585,1107335222,20,0x102850630e944dc289c3e1d92470a62c1940a121da9d6a5cab3264494db8f0e1d502540a3022448a7771709c27289526c08ae0cb4eb024245303080410),(24585,1140889654,20,0x40a1419439921f0876c19b172ccc9922336e3c387540a5024c089122cd3cb12b093604970632c08ad3a284b03080410),(24585,1342216246,24,0x1029ce8da64b612c2a44aad94e3612f48b1a12b8506461c9b024c08b0284274d8742cb3364a86aa2385a9528cc911a15de95665de9f24e0d3936e4899274ebd77a7ca91464d3974c5839d0c8082814a0488),(24585,3221264438,20,0x40a1421b19b61c491c2d0b1c12d4eb52e566eb4a385a953aa44990ecc9922336e3c387540a5024c0891229d9bb563230eb83176858e512a6569d26c093022284a010c0c10),(24585,1074368566,31,0x1365487d8030f6f8184d18526559b170df1c0c376ebc71403094a0a030b83460e372c65b952e1d58b5c1854abbc40e613869499506148b50284099326cd9f20630bd3861d9a36c48bd2a2c42d12f4c9d),(24585,1076400182,17,0x1018cda1e288e128f4e3930754893222448ada64b612cb832b16284b0308043028c0910),(24585,1078497334,9,0x10254e916559b6045499308c386170f298ac348d55c66570956051811241d58b5c185109d0eeddae54fa9329cb870ca45a8142169d),(24585,1107857462,24,0x40ab224d6cb15b0965c1959b546858a5a24ed12ac0a3024c0890973a6d4a1e528e12256e14a0c48bd2af0a1c3a8c38640405a814a0488),(24585,1141411894,24,0x40ad22556ca71b097461c5895c283522cc0a3022c0910973a6d0f2a4b092b8528317a548bc28e0c9c3a8c386168082812a0508),(24585,1342738486,24,0x13a056d325b09660518126044828102a1c8816559b52658115a748099b4282890d85b1628498d04911b0b0923874a91c268b3d3ed4b926a50ab93244ea020a0488172a5a8122118b0eb8506),(24585,3221786678,25,0x1364499103cef1c2c0890b85151a30acd8b155286aa23848dc305101010f4abd38765438156addc5c5f0b42c71818285e895b5de4d6134c093936c0c11201d70614b4ea916a4409),(24585,1073846566,18,0x439cc92287c377f48ac275b9f6e55b142e5a9d363778d51c276c1c331a0484c2d4a046e59a9d2a44bba36e8c1a155d9549018570a34553044e5d3160c1e3d9b2b449dab5de9f3b44a995c29991666c3230eccb93),(24585,1075878182,16,0x11a344a6c08b02450b23261e1dab55b2c56c2599976050dd132c0898caa1b0d22c6acb336c0c5132ccbb028c08b22c489d3a6c08924e5d316464c3ae1419004),(24585,1077975334,6,0x1021dab5571546c25599736c0a30226291aab8aa3612accbb028c0892274e9b022491934e5c390a10e833224c9202090a260e1170a),(24585,1107335462,16,0x46894d8116048a23261e1daab6999b2f44ab028c0898caa1b0d22c6aa516044ab32ec0a322c489d3a6c08924e5d316464c3ae1419004),(24585,1140889894,16,0x44a951e54e2b858117064c3d3a70ac3a4c89134c1cb2e141a9c6ca41b0a30e1a91626c09302251004),(24585,1342216486,7,0x14e9d381392287c2e8d0a4c1821b60409119d1a932a7414491c2d4a9474608ba36689202012edba74ffd51c2c08122266f9b3adcfb72a585270c5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(24585,1074368806,31,0x1361ce7f29f240c2ecc9a3698b272e982068919f1c0c2dcb962903e3e1bb760704c3c40e6181f2b0b834e4d982864e372cdca9708b830a0f65f44ec2c5fcefa384b950c8c391526559b5628589b326cb87668d8b30c48bd32f4abd38b449d),(24585,1076400422,17,0x40633684eb12dc9b542cd0a4818a3d38e4c1d873a8504912b0ddedf4709fe1c4709c3449c9b28e4c0a4c183ad3aa4589321225aa9938d613948b1a60618125c283302880210),(24585,1078497574,18,0x32813a1d0992130cb491270cc923866487c2d4b9532b4e89746ca1174603aa162a1d0a15248e1eea4b099746cc1148505ae1498386086a259b2b449dab51e9c3b44a99604570a606032008c0a10),(24585,1107857702,17,0x406342830923858444c298316711370b888985c491c298b0612f4e9c304a3564911f0926a5c3b42c903142a1225ae326b09a60618125c283302880210),(24585,1141412134,18,0x3281392283c33245610f363d0a0922261726559b3045b142e75589461c58a4c182168966cad1276a583944a995c29818604432008c0a10),(24585,1342738726,18,0x409d0d94c91584b4ba16685de1f4709fbefcfb52e54a1922e8c2d3a25d1b341e3b2a0c2426130d8a162eac4a30ea8d0b150ea5065418491c3dd49613245d1b3460aae142d2144c1d3160c12259b2b449da955b172d44a9960618115c2832008c0a10),(24585,3221786918,18,0x102743653245612d4284bb3778711c2737487c2d4bb42c54cad3a25d1b2251d18341e6b28f43a484c261b142e58eab128c3aa342c543a94197752585d1b3460aae142d30748513160c12259b2b449da955b172d44a99604570a606032008c0a10),(24585,1076465702,17,0xc66c89689646154285b936f4e087260eca810ec3889584e5cbbdbe8e13e538711c270d0708b832d3ae4db9302948b5220499),(24585,1078562854,9,0x409d0f298ac348d32992270dd99f4b09f99c4b09c32e8dba3068907562c5439176ed42a714993090a0b5c293070c12743bb7777dcc27ce2932a0c272e1c32008a45a8142169d),(24585,1107922982,11,0x4d8d224388da302612cf0a1c5468c0a4020248ab8d33e12f8d32612944ab1a511b0d2b23869448c3e528e13049e9f6a5cb3d38d4a1522802085c2831d9d0244abfdcebe14c58bad3b6cfab3668c040cac5291025187),(24585,1141477414,25,0x13644893e76c61566c58a3153ce14c370c14401043d2af4fbd38765408777b7cac27f870ac2731acac2e489bc682b0b922e4d980eb83045a7452916a4409),(24585,1342804006,6,0x1021cdb3658fe89185e9f6a50a91376ecb08978489ffdb630d5918530946245e957e5cf9bb35225e1235ebd27448b15be5dd9f3668c57a675f0977a55e9f3275489172e54bbb778ddfc2553973e6cd2830a4cad3a2518b0e2244390e2ef6fb184fab3668c2932b4e8b12804260e1170a),(24585,1073781170,2,0x4e4429106),(24585,1074303410,2,0x4e441910a),(24585,1074368690,2,0x4e441910a),(24585,1074305330,2,0x4e4429106),(24585,1074370610,2,0x4e4429106),(24585,1074370850,2,0x4e4429106),(24585,1073781172,1,0x1368d17a54c9d42451934041089),(24585,1074303412,16,0x1061c1b2b4eab36c0c29324558a1625001),(24585,1074368692,1,0x12518b4021089),(24585,1074305332,1,0x136850b8f0e1828750914041089),(24585,1074370612,1,0x489b263ff8af85e9f2ef4aa12264ea30eb830a4021089),(24585,1074370852,1,0x4d8d66cb876f4f9ccaa1b0d22ce891a3662a5322984a3d38f4a99424570a0c8c3a00875089),(24585,1610650006,27,0x10e84b938c05617668c8aab2c0ae12ab4289665c83324cc8939b3abd3af4e87288185c9930c08126a50b112b7cbd3a365818204a95a6060824881858102445d9a7664f860a8c9ab14ac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(24585,1610715286,27,0x43913675981123091a34e9f5025849172bcc08e1234ea811c245d123463fa60c2ecfbb346430510ac52b122e4cb938c0ce1506151a3228455c65570955a144b324cc8b32e8c593),(24585,1612746902,17,0x1021b19d2a26e1a5117085522432a14645cb96a0509462d99b2622448b10d48b624ccbc38c0a3024284a010c0c10),(24585,1644204182,24,0x1029c9958d04e1142518b26c093022425cd9d428d0a6d4b942a498d0a512f0d292385d1a36d4b926a50a91464c30540405a814a0488),(24585,1879085206,24,0x409736753a74d12c5c2d4a9724468b1a6c248e174689352e548d0ea94b0927069c91326c305464c5a814a0488a726555a25570955a15814142518b26c09302280410),(24585,1611174166,17,0x4d8f0d8c7a1ca206130d4a172aa4cab142c34e449030d0a0914061491030cc88184b4a38185a972a68a393649c98322a54b449030b9326cd272e98b2e141918b0e261ce8d1d1140c2d4a972c291140c342824301852440c352206135496061726cc9630d4b926a50aae14185cb632e86a88184a39306cca72e94a8a462d3860eb4485ad6b281ac26970a0d6b2816c2b830aa468b3c38c0c3028c0910),(24585,1610717206,9,0x11e1c78bfe23616e7d992666e8996645b962a5c986a74d8f32a384ab93244dcea34e9b27468939306ccb1a692206124e4db930648ff30185b9f2dfca0616e7db962aa040a4e18ba3261d685),(24585,1612748822,24,0x10274d8742d54d0b84d3336ccb91b34b22e132ccdb322ccb92269c3850ca052812229c98f2b2c49c26970a0cb4289a26518726c08b02480410),(24585,1879087126,24,0x1029c5d3157095935646250b85c1a145e89532b4485461c9b024c08b028426ce874286ca0d85b1628ccb92a1aa82e16a54a332ecc911269c3860a8082814a0488),(24585,1611239446,7,0x13675544703091aac6a3c38e4c1922d1c500c34280613070a7f30185b9f2c5e51c0c3fca0616e7db962e55408152a54bca06b0c0da58607d2c27c91b34a4ca8309cba62c2170a0c264cb932f1819c30368e181f4709f226d51a32a0c272e94a8a10b44a70c1518b),(24585,1613271062,17,0x1018cd4450f0d288b845cb9743a491c248daa349c328302918b0e154893222448875a6956c25981460496855c183ab16284b03080410),(24585,1644728342,24,0x1025cd9d4a85ab9418916854e1b6c5ca1665429491c245b176c50b12f2aa70b83868305461c5a812a0508ab224c6c56170965c1918716296890b44ab022c09302880410),(24585,1879609366,24,0x4093224cdc59170a30e16895566d51a1628cd5d31570955a144b028c093022425cd9d4282890d85b1628498d04911b0b0923874a91c268b352e49a942b6a948bc249c1a726cc910c8c385168082814a0488),(24585,3758657558,17,0x1026c39cc69445c2668506552436135ba48e1dea4709ade94b0b83464b1824d4a352e5432a142e731a12f56d1c2a8d1b28a0c194e5d295462c5270c1c2cbe5b4709b526548b50284889162458ef26b0b9366851912f0e3030c0a2010c0910),(24585,1613336582,4,0x4d9d1f1949c344cb19512b0cad23865444c3e4a8e1292b88e13848d3936e4c19228c587150e3b795dbebe134acd9f2e98b24282d70a4c1c309910e34791e68c615468c54385cb24282c52d12943a40c15008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(24585,1879674886,4,0x1363ceab558d64911309299113096726dc983244be928984ad55111f09150a270d9ad42709b34c284e1318a8561e315309ac685309833aa88e1225eacc88f848e53158691a6c48b96ad2a43e1258ca4e1a265a912ed0b15288c58a0f0e2c790e31615c3a308e122acd9a5264c174c58aa4282d70a4c1c309910e34791271658c3a308e122acdaa3464c172c94aa4282c52d12943a40c15008),(24585,1610652050,2,0x4e4429106),(24585,1611174290,2,0x4e441910a),(24585,1611239570,2,0x4e441910a),(24585,1611241490,2,0x4e4429106),(2105353,537002934,31,0x4d973eb436e4cbc62cb832e3c38553a762ab02842c98766892b14ecc9ba952b4e9d02456114f8d3030789260cb071c20dcb35285d19316321d5993ab4e54e8d1e24293066859a103851b9726bc72d18bc58f),(2105353,537019062,6,0x26ab429c3b595436134ac52010d8f2b1edcf8b3641b126e4cbd3a102d6550d84d28148c5b63ca06343820c136a5db126840a16),(2105353,570557110,14,0x1361d5af0234ba168001430243420042719a5c79a1c306db125c283086840b1497599926e5970614ccdb5285d79f26bc58f8156a438d229da000c05090d010809c66971e6e7cd986c4970a0c2db932c5e4566049a165c1853030d4b94587082d1eb040c),(2105353,604111542,24,0x102ac3a7666d49f18003014242c0420271ae3c1872b1459c1c18ecfab1e64d8bad539c86c2e0c9c0cdcb132ec093028426c39766accaf18001430242c2004271ae3c18b332439c1c28ecfb32e64d939d339a86c2e0c9c0cbc70b1ea052020a0608),(2105353,805438134,8,0x50a15e5cbaf39448ac2e8d1e4c1940c5e38f8f148c5b3364e74e50286461cd83363c59a9724526ce9c9a83624d8a160c7a5c3af4235acacab09a5c783142cbcfb32ecc91336bc58e1ea05281861010),(2105353,537004854,22,0x5586dc9b70e5e6ccaebcfaf0e387c7a730e0616c18923261d68f18d0e352ed0814),(2105353,537527094,7,0x4d9f2eb566a50bae3d18b2e0c2870cab32baf3ed0b34207178e5a30a272e3d18b),(2105353,537020982,20,0x11e1c74d0285a6c7a51a5028c34382168c6c49a102c1898fa75e3360c58923261da97),(2105353,537528886,14,0x136bd6fd70f09eb93381e139fcc1e13c5ae4ee0784e2e3c19a942ebcfaf0e3e055a93db9f6e1cb179162b2e0cd0b3024b8f1a14c0c14587082d1eb040c),(2105353,541198902,7,0x14ebcda755940b0ca896132b0e087460d30205090c5e3cf9b9f193861cdcfa71e5d193),(2105353,570559030,7,0x57a75674e5a307b63d187360cc0814245a7cda8b0e3528dcb270cb040c1cdcfa71e5d193),(2105353,604113462,20,0x57ae8c98781326d75e7d7871e3a84e6c1968f5839b1e24a0c0c68704342059a97),(2105353,805440054,7,0x57a75674e5a307b63d187360cc0814245a7cdad02b485c298182440f3528b040c6e593861cdcfa71e5d193),(2105353,2684488246,20,0x438f5e04c8f6971e9469b125c2830e6870434205968c1e4e9d79d3168c1ed8f3439187360c58923261da97),(2105353,537021222,20,0x57ae8c98780d08340859a97),(2105353,537070374,20,0x57ae8c987991ebd3a6f8e0616c19b1e246cfa3261d68f18d0e340859a97),(2105353,541199142,4,0x4d8752ad06648b9c8e903352e509d75e7d1934e5c38fa8b0e242831010),(2105353,570559270,20,0x57ae8c98780d08340859a97),(2105353,604113702,20,0x57ae8c98780d08340859a97),(2105353,805440294,20,0x57ae8c98780d08340859a97),(2105353,537543462,22,0x5580d083408521cfb569b123d28d2b14acd8f6e7c5b528dc397),(2105353,571081510,14,0x1361af16bc38f8152b565c783352ed0b3024c0c14587082d1eb020c),(2105353,604635942,14,0x1361af16bc38f8152b565c783352ed0b3030c0914587082d1eb020c),(2105353,805962534,22,0x1561cf9d39b1e0cbc72d18ac50f6e7c5b70e5e03420d0214),(2105353,537004978,2,0x1429b52e511934449010),(2105353,537527218,2,0x12e84ead18b0e4419a97288892020b460f442918b),(2105353,537529138,16,0x42850eaa72e1c3302849002),(2105353,537594658,2,0x1123ad1e311874419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(2105353,537004980,1,0x50a6d4b94ab528549d3968f19187363c70c360c58bd7a75e74e5a307c61cd8f1f36d83166a5ca12464d010),(2105353,537527220,11,0x1026d5a93e35e946970a5c7830e6e7cb4f9d3ab078000000000000063726559b6061d1a2428f260cdcb1f5838e17af5ab265c3831e3ec09342cc0c3438d4b94193a74caa99b162ed0a1c3cbcfab361958a5e3968c1e41181),(2105353,537529140,20,0x10e0569b5bc306c2b871e68706271e1981268588078f5e6575e7c73438b461640407a30e05a97),(2105353,537594660,1,0x13624caebcf8e6a5ca0f8f3ea2c3839a942eb478c461d004),(2105353,537920438,17,0x14e1d7a6922061604093b34ecc9f563c59b976edd097c940615e38518347d8991e8c5b336cc931204da97),(2105353,537922230,23,0x51a7228b990c941e1746851b32310086060910a165c99b56f18d9c264f5ef328f09e7071c193461b9f666d0086e58833244da91),(2105353,537936566,11,0x53a6d4b919b2205360498112062c2c38808283128d0818ac52b1e6d193),(2105353,537985718,11,0x53a7469b29f19b061cd8f167669d9f563cd99245e9d7a75f9491c2ecd3b327d58f36589352e45193),(2105353,538444470,24,0x102acc91326de8cb83165e7d71e1e39c1a14e0c9cbd7af56f321b0863438fdea469b9f2d70f4f9f3a7260cdcb0a7878f8b5839c1938b478c2ec093022426cba3425369078579f1c49c1a3365c99226e74ca31a236122e0c9c0cbc70b1ea052020a0608),(2105353,542114486,11,0x53a6d4b919b3930691029b024c089030b040e18ac52b1e6d193),(2105353,571474614,19,0x55972edd09131c1c30b462010419923429b9f1eccd9797025d050605081eccdb32ecc931204518b),(2105353,605029046,27,0x43aaccbb3224e6c0914d8126044c109d3bca86c27961c0cb070818ac52326ac78b),(2105353,806355638,27,0x43aaccbb3224e6c0914d8126044c10a35ec3b34a0c3b327da972280808562919318ac78b),(2105353,2685403830,27,0x10e6ce9c9a9b624d8b960c7a440a6c09302240c2c103862b14ac78baaccbb3228c593),(2105353,537922358,7,0x53a75e9d79b30e0619cf9406114d8f261c1862f1e7cd966040911a34e9d19f340ce11cc0c1936dcfa70cdcb1220d48a71e5d193),(2105353,538444598,7,0x4f9736b4f6e7cbc62cb8f2e0c3050eaf3a72a98f8e1a147968c2c9c32f1cbcfa72e3d18b),(2105353,537938486,7,0x136053a74644cc95845303065b96249c317a6c09352e448589469418404161c502840caebcfa72e3d193),(2105353,537987638,19,0x11ebd5991d36500d859922c1842d18bc73132ccd913e3e7c64c1ad56ca71b086356bfcaac26970a5c18f0e5a307b73eccdb324dcb33225d187),(2105353,538446390,14,0x136bc0913243850785c1a5c78c1c5c18510a14685490785c1a5028c1924808086a44baf3ebc38f81563c89fe0c1e16e58fb0246170a0d7bc9a3c279b9f6e593860e5ec3132c0c1120b0e2d1eb040c),(2105353,542116406,7,0x14e9c0a6cabd492385d993ee8c3a1468d886040911a33db9f8c3938620d48a71e5d193),(2105353,571476534,18,0x10e6c0a7229bb7469b9f36298186e58bb022427d79d39b063ca05283059b973eb072020206575e7d3971e1eab322ccb93),(2105353,605030966,7,0x136053a7464329158451960613866e58917a6c09352e4484ea74d94e6c78b1240408a72e1960e502840caebcfa72e3d193),(2105353,806357558,17,0x11e1c08f5e85ae72ab09a666d40a6264c16664830862409ad183e9c0af4ebcd9d39b1e0cb0728143178f3e6cb086040923261da97),(2105353,2685405750,7,0x51a7369d190e5948ac2e8d1b4e1851960609372c310084e3cb90a75e9c07761c6d2c2b061c7260cce9cb478c9439d0a7479d18342181036589352e45193),(2105353,538460726,7,0x12e6c096aa7e4f9585b97a459d1e3ee8c3a2468d90502060aaebcfc62c9c3272e3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(2105353,538509878,15,0x10e74e4d5db175e7cb1e0cbc72b142e64caf3a681cc2a0c0a4e18b2f3e7042f1c9cba3161d68c),(2105353,542638646,12,0x47871d34091e643616048c2c3841a915c296081c18597973e32e0c38523161d68f),(2105353,571998774,7,0x13e5cdad3db9f2f18b2e3cb8328103050e993a757996dd9b7c68e163c2938610b462f1cbcfa72e3d18b),(2105353,605553206,14,0x4d86bc5af0e3e055871e4799558581230b8506173db9f462d3860e5ec3132c0c1120b0e2d1eb040c),(2105353,806879798,12,0x438f3e04f8f22d6550d84d30246171e5c283372c7da9120b040e2e2e5cf975a7b73e5d71e3718b2e0c38523161d68f),(2105353,2685927990,12,0x438f3e047916bccaac26971e6048c2e141961c6a4482c1038b8b973e5deace891a5c7961c3718b2e0c38523161d68f),(2105353,537922470,19,0x55a16f18d9c26626518d8435f9f2970a1c7968f186900420dcfb72cccdb3245e0509b4abf7cc784f9ae63630f394784d161fcc6c615870631326199208ccdb32ec4811),(2105353,537936806,11,0x53a6d4b919b469d3a36bfa99c279d9f32c0c172442bd3bea4b0b02048fb52e4651a562862b1e6d193),(2105353,537985958,18,0x43a74da912f367ce6539b062cfcb9e7668fd490185604946872b143158f362eab322ccb93),(2105353,538444710,6,0x40993663cb4c092e14e0d302260e2e3cbc58f1d20c1e196b850e9231b0d52478570a1c2d68f18426cc9538f183c2f8fbe2c78d2a70a0f0dc50784f1a1472f58e0784e2f3e98b2e3c3a64eaf1ae3612f69b127c68b1e562979f38acdaf1c2d0101e90604),(2105353,542114726,11,0x14e9d7a6c981024ecd2b14ecc9f563cd91a34e9d16574b0bb34c0c3b3eac7993648835225d193),(2105353,571474854,27,0x10eab32ecc8939b029d3b53ffa9bc239f9f3d3e50e767cd303048bd36049a9722427240cb0704562862326ac78b),(2105353,605029286,27,0x43aaccbb3224e6ceaa41b0a4081864a1cac52326ac78b),(2105353,806355878,27,0x10eab32ecc8939b029d19f4f8a99c2c0c3b344873b3e64bd36049a9722427240cb0704562862326ac78b),(2105353,2685404070,27,0x10eab322ccb939b029d1a76995d2c2d8b1e6061d9a2464bd36049a9722427240cb0704562862326ac78b),(2105353,537987750,4,0x1226cc993382615c78e2e0c3878a9d39558f192b0ba3665d123570c1e587052c1cb47a40c31008),(2105353,538002086,17,0x43a75f9bd1c2ecc9f563cd8b976e5dbad326200821f1c3d48b33246852d187d8991eccda3164da97),(2105353,538509990,4,0x4d99226103c2b830a5e2c70f9f3a74fb1e771e13570c2c38acd9f3c2920616b072d1e31008),(2105353,542180006,18,0x43654e9d17664d97a75dd9f36d4b91342eab32ecc893),(2105353,571540134,27,0x10e6cf9d2abd39cd83122cfcb883cecd1f80b022c103958a18ac78baacc8b32e8c593),(2105353,605094566,27,0x43aaccbb3224e6c09c9032c1c1275520d8432c1c80208562862326ac78b),(2105353,806421158,11,0x53a6d48979b3e54eaf4e7360c48b3f2e7843b347e02c08b040e18ac52b1e6d193),(2105353,2685469350,11,0x14e9b52e466ce9d013536c49b172c212040c7a02c08b040e562862b1e6d193),(2105353,537938726,7,0x14e9c0af193062c1181024468cda74e8b6ca58653a1469818326db9f4e19b9624310044e3c835225d193),(2105353,537987878,7,0x4daf4ebd3a73950a9921f08e9ca85363c98706e5f470ba3cecc9a246cb113f4e7d36529d0a34dcb1258107373e6d3866a44b8caebcfa72e3d193),(2105353,538446630,15,0x4c8932a703c2b85270eb8f0e0c72851a15593290785d1b347881e19840f08e6c79b9f6c18b270e5cc19251ebccaf39c283c229f1e3e7130e2c1a7465098452f1c9c3076a5c8a0201168c),(2105353,542116646,7,0x14e9d79b4e04c90f852065838230204862f1e7cd91a3367d3a745b652c3c4cce134b0e30306491b4e187373e8020c20d48a71e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(2105353,571476774,7,0x14e9c0af5e6447c2bc79f8c393062c1181024468cda71a9bb94e851a36dcf8e6e589270c8020c20d48a71e5d193),(2105353,605031206,7,0x4d814e9c69545948ac26581814393866e58917a6c09352e4484e542960e481820caebcfa72e3d193),(2105353,806357798,27,0x10e6c0a7467d36d94b0d834c0c372c487270c65b9f2f4d8126a5d899224272a9ce8f1a14b07240c106575e7d3971e1eab32ecc893),(2105353,2685405990,7,0x1469c4a71a8b96d94b0f17b384d2c386ccb03039b9624310044e1938f2e429d7a70266d2c354cb617429d1e35187260c1181036589352e45193),(2105353,538460966,7,0x4b9f36acb55cbe5617665d1e342888c6e5cf9baf1168c8c113862cbcfa72e3d18b),(2105353,538510118,14,0x1361af16bc38f8f2e7be38185b973eb8f0a462c3cbaa40308b5c2971e0cb0e2d1eb020c),(2105353,542638886,7,0x4b9f367ccf8f85b973eb8f2c38b832c083070a893a6284c22822d18bc7270cbcfa72e3d18b),(2105353,571999014,7,0x4f9b2e7d67d61f0966e5cfae3cb830a581060e893abce98a1308a2c7822d189c32f1cbcfa72e3d18b),(2105353,605553446,10,0xaa1cd813df287c2dcb9f5c7882c08b830c5e3c38e9f1e6ae18187230eac78b),(2105353,806880038,7,0x4f973604b9f59f587c25971e6e5cf9b20b022e0c3050eaf3a24e98a1308a087968c2c9c32f1cbcfa72e3d18b),(2105353,2685928230,12,0x4f9e8c587811e5cbbd3365612d5a9167449d18346d71e148c587976bcaa4c26251a461c5ae14b8f06587082c083968f),(2105353,538004006,4,0x13644c90aa9e4e15849ba36e0cba24e8f1a307050f8f5e9de99e4b09e6e7c935225e31658711930e9032d1e31008),(2105353,538511910,4,0x4899363cc7040f09c5c7979f2ebc3ae0c3c70a8f3a77919584f0a0eb47ac1c9032c3831008),(2105353,542181926,12,0x4f9f4e9d36539d0a7478d12226db973e8c98780b022c103968f),(2105353,571542054,14,0x1361d7b56ad2e3c28c7796384d3336cc9372ccc8975e7c9af0e3e02c08b040c),(2105353,605096486,4,0x48913154d70a130ae3cbc3ae0c3c71c302a72d1ea852c1c9032c3831008),(2105353,806423078,14,0x1361d7ad1242e14804043d6aa9dac2b851a5c7833324dcb3322ccd975e7c9af0e3e02c08b040c),(2105353,2685471270,4,0x4c91363c3accc92e3cdcb132ebc3ae0c3c50e8f3954ea6e8dba24b0e3a3078d2326283ad1e9032c1c31008),(2105353,538526246,31,0x4d812e3d520d843230e2d40a111e5cc50f85b97148c587481900808321af16bc38f),(2105353,542704166,12,0x4f9e8c58780b022c103968f),(2105353,572064294,12,0x4f9e8c58780b022c103968f),(2105353,605618726,12,0x4f9e8c58780b022c103968f),(2105353,806945318,12,0x4f9e8c58780b022c103968f),(2105353,2685993510,12,0x4f9e8c58780b022c103968f),(2105353,537922482,2,0x1469b52e889114041193),(2105353,538444722,2,0x12e8509765c9936608a2248080f462d10a),(2105353,537987762,2,0x53a6d48974449193),(2105353,538510002,2,0x1225ad1e3118b4429008),(2105353,538446642,16,0x42850eaa72e1c3302249002),(2105353,538511922,2,0x47908852d183d1064021187),(2105353,537988002,2,0x53a6d48974449193),(2105353,538510242,2,0x44968852d1e31106401118b),(2105353,538512162,2,0x1123ad1e311064011187),(2105353,537922484,1,0x145010464d091),(2105353,538444724,1,0x142855a2caf466c187373ed8f1696e853a3668c97246118b4041091),(2105353,537987764,1,0x14e9d1a6caf466c187373ed8f1690e853a30689193680417464d091),(2105353,538510004,10,0x40873558f5030588ab3644cacc9d1a2518b2e0cb8f0e303e5cfacc9d1a2518b2e0cb8f0e36b478c2e848a31680401),(2105353,538446644,7,0x41816ad3bb5cb6561147cf1bad5eb4dc8c1b0be383138f0cf871f3d48b1a62658126061a972045181),(2105353,538511924,7,0x1020cd995e73c99c2b0be3479418149c3165e7ce2f1c3e7ce9d6bccaac26b6486c2d8b12587031e5028fa830b072d1e31a972221181),(2105353,537988004,4,0x41876ed5a716950a7c39f165830e183c7eb57adde43617c3831f3d48b1a6649899666d9972645001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(2105353,538510244,1,0x559b3224b98f3f71bc3fd4e613460e1b5c2971e0cbcf8e1f3e7cb977ab3a246961c5c185372cfcf1b3e3968f185d004462d091),(2105353,538512164,1,0x1566c49932a9dcc2b8f2f3e7170a1c187c79f3ea906c2dcb1f587170a1c1968f185d1874011091),(2105353,537924022,11,0x53a6d4b919aac4ab1e6d193),(2105353,537925814,23,0x146833244e8d391229aab0e141e13839d1a36b478a12c0c12336ad5bc632b099146328d0c3e651e17071c193069b9f6e5999b66489a01041a91),(2105353,537940150,11,0x53a6d4b919aac7ab126d193),(2105353,571478198,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032630,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359222,11,0x53a6d4b919aac7ab126d193),(2105353,2685407414,27,0x43aacc8b32e4e6ab12ac78b),(2105353,537925942,7,0x4da34e9d1a73e06d2c3c4d0613439b9f36c0c196e589270c5c857a74d1240c2c08127264d9f6a5c889aebcfa72e3d193),(2105353,538448182,7,0x4b9f2e7cbabcbe4e19891f0ae0c7ac9872648b72e28f9b1c265aa93565d07449c9836c4811326852f1cb44a72e3d18b),(2105353,537942070,18,0x1026c3aaccbb3224ebaf3e9cba3261c7d0b128d2932454185a3d40a1222448554dd1b644cd0a12c0c2010c0890),(2105353,538449974,25,0x136ac091e621e17070c10a590f0f948785c1c30808084e1cbc0af1e9183c2bc7063f5e99a3c25978e4e1979f0ed4b88624088f81567c79f88c1e16e587063f3f19a3c2393866e7c397624482d1ea4409),(2105353,542119990,7,0x14e9c0a6cabd492385d993ee8c3a1468d886040911a33db9f8c3938620d48a71e5d193),(2105353,571480118,23,0x10e8d39f4ddccd9d85d1e346c7270cdcfb72c488271e1e84f9122d7f89584f7796384d0a30b44b3363db9f4021b9620cc9230e4da91),(2105353,605034550,7,0x53a6ca9d79ada48e172644af1e7cd966040911a34e9cf99b4b08e36dcfa70cdcb1220d48a71e5d193),(2105353,806361142,23,0x10e84f92e6462c9585c1a1460cad123db9f666db964020833244e6d1a746453553245611ce8d1b14658186e589270c80410464c4a71e1da91),(2105353,2685409334,19,0x15685ab5695475c3d7061c28f18b3e779617070c5b326900820ccdb72ccc9178f02bd08f6bbcaac26999b0ca053132619922cb44881eccbb12045187),(2105353,537926054,23,0x146833244e8d3a779e1cd920f09ee170f0bb3e6af3c38d8f373ec8d1636c0c12336e3650c36b18dec2e0e1e306728d0c36728c9c225c193069b9f6e5999b66489a00841a91),(2105353,537940390,11,0x53a6d4b919aac7ab126d193),(2105353,537989542,11,0x53a6d48979aac4ab1e6d193),(2105353,538448294,9,0x13e5cf965121e154a0f0de7871c986e59f9e2ee4899a19121e120f0e3a3ce8c3a24ecc9a147cd8eb56ed5c9d6a3486c24833e2cf871c3c7cc4feea8f09f9438d2b36ac529322d68f),(2105353,542118310,11,0x53a6d4b919aac4ab1e6d193),(2105353,571478438,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032870,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359462,11,0x53a6d4b919aac4ab1e6d193),(2105353,2685407654,27,0x43aacc8b32e4e6ab1eac48b),(2105353,537942310,7,0x53a75e0464c182166040911a34e9d19b79e6d2c27a53a146938640118181264db73edcb124e3c835225d193),(2105353,537991462,7,0x4da75e9d3e51270b93248d96234e9b29cb873a14e8c3a3c69b96246d3866a44b89aebcfa72e3d193),(2105353,538450214,4,0x156850a2c92103c2dc3b60c5aff74b3856891f6cfba3ce8d9a3248c178f5e3d7b56b0483c248c2a15dbe1e1b0f0e7288784c3b326cd5a7e6db125429f1a3cb449f4c383161f18e261af3462612cbcfaf1c3e7cd8d1270f71bf85c9b32253163e987271e183b52e45010),(2105353,542120230,7,0x14e9d79b4d2449c2c0812b261c9912bc79f36468d3a3367d399b4b0ca7428d121c9c32008e4c09326db9f20d48a71e5d193),(2105353,571480358,7,0x14e9d7813222614c182166040911a34e3537729d0a346db9f1c802270cdcb1220d48a71e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(2105353,605034790,17,0x478702bc7a1954c616264c2a14987062ccc92d1211890263e9c0653242614c18b046040923261da97),(2105353,806361382,7,0x14e9d7a75e04c3898530608bc79f365981024468d39f4e8f0da586c1a6060c9b1cdcfa70cdcb1220d48a71e5d193),(2105353,2685409574,7,0x1469d19b4e353bdb4b0ca7428d1b1cdcb30304849940113864e3cb90a75e9c06d2130ccb0985d1e35187260c1181036589352e45193),(2105353,538464550,7,0x12e5cb9f579289c2e4c916e5cf9b1426ac9815d79f8c5938608c4819229cbad123d18b),(2105353,542642470,17,0x47875d79f163e5cf97cee4e17264d9f132604b98a1308a5e3938608c48195a247a3161da97),(2105353,572002598,7,0x4b9f3e5d596d944e1a1c644e120e8c3a2468d916e5c51f1c265aaaf2db58ac2e891b2cbcf9a5e385270cb44a72e3d18b),(2105353,605557030,10,0x10d54b9f565b651385c993645b973e2578f1c1e6ab12ac78b),(2105353,806883622,10,0x10e7cb973eab65138797c9c2e8f1ab261c9922dcb9f362475796a9b3a24e8f1a36b44965e7d3974e1978e1e1e6ab12ac78b),(2105353,2685931814,7,0x4b9f2e5bba18b656120e48b93066856ac9cb86a45883a24f0e3a30e8f1a362870996aa5c9adbac5612ce8f3a3064d9a14bc7270c9cbad123d18b),(2105353,537926066,2,0x1469b52e889114041193),(2105353,538448306,2,0x4b96b448f442918b),(2105353,538450226,16,0x42850eaa72e1c3302249002),(2105353,537991586,2,0x53a6d48974449193),(2105353,538515746,2,0x11e3c68d6b2a9bc26d1122d28d2f3e3910a4010b8f461d106),(2105353,537926068,1,0x145010464d091),(2105353,538448308,1,0x4bab425cba1d24561746890a3660ba1223d089404118b),(2105353,538450228,1,0x136ad1a14195291f869992c2d830e6e7db1e2ddd2ce1746cd123064b8f461d0894041091),(2105353,537991588,1,0x14e6d1a74e96d2c3c52ce17460d12be790047e7cd991e84497464d091),(2105353,538515748,27,0x1060f289385c9922266d57767fa9bc2e851835fe34e1337cf2008fcf971e8c3a12284481),(2105353,545264054,19,0x4b96b448fa156d58f31830993d272809c225d9934d0e3030d0b1420cc933226d18b),(2105353,545265846,17,0x5081528248878599324e0d3832714091062458a7c921e136684b1328043030c09312641a94),(2105353,545280182,8,0x14283528465cdb56d79f464c92b363e51a16a05281261010),(2105353,578818230,27,0x43ab42458bcecfba3c69a1c14c0c342c8041028cc933224e6ab12ac78b),(2105353,612372662,24,0x40aac0a3022426cba342a5492385c193849a94228c98b50290101ea0488),(2105353,813699254,24,0x102ab022c0a109736ddb7068cab368c9af3ebc70f16a052020a0488),(2105353,545265974,17,0x54a1421d49a89206172644b8b0187f980c27979f5e396894e187960ecc99230721d39bfc0de15e7c7f30138449b626581860483b12641a94),(2105353,545788214,27,0x43973e5cf6ca270d5a18c056120e4c147244cd0ca0270907461d127664d1f14384de97fcc561145978e4e1af9e5e7d6891e1e6ab12ac78b),(2105353,545282102,16,0x4890aaad38e983230ed0b136048a53e4a2709b624d812626489a14b4789aac0a302261008),(2105353,545331254,7,0x1368d3914d2280c2e8d1214e4c1b32892061914d2280c371e1c7478d1214e4db93065a942346d40da384dd502384d3528a051152654181026f5e9d7a6716c2d0a1c1468b5bb74e9c8a60670887460911326af9b3cbcfad129c32f1c3d193),(2105353,545790006,20,0x142050a3e529617069c1c32a0498104a458b1232c43c39631e10eb478a34644b0308043438d0b302441a91),(2105353,549460022,8,0x51a1428f94a985c1c32a0498284e84da0caa38386999324a050f5024c352845010),(2105353,578820150,8,0x142854a14a48e1664c93834a049c22628d0a136d5c7870f7755384d3336a05230e3d40930489b52251010),(2105353,612374582,16,0x5591629c7cb11b086461c9b024d0b2d1e65a1c12c0c14914f96c9c26d81212c4cb030c0a312645008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(2105353,813701174,24,0x102ab022c0a109b0e851a1699512c2d8b1e666dc1a2464a506649a94224e75bb6e0d19be6d1933cbcfaf1c9c3071ea052020a0488),(2105353,2692749366,17,0x50815285b766d99324e0d3832714091062458a7cb64e136684b1328043030c09312641a94),(2105353,545804342,8,0x14283522526cbb56eaa52c26579f248c3ab3728d0b50287a81261010),(2105353,545853494,9,0x439f2e5cf987030be5018727c0c2e891a4c5971e0c39408146cf879f1e7c87efb00617c68f18526559b3e1872b14a44230e2d68f),(2105353,549982262,18,0x4065428517064c14a151c1c30d4a113422ab028c0890),(2105353,579342390,24,0x409b2ed5afe94b0923ddd54e134bcfab368c3af1c2d40a1ea0488aac08b02880410),(2105353,612896822,24,0x102ab028c08909b2e8d54b384cd4a15248e124e0c9c6a508af3eacdaf1c8c38b50287a020a0488),(2105353,814223414,24,0x1026cbb76bfa5ec278cd1a15248e1a96470ce88d8431674789352845c1934bcfab36bc7230e2d40a1ea0488aac0a302280410),(2105353,2693271606,8,0x14283522525cdb569954a000620002a2cc02038c8b83271b066c50b123d47ba91c245c1934acda30ebc70f16a05281261010),(2105353,545282342,16,0x55a719306461c9b42cc0c302452a54796950a7c68f1c60618122cc0a312645004),(2105353,545331494,22,0x5587126804c212a4f7dc030be3c7ce261c9c7a608183dab4e2dbe3e70c31327999ba4699922646746bcbcf871f1ce1c0c21e1dea4c891a5e7c9af0e3c753ca4030936c48353f32030936c49b063cd0e3522d0214),(2105353,545790246,4,0x50a942854491130d290985c8932e241e14c1db1e0d5388e17429d1e7064d1c2460b11a17a83294e851a2439a16b879a1c30903352251010),(2105353,549460262,4,0x51a1423d1a1e52ce1666c92d12647a30e9035c3cd0e18284e8506551c491c2e0c9c7478d332648c352845010),(2105353,578820390,4,0x142854873222614c18396664c911a3423c6a17979fb879a1c30387a30e903342c489b52251010),(2105353,612374822,24,0x1028d0a1e30961685893438509d4a10d94c909853062c1d9932471a942212ab028c0890),(2105353,813701414,4,0x51a11e8d08ce59612c3dd2ce134bcf981cd0b333649689323d1874818a13a152843612130ccb0985d1e35187260c1d99330589352845010),(2105353,2692749606,22,0x558142843a9324261991130b83268e461c98307664c9180951e5376c4c9b7c68f1c60618934011812204603408d0814),(2105353,545804582,7,0x12e5cb55268719158483a3065d12346d79f4e1850f973e5aa7ca270ba3cecc9a367c52d1e2518b),(2105353,579342630,4,0x142a50a1518491c32fba91c22dd1b7428d1c2460b11a0ca878c2584c343869a1624903352251010),(2105353,612897062,25,0x1361f75538558a566c5cb54bc70a462c38f872e5cf55438c4ac241c981c7dc9136283ad1ea4589),(2105353,814223654,25,0x1365c3bd2ef64b1585d122c28d5f3cbc7270cbcf87376bfa5ec27bbaa9c26958a5e3979f461d59b163e5c39f2d550e312b090726070a7668fb9221cdad1ea4589),(2105353,545347622,4,0x13644892aa9f7915849ba36e891a326050f871eacf7ef92361c9f270963c7d99b62659922290a0627569cc90f85a162490314987130d491ca24e17264c2aad4dd1b3ce24561746091a14713160cd4a11464c3ad1e25008),(2105353,578885670,17,0x10e6a24818491c4c3527b88938652a14f8d1e3e713164c3830489527549ef8f9c6c48f2814987160c8020813124225098452d128042f1c113861e1ed5ab4e15475c1970f1c714083028f56ad52a7790d85f0e381031ea458d3336cc9230e4da94)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(2105353,612440102,19,0x55813634f20d8434a1d671a59c265418143e7ca1ca052d1e2444790aa449c582b0b43864c342c3852d123d2064020214a95a4cfc9f2709f5a3c4b132ccd8640202522ccc9352845187),(2105353,813766694,17,0x439b027143898454c3898474f7efa24e17264dbe893879449c26e9ecfa5849393664f1f4c5930e0c122549d4e7f2da385f1a3e6db123ca05261c5832008a4c8813124c890aa9ba24e4d9a3028cad128042f1c113861e1ed38b4a0508315aa56933e7be3e3968f128041e081a91634cc9230eccdb1324da94),(2105353,545266098,2,0x50a0d4a114449010),(2105353,545788338,2,0x4b96b448f442918b),(2105353,545331378,10,0x102143b2e4cb336a0c33224c9281221102),(2105353,545790258,2,0x50a0d48944449010),(2105353,545855538,2,0x47908852d123d106461d008),(2105353,545855778,4,0x10a1c2550aa3891584e3a3c49316349870a4e3c3a42819002),(2105353,545266100,1,0x1451934041091),(2105353,545788340,1,0x4ba1425cba1d24561746890a3660a21223d089404118b),(2105353,545331380,1,0x126453914fa48ac249d1a146cc19464d0914021089),(2105353,545790260,1,0x1428cda141952c2585a1c2ddd2ce1746cd18248c38f32844944041091),(2105353,545855540,1,0x4dab26448557b198ac25979f5c1971e1dde2ce1746cd0a3064a230e3d0914021089),(2105353,545855780,1,0x559b1a35e954ace34b384cba304851affcab0ae147979f6870b0e9e41b0d53c98570a1c187a30e510044245089),(268443657,537924022,11,0x53a74ead8c1203098b14b20615224ce088185c193068a9760409119aac4ab1e6d193),(268443657,537925814,24,0x17af46bd3605abe82b08a6048828102578f3e18b0e80e08381069e1e),(268443657,537940150,27,0x10e84996aa7bb3e6852d1e2500820cc933224e6ab12ac78b),(268443657,537989302,15,0x4997265c3c60670b322ecd133665418142245eb554046134acdbc307979f5e3842b142d689),(268443657,538448054,24,0x5ebd1af4d816a8283c2ac58a6048828102578f3e18b0e80e08381069e1e),(268443657,540020918,11,0x53a6c6052ca385c1810a449960408929aac7ab126d193),(268443657,542118070,11,0x14e9b281629652c265489706041a60409119aac7ab126d193),(268443657,571478198,24,0x5ebd1af4d816a8289c2ac58a6048828102578f3e18b0e80e08381069e1e),(268443657,605032630,27,0x10e856af3df0e7e3cf9ea45883324d4ab32ecc8939aac7ab128c98b),(268443657,2685407414,24,0x40b57ad53df25b0b32e4cd9614e0d3024c0890bd6a6cb5e2c7921ce0d2814808281221e1e),(268443657,537925942,7,0x14e9d3b18240613171d1e7460d1b60409119b3a7ce5429f1a7e6db963e7af5f31d84fd2da64b0927c69f1f3d18b0e129c3271e5d193),(268443657,538448182,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e36685270cbc72d123d18b),(268443657,537942070,8,0x58a17253a147891ab57ad54da585993365892814f0f3834e0ca81261010),(268443657,537991222,26,0x1727c8aa0230c6ace89272e1e70614216891ef8fbe2cf871e9338e240c23a8240c22968f12e0cbc3ce0418),(268443657,538449974,24,0x5ebd7a6c0b595056114c091050204af1e7cb0e80e08381069e1e),(268443657,540022838,24,0x17af5e9b02d5051385c1914c091050204af1e7cb0e80e08381069e1e),(268443657,542119990,26,0x17203820e04189f22858aa923099742892020216891ef8fbe1cf0c1e),(268443657,571480118,26,0x5c9f2285549185d0a24808085a247be3ef8b3e1c7a03820e0418),(268443657,605034550,24,0x1029c9ad7bbc89c27d99b2e25c19a4589b022c09109b7a7268752c361a9f1b0b33649b97265832f0e7c7ca1ca053832808281221e1e),(268443657,2685409334,30,0x122048b13e9ba368c9ba241d68f7c38d0a20268589b42c5549185d0a34487a912648a02021e18),(268443657,538464310,8,0x5cb1425ba37285ba14f8b12347a6c9bcbcf8b7065c1a78787a81261010),(268443657,538513462,7,0x4b973e5cfb94140617468c3e3c7cd8e5020509932ee49977405617468d995c38f28302842d123d18b),(268443657,540545078,24,0x17af5e9b02d654158558b14c091050204af1e7cb0e80e08381069e1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(268443657,542642230,26,0x17203820e04189f2284ba922308b742892020216891ef8fbe1cf0c1e),(268443657,572002358,24,0x17af5e9b02d505138558b14c091050204af1e7cb0e80e08381069e1e),(268443657,605556790,7,0x12e7cb813ee5051385c1930f8f1f20a040a1c264cbb9265dcd9584daf3e6570e3ca0c0a404042d123d18b),(268443657,2685931574,26,0x17244f9e8c5875a3c4d0b12ed8b746ccba144901010f8b3e1c7a03820e0418),(268443657,537926054,4,0x162e50a15241e1664c8ba14f873e2c48f1abd7a3260c58751a145a95665d916666c913634f9443c26f0443c248ad6ca35b096665d99b66489917064d3c3c61010),(268443657,537940390,10,0x10d54b96b4789b8e8f3a30cc91b344e6ab1eac48b),(268443657,537989542,10,0x43972d6891eaab64b1584b4f7c7d70f3c3ab522ce8f1a6649a956645997364e6ab12ac78b),(268443657,538448294,9,0x13e5cfb92f9243c2e4c8a30f8f1f363ad587860f4e9ef8f9e9438d2b36ac529322d68f),(268443657,540021158,27,0x10e8499fbe24e13eb4789a26483324ccbb3224e6ab1eac48b),(268443657,542118310,19,0x12e5ad123e858cb14309993ce44e112e0c984011a95665e91a20cc933226d18b),(268443657,571478438,27,0x43a18b8861b58a0561147ab658ad84b3c3c632c50c2e0c1a4011a9520cc8b32ecc9139aac4ab1e8c98b),(268443657,605032870,27,0x10e856ca41b0866a55997a45900420cc8b3244e6ab1eac48b),(268443657,2685407654,27,0x10e856ad2203610cf0c1e97be4561152f7c8ac22968f1348d1640108352accbb324cc8939aac7ab128c98b),(268443657,537991334,26,0x5c9f223260c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,538005670,9,0x4b813e5c354ecd13367c228102a45ba7cd48e12269193566d49930ac529102d68f),(268443657,538513574,9,0x4b9f2e7dca0a0f0ba3461f1e3e6c728102a45a9d5467611c69e1e566d49930ac529102d68f),(268443657,540086438,27,0x43933eb4f7c38f572ccc9332e7d68f1344cb3224e6ab1eac48b),(268443657,542183590,19,0x12e5ad1e264c9cb1670b83020ccfb1cef96130ecc9f5a3c4d234cc9352accbb3226d18b),(268443657,571543718,9,0x10e5cf97618289c26140814ecd332e7cd93913ad5fa9f3b09f34acd8e7878c2b148c9a9102d68f),(268443657,605098150,27,0x10eb579ef873f1e7da953cccbd22ccc8b3244e6ab1eac48b),(268443657,2685472934,26,0x1724489eb47ab16284c64c1900410f8b3e1c7a049972dd1b153afa8ec23958a16b4789706423c3ce0418),(268443657,537942310,10,0xaae50a75e7e479584797461df1f26e8dbe2c41d123d429d6c962b096665c9ba36e0c917479d127040c1a),(268443657,537991462,14,0x5cbd7a6c758e1f0a60c1e1b726dc39712bc79f2d2a9d6bdde4fe15e3cf97a4589ba24e8db83228d18b13e6d26449193121e3da5c2af9b2ebc3ae0c3df1f32f8b3c30f8d1e),(268443657,538450214,26,0x5c8142759746d6891f2873a14498cdbd7979f1c8881e144f0f0aa88785b973e987062d1a22614e1838fe51270892a4423832e08189f1a358a631309940402272e1cf183c29c3865a247be3ef8b3e1cf0c1e),(268443657,540023078,24,0x17af5e9b1ef98ec21e3c36e4cba60e184af1e7cb0e81418d6c9647096665d187666c9919d7a1a60ec89960d2873a14e8d9208e0cb82069e1e),(268443657,542120230,23,0x10e6ce9f3950a7c68f9e81338761b16ff99bc26ccbe34f8f9e98e270bc3ce0c98211820e129c3271e1e85ab4f0c1ea46883324ccdb3228c393),(268443657,571480358,24,0x17af5e9b1ef7c9c21e1b726dc39712bc79f2c3a050a54e1b16e543972d7d997b67d99b264675e86983b2265834a1ce853a36482382069e1e),(268443657,605034790,7,0x53a6ca9c0992130a60c10d9660409119b3950a957af38ac27e832254e9fed9584d91d922b092401083c30f8f9e98e2b0be3c5850e129c3271e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(268443657,2685409574,19,0x478f7ae3c6c27af64b1f85912356950a7861f1a6c48f16b97ad5a666c916946970a30b8f0e5a2430fa16ad3c3c63bc90c2e0c1a401199b20cc933225d187),(268443657,538464550,10,0xaa1cbb8e8f3a306e5dc7479d1836b448f0e6a6ab12ac78b),(268443657,538513702,7,0x4b9f2e5cfb8c144e17265d1a30f8f1f362870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,540545318,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,542642470,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e36685270cbc72d123d18b),(268443657,572002598,7,0x12e7cb9f725b651385d1a3661f1e3e2870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,605557030,10,0x10d54b9f725b651385c993661f1e3e2578f1c1e6ab12ac78b),(268443657,2685931814,7,0x12e4cb552ee3830e8f1b34bc70a329c30f9f2e5bbb18b656172448393066e3a3ce8c1a146c72d1e2518b),(268443657,538007590,25,0x1724589f024537449d1b14111930ef8fad1e684cd871e9906c21bfa4fc2fcf97274ebff4b785f1a2c6d79f4e5d1930e8020f522441e8122d39362550a08e0d3c3ce0418),(268443657,538515494,26,0x1727c88d7483610c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,540088358,26,0x1727c88d7483610c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,542185510,23,0x43b569e1e3148d3336cc8b3244e6c09d54c7611ca0528302274c509845461c80404129c323269c787),(268443657,571545638,30,0x162d5a64edf1f2ccc99b2536ea4ac2b870f502452008227c88d4c83610c802085a247be3ef8b3e1c69e18),(268443657,605100070,18,0x438f1ecf78b384cb336cc8865a247b32e4d940992130a60c126dc9ef8fbe1c79418137a9d3fdb4b09b229cbbc307979f5e396891e802082c8c987),(268443657,2685474854,26,0x5c911aa906c219004114ec59502445b324dd1b744853e2cf871e812675471384753ca8270937449d1b14b4789706423c3ce0418),(268443657,538529830,7,0x12e5cf96aac3b32e8c1a502051f36264cb932ee7ed9585d1a3c9cbaf3e6cca8302842d123d18b),(268443657,540610598,24,0x17af5e9b026384c29830450204af1e7cb0e93025e34138454ec6a3b08e56285b1221168f12e0cb81069e1e),(268443657,542707750,7,0x12e5cf8119306083940814264cbb9265bcd958579f7468d995c38f28302842d123d18b),(268443657,572067878,14,0x1361c89fdbe761566cfbc3c6158a52205cb813122614c18228102918b0e261af16bc38f),(268443657,605622310,9,0x10e0489f1ea60ec2f0f2932187185628229102e5c0553142614c187045020523161d68f),(268443657,2685997094,7,0x12e5cf97026384c2d942617468f462c98304363940814264cb93725dcd9585d1a3678ca8309c32f1c2842d123d18b),(268443657,537926066,2,0x14294e787a50e348c99844490104429106),(268443657,538448306,2,0x4b96b448f442918b),(268443657,537991346,2,0x48913973c3c3968f302510a4021106),(268443657,538513586,2,0x1265ad1e88509402118b),(268443657,538450226,10,0x43810a15c54b873a3479818249c786201d102),(268443657,538515506,2,0x47908852d123d1064021187),(268443657,537991586,26,0x1021428571d1e746090614127467c58f4a1c883221480202),(268443657,538513826,2,0x4b96b448f442918b),(268443657,538515746,2,0x478d6a33e2c79112946910a1c8020f461d106),(268443657,537926068,1,0x4da14e9d0bcfcfba3448d977878c21223d0894041193),(268443657,538448308,1,0x4ba1265debcbc71f36e0d3c3c64c21228080f462d089),(268443657,537991348,1,0x1224d3914fa48ac248538346d1934244c984021089),(268443657,538513588,1,0x125008462d089),(268443657,538450228,1,0x136850bd7979f1d65d1b7064d127878c21228080f461d089),(268443657,538515508,1,0x489b26f5e5e7c73834647a30ef0f184021089),(268443657,537991588,1,0x4da74ef5ca6e8918357cf3f3e6cba0088488f464d089),(268443657,538513828,4,0x1061c1636ac3c307a74f7c7cf4a1c68aab36ac511526558f1625001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(268443657,538515748,1,0x4db97af5e5e7c71abd7979f1d6693a246dc193458c59c69670997860f21223d0894011187),(268443657,553652662,11,0x14e9d3a98240612971b1e6c50b1760409119aac4ab1e6d193),(268443657,553654454,8,0x54b94284c9078599322d833e1cf8d123c5af5e94a851a1d4685ede37f09f666d91a665c913d510f0daca36b09a666d9922754b916854b3c3c51010),(268443657,553668790,27,0x10e84996ab2a0ac26852d1e2500820cc933224e6ab12ac78b),(268443657,553717942,15,0x4997265c3c60670b3224cd99142245eb7540461348c9ab367979f5e3842b142d689),(268443657,554176694,20,0x409b2e4cbbd79d9f357979f546871b322af2f3ebc72b142c7cb502968f522c488ad7b5c97c268bb42cc09342ac08a01041e1e),(268443657,555749558,27,0x43a1279c49c280409a26483324ccbb3224e6ab1eac48b),(268443657,557846710,11,0x53a6ca0549118550a522441a60409119aac7ab126d193),(268443657,587206838,27,0x43a1265e34138452d1e2500820cc933224e6ab1eac48b),(268443657,620761270,27,0x43a15ab3c3c5291620cc9332ecc8939aac7ab128c98b),(268443657,2701136054,27,0x43a1265cfaad4ad67879a1628ccb8e14b4789402083324cc8939aac7ab128c98b),(268443657,553654582,19,0x478e9abaf3e3ae50afa8c0615e38fb42a45b126840a5c78d85f1f5c38f165a2430fa1520550c256d6503584d3c3cd0a94ca0430b4285999b20cc933225d187),(268443657,554176822,7,0x4b9f2e5cfb97a3260c5a8650138483a25648bb3268a3e3c7cd8a1c265de552dd1b347979f4e5c5270cbc72d123d18b),(268443657,553670710,7,0x13605cad5aa53fe65709b6e7d8112a5c9462d4e9b024453970c7a9b024c089421479a91c245010526540a1026baf3f18b272eb44a70c3d193),(268443657,553719862,9,0x438f3e3a6bddbe36134f8f0e0cdcb33367cb93a74ecb93244dcebd7cc7613e3ab329ce853e1c6893c287a7b73f187164e18ba3261d68f),(268443657,554178614,8,0x54b9423cd1a5843b62ed833e1cf8d123c5af5e94a851a1d1ebc7bd90c1e134d892d121978e3e3efef1bf84fde5e3979f1e1e83625548976854b3c3c51010),(268443657,555751478,19,0x11e7c74d69f686c269f1e1c199926e5999b3e5e3a6aebcf8eb90285fddf1b0af1c7d99b2221b126840a5c78d85f1f5c38f160d65c99664599b6648bad123d187),(268443657,557848630,23,0x439b3a7ce54a040a7c68f9e8c39386129c787a16ad648158452010f0a1ea46883324ccdb3228c393),(268443657,587208758,8,0x152e50a8d55491c2cc9912af8fb62ef8d123c5af5e94a851a1d458918f5e3d0d511b0916c4832f1c7c7a30e4e85522d89176854b3c3c51010),(268443657,620763190,23,0x43a125c998f3fbc86c27c32d1e26916402083322ccdb3244e6c0b93aa98ec2395513158470a3d3974c7158450e7878a109d2872814808084e19193129c787),(268443657,2701137974,20,0x5ebd0252a1422b53ad92e3616854ba30e4d8110cc0910343a051a11db06461d997244e9eb823849478f6b5c9ac26999b5a24786461d9922754b9168544342059e1e),(268443657,554192950,7,0x12e5c0552f2a0ac2e891b344140814264cb932eb567878a462c9cbaf3e6cc8a4e1842d123d18b),(268443657,554242102,7,0x4b932e5defee8309e5e7cda72e2978e103e5cb9f3ee50f81868500c2dcab72c5d40828f8f1f1c6c52d1e2518b),(268443657,556273718,9,0x40b90e3cf9ef8f8e0c2e5cf9ef8f8e148c5873d5af56c571b0a70e5c7066859812a2658117878a1096a0529162168f),(268443657,558370870,7,0x12e5cf8d3f7a1fc29cb9f5c7830e5020509932ef4bfee9b09b3cbcfa72e9c32f1c2842d123d18b),(268443657,587730998,11,0x4d917a852891848bc288081e5e3842b14bcfab363e3cf9f69f1eb668fab363958a0cac7a91025187),(268443657,621285430,11,0x13645ea152446124f0a20207979f566d78e10ac50f9f1e7d4f9d85f1e3eacda9321872b14ac7a91025187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(268443657,2701660214,30,0x152840a1537552c255b17222093e34f8716933642b143c5c38f3e3da5d21b092566df1a5264bab14f8b0e0c2e5cfa262b0ae0cf8d0e148c5875a3c4a01041e14),(268443657,553654694,22,0x1727c4b8f1b086a131e2616c1892020116891ef8faa14f8d3e1c7a03420d0214),(268443657,553669030,10,0x43552e5c97664d8f973dd9f36b4789344e6ab1eac48b),(268443657,553718182,9,0x10e7cb9fcbe4e17c79d9a7664fb32e6c713a74edf352384d29324558a2eacda3262d68f),(268443657,554176934,22,0x1727ca542add31b384cab362d6891ef8fbe34f871e80d023420f0f14),(268443657,555749798,11,0x53a6c69651c2a449960408929aac4ab1e6d193),(268443657,557846950,19,0x12e5ad123e8546a56f5adf22b08a3ef0f342a51997401291a20cc933226d18b),(268443657,587207078,20,0x17af5e9b2e1bb266e52a142c4af1e7cd0e80d02342059e1e),(268443657,620761510,27,0x43a15ab3c3c5291620cc9332ecc8939aac4ab1e8c98b),(268443657,2701136294,19,0x12e5ad1e268546a56b3c3cd0b14665d00420cc933226d18b),(268443657,553719974,4,0x5ca959ad65520f0b32648886b74d7483c248d7eb8784dd26449f1a7e6cfe31ab85991666db9f265caca5429f1a7c38b1ebd5af5f31d8578f3e5c7240cf0f342c51008),(268443657,553734310,10,0x10e5cb5a3c4aa938b256132a0488ace8f522c699926645997364e6ab1eac48b),(268443657,554242214,15,0x1265c9977224e0cb871ebd79d9f357979f546873c3c50d991480208917a24640d8433c287979f566d78e401042b142d689),(268443657,555815078,27,0x10e4cfe77c70b32e7d68f1344cb3224e6ab1eac48b),(268443657,557912230,19,0x12e5ad1e264e58b384ccfe77cb0bb327d68f1348d3324ccbb3226d18b),(268443657,587272358,27,0x10ead6cb16f0ef96384fd23459e1e28ccbd12acc933224e6ab1eac48b),(268443657,620826790,27,0x43ad59e1e2948b332ecc8b3244e6ab1eac48b),(268443657,2701201574,27,0x10eb567878a55b5025e4795872996c2b830e1ea04881548d3408f0f14cb1570952cccbb324cc8939aac7ab128c98b),(268443657,553670950,4,0x15285087523260c583b32648895ad5a8b3275489724f0f342cd0aa40c51010),(268443657,553720102,18,0x439b4e9d97264d91653af5e91d84f8e9ce853e1c78d5c6c79b142c9c317134ebdee9b4b0ba347978e4e18b1b5e7d3971e1e3c7b2e4cb336196891eccba30ecc893),(268443657,554178854,20,0x5ebd2af4d8f7c67610f03291fc320c1e14e1cbb024412040c2578f3e28d0e80d02342059e1e),(268443657,555751718,22,0x1727c4b8f1b0a70e1a847992130a3261db176c1892020116891ef8faa14f8d3e1c7a03420d0214),(268443657,557848870,6,0x439b4e9d97264d914e5c4a71e1e05ca1419922279214089ae6520d858126044a4f7c7d70f3c39004208c393),(268443657,587208998,20,0x17af4abd363def93843c79091b0a4081af389c29c3072e2578f3e28d0e80d02342059e1e),(268443657,620763430,4,0x5ca9423cc909851930ed8bbe1cd83122c7af56655999726487240cd0b3c3c51010),(268443657,2701138214,4,0x1528508752e6eaa585b177c68f160ecc9922256f56ad45993aa44b921cf0f342c903342a51010),(268443657,554193190,20,0x17af4d970e5f25138453b321cdca562858986bc3af163cf9a80d02342059e1e),(268443657,554242342,7,0x4b9f2e5cfb97a638ac298316e72270ba25648bb3268a3e3c7cd8a1c265de552dd1b347979f4e5c52f1c9c32d123d18b),(268443657,556273958,20,0x17af5e9b2e5c3ad593970ce8907146e52a142c4af1e7cd0e80d02342059e1e),(268443657,558371110,7,0x12e7cb9f2ee408c9030498e2b0e5215843342b48d3024c08a00840a3e3c28f9b1c265aa9779d1e36bcf9a14bc72d123d18b),(268443657,587731238,22,0x1727ca542ad476c5db06248c3ab36ac50b5a247be3ef8d3e1c7a03420d0214),(268443657,621285670,4,0x5ca9423cc909843b62ef87360c48b1eacc89240cd0b3c3c51010),(268443657,2701660454,20,0x102b37ac9c3072ed0b3024d0ab02242b56d574b09724d0b240cd0aa02011e1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(268443657,553736230,23,0x10e7c74d5121408dcb066e54fd972656891eccdb324cc8939b0225a64d8b12787a51a526540a2822b567878a32992130eb32585a1528689462c80404129c323269c787),(268443657,554244134,26,0x5cbd7a6c7be33b087812940a109020612bc79f1d4a3c09d7979f1f346761542870868543b62ed83126810b14a93e45c5098670614b44a0103df1f7c3823c28f8b1e),(268443657,555816998,18,0x10e6d3a6c5c99226d94e5d23b0de91d84f8e9ce853e1c78d5c6c51b1e2c9c317135ef53e9b4b09b7c68f2f1c9c3165e7d3971e1e3c7b2e4cb322b44b336187b32e8c393),(268443657,557914150,23,0x10e6ce9f395281029f1a3e7a05531d8540a111820e129c3271e1ed5a551130640104475c1970f1cf0a0a3d48d3324cc8b3368c393),(268443657,587274278,4,0x5ca95ab35552470b32644906873eb4c9098490e6e7d38f4e183d166449972b2950a7c69f0e2c7af56bd1ef98ec21d78f3e5c7240cf0f342c51008),(268443657,620828710,18,0x10d944a7aa48e122d0ab63cd8b94992130b42812e363cd8a260818b078f65c995a247b32e8c3b336cc893),(268443657,2701203494,23,0x439b1e7daef26b09ab4b853e347ae3628d8f16ef1670991c184d972656891eccdb324cc8939b0224ebea3b08e5028a089d3a8284c2f0a1e157cc261be63b0bc3c523161c804044e184a3269c787),(268443657,554258470,7,0x1265cb897a5d6a459d121469e1e289c32008bcf9b4e5c788972e7aaa0a270bb32694083e28dad1e2518b),(268443657,556339238,7,0x12e5c09f2e7d131d85f1e3e6e3164c1870450205099312f2f3ebc73c3c51386401042d123d18b),(268443657,558436390,7,0x12e5c09f193061c1140814264cb897979f7878a270cbc70a401042d123d18b),(268443657,587796518,11,0x136047b93e7be3e38f2428182291026446a481b0865e3900410ac52b123d187),(268443657,621350950,7,0x12e7cb8144c5614c1822810287099312f2f3ebc73c3c51386401042d123d18b),(268443657,2701725734,27,0x10e5cb813e8984c344c7617878a462c9830e08a040a1326246977a93a24685165e39e1e289c32008216891e1e6ab1eac48b),(268443657,553654706,2,0x142950a755a152e44b3c3c511124041193),(268443657,554176946,2,0x4b96b448f442918b),(268443657,553719986,2,0x489cbab2224f8b3c287872d1e2510a4021106),(268443657,554242226,2,0x4b96b4789442918b),(268443657,554178866,20,0x40b5391069438d22248850284c09200441e1e),(268443657,554244146,2,0x47908852d128040f4419187),(268443657,553720226,2,0x1129d3aad4a97228c9a224885144419004),(268443657,554242466,2,0x4b96b448f442918b),(268443657,554244386,20,0x102d6553584d22248850284903200411e1e),(268443657,553654708,17,0x41810ea7391384b312ac0931324d8142025081),(268443657,554176948,1,0x4b972685072ca45617468d922880821226450f462d089),(268443657,553719988,1,0x136453a74fa48ac2e8d12365d091143d0894021193),(268443657,554242228,1,0x125008462d089),(268443657,554178868,1,0x136850bd7979f1d1db066c5cb127878a21228080f461d089),(268443657,554244148,1,0x136449738b2561af8b2be12ebcfae3c38dd12a65091143d1874021089),(268443657,553720228,1,0x4da74ee5ea6d8916297cf3f3e6cba1223d004464d089),(268443657,554242468,4,0x4187058f2e23867da6449f167c68ff35238471e6850aab1445499566d58f1625001),(268443657,554244388,1,0x136e5ebd7979f1c6af5e5e7c7528ed8bb60c48d342a58a54a98aa7e12af8fbe1cf8d167850f21223d0894011187),(268443657,1610617270,27,0x43a1271819c2e0c199f03e4e17664fad1e2599720cc933224e6ab1eac48b),(268443657,1610619062,16,0x1729c9a91aa4e12b9464e12cb47897069c1926c09302262458b14f2c63c24d68f34c091960444b03051008),(268443657,1610633398,11,0x14e9c09b6d79f946958a1ea448860409119aac7ab126d193),(268443657,1610682550,9,0x4b872e7be48185d993eccb9b262a9db7d10309f22acda9328c98b96a0529162168f),(268443657,1611141302,9,0x13e5cf9702c587668cd048785c193040d9f502050e9102d3024e0d10566d49930ac529102d68f),(268443657,1612714166,11,0x53a6c6052ca385c1810a449960408929aac7ab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(268443657,1614811318,27,0x10e858aad4ab02861008a46883322ccbb3244e6ab1eac48b),(268443657,1644171446,27,0x43a1267e2f9384fad1e2500820cc8b32ecc9139aac4ab1e8c98b),(268443657,1677725878,27,0x10e8499f93e4e17664fad1e2500820cc9332ecc8939aac7ab128c98b),(268443657,3758100662,27,0x43a1265cfb161d9a33cd04e17064c0e14b4789402083324cc8b32e4e6ab12ac78b),(268443657,1610619190,24,0x152850a90e9aa88185c9936dcb872ccc99222569d99f03e4e13eb4789aad4ab32e6d18770689b024e0cb02241e14),(268443657,1611141430,11,0x4d8f1e7cfa9f3b09f566e51a1cac5065264b898f5d35ca8d85a142c54359b7fd40617040d18fe9670ff48185c103064baf3ebc72b14acdab123d187),(268443657,1610635318,17,0x409b0e8507860a33244ebc62c9cbaf3e9c323261c7d852654181222e3030c0a10),(268443657,1610684470,23,0x439f1ea3ea0d84a372c19b953f65ce2c8185c0830656891eccdb324cc8939b3e75450a030946e59b95502051f5d31c061502050e129c323269c787),(268443657,1611143222,20,0x122048b1631699c33f2c63c21dd9f36b47b42c698126854cb02228809a142c589b552461ba9670ba36a870a1e6948932488a02021e18),(268443657,1612716086,16,0x122c5ca6c095126c089432264d38f3f17c9c27d99b2eb47a30e4d81112e0cb834c09302861008),(268443657,1614813238,8,0x4da14195066449b8344940a3142c50874cc9614e183b32644c927860a0fb0a4ca83025010),(268443657,1644173366,18,0x102858a0c69d492385d0a36d4bb42c559932268a54a14a48e1664c8a814e0d1678514093022e3030c0a10),(268443657,1677727798,8,0x509b42a50a92470b3264a50e5028b3832447a8126285065aa48e16854b3326488bc3051010),(268443657,3758102582,8,0x1428509b6dd9b664c7b83449c1922a0498a1421d8b1369d549185d0a369cba70c3d48934643b326488bc3051010),(268443657,1611157558,7,0x4b973e5aab0eccba3069408147cd89932e849b12e83a246cd192880828302842d123d18b),(268443657,1611206710,27,0x10e5cf9f2ec587668cd048185c9930a040a1c7c4c99727fba0c2bc719506052f3e216891e1e6ab1eac48b),(268443657,1613238326,17,0x4063426d8a12e5ba362a9448c2a850b24687945225c183222e3028c0c10),(268443657,1615335478,18,0x406542c509b2e5ba362a9488c2a850b1e454893251c183422e3028c0c10),(268443657,1644695606,11,0x1364409ebad2b36c093834187302840c2b14a440991629688c26a832a14a48e1225893c28e0d185e7d59b404042b14bc72b123d187),(268443657,1678250038,18,0x101950a0c64d49238540a16548b832a0498a1aa48e168548b60cf0c142c22e3030c0a10),(268443657,3758624822,16,0x48b962443b12e7e331d8403980000000000031a72e19a156859812604471b341d68f14a459928264cb766ed2b36ac50b6049c1a5a3d81112e0cb02861008),(268443657,1610619302,4,0x142854a1529aa88785c99373081e16c18b96664c9152262858a1aa21e1664c9342a648bc3051010),(268443657,1610633638,9,0x4b9eaa5c3764cd9a3e2ada326acdca34a4cab142d68f),(268443657,1610682790,9,0x43973e5be5138453b34ecc9f665cd93a76edd4fa38558a347c8ab36a4ca3262d68f),(268443657,1611141542,4,0x50a152854595130cffe61308f6e7cbc61d3f7b95c23eb9f4c39b170c589152262850d52470b42c49a15229033c3051010),(268443657,1612714406,27,0x10e8499f8be4e13eb4789a26483324ccbb3224e6ab1eac48b),(268443657,1614811558,19,0x12e5ad123e8546a56c5acb12b08a6854cb03051997401291a20cc933226d18b),(268443657,1644171686,27,0x10e855ad8c83610cd0b20085289520cc8b32ecc9139aac4ab1e8c98b),(268443657,1677726118,27,0x43a15ab6520d84320085291620cc9332ecc8939aac4ab1e8c98b),(268443657,3758100902,11,0x53a7029d4a9426444c33242617068cc61cd83182a5aab42a50b8460409119aac7ab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(268443657,1610684582,4,0x1226c990aa6284c2b830e70685191ef0a18b9455243c2551243c246ad4ca3270b32458bc6a9384af319384893a756a658c784b33245e89526e4db834e489931624589fdbe561766cfcc7078668cec24f598ec2447342a685342c903197860a2d1e25008),(268443657,1610698918,9,0x1025c3552e7bb3e6cd13154eddefa384f91566d499464c58496a0529162168f),(268443657,1611206822,9,0x4b813e5cfb94121e17264c58b0ecd197860a1f3638228102a048951b07611d3a7f71bf84f86aa33b08e34acda932f0a185628229102d68f),(268443657,1612779686,27,0x10e4cfdf17f0b32e7d68f1344cb3224e6ab1eac48b),(268443657,1614876838,11,0x53a74d94dfd74b0af3e3ec7292384c2910a4c893448b919aac7ab126d193),(268443657,1644236966,27,0x10eac0972ffc5bc38dc5615e38ff196384d0a1f2d40a5a3c488ac903342c11e1828ccbd12acc933224e6ab1eac48b),(268443657,1677791398,27,0x43ad5b2906c29020628ccbd22ccc8b3244e6ab1eac48b),(268443657,3758166182,9,0x43972e04faad4ad8b0ecd197860a332ecc93322382281028d938122dd3a6c69ae923879d11c258b952444d2b36a4cbc286158a088c9a9102d68f),(268443657,1610635558,16,0x5ca8d69d46e589b0245cab022629c64c19a16461c9b024c08b03051004),(268443657,1610684710,18,0x43a74e6f289385c99135ebfeb2b85a142abc7270c5979f1e44dcd65120484c2136480c3b4096108f0c1435126804c211b142c253864e3cb878f1ece34b384cad12cc8b336187a30eccb93),(268443657,1611143462,16,0x172a54cb1570966048ab022623568dac67611c9c7970f20c1e1af246fe13e9c7a72e1c3342cc09342ac08b03051004),(268443657,1612716326,16,0x5c89529e58ad86db73eccd97706918726c09160ce0cb022629d9b19624e1342689968589b024c08b03051004),(268443657,1614813478,4,0x142854a0caa491c2e853a36e0c9a664c8952462850d52470b32645a15249033c3051010),(268443657,1644173606,4,0x50a0c6833244da152252854a1521cc889853060e5999324548bc2861010),(268443657,1677728038,4,0x50a0ca833224da162452854a0ca1cc909853060e59993225493c2861010),(268443657,3758102822,16,0x172254a8d69b7265cb3024558110c629c64d5e45c6c25da151c19a16461c9b024c08b03051004),(268443657,1611157798,7,0x12e5cb55268719158483a2465d18346d79f4e1850f973e5aab19144e1744883b32e8c1a367c52d1e2518b),(268443657,1611206950,7,0x4b972ffb8ac26d79f4e1978e143e5cf9f2e21c48184e280c2ecd197860a4d01d8425491f030944c593974c1031b3e3852d1e2518b),(268443657,1613238566,17,0xc604d876a9491c24aaa51c26979f5e3958a566c5cbb912b0af1c2918b4e1838f96e4dad1ea45890866e3030c0a10),(268443657,1615335718,4,0x50a142a32975248e116e8db832e851a2a44918a1435491c2d0a91481893c3051010),(268443657,1644695846,26,0x17207196385811604885062d0a9140402148142831a92fba91c22dd1b2ce8515244423c28e0818),(268443657,1678250278,10,0x10d54b973ce287c353538ac251b956e58bd491f2b0944c113164e5c31f362578f1c1e6ab12ac78b),(268443657,3758625062,16,0x5ca9532c55c2598122ac0898ad5e5cf972e46c9c3236561cb19309a326c50e128c5a71e1c3378daae7611c9c7a70c1cbb42cc09342ac08b03051004),(268443657,1610700838,8,0x172a449b0ea54a8d85b972a4d3871ea05383418b3832a04989b0e3a6ca41b0b6245835972cc899666cb93af5da152cbcfa72e8c9a70c1c7d894a051a52644bc3051004),(268443657,1611208742,24,0x40a912a4db860f0db766d79f1c9c38f2c19c1a7064aa814a0488912554d2840f0af0eb830f1ce0d19151e7c7a93d5243c28921e12345c91327ca974c587069d1942611519c2611d527c6fab84fa72e553164c383075a3c4a01011e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(268443657,1612781606,17,0x10d8cda76245380e22261d92470b42c502270c4851a2ee4db930a4409a723fa51c221689726179f369cb8f321e3c7af73e3615e38fdab53970e14f0a18a468b3324b44b336187b32e8c393),(268443657,1614878758,23,0x43b56a02a98a130cfc9f2b09f5c3c30e78502281028c333748d3322cc9139b1204e5c3940a50604149d3d54c50987598ac250d372a7c5201118704129c323269c787),(268443657,1644238886,23,0x439f22a7f96384b3c2863fc69c2216891f53bd71c251b963eccdb32544ab3224e6c0893970e5028a28302274f289130ea51384a372adcb1f1531c4e11c804044e184a3269c787),(268443657,1677793318,18,0x4365129ea923848b42ad8b94992130b42812a4f7d54b09f4c38aa72e9c7b628982062c1e3d9ef1670995a247b32e8c3b336cc893),(268443657,3758168102,23,0x439b3e3c0b528d281422a62a9385008a264aa42898b040c384d9ef1670995a247b336cc933224e6c0893970e5029418282272a70a130eab9585a16aa45a15294142617850c1a157cc7611c804044e184a3269c787),(268443657,1611223078,7,0x4997265c4975993a344a66cac3ff136134d0a9650605144e1979f36802194e5c788972d5589eecf997460d281028dad1e2518b),(268443657,1613303846,17,0xc66c3911a9446c21978e401042b14acd8b93125c6dee470a72e5978e14510044e18423161c7cb726d68f522c499),(268443657,1615400998,7,0x12e5c09f193061c1140814264cbb9265dcd9587fe2ec2693975e7d78e4e18d9928a0c0a401042d123d18b),(268443657,1644761126,27,0x10e5cf9f2e04c7138530608a040a1c7c4c997fdcde15e385085e7d6891e1e6ab1eac48b),(268443657,1678315558,7,0x49972e4f171584ca830bc70a1e225aa8131c5614c1820e502052d1e2518b),(268443657,3758690342,7,0x12e7cb812e6384c2d9c4e1c663b0b92265e182918b1b4c18228102870993125c6932f1b99c3adc8e1226ccb42a9cb9614bc73c3051386401042d123d18b),(268443657,1610619314,2,0x50a0f0c144449010),(268443657,1611141554,2,0x4b96b448f442918b),(268443657,1610684594,2,0x12272e1cb47894429106464d008),(268443657,1611206834,2,0x1265ad1e88509402118b),(268443657,1611143474,2,0x50a0f0c144449010),(268443657,1611208754,2,0x47908852d123d1064021187),(268443657,1610684834,2,0x44a74e9d56a5489b2e8892214510044419193),(268443657,1611207074,2,0x4b96b448f442918b),(268443657,1611208994,20,0x102d6553584d22248850284903200411e18),(268443657,1610619316,16,0x1060dc60618142225001),(268443657,1611141556,16,0x1060dc60618142225001),(268443657,1610684596,1,0x48934e453b448538346d1934244c984021089),(268443657,1611206836,1,0x125008462d089),(268443657,1611143476,16,0x41b8c0c302845001),(268443657,1611208756,1,0x13644892aa3ff89584bae0cbcf8e7068ca12229e14303d0894021187),(268443657,1610684836,15,0x1069d3befcf9b2e848a32605689),(268443657,1611207076,1,0x4b932e5d4c592b0f18b384d3c3052895148489b328020f462d089),(268443657,1611208996,4,0x418706e7289385c9931aa23e1aa5da164819a15284568f0e25001),(268443657,537956758,27,0x10e849819430b83066ab52ab4289665c83324cc8939b468d9a6c091820575445c34ec6088184c302049a972a46f58fe9830907860f3b3eecd1956282a326ac48b),(268443657,537958550,24,0x17af46bd02d5a934144e112e0c9b14c0910b553e7616c5c92020a05083e1871680e08381069e1e),(268443657,537972886,8,0x172c5096e8dca16e853e2c48d1e936a8f3523848a3266d40a16e0cb834f0f281261010),(268443657,538022038,27,0x10e6c881c230d8a6023099aa02309a3d7aa80ec239c197879c1a302158a0aac48b93271819c2e0c191155a955a144b324cc8b32e8c593),(268443657,538480790,26,0x5ca15bfc97c25c8489754696116e8da02021d0a249833e2cf8fbe1c7a03820e0418),(268443657,540053654,26,0x172b57a0cc8b2204c937a1fe4be120cc9132e9833e2cf8fbe1c7a03820e0418),(268443657,542150806,8,0x172c5096916461522519316e8dbe1ce8512347a5d2644919316a053834f0f281261010),(268443657,571510934,8,0x50a162e43a51230a9122df0e7428f1a664c9119b2ef5549d8473c3ce0d0b50282a81261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(268443657,605065366,27,0x43a126ab52accbd22cb4289402083322cc9139b22c5549184cd1e6a470917064c4a1c8080856282a326ac48b),(268443657,2685440150,25,0x5c91021d8ef1670bb3669891264148b136285087dd2ce1746c5b3264889a4041489107a03820e0418),(268443657,537958678,30,0x58b14e9d3befcf97364a2e300b842d12a8c393a74a9df7c7cb9636c09312644c90af5d187274e1dba7b2406160408994e18392a1fe506120cc913be6cbbe3ef873e2c69e18),(268443657,538480918,26,0x5c932e822481848ba24284cdb2c6fbf3ed4b9522163d43018434a1cac52d0a2518717439440c245d1236e0cb820628589752406116e8519746c957ad7403610c1ffca0c25e5c64c1918716e853a364883e3ef873e2cf0c1e),(268443657,537974806,8,0x58a17253a147891ab57ad54da585993365892814f0f3834e0ca81261010),(268443657,538023958,26,0x5c8d5e9ffb258495f365d1930f22a806c22270a0cf8b3e3ef871e93389180c3789180c2f920614e5c39f2c18e240c23a8240c22968512e0cbc3ce0418),(268443657,538482710,30,0x58b08080891032b8ac2e89101542c7752584cba36e8512404043e3ef873e2c69e18),(268443657,540055574,26,0x5c8d5ff957c29c297464c3a6ba51b0a70a1c33e2cf8fbe1c7a03820e0418),(268443657,542152726,26,0x5c80e08381062450b14b24615224cba364901011429d22641d129c19d1b14f8fbe1cf0c1e),(268443657,571512854,24,0x102d2abd4f2c4ac24d8112c3853024e0d10bd5527611ca053834808281221e1e),(268443657,605067286,8,0x4db142843a52470a52a1d9932444cce4d7a1d4f8d85b97267dc192c9c386787a50e5028c05b0a4ca83025010),(268443657,2685442070,8,0x50b136843d69470a52a1d993241548932466deb55367613639e1e706940a0ae0ca81261010),(268443657,538497046,16,0x122e58b10e4579552b095ff22b0977c7df167449d1b141d48b32b429a3c26f5a556959b1628b3024e0d3c3c61008),(268443657,538546198,30,0x162c4d874c0461a60670ab36285cb97599129a02b0be1c593864a55397362918b0e154893222448b8a030ab162454baa02308b97fc0de15264da916265ba36a85a8122843e3ef873e2c69e18),(268443657,540577814,25,0x17204891632b8ac2e893e1c685291624858a0ca44615225d1b742893e2c69010107a03820e0418),(268443657,542674966,18,0x328172c3291185489746ccba1479c18106a448b171d1e34284a010c0c10),(268443657,572035094,8,0x58b9425f7525845ba36f873e2ce85123c6a5deaa93b08e16a053c3ce0d281261010),(268443657,605589526,8,0x16285c9b41947992470a52a1db067c7db172c4829e22a44999336726bd53e361aa71b0973e5834a1cf0f05461d40a16e0ca81261010),(268443657,2685964310,8,0x50b136858b92ed8b746cf1a241548932464dabd5367611c6de1e706940a16e0ca81261010),(268443657,537958790,16,0x172c53a74efbf3e5cd928b8c62e10b44a93a74a9df7c7cb9636c09312644cc64c19f0e7c58d1ebd4ed651ad8599736e0c936044b3024f0f383461004),(268443657,537973126,11,0x4d814ecb9aa9670ab14ecd1b32c0c12a76a51a5628db030c091121475991c2450104a5520608169db946958a22a4cab3625193),(268443657,538022278,5,0x439726f7f8b385e183cecd3b3eccbd12acc899364e9d3aad4a912f7ad5491d8490eb16997f4a585d9f6c5cb1232f0c1ebd4dd12be5dd183cecfca1cecc9a5628da3262d689),(268443657,538481030,31,0x5cbd7a0464c1825ab4d941e1562c538326d8122038b407f25f243c227b8dfc22cbc9e490f089762cd847065c103462c588c9833e1c802197c5883c30f8d1e),(268443657,540053894,16,0x172c5aa7449b0224a1dac69670b0224958a52245d1624499b33193067c39f16347af5aa7272c49c22518b26c08b8326cb3024f0f383461004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(268443657,542151046,18,0x10e9b2814ec52ca585489338248e17064c1708698102335958a594b0b022658182171d1e7460d2b1415589362e5cbaad4ab32e2968566444a316ccd93),(268443657,571511174,18,0x4381369d3632a48e1951130b60cd8f162a5c8ab36ac509a2c48a52a9032d121425ca74efbf3e6cbb0228021e606080b9755a955a144b336cc8b32e8c593),(268443657,605065606,19,0x12e5aab6f944e17c78fd08142ab52accb9208f0f18c592b0b8304283324e4c312044c8e14b4289a15ab6480d8432008f0c1ea45883324ccbb3226d18b),(268443657,2685440390,23,0x439b0355c5c34ece34b384cb03049a912a428a021548a52a102d3b74ec6152384c302048d2b14b4291526559b122e5cba1171549c344c95401083324cc88a5a144b3368c593),(268443657,538024070,26,0x5c81268aa48784aa2487848e519386fbf3eccbb336489ad0a2423832e0418912205c50985685093830a1319306401043e3ef873e2cf0c1e),(268443657,538038406,27,0x4393265e2c958453b34e0c083355a955a144b32ecc933224e6c8b1552461336aa6d2c2caa7d2c354c9616c18b963e49e1e7064c4a348020856282a326ac48b),(268443657,538546310,24,0x5ebd7a0464c1824baa33b08b502540a107c71693025f248784dcebd7bb8dfc27cb06aa33b08e566c5d04878558b14b428412e0cb81069e1e),(268443657,540119174,26,0x172049872a5389c23a8949c2289d36245193566c5ad0a2423832e0418912205d28985685093830a1319306401043e3ef873e2cf0c1e),(268443657,542216326,18,0x10d94d81524461706150a112243a30290080816453e5247091566d49930ac5291024d0b9755a955a144b3368c5b32ecc893),(268443657,571576454,27,0x439b229708c36a9488c24aaa48c268f5eaa93b08e7879c1a30802080aac52b122eac9978b82e1b8a170d65c19f161ce8d1e506052008216890b44ab322cc9332e8c593),(268443657,605130886,27,0x43ad5abe58ab84ae570d85f0e3ef0c063cccbd22ccc8b3244e6c89d1bfa88c2f8f967860f5520d8434a1c8020856282a326ac48b),(268443657,2685505670,26,0x5c912205c50985685093832b16245464c1900410f8b3e1c7a049872f2a09c2e890a95c9c4e11ce851b274e9b1e65470952445193566d58a16b4289706423c3ce0418),(268443657,537975046,7,0x53a74e04de51270b93225285086d8102446252992130924042316089c3270a5d193),(268443657,538024198,23,0x438b171815c210ad9c69670995a242b336cc933224e6c4809130d381c130df7e7cf39306ccc0889848cb00984a844e184a3269c287),(268443657,538482950,26,0x5c8d1a8551a585d0a248080709754361a175496124808240a1270a0cf8b3e3ef871e81368b12294aa40c94385a342a549c2e85122bca24e122b4289706423c3ce0818),(268443657,540055814,19,0x11e3c0906170e520b84b4830b8591624b44904810305a166d3c3ce0d18a26483322ccdb3245d187),(268443657,542152966,23,0x10e24c689868caa8984acc889866944c2548898c39010089c3270a1e85ab4f0f18a46883324ccdb3228c393),(268443657,571513094,23,0x43a1175c45c280205a25483324ccdb3224e6c4a2a922612a89226122808044e184a3269c287),(268443657,605067526,7,0x53a6ca024389853064a14216604091189368caa8984aea8898693224dcb152225010089c3270a5d193),(268443657,2685442310,23,0x10e845b38d2ce132b4485401083324cc8b3364e6c4a3aa2261234a5484c249b962a808044e184a3269c287),(268443657,538497286,30,0x58a12dd1b942dd0a7c5891a8b126c56b615246c2f8b1a62648a72e5518b12183c38d1ed5a566c53e34d89172c9b2906c2d89160c2e4cb96a9d1a146cca3169c3075a242a00841e18)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(268443657,538546438,22,0x172f5eb56a1ac715853060eac59b14b92380c29820648e030c091d84245912030854c1d3040c2891f1d4a5deeea7f09f94385ba36e0cba1448d18b16ad5c91584512b595c561151ff6d2c28c5876c1895f2e6ccbe3ef8d3c30f871e),(268443657,540578054,26,0x172846cae1b086401084baedcba30e2dd1b25423200938310744853e2cf8fbe1c7a050b32ef7753f84fca1c2dd0a5a144ba3649891706423c3ce0818),(268443657,542675206,18,0x10195ca1625f7525845ba36648be1ce851e977aa7d2c27e50e16e8db832e853a3c60d04b9162b5889c3170e56cb9c594b0ba346e89532b44853cc08a008c0c10),(268443657,572035334,17,0x4063363a2487863d8b4f0f18eea4709a566d58a2e2c34a8938518b0e252852a12e5ab4a9dbe3e3958b362a36570d8433e1cf8b1a60490043cc0c10),(268443657,605589766,18,0xca04d8f3242610f1db174c1db1e0c261c7a3ad296133548b63c5d2955a245a50e90305085ae458ad62270c5ca87b3c62ce132b448560450043cc0c10),(268443657,2685964550,26,0x5ca11b2b86c219004212ecd8b2c0890136cc8b746c9508c8024e0c41d1214f8b3e1c7a04d87458914a545a40c94385a1465f752b845ba14e8d9524c79449c3df28e11764d9522b4289706423c3ce0818),(268443657,538040326,23,0x438b675c59c2656890b7acbc3144c9e6e59b9f2accdb324cc8938931a261ad4a44c5098451a7860f4c909849201026316089c323269c287),(268443657,538548230,30,0x58b1363467c38b5320784356644a98c8c34c656114f8fbe1c592954e5d3860e802055224c888d1a4465098452010942840f22ea86c2802089c2833e3ef873e2c69e18),(268443657,540121094,23,0x10ecc58f631609c39624e134f0f1840203045a144b33744cb324cc8939b12b52914dd1b1469e183d2a42612534a2612c804044e184a3269c287),(268443657,542218246,23,0x43b569e1e3148d3336cc8b3244e24c6898644e7878c4c509845461c80409089c323269c287),(268443657,571578374,23,0x438936f1c48984758905122617c3851a7860f4c48984b0940202270c9c2878b6ad3c307b5cb1c2696890b44ab322ccdb3248c393),(268443657,605132806,18,0x436536240b8d8f28302034c9098530608269ea923848a52a9cba70c942052c1e3d9ef167099666d9915a242b32e8c393),(268443657,2685507590,23,0x10e2c59b8aa4e140204d13210ad9ef1670995a242b336cc933224e6c49162c5cb8a130be1c78d19153a8284c22a6384c239e1e30804044e184a3269c287),(268443657,538562566,10,0x1026c355728289c2e0c98b15e554ac257fc8ac25dd127c7dd1b32f8b3a3078d07562c4c88726f76f9584fbc3ce0d19566c5985a252870a126dc8761cdaa594b09222acd9954685c9975991299b2b0be3e59d1a4a55386369cb99462c39e40102a830a0488),(268443657,540643334,17,0xc66c3445030c8917bb7d1c27c53834f0f39366025288b85004102e4cb9772b32257225617c38b3a3479418369cb8a4e19004108c5870b22e58b912b0be1c68f0a726148b5220499),(268443657,542740486,30,0x58b136d5a8795c561ca66f0be3e393974a553860eac59b14c8920081548932229489691646152245ba3621d0a24f8fbe1c69e18),(268443657,572100614,26,0x5c9122e289c2ac58a131b8b86c21900410f8b3e3ef871e81361c8bd6cfab369032a1c285a50e161deeea3b08eb67d59b56285ca5c9830eca8270ba24e8d8a462c3ad0a2423c3ce0418),(268443657,605655046,7,0x4d81122b596daa8e136a4c914e5ca865029418112252e4c19e1e1c6154c509853061c29008082604b932ee7171587fe1bc2f8f8e3c9cba52a9c31b32a0c0a10b44a5081518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(268443657,2686029830,14,0x17204d8f0ef47a973b0973498b2b142c34c709853060e261ae937bb98ec258cab36a8d0a16b44a40c9438509365aeaa43b086461c5a814150045024418b16a246ac9cb870ab830a6449f16401043e34f0c1e),(268443657,537958802,2,0x509cb873c3c6111244291064041193),(268443657,538481042,18,0x4381721429cb870a0c79818202d102),(268443657,538024082,2,0x12272e1cf0f1844291064021193),(268443657,538546322,6,0x40850ee4e5438f28302d4091421102),(268443657,538482962,10,0x10e042857272e1c79818249c286201d102),(268443657,538548242,2,0x47908852d12151064021187),(268443657,538024322,2,0x44a74e9d56a5489b2e8892214150044419193),(268443657,538546562,2,0x44968852d1215106401118b),(268443657,538548482,10,0x428702f262d38f261c113850e19102),(268443657,537958804,1,0x4d4225085),(268443657,538481044,1,0x4d4215089),(268443657,538024084,1,0x4d4215089),(268443657,538546324,1,0x4d4215089),(268443657,538482964,1,0x4d4225085),(268443657,538548244,1,0x4d4225085),(268443657,538024324,1,0x4d4225085),(268443657,538546564,1,0x4d4225085),(268443657,538548484,1,0x4d4225085),(268443657,1610650006,20,0x142c50b10e9640c2a44bb362cd332648c91a7564c0c8b84cad1216ce303384cb3365d18b68589b024d0ab02241e18),(268443657,1610651798,8,0x50a1626eb48b85a950aa449922526d4a1412443c2cc992706940a70648950af0a281261010),(268443657,1610666134,11,0x14e9c0a7375445c2d4a852ea44886040911916297552584918404251a10ac52b126d193),(268443657,1610715286,27,0x10e4c9c60670b83020cd5c65570955a144b32ecc933224e6c881c230d8aa02309aa602309929469f502584915e60470917851c1a7064c0856282a326ac48b),(268443657,1611174038,8,0x50b13686a88b85a95221548932524cda942846923849112a15c1a50285b832f0a281261010),(268443657,1612746902,16,0x17245887449a916c089912524d3c65270a3164d8125a144b832c08b02861008),(268443657,1614844054,5,0x4991024b83240c0ba14195066449b83448c58a1aa82e16a548997860a202021689),(268443657,1644204182,16,0x122e48b10f2c49c24d81234ac58a6045a155a14a09a7564a316b4485a2549b024c08b02861008),(268443657,1677758614,17,0x102850653248e16c19b176854b332648a49a15248e1248c9bc28a050b70654093022e3030c0a10),(268443657,3758133398,16,0x48b9621c8b18b4ce1766cd30242981126a459928264d5a78caae126c09155a144b832c08b02861008),(268443657,1611174166,20,0x58a162824881863cc881843b60cd8b968f2a40610ed42b52ed0b152468899af56b270c143c5817170859b632809c26b1819c36ab80ac228de58c184d19128c5a70c9c2872ec09342cc08b42a41e18),(268443657,1610668054,18,0x409b0e8507860a33224eba52a9cbc62c9c323261c2d852654181222e3030c0a10),(268443657,1610717206,17,0x10e6a248186e53d51030b52a5dc9b28651240c2e4c9881c470b19604709528a4ca830204b1a7229811c221c9836656894a553970a1e3d79366db8346043132d4a157e7d99b5a242b32e8c393),(268443657,1611175958,24,0x1024d5c55270955a144b832c093022426d0a9412443c2e0d124a1dc192a4540a0a808281221e14),(268443657,1612748822,16,0x122c5ca6c095126c089432264d38f6a8289c22999b2eb42a30e4d81112e0cb834c09302861008),(268443657,1614845974,8,0x1428589bad2a616a542a912648949b521d0a0cc91126943950af0a281261010),(268443657,1644206102,8,0x142858a10d8ca92385a166a5d2852a1d99322689149b521d0a0cc91126943950aa04bc2861010),(268443657,1677760534,8,0x50a1626d0a52470b3264aa976a542a912648949b521d0a0cc91126943950aa04bc2861010),(268443657,3758135318,8,0x1428589b435a51c2cc9926a542a912648949b521d0a0cc91126943950aa04bc2861010),(268443657,1611190294,10,0x1024497064c4355732289c396256132d0ab022c09147060d07562d68512428589b42c4b542dd1b344829928a04a020a0c08)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(268443657,1611239446,7,0x136e4aa0a0308a98e0308eab2aa0612a9cb863122c58b8a030cc701872c40c3934061726c8ec901849272e98b061c68c8a7860a5cb12f281ac3560512c2d8b17c658309525cc08e123740de1ba07f09f4e5c35501d8471b34a4ca8145141810264cbb9265dd03386e811c246680ec238d994e5d29528a0c0a4e1842d121518b),(268443657,1613271062,17,0x4063426d8a088a1e1a511708b972dd1b148c58724682945225c183222e3028c0c10),(268443657,1615368214,18,0x101950b13682892385a9522154893251c183422e3028c0c10),(268443657,1644728342,20,0x40b1428318f2a48e10ed42b52ed0b152248d089122c43cb1270b022d0aad0a1da166048d2b16284a01041e18),(268443657,1678282774,18,0x406542849a92470a8142c8b832a0498a11e6491c21db1768548b60cf0c142c22e3030c0a10),(268443657,3758657558,20,0x4881222d8ab632c57c2c091a2ec089968583ad0ad0a8a2026c589b4286a891865ba36a858aaa5da9524442a91268ca02021e18),(268443657,1610717318,4,0x136e55e51270b932465549c3cca4e1238caae17244c953122c58af56b3324449b2b87857443c24718d9c2cc893beecf9b2e68cb42cd0a8a4819e182826448a974c5618c38b252a292063090a2d1215008),(268443657,1610731654,19,0x12e5c05562e577e7e664ac2cc8974819a166854a19a0a270b83260d04502052d0a264c9978b256114ecd383020cd56b113066859a042944c955a144b324cc8b32e6d18b),(268443657,1611239558,21,0x1362408898e183c239a16502832830a458829725543c28921e172648cb1ab8658d1c24559b526558a16610086850209817225493746361aa33b08e706940a16e0c960c62cd132d48bc30516891094205),(268443657,1612812422,17,0x10d8cd445030d288b84448914fa491c249c1a14e4d9840212140815489322e5dbb0ea0652b58420a34e4c291065f9f665d9925a144b3368c593),(268443657,1614909574,18,0x10d94d815244615429c18112243a14610084850205914f9491c245499566cc2b14a4409342e5d5df157095665d9915a144b3368c593),(268443657,1644269702,19,0x4b9702e30513872a09c2e891a3162bbf3f9344e16648ba40cd0b1a7861a1528b42845020509ab5604bc54170e588b84b6588b84d28302842d12902052944ab322cc9332e6d18b),(268443657,1677824134,27,0x10eb564d02a386c3372906c2154091421e181c9020628ccbd22ccc8b3244e6c8891aa205c2d0a967860a5d50d8434a1c8020856282a326ac48b),(268443657,3758198918,27,0x10e4c99b531645c2e0c1440102d12a20cd5df1570955a144b32ecc933224e6c8b912a54a7d3696125cb68e12258a867069c1931658b52a46d529118493b3465e18288020856282a326ac48b),(268443657,1611255814,25,0x4d81721c68fad22e12ed0a96a641b086172e5ff8b38717d9c27ffd51c3abe8e13e44da72e94a8a4e1918b0e51c1811221c8a91e664ac332256122acdb8345cb252a29206485059840212870816043b92156331586644ac244d342cd0a8a4818a55a255c917850c075a1422916a4409),(268443657,1613336582,17,0xc66c0b888a1e1a511708b972e32889d8477fba386b9f2c9cb9b148c5a70c1ca383022443911eb32257225619913b08e2c5d59b706850b30804240c943a428102c8b102e439512b0ca89d847342c903072811685726cd0a522dc985220499),(268443657,1615433734,7,0x13624089165ffbb785499375cfa72e5540a0ca0c08292ae98ac22a30eb92a70a4c38c2428190080826044932e5dca1586650ec239912a4e891a362939732f0c252a5138610b44a5081518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(268443657,3758723078,4,0x4d871ee458f2b1b95c3cdc8e12269754ec2ba27612298b0e566d4992e5558a3090a0617725505098454c7098474a9c2930e0c62458b18dc561b912b091c663b0cc89d8488e3465a1668545240cf0c14462c38987224476f26e5cac332e7611ce0d2b3664b174a545240c6121416b44a50e15008),(268443657,1610652050,2,0x50a0f0c144449010),(268443657,1611174290,2,0x50a0f0c144449010),(268443657,1610717330,2,0x48914e9d3b245c99365c49844290084449193),(268443657,1611239570,2,0x4a462d70e44290084449106),(268443657,1611241490,2,0x47908852d12151064021187),(268443657,1610652052,1,0x4d4225085),(268443657,1611174292,1,0x4d4215089),(268443657,1610717332,1,0x4d4215089),(268443657,1611239572,1,0x4d4215089),(268443657,1611241492,1,0x4d4225085),(2415919113,1610650006,11,0x14e9d3491030b020ecd12766489ba74eddba1aa20616a54a383068cb020488bf365d193),(2415919113,1610657942,8,0x1428548b7f9445c2cc99b6a5c29522e0ca81262858a10e4a9122d99324648bc3051010),(2415919113,1610715286,11,0x14e9d3b1ca48e130ecd125625d99226e9d3b76ee2892385b16aa15a9528e0c1a32488bf365d193),(2415919113,1612746902,8,0x142858a1629a892385b162eecd9a664c9192252831a0cc91370648bc2861010),(2415919113,1644204182,8,0x142850635da166a5cab32648894a1525d0a52470b8344919316a051522a04bc2861010),(2415919113,1611174166,20,0x58a162fea88185a952eecd9a2266bd9c60670997e6cbb42cc08b42a41e18),(2415919113,1610659862,7,0x53a75e2dc81cd28e1706540910c08186a50295226e9d4954470b02051b9622dcaa70c9c2bf365d193),(2415919113,1610717206,7,0x53af4ebdce74470b93261a142c44a9ba6c6a6aa2384a372c648a70adcabf365d193),(2415919113,1612748822,7,0x53a76eddcd944b0b02051c183465b96245e9d36361d9a7260cb0204493f2e6d193),(2415919113,1611182102,8,0x142850b7ca48e136e0d1270648a81262850b162fa892385b16aa15a952eecd9a32488bc3051010),(2415919113,1611239446,27,0x10e3c7af5ee48b60170d301b846885629d9a5625d9930d0a162a1828bb9565540c256b4cb0184b270c165a814a04883122c587668c89932ee80ac301c3e1af032ae100002a29000045c9c644ab22498b061cecd0a332ad809c2ecc9ab603b08e50284cb01b846c9976c05619a03b08e76685199a26bcd01b86681bc3034b6100004c49000023a9c648d3122a4ca8142630e2c94a8d4e182887860a23161df97),(2415919113,1613271062,17,0x1018d0b17e82892385b16245dd9b3451c183222e3028c0c10),(2415919113,1644728342,8,0x50a0c63d0952470b42c4a28d0ed42b52e54894a1425d2923845a814e0d1250248bc2861010),(2415919113,1611247622,5,0x102e43bf558b93245295369cb878f2234a589170800022e48000051ce324c48b83269b952cb8709b38d2ce133aa22e16a548ab1229f9b2e8c38b4818c2428121df892e34a5891708000262c800001d4e324c48bb3269a152cb8709b38d2ce133aa22e16a548a81229e18289c31b4e5c3a5b95da166a5ca54bf129185c349c2e11ca04b83419c195028db72e59e1430551871680208),(2415919113,1613336582,4,0x1724d990ac51b16a6df389384d8db77e3dab938655cdc236936245834d8d8b4b619a12000095c40000c648b2e1c9030d0a8c39734ac52b362c4d132c65c8bf1e74e2a000049c100006364493161c1968dacc895a88b86944dc234b240c151872ee0d0a16e44b936648988f22d949c28c5898a343a40c902bc3051008),(2415919113,1610652050,2,0x50a0f0c144449010),(2415919113,1611174290,2,0x50a0f0c144449010),(2415919113,1611239570,2,0x12970e4429106462d008),(2415919113,1611241490,2,0x47911a5524448d165c38c221480417461d106),(2415919113,1619005846,20,0x142c50b10efd2c81855891e2dd9b34cc99232469d98194f099b0ecd3b326d18b68589b024d0ab02241e18),(2415919113,1619007638,8,0x142858a162fd2c8786a683c2a05091eecd9a664c9192252854a16f3443c26d993245540970648bc2861010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(2415919113,1619013782,11,0x17edc8562a48832ac48f91628f34a3848a02061d9a10ac53b32ac4ab1e6d193),(2415919113,1652560022,11,0x5f916e9688c2e0c1a10ac52f1cbc6ab123e44faa93b08e923442b14ac4ab1e6d193),(2415919113,1619007766,21,0x5ca152843955030ccb01853860a1d99324588b5a78c0ae126c093832158112062850d92030b32649a166a148bc30d0814),(2415919113,1619530006,7,0x12e5cf973ce347c353694dc2513160d14ad4d663b0948c592954e1828e143449b972ed289c22978e4e184af1a9c2bf363d18b),(2415919113,1619015702,8,0x50a1624dfb1421d52b5853854e1978e50283b32648d0f726c4992252854a16f3a51c26d99324a049570648bc2861010),(2415919113,1619073046,26,0x5c9122c5fb49030dc5018578e1a3dd9b322454f9d03ed619f2c06e11a9c2bb328c99b0c1ea81ac2fcd8f943a7d301b846d9a60670997e6c7aa1ca048a1052ddf9126e280c2bc70d14a63923018578e0cb428d123d18727239240c225d0a36e0cbc28e0418),(2415919113,1619531798,8,0x50a162858bfdd2ce1eea6b0a814247bb36689192252831b7cb68e136e0d2814548b832a04bc2861010),(2415919113,1621104662,8,0x50a162c50877e5651c36ca8e1129c2af1cbc6a70c3c3bb36cc9913464914a1418b32645c19706893c2861010),(2415919113,1652561942,8,0x142850a52470b326a05491aa04917068918a142c31d92470b42c55993344493c3051010),(2415919113,1619537942,7,0x4b973e5a9b0ecd393065408143849b972e5289c2a040914bc7270c9c2bf363d18b),(2415919113,1619595286,7,0x12e5cf973ec587668cd048185c993039408143449b976e5da48185408149c2af1a644bf363d18b),(2415919113,1621626902,17,0x406342c50bf2e5a814269651c2a448b1e49d9b3451c183222e3028c0c10),(2415919113,1653084182,7,0x12e5a996a050812bc6a70a3e5cf9f2e04a693866389c29c30520a040a1c344bf1e6d18b),(2415919113,1619015942,4,0x50a942a5087152850ecc9922c44a98a1435491c2cc99268588b42a902bc3051010),(2415919113,1619073286,7,0x5f9b3d744385030d964e030996a44abc3052680ec2105270c382ada4d030a508146a9a7455349c29429525ca24e122369b2b890e061d52030856855b066810a16766893922e4c19126e253a76edc0e09875811c2d0a947060d1924442270cbc7270abc6bf363d193),(2415919113,1619532038,4,0x50a152854595130c7b950f0a61c3d3070d1ed583c29468f4a1d2060a589152262850d52470b42c4920568548bc3051010),(2415919113,1621104902,4,0x142854a0c6db834e4d99664c9162262850d92470b32649a1622902bc3051010),(2415919113,1652562182,4,0x50a152843996470a60c1d9932258918a0c6833244c8b42a902bc3051010),(2415919113,1619538182,7,0x12e5a997631289c2e48907668539306449b972ee289c2bc70a4e144bf363d18b),(2415919113,1653084422,17,0xc6050a1515444c31ee551c29870f4c1c347b56470a51a3d28748182962461a140856e3028c0c10),(2415919113,1619081222,25,0x172049b54d944d52170856c19a152c49c91764cdf153585d9b34a05091122458bf1e5289c2bc7074819a161eecd9a14d0aa40a25008085205bbf21547a592b0d250b8589522157061c2aae248b842d12ae4889461c79391d5256114e449b7069e1408e0418),(2415919113,1652627462,9,0x1014c78f22543eee270937e6cd189c2978e485030f94d270af1e1e3a40cb47a50e14684b96ad369078594e5c39b062c1d99324fc79b8d3a2270a3c3f150d867f151b846a70a9c7870d2871a5028a2008a0c08),(2415919113,1619007890,2,0x14283c30511934449010),(2415919113,1619530130,2,0x4b96fcd8f442918b),(2415919113,1619073170,2,0x489159b164449e14126110a4021106),(2415919113,1619532050,2,0x50a0f0c144449010),(2415919113,1619597330,8,0x4285721566c5831424a04a83029002),(2415919113,1619597570,2,0x119746a963b0961e391874419004444910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71)
end Cert26
namespace Q6TwoAxis.Pair26
def Pool32790_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool32790_04 : pool 32790 false 4 = Pool32790_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool32790_05L : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 12], [0, 3, 5, 6, 17], [0, 3, 5, 6, 18], [0, 3, 5, 6, 20], [0, 3, 5, 6, 23], [0, 3, 5, 6, 24], [0, 3, 5, 6, 27], [0, 3, 5, 6, 29], [0, 3, 5, 6, 30], [0, 3, 5, 10, 12], [0, 3, 5, 10, 20], [0, 3, 5, 12, 18], [0, 3, 5, 18, 20], [0, 3, 6, 9, 12], [0, 3, 6, 9, 20], [0, 3, 6, 12, 17], [0, 3, 6, 17, 20], [0, 5, 6, 9, 10], [0, 5, 6, 9, 18], [0, 5, 6, 10, 17], [0, 5, 6, 17, 18]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool32790_05 : pool 32790 false 5 = Pool32790_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool32790_14L : List (List N) := [[7, 8, 11, 13], [7, 8, 11, 14], [7, 8, 11, 31], [7, 8, 13, 14], [7, 8, 13, 31], [7, 8, 14, 31], [7, 11, 13, 14], [7, 11, 13, 16], [7, 11, 13, 19], [7, 11, 13, 21], [7, 11, 13, 22], [7, 11, 13, 25], [7, 11, 13, 26], [7, 11, 13, 28], [7, 11, 13, 31], [7, 11, 14, 16], [7, 11, 14, 19], [7, 11, 14, 21], [7, 11, 14, 22], [7, 11, 14, 25], [7, 11, 14, 26], [7, 11, 14, 28], [7, 11, 14, 31], [7, 11, 16, 31], [7, 11, 19, 31], [7, 11, 21, 31], [7, 11, 22, 31], [7, 11, 25, 31], [7, 11, 26, 31], [7, 11, 28, 31], [7, 13, 14, 16], [7, 13, 14, 19], [7, 13, 14, 21], [7, 13, 14, 22], [7, 13, 14, 25], [7, 13, 14, 26], [7, 13, 14, 28], [7, 13, 14, 31], [7, 13, 16, 31], [7, 13, 19, 31], [7, 13, 21, 31], [7, 13, 22, 31], [7, 13, 25, 31], [7, 13, 26, 31], [7, 13, 28, 31], [7, 14, 16, 31], [7, 14, 19, 31], [7, 14, 21, 31], [7, 14, 22, 31], [7, 14, 25, 31], [7, 14, 26, 31], [7, 14, 28, 31], [8, 11, 13, 14], [8, 11, 13, 31], [8, 11, 14, 31], [8, 13, 14, 31], [11, 13, 14, 16], [11, 13, 14, 19], [11, 13, 14, 21], [11, 13, 14, 22], [11, 13, 14, 25], [11, 13, 14, 26], [11, 13, 14, 28], [11, 13, 14, 31], [11, 13, 16, 31], [11, 13, 19, 31], [11, 13, 21, 31], [11, 13, 22, 31], [11, 13, 25, 31], [11, 13, 26, 31], [11, 13, 28, 31], [11, 14, 16, 31], [11, 14, 19, 31], [11, 14, 21, 31], [11, 14, 22, 31], [11, 14, 25, 31], [11, 14, 26, 31], [11, 14, 28, 31], [13, 14, 16, 31], [13, 14, 19, 31], [13, 14, 21, 31], [13, 14, 22, 31], [13, 14, 25, 31], [13, 14, 26, 31], [13, 14, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool32790_14 : pool 32790 true 4 = Pool32790_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool32790_15L : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 31], [7, 8, 11, 19, 31], [7, 8, 11, 21, 31], [7, 8, 11, 22, 31], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 31], [7, 8, 13, 19, 31], [7, 8, 13, 21, 31], [7, 8, 13, 22, 31], [7, 8, 13, 25, 31], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 31], [7, 8, 14, 19, 31], [7, 8, 14, 21, 31], [7, 8, 14, 22, 31], [7, 8, 14, 25, 31], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 31], [7, 11, 16, 21, 31], [7, 11, 16, 22, 31], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 31], [7, 11, 19, 22, 31], [7, 11, 19, 25, 31], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 31], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 31], [7, 13, 16, 21, 31], [7, 13, 16, 22, 31], [7, 13, 16, 25, 31], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 31], [7, 13, 19, 22, 31], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 31], [7, 13, 21, 25, 31], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 31], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 31], [7, 14, 16, 21, 31], [7, 14, 16, 22, 31], [7, 14, 16, 25, 31], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 31], [7, 14, 19, 22, 31], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 31], [7, 14, 21, 25, 31], [7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 31], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 31], [8, 11, 13, 19, 31], [8, 11, 13, 21, 31], [8, 11, 13, 22, 31], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 31], [8, 11, 14, 19, 31], [8, 11, 14, 21, 31], [8, 11, 14, 22, 31], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 13, 14, 16, 31], [8, 13, 14, 19, 31], [8, 13, 14, 21, 31], [8, 13, 14, 22, 31], [8, 13, 14, 25, 31], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31], [11, 13, 14, 28, 31], [11, 13, 16, 19, 31], [11, 13, 16, 21, 31], [11, 13, 16, 22, 31], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 31], [11, 13, 19, 22, 31], [11, 13, 19, 25, 31], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 31], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 31], [11, 14, 16, 21, 31], [11, 14, 16, 22, 31], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 31], [11, 14, 19, 22, 31], [11, 14, 19, 25, 31], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 31], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 22, 28, 31], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [13, 14, 16, 19, 31], [13, 14, 16, 21, 31], [13, 14, 16, 22, 31], [13, 14, 16, 25, 31], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 31], [13, 14, 19, 22, 31], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 31], [13, 14, 21, 25, 31], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 31], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool32790_15 : pool 32790 true 5 = Pool32790_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids32790 : List Nat := [27113, 76265, 535017, 4205033, 33565161, 67119593, 2147494377, 2147551721, 2148010473, 2149583337, 2181040617, 2415921641, 92393, 551145, 33581289, 600297, 4270313, 33630441, 67184873, 2147559657, 2631913, 4729065, 34089193, 67643625, 268970217, 2148018409, 37759209, 71313641, 2151688425, 100673769, 2181048553, 335554793, 2214602985, 2148075753, 2149648617, 2181105897, 2415986921, 2150107369, 2181564649, 2416445673, 2153777385, 2183137513, 2216691945, 2418018537, 2248149225, 2449475817, 92521, 551273, 33581417, 2147510633, 2147559785, 2148018537, 2151688553, 2181048681, 2214603113, 616553, 33646697, 2147575913, 2648169, 34105449, 268986473, 2148034665, 100690025, 2181064809, 2148083817, 2151753833, 2181113961, 2214668393, 2150115433, 2152212585, 2181572713, 2215127145, 2416453737, 2185242729, 2218797161, 2248157289, 2483038313, 11241, 19433, 2147486697, 2147501033, 27369, 76521, 535273, 4205289, 33565417, 67119849, 2147494633, 84713, 543465, 2116329, 4213481, 33573609, 67128041, 268454633, 2147502825, 2147551977, 2148010729, 2149583593, 2151680745, 2181040873, 2214595305, 2415921897, 2147566313, 2148025065, 2151695081, 2181055209, 2214609641, 27497, 2147494761, 2147502953, 92777, 551529, 4221545, 33581673, 67136105, 2147510889, 2147560041, 2148018793, 2151688809, 2181048937, 2214603369, 2147568233, 2148026985, 2149599849, 2151697001, 2181057129, 2214611561, 2415938153, 141801, 149993, 2147617257, 2147631593, 157929, 207081, 665833, 4335849, 33695977, 67250409, 2147625193, 215273, 674025, 2246889, 4344041, 33704169, 67258601, 268585193, 2147633385, 2147682537, 2148141289, 2149714153, 2151811305, 2181171433, 2214725865, 2416052457, 2147696873, 2148155625, 2151825641, 2181185769, 2214740201, 158057, 2147625321, 2147633513, 223337, 682089, 4352105, 33712233, 67266665, 2147641449, 2147690601, 2148149353, 2151819369, 2181179497, 2214733929, 2147698793, 2148157545, 2149730409, 2151827561, 2181187689, 2214742121, 2416068713, 8399337, 2155874793, 8415465, 8464617, 8923369, 12593385, 41953513, 75507945, 2155882729, 2155940073, 2156398825, 2157971689, 2189428969, 2424309993, 8415593, 2155882857, 8480873, 8939625, 41969769, 2155898985, 2155948137, 2156406889, 2160076905, 2189437033, 2222991465, 16787945, 2164263401, 16804073, 16853225, 17311977, 20981993, 50342121, 83896553, 2164271337, 2164328681, 2164787433, 2166360297, 2197817577, 2432698601, 16804201, 2164271465, 16869481, 17328233, 50358377, 2164287593, 2164336745, 2164795497, 2168465513, 2197825641, 2231380073, 134228457, 2281703913, 134242793, 2281710057, 134244585, 134293737, 134752489, 136325353, 138422505, 167782633, 201337065, 402663657, 2281711849, 2281769193, 2282227945, 2283800809, 2315258089, 2550139113, 134308073, 134766825, 136339689, 167796969, 402677993, 2281726185, 2281775337, 2282234089, 2283806953, 2285904105, 2315264233, 2348818665, 2550145257, 134244713, 2281711977, 2281726313, 134309993, 134768745, 136341609, 167798889, 402679913, 2281728105, 2281777257, 2282236009, 2283808873, 2285906025, 2315266153, 2348820585, 2550147177, 2281791593, 2282250345, 2283823209, 2315280489, 2550161513, 15785, 23977, 2147491241, 2147505577, 31913, 81065, 539817, 4209833, 33569961, 67124393, 2147499177, 89257, 548009, 2120873, 4218025, 33578153, 67132585, 268459177, 2147507369, 2147556521, 2148015273, 2149588137, 2151685289, 2181045417, 2214599849, 2415926441, 2147570857, 2148029609, 2151699625, 2181059753, 2214614185, 32041, 2147499305, 2147507497, 97321, 556073, 4226089, 33586217, 67140649, 2147515433, 2147564585, 2148023337, 2151693353, 2181053481, 2214607913, 2147572777, 2148031529, 2149604393, 2151701545, 2181061673, 2214616105, 2415942697, 1060265, 1068457, 2148535721, 1074601, 2148541865, 2148550057, 1076393, 1125545, 1584297, 3157161, 5254313, 34614441, 68168873, 269495465, 2148543657, 1133737, 1592489, 3165353, 5262505, 34622633, 68177065, 269503657, 2148551849, 2148601001, 2149059753, 2150632617, 2152729769, 2182089897, 2215644329, 2416970921, 1139881, 1598633, 3171497, 5268649, 34628777, 68183209, 269509801, 2148557993, 2148607145, 2149065897, 2150638761, 2152735913, 2182096041, 2215650473, 2416977065, 2148615337, 2149074089, 2150646953, 2152744105, 2182104233, 2215658665, 2416985257, 1076521, 2148543785, 2148551977, 2148558121, 1141801, 1600553, 3173417, 5270569, 34630697, 68185129, 269511721, 2148559913, 2148609065, 2149067817, 2150640681, 2152737833, 2182097961, 2215652393, 2416978985, 2148617257, 2149076009, 2150648873, 2152746025, 2182106153, 2215660585, 2416987177, 2148623401, 2149082153, 2150655017, 2152752169, 2182112297, 2215666729, 2416993321, 1321385, 1329577, 2148796841, 2148811177, 1337513, 1386665, 1845417, 5515433, 34875561, 68429993, 2148804777, 1394857, 1853609, 3426473, 5523625, 34883753, 68438185, 269764777, 2148812969, 2148862121, 2149320873, 2150893737, 2152990889, 2182351017, 2215905449, 2417232041, 2148876457, 2149335209, 2153005225, 2182365353, 2215919785, 1337641, 2148804905, 2148813097, 1402921, 1861673, 5531689, 34891817, 68446249, 2148821033, 2148870185, 2149328937, 2152998953, 2182359081, 2215913513, 2148878377, 2149337129, 2150909993, 2153007145, 2182367273, 2215921705, 2417248297]
def ts32790 : List Nat := [1526406872092677412414377926629525963251170272789184832, 1530804487568174846533248043246226578850134311142214144, 1530900852477891055175872160316646010690936063784440064, 1526455054547535516735689985164735679171571149110297120, 1529451041471011278576686140956149044131415009773801504, 1529306494106436965612749965350519896370212380810463296]
def refs32790 : List Nat := [0, 1, 2, 1, 1, 1, 2, 1, 1, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 2, 4, 2, 4, 4, 0, 0, 5, 0, 5, 0, 0, 0, 5, 1, 5, 5, 1, 5, 5, 0, 3, 0, 0, 0, 3, 0, 0, 4, 5, 0, 1, 3, 0, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 4, 3, 3, 4, 3, 3, 3, 4, 3, 4, 4, 4, 4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 3, 3, 3, 4, 2, 4, 2, 4, 4, 2, 4, 2, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 2, 4, 0, 5, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 5, 5, 5, 5, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 1, 5, 5, 1, 5, 5, 1, 5, 1, 1, 1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 5, 3, 0, 0, 0, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 4, 5, 0, 1, 3, 0, 0, 1, 2, 1, 1, 1, 2, 1, 3, 4, 3, 3, 4, 3, 3, 0, 0, 5, 0, 5, 0, 0, 4, 5, 0, 1, 3, 0, 0, 1, 3, 2, 4, 4, 4, 0, 1, 5, 5, 5, 0, 3, 0, 0, 4, 5, 1, 0, 3, 0, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 4, 3, 3, 4, 3, 3, 4, 3, 4, 4, 4, 3, 4, 3, 3, 3, 3, 3, 4, 3, 3, 0, 5, 0, 5, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 0, 0, 0, 0, 5, 0, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 0, 0, 0, 5, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 0, 0, 0, 5, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 1, 3, 4, 0, 5, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 2, 4, 2, 4, 4, 0, 0, 5, 0, 5, 0, 0, 0, 5, 1, 5, 5, 1, 5, 5, 0, 3, 0, 0, 0, 3, 0, 0, 1, 3, 0, 0, 4, 5, 0, 1, 3, 0, 0, 1, 2, 1, 1, 1, 2, 1, 3, 4, 3, 3, 4, 3, 3, 0, 0, 5, 0, 5, 0, 0, 1, 3, 4, 0, 5, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 2, 4, 2, 4, 4, 0, 0, 5, 0, 5, 0, 0, 0, 5, 1, 5, 5, 1, 5, 5, 0, 3, 0, 0, 0, 3, 0, 0, 1, 3, 0, 0, 4, 5, 0, 1, 3, 0, 0, 1, 2, 1, 1, 1, 2, 1, 3, 4, 3, 3, 4, 3, 3, 0, 0, 5, 0, 5, 0, 0, 2, 4, 4, 4, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 2, 4, 4, 4, 4, 2, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 4, 2, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 2, 4, 4, 1, 5, 1, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 5, 1, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5, 1, 5, 5, 1, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 0, 0, 0, 5, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work32790 : certified 32790 4 ids32790 ts32790 refs32790 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool32790_04,Pool32790_05,Pool32790_14,Pool32790_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool16777238_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool16777238_04 : pool 16777238 false 4 = Pool16777238_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool16777238_05L : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 12], [0, 3, 5, 6, 15], [0, 3, 5, 6, 17], [0, 3, 5, 6, 18], [0, 3, 5, 6, 20], [0, 3, 5, 6, 23], [0, 3, 5, 6, 27], [0, 3, 5, 6, 29], [0, 3, 5, 6, 30], [0, 3, 5, 10, 12], [0, 3, 5, 10, 20], [0, 3, 5, 12, 18], [0, 3, 5, 18, 20], [0, 3, 6, 9, 12], [0, 3, 6, 9, 20], [0, 3, 6, 12, 17], [0, 3, 6, 17, 20], [0, 5, 6, 9, 10], [0, 5, 6, 9, 18], [0, 5, 6, 10, 17], [0, 5, 6, 17, 18]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool16777238_05 : pool 16777238 false 5 = Pool16777238_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool16777238_14L : List (List N) := [[7, 8, 16, 25], [7, 8, 16, 26], [7, 8, 16, 28], [7, 8, 25, 26], [7, 8, 25, 28], [7, 8, 26, 28], [7, 16, 25, 26], [7, 16, 25, 28], [7, 16, 26, 28], [7, 25, 26, 28], [8, 11, 16, 25], [8, 11, 16, 26], [8, 11, 16, 28], [8, 11, 25, 26], [8, 11, 25, 28], [8, 11, 26, 28], [8, 13, 16, 25], [8, 13, 16, 26], [8, 13, 16, 28], [8, 13, 25, 26], [8, 13, 25, 28], [8, 13, 26, 28], [8, 14, 16, 25], [8, 14, 16, 26], [8, 14, 16, 28], [8, 14, 25, 26], [8, 14, 25, 28], [8, 14, 26, 28], [8, 16, 19, 25], [8, 16, 19, 26], [8, 16, 19, 28], [8, 16, 21, 25], [8, 16, 21, 26], [8, 16, 21, 28], [8, 16, 22, 25], [8, 16, 22, 26], [8, 16, 22, 28], [8, 16, 25, 26], [8, 16, 25, 28], [8, 16, 25, 31], [8, 16, 26, 28], [8, 16, 26, 31], [8, 16, 28, 31], [8, 19, 25, 26], [8, 19, 25, 28], [8, 19, 26, 28], [8, 21, 25, 26], [8, 21, 25, 28], [8, 21, 26, 28], [8, 22, 25, 26], [8, 22, 25, 28], [8, 22, 26, 28], [8, 25, 26, 28], [8, 25, 26, 31], [8, 25, 28, 31], [8, 26, 28, 31], [11, 16, 25, 26], [11, 16, 25, 28], [11, 16, 26, 28], [11, 25, 26, 28], [13, 16, 25, 26], [13, 16, 25, 28], [13, 16, 26, 28], [13, 25, 26, 28], [14, 16, 25, 26], [14, 16, 25, 28], [14, 16, 26, 28], [14, 25, 26, 28], [16, 19, 25, 26], [16, 19, 25, 28], [16, 19, 26, 28], [16, 21, 25, 26], [16, 21, 25, 28], [16, 21, 26, 28], [16, 22, 25, 26], [16, 22, 25, 28], [16, 22, 26, 28], [16, 25, 26, 28], [16, 25, 26, 31], [16, 25, 28, 31], [16, 26, 28, 31], [19, 25, 26, 28], [21, 25, 26, 28], [22, 25, 26, 28], [25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool16777238_14 : pool 16777238 true 4 = Pool16777238_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool16777238_15L : List (List N) := [[7, 8, 11, 16, 25], [7, 8, 11, 16, 26], [7, 8, 11, 16, 28], [7, 8, 11, 25, 26], [7, 8, 11, 25, 28], [7, 8, 11, 26, 28], [7, 8, 13, 16, 25], [7, 8, 13, 16, 26], [7, 8, 13, 16, 28], [7, 8, 13, 25, 26], [7, 8, 13, 25, 28], [7, 8, 13, 26, 28], [7, 8, 14, 16, 25], [7, 8, 14, 16, 26], [7, 8, 14, 16, 28], [7, 8, 14, 25, 26], [7, 8, 14, 25, 28], [7, 8, 14, 26, 28], [7, 8, 16, 19, 25], [7, 8, 16, 19, 26], [7, 8, 16, 19, 28], [7, 8, 16, 21, 25], [7, 8, 16, 21, 26], [7, 8, 16, 21, 28], [7, 8, 16, 22, 25], [7, 8, 16, 22, 26], [7, 8, 16, 22, 28], [7, 8, 16, 25, 26], [7, 8, 16, 25, 28], [7, 8, 16, 25, 31], [7, 8, 16, 26, 28], [7, 8, 16, 26, 31], [7, 8, 16, 28, 31], [7, 8, 19, 25, 26], [7, 8, 19, 25, 28], [7, 8, 19, 26, 28], [7, 8, 21, 25, 26], [7, 8, 21, 25, 28], [7, 8, 21, 26, 28], [7, 8, 22, 25, 26], [7, 8, 22, 25, 28], [7, 8, 22, 26, 28], [7, 8, 25, 26, 28], [7, 8, 25, 26, 31], [7, 8, 25, 28, 31], [7, 8, 26, 28, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 28], [7, 11, 16, 26, 28], [7, 11, 25, 26, 28], [7, 13, 16, 25, 26], [7, 13, 16, 25, 28], [7, 13, 16, 26, 28], [7, 13, 25, 26, 28], [7, 14, 16, 25, 26], [7, 14, 16, 25, 28], [7, 14, 16, 26, 28], [7, 14, 25, 26, 28], [7, 16, 19, 25, 26], [7, 16, 19, 25, 28], [7, 16, 19, 26, 28], [7, 16, 21, 25, 26], [7, 16, 21, 25, 28], [7, 16, 21, 26, 28], [7, 16, 22, 25, 26], [7, 16, 22, 25, 28], [7, 16, 22, 26, 28], [7, 16, 25, 26, 28], [7, 16, 25, 26, 31], [7, 16, 25, 28, 31], [7, 16, 26, 28, 31], [7, 19, 25, 26, 28], [7, 21, 25, 26, 28], [7, 22, 25, 26, 28], [7, 25, 26, 28, 31], [8, 11, 13, 16, 25], [8, 11, 13, 16, 26], [8, 11, 13, 16, 28], [8, 11, 13, 25, 26], [8, 11, 13, 25, 28], [8, 11, 13, 26, 28], [8, 11, 14, 16, 25], [8, 11, 14, 16, 26], [8, 11, 14, 16, 28], [8, 11, 14, 25, 26], [8, 11, 14, 25, 28], [8, 11, 14, 26, 28], [8, 11, 16, 19, 25], [8, 11, 16, 19, 26], [8, 11, 16, 19, 28], [8, 11, 16, 21, 25], [8, 11, 16, 21, 26], [8, 11, 16, 21, 28], [8, 11, 16, 22, 25], [8, 11, 16, 22, 26], [8, 11, 16, 22, 28], [8, 11, 16, 25, 26], [8, 11, 16, 25, 28], [8, 11, 16, 25, 31], [8, 11, 16, 26, 28], [8, 11, 16, 26, 31], [8, 11, 16, 28, 31], [8, 11, 19, 25, 26], [8, 11, 19, 25, 28], [8, 11, 19, 26, 28], [8, 11, 21, 25, 26], [8, 11, 21, 25, 28], [8, 11, 21, 26, 28], [8, 11, 22, 25, 26], [8, 11, 22, 25, 28], [8, 11, 22, 26, 28], [8, 11, 25, 26, 28], [8, 11, 25, 26, 31], [8, 11, 25, 28, 31], [8, 11, 26, 28, 31], [8, 13, 14, 16, 25], [8, 13, 14, 16, 26], [8, 13, 14, 16, 28], [8, 13, 14, 25, 26], [8, 13, 14, 25, 28], [8, 13, 14, 26, 28], [8, 13, 16, 19, 25], [8, 13, 16, 19, 26], [8, 13, 16, 19, 28], [8, 13, 16, 21, 25], [8, 13, 16, 21, 26], [8, 13, 16, 21, 28], [8, 13, 16, 22, 25], [8, 13, 16, 22, 26], [8, 13, 16, 22, 28], [8, 13, 16, 25, 26], [8, 13, 16, 25, 28], [8, 13, 16, 25, 31], [8, 13, 16, 26, 28], [8, 13, 16, 26, 31], [8, 13, 16, 28, 31], [8, 13, 19, 25, 26], [8, 13, 19, 25, 28], [8, 13, 19, 26, 28], [8, 13, 21, 25, 26], [8, 13, 21, 25, 28], [8, 13, 21, 26, 28], [8, 13, 22, 25, 26], [8, 13, 22, 25, 28], [8, 13, 22, 26, 28], [8, 13, 25, 26, 28], [8, 13, 25, 26, 31], [8, 13, 25, 28, 31], [8, 13, 26, 28, 31], [8, 14, 16, 19, 25], [8, 14, 16, 19, 26], [8, 14, 16, 19, 28], [8, 14, 16, 21, 25], [8, 14, 16, 21, 26], [8, 14, 16, 21, 28], [8, 14, 16, 22, 25], [8, 14, 16, 22, 26], [8, 14, 16, 22, 28], [8, 14, 16, 25, 26], [8, 14, 16, 25, 28], [8, 14, 16, 25, 31], [8, 14, 16, 26, 28], [8, 14, 16, 26, 31], [8, 14, 16, 28, 31], [8, 14, 19, 25, 26], [8, 14, 19, 25, 28], [8, 14, 19, 26, 28], [8, 14, 21, 25, 26], [8, 14, 21, 25, 28], [8, 14, 21, 26, 28], [8, 14, 22, 25, 26], [8, 14, 22, 25, 28], [8, 14, 22, 26, 28], [8, 14, 25, 26, 28], [8, 14, 25, 26, 31], [8, 14, 25, 28, 31], [8, 14, 26, 28, 31], [8, 16, 19, 21, 25], [8, 16, 19, 21, 26], [8, 16, 19, 21, 28], [8, 16, 19, 22, 25], [8, 16, 19, 22, 26], [8, 16, 19, 22, 28], [8, 16, 19, 25, 26], [8, 16, 19, 25, 28], [8, 16, 19, 25, 31], [8, 16, 19, 26, 28], [8, 16, 19, 26, 31], [8, 16, 19, 28, 31], [8, 16, 21, 22, 25], [8, 16, 21, 22, 26], [8, 16, 21, 22, 28], [8, 16, 21, 25, 26], [8, 16, 21, 25, 28], [8, 16, 21, 25, 31], [8, 16, 21, 26, 28], [8, 16, 21, 26, 31], [8, 16, 21, 28, 31], [8, 16, 22, 25, 26], [8, 16, 22, 25, 28], [8, 16, 22, 25, 31], [8, 16, 22, 26, 28], [8, 16, 22, 26, 31], [8, 16, 22, 28, 31], [8, 16, 25, 26, 31], [8, 16, 25, 28, 31], [8, 16, 26, 28, 31], [8, 19, 21, 25, 26], [8, 19, 21, 25, 28], [8, 19, 21, 26, 28], [8, 19, 22, 25, 26], [8, 19, 22, 25, 28], [8, 19, 22, 26, 28], [8, 19, 25, 26, 28], [8, 19, 25, 26, 31], [8, 19, 25, 28, 31], [8, 19, 26, 28, 31], [8, 21, 22, 25, 26], [8, 21, 22, 25, 28], [8, 21, 22, 26, 28], [8, 21, 25, 26, 28], [8, 21, 25, 26, 31], [8, 21, 25, 28, 31], [8, 21, 26, 28, 31], [8, 22, 25, 26, 28], [8, 22, 25, 26, 31], [8, 22, 25, 28, 31], [8, 22, 26, 28, 31], [8, 25, 26, 28, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 28], [11, 13, 16, 26, 28], [11, 13, 25, 26, 28], [11, 14, 16, 25, 26], [11, 14, 16, 25, 28], [11, 14, 16, 26, 28], [11, 14, 25, 26, 28], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 26, 28], [11, 16, 21, 25, 26], [11, 16, 21, 25, 28], [11, 16, 21, 26, 28], [11, 16, 22, 25, 26], [11, 16, 22, 25, 28], [11, 16, 22, 26, 28], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 25, 26, 28], [11, 21, 25, 26, 28], [11, 22, 25, 26, 28], [11, 25, 26, 28, 31], [13, 14, 16, 25, 26], [13, 14, 16, 25, 28], [13, 14, 16, 26, 28], [13, 14, 25, 26, 28], [13, 16, 19, 25, 26], [13, 16, 19, 25, 28], [13, 16, 19, 26, 28], [13, 16, 21, 25, 26], [13, 16, 21, 25, 28], [13, 16, 21, 26, 28], [13, 16, 22, 25, 26], [13, 16, 22, 25, 28], [13, 16, 22, 26, 28], [13, 16, 25, 26, 28], [13, 16, 25, 26, 31], [13, 16, 25, 28, 31], [13, 16, 26, 28, 31], [13, 19, 25, 26, 28], [13, 21, 25, 26, 28], [13, 22, 25, 26, 28], [13, 25, 26, 28, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 28], [14, 16, 19, 26, 28], [14, 16, 21, 25, 26], [14, 16, 21, 25, 28], [14, 16, 21, 26, 28], [14, 16, 22, 25, 26], [14, 16, 22, 25, 28], [14, 16, 22, 26, 28], [14, 16, 25, 26, 28], [14, 16, 25, 26, 31], [14, 16, 25, 28, 31], [14, 16, 26, 28, 31], [14, 19, 25, 26, 28], [14, 21, 25, 26, 28], [14, 22, 25, 26, 28], [14, 25, 26, 28, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 28], [16, 19, 21, 26, 28], [16, 19, 22, 25, 26], [16, 19, 22, 25, 28], [16, 19, 22, 26, 28], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 22, 25, 26], [16, 21, 22, 25, 28], [16, 21, 22, 26, 28], [16, 21, 25, 26, 28], [16, 21, 25, 26, 31], [16, 21, 25, 28, 31], [16, 21, 26, 28, 31], [16, 22, 25, 26, 28], [16, 22, 25, 26, 31], [16, 22, 25, 28, 31], [16, 22, 26, 28, 31], [16, 25, 26, 28, 31], [19, 21, 25, 26, 28], [19, 22, 25, 26, 28], [19, 25, 26, 28, 31], [21, 22, 25, 26, 28], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool16777238_15 : pool 16777238 true 5 = Pool16777238_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids16777238 : List Nat := [33622505, 268503529, 100665833, 301992425, 100729321, 2181104105, 101188073, 302514665, 369099241, 2248147433, 369101033, 2516582633, 33630569, 67185001, 100673897, 335554921, 34146665, 269027689, 35719529, 69273961, 100731241, 302057833, 2181106025, 2415987049, 101189993, 302516585, 102762857, 304089449, 337643881, 369101161, 2248149353, 2449475945, 2248212841, 103285097, 338166121, 369623401, 2248671593, 2449998185, 2516582761, 369109097, 369625193, 371198057, 2516584553, 33620969, 67175401, 100664297, 335545321, 100729577, 335610601, 369099497, 33622889, 67177321, 268503913, 100666217, 301992809, 335547241, 33637225, 67191657, 100680553, 335561577, 34145129, 67699561, 269026153, 37815145, 71369577, 100729705, 2181104489, 335610729, 2214658921, 101188457, 302515049, 336069481, 104858473, 339739497, 369099625, 2248147817, 2483028841, 100731497, 302058089, 335612521, 369101417, 100745833, 335626857, 369115753, 101253737, 302580329, 336134761, 104923753, 339804777, 369164905, 2248213097, 2483094121, 369623657, 373293673, 2516583017, 33653225, 100696553, 100761833, 369131753, 33655145, 268536169, 100698473, 302025065, 34177385, 269058409, 100761961, 2181136745, 101220713, 302547305, 369131881, 2248180073, 100763753, 302090345, 369133673, 101285993, 302612585, 369197161, 2248245353, 369655913, 2516615273, 167838185, 402719209, 234881513, 436208105, 503316713, 167840105, 402721129, 234883433, 436210025, 167846249, 201400681, 402727273, 234889577, 436216169, 469770601, 234946921, 436273513, 2315321705, 2550202729, 235405673, 436732265, 236978537, 438305129, 471859561, 503316841, 2382365033, 2583691625, 503318633, 503324777, 2650800233, 33625513, 67179945, 100668841, 335549865, 100734121, 335615145, 369104041, 33627433, 67181865, 268508457, 100670761, 301997353, 335551785, 33641769, 67196201, 100685097, 335566121, 34149673, 67704105, 269030697, 37819689, 71374121, 100734249, 2181109033, 335615273, 2214663465, 101193001, 302519593, 336074025, 104863017, 339744041, 369104169, 2248152361, 2483033385, 100736041, 302062633, 335617065, 369105961, 100750377, 335631401, 369120297, 101258281, 302584873, 336139305, 104928297, 339809321, 369169449, 2248217641, 2483098665, 369628201, 373298217, 2516587561, 34669993, 68224425, 101713321, 303039913, 336594345, 370148521, 34671913, 68226345, 269552937, 101715241, 303041833, 336596265, 34678057, 68232489, 269559081, 101721385, 303047977, 336602409, 34686249, 68240681, 269567273, 101729577, 303056169, 336610601, 101778729, 2182153513, 336659753, 2215707945, 102237481, 303564073, 337118505, 103810345, 305136937, 338691369, 105907497, 307234089, 340788521, 370148649, 2249196841, 2450523433, 2484077865, 370150441, 370156585, 370164777, 2517632041]
def ts16777238 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1529451041471011278576686140956149044131415009773801504, 1530804487568174846533248043246226578850134311142214144, 1529306494106436965612749965350519896370212380810463296, 1526406872092677412414377926629525963251170272789184832, 1526455054547535516735689985164735679171571149110297120, 1530900852477531365737186836795318132733217603450245376, 1529451041470651589138000817434821166173696549439606816, 1530804487567815157094562719724898700892415850808019456, 1529306494106077276174064641829192018412493920476268608, 1526406872092317722975692603108198085293451812454990144, 1526455054547175827297004661643407801213852688776102432]
def refs16777238 : List Nat := [0, 1, 1, 1, 0, 1, 2, 3, 3, 2, 3, 3, 4, 5, 4, 5, 4, 4, 6, 7, 7, 8, 9, 9, 10, 11, 10, 7, 9, 8, 10, 11, 10, 1, 0, 1, 2, 3, 3, 5, 4, 4, 4, 1, 3, 4, 7, 6, 7, 1, 8, 9, 9, 3, 11, 10, 10, 4, 7, 6, 7, 8, 9, 9, 11, 10, 10, 10, 7, 9, 10, 7, 9, 10, 10, 2, 0, 2, 0, 2, 2, 1, 5, 5, 1, 5, 5, 6, 7, 7, 8, 0, 8, 1, 11, 11, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 3, 4, 4, 4, 3, 4, 2, 6, 2, 8, 9, 9, 3, 10, 10, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 7, 5, 5, 9, 4, 4, 10, 11, 10, 5, 4, 4, 4, 5, 4, 5, 5, 5, 4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 8, 6, 8, 7, 11, 11, 7, 6, 6, 7, 7, 7, 9, 10, 10, 8, 9, 8, 9, 9, 9, 11, 10, 10, 10, 11, 10, 7, 9, 10, 0, 2, 2, 1, 5, 5, 1, 1, 0, 1, 4, 3, 4, 3, 2, 3, 3, 4, 5, 4, 4, 4, 6, 8, 8, 2, 7, 11, 11, 5, 7, 6, 7, 8, 8, 8, 11, 11, 11, 7, 7, 6, 7, 7, 8, 11, 1, 10, 9, 10, 4, 6, 6, 6, 8, 9, 9, 10, 10, 10, 9, 8, 9, 9, 2, 9, 10, 3, 7, 7, 7, 9, 9, 9, 11, 10, 10, 10, 11, 10, 10, 5, 4, 10, 4, 6, 8, 8, 7, 11, 11, 7, 7, 6, 7, 10, 9, 10, 9, 8, 9, 9, 10, 11, 10, 10, 10, 8, 11, 7, 10, 9, 10, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 1, 5, 5, 1, 5, 5, 1, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 1, 5, 5, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 1, 5, 5, 1, 5, 5, 5, 3, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 4, 4, 4, 3, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3, 3, 3, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 2, 5, 4, 1, 3, 4, 1, 3, 4, 4, 0, 1, 1, 1, 0, 1, 2, 3, 3, 2, 3, 3, 4, 5, 4, 5, 4, 4, 0, 1, 1, 2, 3, 3, 4, 5, 4, 1, 3, 2, 4, 5, 4, 1, 0, 1, 2, 3, 3, 5, 4, 4, 4, 1, 3, 4, 1, 0, 1, 1, 2, 3, 3, 3, 5, 4, 4, 4, 1, 0, 1, 2, 3, 3, 5, 4, 4, 4, 1, 3, 4, 1, 3, 4, 4, 8, 6, 8, 6, 8, 8, 6, 8, 8, 8, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 6, 8, 6, 8, 8, 6, 6, 6, 8, 8, 8, 8, 6, 8, 6, 8, 8, 8, 6, 8, 6, 6, 6, 8, 8, 8, 6, 8, 8, 8, 6, 8, 8, 6, 6, 6, 6, 8, 8, 8, 8, 6, 8, 8, 8, 6, 6, 6, 8, 8, 8, 6, 8, 8, 8, 6, 8, 8, 6, 8, 8, 8, 7, 11, 11, 7, 11, 11, 7, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 11, 11, 7, 11, 11, 11, 11, 11, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 7, 11, 7, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 7, 11, 11, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 7, 11, 11, 7, 11, 11, 11, 9, 10, 10, 10, 9, 10, 10, 9, 10, 10, 9, 10, 10, 10, 9, 10, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 9, 10, 10, 9, 9, 9, 10, 10, 10, 10, 9, 9, 10, 10, 10, 10, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 10, 9, 10, 10, 9, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 10, 9, 10, 10, 8, 11, 10, 7, 9, 10, 7, 9, 10, 10, 6, 7, 7, 7, 6, 7, 8, 9, 9, 8, 9, 9, 10, 11, 10, 11, 10, 10, 6, 7, 7, 8, 9, 9, 10, 11, 10, 7, 9, 8, 10, 11, 10, 7, 6, 7, 8, 9, 9, 11, 10, 10, 10, 7, 9, 10, 7, 6, 7, 7, 8, 9, 9, 9, 11, 10, 10, 10, 7, 6, 7, 8, 9, 9, 11, 10, 10, 10, 7, 9, 10, 7, 9, 10, 10, 6, 7, 7, 1, 0, 1, 7, 6, 7, 7, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 6, 7, 7, 6, 6, 6, 7, 7, 7, 7, 6, 6, 7, 7, 7, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 7, 6, 7, 1, 6, 6, 6, 0, 7, 7, 7, 1, 7, 6, 7, 6, 6, 6, 7, 7, 7, 7, 7, 6, 7, 7, 6, 7, 7, 8, 9, 9, 2, 3, 3, 8, 9, 9, 9, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 9, 9, 9, 9, 9, 8, 9, 8, 9, 9, 9, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 8, 8, 8, 2, 8, 9, 9, 3, 9, 9, 9, 3, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 8, 9, 9, 8, 9, 9, 9, 10, 11, 10, 5, 4, 4, 11, 10, 10, 10, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 11, 11, 11, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 10, 5, 5, 5, 4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 11, 11, 11, 5, 10, 10, 10, 4, 11, 10, 10, 4, 11, 11, 11, 10, 10, 10, 11, 10, 10, 10, 11, 10, 10, 11, 10, 10, 10, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 8, 0, 8, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 8, 8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 8, 8, 8, 0, 8, 8, 8, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 6, 2, 2, 2, 2, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 8, 6, 8, 6, 8, 8, 6, 8, 8, 8, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 6, 8, 6, 8, 8, 6, 6, 6, 8, 8, 8, 8, 6, 8, 6, 8, 8, 8, 6, 8, 6, 6, 6, 8, 8, 8, 6, 8, 8, 8, 6, 8, 8, 6, 6, 6, 6, 8, 8, 8, 8, 6, 8, 8, 8, 6, 6, 6, 8, 8, 8, 6, 8, 8, 8, 6, 8, 8, 6, 8, 8, 8, 1, 5, 5, 1, 5, 5, 1, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 1, 5, 5, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 1, 5, 5, 1, 5, 5, 5, 1, 11, 11, 1, 1, 1, 11, 11, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 1, 11, 1, 11, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11, 11, 1, 11, 11, 11, 1, 11, 11, 11, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 5, 5, 5, 5, 5, 7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 5, 7, 7, 7, 5, 7, 7, 7, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 11, 11, 7, 11, 11, 7, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 11, 11, 7, 11, 11, 11, 11, 11, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 7, 11, 7, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 7, 11, 11, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 7, 11, 11, 7, 11, 11, 11, 3, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 4, 4, 4, 3, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3, 3, 3, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 3, 3, 3, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 3, 10, 10, 3, 3, 3, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 10, 10, 10, 3, 10, 10, 10, 3, 10, 10, 10, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 4, 4, 4, 4, 4, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 9, 9, 9, 4, 9, 9, 9, 4, 9, 9, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 9, 10, 10, 10, 9, 10, 10, 9, 10, 10, 9, 10, 10, 10, 9, 10, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 9, 10, 10, 9, 9, 9, 10, 10, 10, 10, 9, 9, 10, 10, 10, 10, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 10, 9, 10, 10, 9, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 9, 10, 10, 9, 10, 10]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work16777238 : certified 16777238 4 ids16777238 ts16777238 refs16777238 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool16777238_04,Pool16777238_05,Pool16777238_14,Pool16777238_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool134217750_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool134217750_04 : pool 134217750 false 4 = Pool134217750_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool134217750_05L : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 12], [0, 3, 5, 6, 15], [0, 3, 5, 6, 17], [0, 3, 5, 6, 18], [0, 3, 5, 6, 20], [0, 3, 5, 6, 23], [0, 3, 5, 6, 24], [0, 3, 5, 6, 29], [0, 3, 5, 6, 30], [0, 3, 5, 10, 12], [0, 3, 5, 10, 20], [0, 3, 5, 12, 18], [0, 3, 5, 18, 20], [0, 3, 6, 9, 12], [0, 3, 6, 9, 20], [0, 3, 6, 12, 17], [0, 3, 6, 17, 20], [0, 5, 6, 9, 10], [0, 5, 6, 9, 18], [0, 5, 6, 10, 17], [0, 5, 6, 17, 18]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool134217750_05 : pool 134217750 false 5 = Pool134217750_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool134217750_14L : List (List N) := [[7, 11, 19, 25], [7, 11, 19, 26], [7, 11, 19, 31], [7, 11, 25, 26], [7, 11, 25, 31], [7, 11, 26, 31], [7, 19, 25, 26], [7, 19, 25, 31], [7, 19, 26, 31], [7, 25, 26, 31], [8, 11, 19, 25], [8, 11, 19, 26], [8, 11, 19, 31], [8, 11, 25, 26], [8, 11, 25, 31], [8, 11, 26, 31], [8, 19, 25, 26], [8, 19, 25, 31], [8, 19, 26, 31], [8, 25, 26, 31], [11, 13, 19, 25], [11, 13, 19, 26], [11, 13, 19, 31], [11, 13, 25, 26], [11, 13, 25, 31], [11, 13, 26, 31], [11, 14, 19, 25], [11, 14, 19, 26], [11, 14, 19, 31], [11, 14, 25, 26], [11, 14, 25, 31], [11, 14, 26, 31], [11, 16, 19, 25], [11, 16, 19, 26], [11, 16, 19, 31], [11, 16, 25, 26], [11, 16, 25, 31], [11, 16, 26, 31], [11, 19, 21, 25], [11, 19, 21, 26], [11, 19, 21, 31], [11, 19, 22, 25], [11, 19, 22, 26], [11, 19, 22, 31], [11, 19, 25, 26], [11, 19, 25, 28], [11, 19, 25, 31], [11, 19, 26, 28], [11, 19, 26, 31], [11, 19, 28, 31], [11, 21, 25, 26], [11, 21, 25, 31], [11, 21, 26, 31], [11, 22, 25, 26], [11, 22, 25, 31], [11, 22, 26, 31], [11, 25, 26, 28], [11, 25, 26, 31], [11, 25, 28, 31], [11, 26, 28, 31], [13, 19, 25, 26], [13, 19, 25, 31], [13, 19, 26, 31], [13, 25, 26, 31], [14, 19, 25, 26], [14, 19, 25, 31], [14, 19, 26, 31], [14, 25, 26, 31], [16, 19, 25, 26], [16, 19, 25, 31], [16, 19, 26, 31], [16, 25, 26, 31], [19, 21, 25, 26], [19, 21, 25, 31], [19, 21, 26, 31], [19, 22, 25, 26], [19, 22, 25, 31], [19, 22, 26, 31], [19, 25, 26, 28], [19, 25, 26, 31], [19, 25, 28, 31], [19, 26, 28, 31], [21, 25, 26, 31], [22, 25, 26, 31], [25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool134217750_14 : pool 134217750 true 4 = Pool134217750_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool134217750_15L : List (List N) := [[7, 8, 11, 19, 25], [7, 8, 11, 19, 26], [7, 8, 11, 19, 31], [7, 8, 11, 25, 26], [7, 8, 11, 25, 31], [7, 8, 11, 26, 31], [7, 8, 19, 25, 26], [7, 8, 19, 25, 31], [7, 8, 19, 26, 31], [7, 8, 25, 26, 31], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 31], [7, 11, 13, 26, 31], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 31], [7, 11, 14, 26, 31], [7, 11, 16, 19, 25], [7, 11, 16, 19, 26], [7, 11, 16, 19, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 31], [7, 11, 16, 26, 31], [7, 11, 19, 21, 25], [7, 11, 19, 21, 26], [7, 11, 19, 21, 31], [7, 11, 19, 22, 25], [7, 11, 19, 22, 26], [7, 11, 19, 22, 31], [7, 11, 19, 25, 26], [7, 11, 19, 25, 28], [7, 11, 19, 25, 31], [7, 11, 19, 26, 28], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 25, 26], [7, 11, 21, 25, 31], [7, 11, 21, 26, 31], [7, 11, 22, 25, 26], [7, 11, 22, 25, 31], [7, 11, 22, 26, 31], [7, 11, 25, 26, 28], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 19, 25, 26], [7, 13, 19, 25, 31], [7, 13, 19, 26, 31], [7, 13, 25, 26, 31], [7, 14, 19, 25, 26], [7, 14, 19, 25, 31], [7, 14, 19, 26, 31], [7, 14, 25, 26, 31], [7, 16, 19, 25, 26], [7, 16, 19, 25, 31], [7, 16, 19, 26, 31], [7, 16, 25, 26, 31], [7, 19, 21, 25, 26], [7, 19, 21, 25, 31], [7, 19, 21, 26, 31], [7, 19, 22, 25, 26], [7, 19, 22, 25, 31], [7, 19, 22, 26, 31], [7, 19, 25, 26, 28], [7, 19, 25, 26, 31], [7, 19, 25, 28, 31], [7, 19, 26, 28, 31], [7, 21, 25, 26, 31], [7, 22, 25, 26, 31], [7, 25, 26, 28, 31], [8, 11, 13, 19, 25], [8, 11, 13, 19, 26], [8, 11, 13, 19, 31], [8, 11, 13, 25, 26], [8, 11, 13, 25, 31], [8, 11, 13, 26, 31], [8, 11, 14, 19, 25], [8, 11, 14, 19, 26], [8, 11, 14, 19, 31], [8, 11, 14, 25, 26], [8, 11, 14, 25, 31], [8, 11, 14, 26, 31], [8, 11, 16, 19, 25], [8, 11, 16, 19, 26], [8, 11, 16, 19, 31], [8, 11, 16, 25, 26], [8, 11, 16, 25, 31], [8, 11, 16, 26, 31], [8, 11, 19, 21, 25], [8, 11, 19, 21, 26], [8, 11, 19, 21, 31], [8, 11, 19, 22, 25], [8, 11, 19, 22, 26], [8, 11, 19, 22, 31], [8, 11, 19, 25, 26], [8, 11, 19, 25, 28], [8, 11, 19, 25, 31], [8, 11, 19, 26, 28], [8, 11, 19, 26, 31], [8, 11, 19, 28, 31], [8, 11, 21, 25, 26], [8, 11, 21, 25, 31], [8, 11, 21, 26, 31], [8, 11, 22, 25, 26], [8, 11, 22, 25, 31], [8, 11, 22, 26, 31], [8, 11, 25, 26, 28], [8, 11, 25, 26, 31], [8, 11, 25, 28, 31], [8, 11, 26, 28, 31], [8, 13, 19, 25, 26], [8, 13, 19, 25, 31], [8, 13, 19, 26, 31], [8, 13, 25, 26, 31], [8, 14, 19, 25, 26], [8, 14, 19, 25, 31], [8, 14, 19, 26, 31], [8, 14, 25, 26, 31], [8, 16, 19, 25, 26], [8, 16, 19, 25, 31], [8, 16, 19, 26, 31], [8, 16, 25, 26, 31], [8, 19, 21, 25, 26], [8, 19, 21, 25, 31], [8, 19, 21, 26, 31], [8, 19, 22, 25, 26], [8, 19, 22, 25, 31], [8, 19, 22, 26, 31], [8, 19, 25, 26, 28], [8, 19, 25, 26, 31], [8, 19, 25, 28, 31], [8, 19, 26, 28, 31], [8, 21, 25, 26, 31], [8, 22, 25, 26, 31], [8, 25, 26, 28, 31], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 31], [11, 13, 14, 26, 31], [11, 13, 16, 19, 25], [11, 13, 16, 19, 26], [11, 13, 16, 19, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 31], [11, 13, 16, 26, 31], [11, 13, 19, 21, 25], [11, 13, 19, 21, 26], [11, 13, 19, 21, 31], [11, 13, 19, 22, 25], [11, 13, 19, 22, 26], [11, 13, 19, 22, 31], [11, 13, 19, 25, 26], [11, 13, 19, 25, 28], [11, 13, 19, 25, 31], [11, 13, 19, 26, 28], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 25, 26], [11, 13, 21, 25, 31], [11, 13, 21, 26, 31], [11, 13, 22, 25, 26], [11, 13, 22, 25, 31], [11, 13, 22, 26, 31], [11, 13, 25, 26, 28], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 25], [11, 14, 16, 19, 26], [11, 14, 16, 19, 31], [11, 14, 16, 25, 26], [11, 14, 16, 25, 31], [11, 14, 16, 26, 31], [11, 14, 19, 21, 25], [11, 14, 19, 21, 26], [11, 14, 19, 21, 31], [11, 14, 19, 22, 25], [11, 14, 19, 22, 26], [11, 14, 19, 22, 31], [11, 14, 19, 25, 26], [11, 14, 19, 25, 28], [11, 14, 19, 25, 31], [11, 14, 19, 26, 28], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 25, 26], [11, 14, 21, 25, 31], [11, 14, 21, 26, 31], [11, 14, 22, 25, 26], [11, 14, 22, 25, 31], [11, 14, 22, 26, 31], [11, 14, 25, 26, 28], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [11, 16, 19, 21, 25], [11, 16, 19, 21, 26], [11, 16, 19, 21, 31], [11, 16, 19, 22, 25], [11, 16, 19, 22, 26], [11, 16, 19, 22, 31], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 25, 31], [11, 16, 19, 26, 28], [11, 16, 19, 26, 31], [11, 16, 19, 28, 31], [11, 16, 21, 25, 26], [11, 16, 21, 25, 31], [11, 16, 21, 26, 31], [11, 16, 22, 25, 26], [11, 16, 22, 25, 31], [11, 16, 22, 26, 31], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 21, 22, 25], [11, 19, 21, 22, 26], [11, 19, 21, 22, 31], [11, 19, 21, 25, 26], [11, 19, 21, 25, 28], [11, 19, 21, 25, 31], [11, 19, 21, 26, 28], [11, 19, 21, 26, 31], [11, 19, 21, 28, 31], [11, 19, 22, 25, 26], [11, 19, 22, 25, 28], [11, 19, 22, 25, 31], [11, 19, 22, 26, 28], [11, 19, 22, 26, 31], [11, 19, 22, 28, 31], [11, 19, 25, 26, 28], [11, 19, 25, 28, 31], [11, 19, 26, 28, 31], [11, 21, 22, 25, 26], [11, 21, 22, 25, 31], [11, 21, 22, 26, 31], [11, 21, 25, 26, 28], [11, 21, 25, 26, 31], [11, 21, 25, 28, 31], [11, 21, 26, 28, 31], [11, 22, 25, 26, 28], [11, 22, 25, 26, 31], [11, 22, 25, 28, 31], [11, 22, 26, 28, 31], [11, 25, 26, 28, 31], [13, 14, 19, 25, 26], [13, 14, 19, 25, 31], [13, 14, 19, 26, 31], [13, 14, 25, 26, 31], [13, 16, 19, 25, 26], [13, 16, 19, 25, 31], [13, 16, 19, 26, 31], [13, 16, 25, 26, 31], [13, 19, 21, 25, 26], [13, 19, 21, 25, 31], [13, 19, 21, 26, 31], [13, 19, 22, 25, 26], [13, 19, 22, 25, 31], [13, 19, 22, 26, 31], [13, 19, 25, 26, 28], [13, 19, 25, 26, 31], [13, 19, 25, 28, 31], [13, 19, 26, 28, 31], [13, 21, 25, 26, 31], [13, 22, 25, 26, 31], [13, 25, 26, 28, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 31], [14, 16, 19, 26, 31], [14, 16, 25, 26, 31], [14, 19, 21, 25, 26], [14, 19, 21, 25, 31], [14, 19, 21, 26, 31], [14, 19, 22, 25, 26], [14, 19, 22, 25, 31], [14, 19, 22, 26, 31], [14, 19, 25, 26, 28], [14, 19, 25, 26, 31], [14, 19, 25, 28, 31], [14, 19, 26, 28, 31], [14, 21, 25, 26, 31], [14, 22, 25, 26, 31], [14, 25, 26, 28, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 31], [16, 19, 21, 26, 31], [16, 19, 22, 25, 26], [16, 19, 22, 25, 31], [16, 19, 22, 26, 31], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 25, 26, 31], [16, 22, 25, 26, 31], [16, 25, 26, 28, 31], [19, 21, 22, 25, 26], [19, 21, 22, 25, 31], [19, 21, 22, 26, 31], [19, 21, 25, 26, 28], [19, 21, 25, 26, 31], [19, 21, 25, 28, 31], [19, 21, 26, 28, 31], [19, 22, 25, 26, 28], [19, 22, 25, 26, 31], [19, 22, 25, 28, 31], [19, 22, 26, 28, 31], [19, 25, 26, 28, 31], [21, 22, 25, 26, 31], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool134217750_15 : pool 134217750 true 5 = Pool134217750_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids134217750 : List Nat := [34081257, 2148010473, 100665833, 2181040617, 101188073, 2181562857, 2248147433, 34089193, 67643625, 2148018409, 100673769, 2181048553, 2214602985, 101189865, 302516457, 2181564649, 2416445673, 102762729, 2183137513, 2216691945, 369101033, 2248149225, 2449475817, 2248155369, 2516582633, 34089321, 67643753, 2148018537, 100673897, 2181048681, 2214603113, 34146665, 2148075881, 100731241, 2181106025, 36178281, 69732713, 2150107497, 101189993, 302516585, 2181564777, 2416445801, 102762857, 2183137641, 2216692073, 369101161, 2248149353, 2449475945, 101196137, 2181570921, 2215125353, 2248155497, 2248212841, 103285097, 2183659881, 2217214313, 369623401, 2248671593, 2449998185, 2250244457, 2516582761, 34105449, 2148034665, 100690025, 2181064809, 36186217, 69740649, 2150115433, 38283369, 2152212585, 101197929, 302524521, 2181572713, 336078953, 2215127145, 2416453737, 102770793, 2183145577, 2216700009, 104867945, 2185242729, 2218797161, 369109097, 2248157289, 2449483881, 2483038313, 369625193, 2449999977, 106956905, 2187331689, 371198057, 2250246249, 2451572841, 2485127273, 2516584553, 2248171625, 2250252393, 2252349545, 2516590697, 34081513, 67635945, 2148010729, 100666089, 2181040873, 2214595305, 101188329, 2181563113, 2215117545, 2248147689, 34081641, 67636073, 2148010857, 100666217, 2181041001, 2214595433, 101188457, 2181563241, 2215117673, 2248147817, 34089577, 67644009, 2148018793, 100674153, 2181048937, 2214603369, 34097769, 67652201, 2148026985, 100682345, 2181057129, 2214611561, 34146921, 67701353, 2148076137, 100731497, 2181106281, 2214660713, 36178537, 69732969, 2150107753, 38275689, 71830121, 2152204905, 101190249, 302516841, 2181565033, 336071273, 2215119465, 2416446057, 102763113, 2183137897, 2216692329, 104860265, 2185235049, 2218789481, 369101417, 2248149609, 2449476201, 2483030633, 101196393, 2181571177, 2215125609, 2248155753, 101204585, 2181579369, 2215133801, 2248163945, 101253737, 2181628521, 2215182953, 2248213097, 103285353, 2183660137, 2217214569, 105382505, 2185757289, 2219311721, 369623657, 2248671849, 2449998441, 2483552873, 2250244713, 2252341865, 2516583017, 34085097, 2148014313, 100669673, 2181044457, 101191913, 2181566697, 2248151273, 34085225, 2148014441, 100669801, 2181044585, 101192041, 2181566825, 2248151401, 34093161, 67647593, 2148022377, 100677737, 2181052521, 2214606953, 34150505, 2148079721, 100735081, 2181109865, 36182121, 69736553, 2150111337, 101193833, 302520425, 2181568617, 2416449641, 102766697, 2183141481, 2216695913, 369105001, 2248153193, 2449479785, 101199977, 2181574761, 2215129193, 2248159337, 101257321, 2181632105, 2248216681, 103288937, 2183663721, 2217218153, 369627241, 2248675433, 2450002025, 2250248297, 2516586601, 34113769, 2148042985, 100698345, 2181073129, 101220585, 2181595369, 2248179945, 34113897, 2148043113, 100698473, 2181073257, 101220713, 2181595497, 2248180073, 34121833, 67676265, 2148051049, 100706409, 2181081193, 2214635625, 34179177, 2148108393, 100763753, 2181138537, 36210793, 69765225, 2150140009, 101222505, 302549097, 2181597289, 2416478313, 102795369, 2183170153, 2216724585, 369133673, 2248181865, 2449508457, 101228649, 2181603433, 2215157865, 2248188009, 101285993, 2181660777, 2248245353, 103317609, 2183692393, 2217246825, 369655913, 2248704105, 2450030697, 2250276969, 2516615273, 50858217, 2164787433, 117442793, 2197817577, 2264924393, 50858345, 2164787561, 117442921, 2197817705, 117965161, 2198339945, 2264924521, 50866281, 84420713, 2164795497, 117450857, 2197825641, 2231380073, 117966953, 319293545, 2198341737, 2433222761, 119539817, 2199914601, 2233469033, 385878121, 2264926313, 2466252905, 2264932457, 2533359721, 570951913, 604506345, 2684881129, 637536489, 2717911273, 2751465705, 2785018089, 570952041, 604506473, 2684881257, 637536617, 2717911401, 2751465833, 638058857, 2718433641, 2751988073, 2785018217, 570959977, 604514409, 2684889193, 637544553, 2717919337, 2751473769, 570968169, 604522601, 2684897385, 637552745, 2717927529, 2751481961, 638060649, 839387241, 2718435433, 872941673, 2751989865, 2953316457, 639633513, 2720008297, 2753562729, 641730665, 2722105449, 2755659881, 905971817, 2785020009, 2986346601, 3019901033, 2785026153, 2785034345, 3053453417, 34086057, 67640489, 2148015273, 100670633, 2181045417, 2214599849, 101192873, 2181567657, 2215122089, 2248152233, 34086185, 67640617, 2148015401, 100670761, 2181045545, 2214599977, 101193001, 2181567785, 2215122217, 2248152361, 34094121, 67648553, 2148023337, 100678697, 2181053481, 2214607913, 34102313, 67656745, 2148031529, 100686889, 2181061673, 2214616105, 34151465, 67705897, 2148080681, 100736041, 2181110825, 2214665257, 36183081, 69737513, 2150112297, 38280233, 71834665, 2152209449, 101194793, 302521385, 2181569577, 336075817, 2215124009, 2416450601, 102767657, 2183142441, 2216696873, 104864809, 2185239593, 2218794025, 369105961, 2248154153, 2449480745, 2483035177, 101200937, 2181575721, 2215130153, 2248160297, 101209129, 2181583913, 2215138345, 2248168489, 101258281, 2181633065, 2215187497, 2248217641, 103289897, 2183664681, 2217219113, 105387049, 2185761833, 2219316265, 369628201, 2248676393, 2450002985, 2483557417, 2250249257, 2252346409, 2516587561, 35130537, 68684969, 2149059753, 101715113, 2182089897, 2215644329, 102237353, 2182612137, 2216166569, 2249196713, 35130665, 68685097, 2149059881, 101715241, 2182090025, 2215644457, 102237481, 2182612265, 2216166697, 2249196841, 35138601, 68693033, 2149067817, 101723177, 2182097961, 2215652393, 35146793, 68701225, 2149076009, 101731369, 2182106153, 2215660585, 35195945, 68750377, 2149125161, 101780521, 2182155305, 2215709737, 37227561, 70781993, 2151156777, 39324713, 72879145, 2153253929, 102239273, 303565865, 2182614057, 337120297, 2216168489, 2417495081, 103812137, 2184186921, 2217741353, 105909289, 2186284073, 2219838505, 370150441, 2249198633, 2450525225, 2484079657, 102245417, 2182620201, 2216174633, 2249204777, 102253609, 2182628393, 2216182825, 2249212969, 102302761, 2182677545, 2216231977, 2249262121, 104334377, 2184709161, 2218263593, 106431529, 2186806313, 2220360745, 370672681, 2249720873, 2451047465, 2484601897, 2251293737, 2253390889, 2517632041, 34082529, 2148011745, 100667105, 2181041889, 101189345, 2181564129, 2248148705, 34082657, 2148011873, 100667233, 2181042017, 101189473, 2181564257, 2248148833, 34090593, 67645025, 2148019809, 100675169, 2181049953, 2214604385, 34147937, 2148077153, 100732513, 2181107297, 36179553, 69733985, 2150108769, 101191265, 302517857, 2181566049, 2416447073, 102764129, 2183138913, 2216693345, 369102433, 2248150625, 2449477217, 101197409, 2181572193, 2215126625, 2248156769, 101254753, 2181629537, 2248214113, 103286369, 2183661153, 2217215585, 369624673, 2248672865, 2449999457, 2250245729, 2516584033, 34343649, 2148272865, 100928225, 2181303009, 2214857441, 2248409825, 34343777, 67898209, 2148272993, 100928353, 2181303137, 2214857569, 101450593, 2181825377, 2215379809, 2248409953, 34351713, 67906145, 2148280929, 100936289, 2181311073, 2214865505, 34359905, 67914337, 2148289121, 100944481, 2181319265, 2214873697, 101452385, 302778977, 2181827169, 2416708193, 103025249, 2183400033, 2216954465, 105122401, 2185497185, 2219051617, 369363553, 2248411745, 2449738337, 2483292769, 2248417889, 2248426081, 2516845153]
def ts134217750 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1529451041471011278576686140956149044131415009773801504, 1530900852477531365737186836795318132733217603450245376, 1529451041470651589138000817434821166173696549439606816]
def refs134217750 : List Nat := [0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 0, 3, 3, 3, 1, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 3, 2, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 2, 1, 1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2, 2, 2, 2, 3, 0, 3, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 3, 1, 0, 1, 3, 2, 3, 3, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 0, 3, 3, 3, 1, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 3, 3, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work134217750 : certified 134217750 4 ids134217750 ts134217750 refs134217750 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool134217750_04,Pool134217750_05,Pool134217750_14,Pool134217750_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool24585_04L : List (List N) := [[5, 6, 12, 15], [5, 10, 12, 15], [5, 12, 15, 30], [6, 9, 12, 15], [6, 12, 15, 29], [9, 10, 12, 15], [9, 12, 15, 30], [10, 12, 15, 29], [12, 15, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool24585_04 : pool 24585 false 4 = Pool24585_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool24585_05L : List (List N) := [[5, 6, 9, 10, 12], [5, 6, 9, 10, 15], [5, 6, 9, 12, 15], [5, 6, 9, 12, 30], [5, 6, 9, 15, 30], [5, 6, 10, 12, 15], [5, 6, 10, 12, 29], [5, 6, 10, 15, 29], [5, 6, 12, 15, 17], [5, 6, 12, 15, 18], [5, 6, 12, 15, 20], [5, 6, 12, 15, 23], [5, 6, 12, 15, 24], [5, 6, 12, 15, 27], [5, 6, 12, 15, 29], [5, 6, 12, 15, 30], [5, 6, 12, 29, 30], [5, 6, 15, 29, 30], [5, 9, 10, 12, 15], [5, 9, 10, 12, 30], [5, 9, 10, 15, 30], [5, 9, 12, 15, 30], [5, 10, 12, 15, 17], [5, 10, 12, 15, 18], [5, 10, 12, 15, 20], [5, 10, 12, 15, 23], [5, 10, 12, 15, 24], [5, 10, 12, 15, 27], [5, 10, 12, 15, 29], [5, 10, 12, 15, 30], [5, 10, 12, 29, 30], [5, 10, 15, 29, 30], [5, 12, 15, 17, 30], [5, 12, 15, 18, 30], [5, 12, 15, 20, 30], [5, 12, 15, 23, 30], [5, 12, 15, 24, 30], [5, 12, 15, 27, 30], [5, 12, 15, 29, 30], [6, 9, 10, 12, 15], [6, 9, 10, 12, 29], [6, 9, 10, 15, 29], [6, 9, 12, 15, 17], [6, 9, 12, 15, 18], [6, 9, 12, 15, 20], [6, 9, 12, 15, 23], [6, 9, 12, 15, 24], [6, 9, 12, 15, 27], [6, 9, 12, 15, 29], [6, 9, 12, 15, 30], [6, 9, 12, 29, 30], [6, 9, 15, 29, 30], [6, 10, 12, 15, 29], [6, 12, 15, 17, 29], [6, 12, 15, 18, 29], [6, 12, 15, 20, 29], [6, 12, 15, 23, 29], [6, 12, 15, 24, 29], [6, 12, 15, 27, 29], [6, 12, 15, 29, 30], [9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20], [9, 10, 12, 15, 23], [9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30], [9, 10, 12, 29, 30], [9, 10, 15, 29, 30], [9, 12, 15, 17, 30], [9, 12, 15, 18, 30], [9, 12, 15, 20, 30], [9, 12, 15, 23, 30], [9, 12, 15, 24, 30], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30], [10, 12, 15, 17, 29], [10, 12, 15, 18, 29], [10, 12, 15, 20, 29], [10, 12, 15, 23, 29], [10, 12, 15, 24, 29], [10, 12, 15, 27, 29], [10, 12, 15, 29, 30], [12, 15, 17, 29, 30], [12, 15, 18, 29, 30], [12, 15, 20, 29, 30], [12, 15, 23, 29, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool24585_05 : pool 24585 false 5 = Pool24585_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool24585_14L : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool24585_14 : pool 24585 true 4 = Pool24585_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool24585_15L : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool24585_15 : pool 24585 true 5 = Pool24585_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids24585 : List Nat := [37366, 102646, 2134262, 33591542, 268472566, 39286, 561526, 104566, 563318, 2136182, 33593462, 268474486, 2147522678, 626806, 2658422, 34115702, 268996726, 2148044918, 104806, 2136422, 33593702, 268474726, 627046, 2658662, 34115942, 268996966, 2148045158, 2723942, 34181222, 269062246, 39410, 561650, 626930, 563570, 628850, 629090, 38326, 103606, 2135222, 4232374, 33592502, 67146934, 268473526, 562486, 105526, 2137142, 4234294, 268475446, 627766, 2659382, 4756534, 34116662, 67671094, 268997686, 2148045878, 2724902, 4822054, 269063206, 40370, 562610, 627890, 564530, 629810, 630050, 1073779126, 1073844406, 1075876022, 1077973174, 1107333302, 1140887734, 1342214326, 1073781046, 1074303286, 1073846326, 1074305078, 1075877942, 1077975094, 1107335222, 1140889654, 1342216246, 3221264438, 1074368566, 1076400182, 1078497334, 1107857462, 1141411894, 1342738486, 3221786678, 1073846566, 1075878182, 1077975334, 1107335462, 1140889894, 1342216486, 1074368806, 1076400422, 1078497574, 1107857702, 1141412134, 1342738726, 3221786918, 1076465702, 1078562854, 1107922982, 1141477414, 1342804006, 1073781170, 1074303410, 1074368690, 1074305330, 1074370610, 1074370850, 1073781172, 1074303412, 1074368692, 1074305332, 1074370612, 1074370852, 1610650006, 1610715286, 1612746902, 1644204182, 1879085206, 1611174166, 1610717206, 1612748822, 1879087126, 1611239446, 1613271062, 1644728342, 1879609366, 3758657558, 1613336582, 1879674886, 1610652050, 1611174290, 1611239570, 1611241490]
def ts24585 : List Nat := [1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 1530900852477891055175872160316646010690936063784440064, 1385783832008018416201096534951902764123875563907109123, 1529450852890514538049933899462179296013154572290267168, 1385783643427521675674344293457933016005615126423574787, 1530900663897394314649119918822676262572675626300905728, 1387233454434401452273530312818429982565136180434212899, 886888646050520387201300133924345505713901364722571309, 886888457470023646674547892430375757595640927239065645, 843349009250162096206994990004420978723284711465588782, 843348820669665355680242748510451230605024273982083118, 891238079071159716998858192005836405392464526754486541, 891237890490662976472105950511866657274204089270980877, 838999576229522766409436931922930079044721549433673998, 838999387649026025882684690428960330926461111950168334]
def refs24585 : List Nat := [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 3, 1, 3, 1, 1, 1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, 0, 3, 0, 0, 0, 3, 3, 0, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 4, 4, 2, 5, 2, 2, 5, 5, 2, 5, 2, 2, 2, 2, 2, 2, 2, 5, 4, 1, 1, 1, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 1, 1, 4, 4, 4, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 4, 4, 5, 4, 4, 5, 5, 4, 4, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 6, 0, 0, 7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 3, 3, 6, 6, 6, 3, 7, 3, 3, 3, 3, 3, 3, 3, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 0, 0, 7, 7, 0, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 0, 0, 3, 0, 0, 0, 3, 3, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 3, 0, 4, 7, 4, 7, 7, 4, 7, 4, 4, 7, 4, 4, 7, 7, 7, 5, 7, 5, 7, 7, 4, 6, 4, 6, 4, 4, 4, 7, 4, 4, 6, 4, 6, 4, 4, 4, 7, 7, 7, 5, 7, 5, 7, 7, 4, 7, 7, 4, 7, 4, 4, 7, 4, 6, 4, 6, 4, 4, 4, 7, 7, 5, 7, 5, 7, 7, 7, 4, 7, 4, 4, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 4, 4, 5, 4, 4, 5, 5, 4, 4, 6, 7, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 4, 5, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 4, 5, 5, 4, 4, 4, 4, 5, 4, 4, 5, 5, 4, 4, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 4, 4, 0, 7, 2, 0, 7, 5, 0, 7, 0, 2, 0, 2, 0, 0, 0, 7, 4, 1, 1, 3, 6, 4, 4, 1, 7, 1, 1, 3, 1, 3, 1, 1, 4, 7, 7, 4, 7, 4, 4, 7, 4, 6, 4, 6, 4, 4, 4, 7, 7, 5, 7, 5, 7, 7, 1, 0, 7, 4, 4, 7, 7, 2, 1, 1, 6, 7, 7, 1, 7, 4, 0, 3, 0, 4, 0, 5, 4, 4, 8, 8, 8, 9, 10, 9, 9, 11, 8, 10, 11, 8, 10, 10, 11, 9, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 13, 10, 13, 13, 11, 12, 10, 11, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 9, 14, 9, 9, 15, 8, 14, 15, 8, 14, 14, 15, 9, 15, 14, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 9, 10, 9, 9, 11, 8, 10, 11, 8, 10, 10, 11, 9, 11, 10, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 12, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 10, 10, 11, 13, 11, 11, 10, 11, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 9, 9, 15, 10, 10, 15, 12, 9, 10, 9, 9, 15, 9, 12, 12, 12, 10, 10, 9, 9, 15, 12, 10, 12, 12, 10, 10, 15, 9, 15, 10, 12, 15, 12, 9, 10, 9, 9, 15, 9, 10, 15, 12, 9, 10, 15, 9, 15, 15, 10, 12, 12, 10, 10, 9, 9, 15, 10, 10, 15, 12, 9, 10, 9, 9, 15, 9, 12, 12, 12, 9, 10, 9, 9, 15, 9, 10, 15, 12, 10, 10, 15, 9, 15, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 10, 10, 13, 13, 11, 12, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 10, 10, 13, 13, 11, 12, 10, 12, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 8, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 14, 14, 15, 9, 15, 15, 8, 11, 8, 13, 14, 11, 13, 11, 11, 8, 8, 8, 14, 14, 11, 13, 11, 8, 8, 8, 8, 14, 14, 13, 13, 11, 8, 14, 8, 8, 14, 14, 11, 13, 11, 14, 8, 11, 8, 13, 14, 13, 13, 11, 13, 14, 11, 8, 13, 14, 11, 13, 11, 11, 8, 11, 8, 13, 14, 11, 13, 11, 11, 8, 8, 8, 14, 14, 11, 13, 11, 8, 8, 8, 8, 13, 14, 13, 13, 11, 8, 14, 11, 8, 14, 14, 11, 13, 11, 11, 8, 8, 8, 9, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 14, 8, 8, 14, 14, 15, 9, 15, 14, 8, 8, 8, 14, 14, 9, 9, 15, 8, 14, 8, 8, 14, 14, 15, 9, 15, 14, 8, 8, 8, 14, 14, 9, 9, 15, 8, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 11, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 9, 10, 11, 9, 11, 11, 8, 11, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 9, 10, 11, 9, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 8, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 10, 10, 11, 9, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 11, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 11, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 13, 10, 11, 13, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 15, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 9, 14, 15, 9, 15, 15, 8, 15, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 9, 14, 15, 9, 15, 15, 8, 15, 8, 9, 14, 9, 9, 15, 9, 10, 11, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 9, 14, 9, 9, 15, 8, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 8, 11, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 9, 10, 11, 9, 11, 11]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work24585 : certified 24585 4 ids24585 ts24585 refs24585 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool24585_04,Pool24585_05,Pool24585_14,Pool24585_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2105353_04L : List (List N) := [[5, 9, 17, 29], [5, 9, 20, 29], [5, 9, 23, 29], [5, 12, 17, 29], [5, 12, 20, 29], [5, 12, 23, 29], [5, 15, 17, 29], [5, 15, 20, 29], [5, 15, 23, 29]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2105353_04 : pool 2105353 false 4 = Pool2105353_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2105353_05L : List (List N) := [[5, 6, 9, 17, 29], [5, 6, 9, 20, 29], [5, 6, 9, 23, 29], [5, 6, 12, 17, 29], [5, 6, 12, 20, 29], [5, 6, 12, 23, 29], [5, 6, 15, 17, 29], [5, 6, 15, 20, 29], [5, 6, 15, 23, 29], [5, 9, 10, 17, 29], [5, 9, 10, 20, 29], [5, 9, 10, 23, 29], [5, 9, 12, 17, 20], [5, 9, 12, 17, 23], [5, 9, 12, 17, 29], [5, 9, 12, 20, 23], [5, 9, 12, 20, 29], [5, 9, 12, 23, 29], [5, 9, 15, 17, 20], [5, 9, 15, 17, 23], [5, 9, 15, 17, 29], [5, 9, 15, 20, 23], [5, 9, 15, 20, 29], [5, 9, 15, 23, 29], [5, 9, 17, 18, 29], [5, 9, 17, 20, 29], [5, 9, 17, 23, 29], [5, 9, 17, 24, 29], [5, 9, 17, 27, 29], [5, 9, 17, 29, 30], [5, 9, 18, 20, 29], [5, 9, 18, 23, 29], [5, 9, 20, 23, 29], [5, 9, 20, 24, 29], [5, 9, 20, 27, 29], [5, 9, 20, 29, 30], [5, 9, 23, 24, 29], [5, 9, 23, 27, 29], [5, 9, 23, 29, 30], [5, 10, 12, 17, 29], [5, 10, 12, 20, 29], [5, 10, 12, 23, 29], [5, 10, 15, 17, 29], [5, 10, 15, 20, 29], [5, 10, 15, 23, 29], [5, 12, 15, 17, 20], [5, 12, 15, 17, 23], [5, 12, 15, 17, 29], [5, 12, 15, 20, 23], [5, 12, 15, 20, 29], [5, 12, 15, 23, 29], [5, 12, 17, 18, 29], [5, 12, 17, 20, 29], [5, 12, 17, 23, 29], [5, 12, 17, 24, 29], [5, 12, 17, 27, 29], [5, 12, 17, 29, 30], [5, 12, 18, 20, 29], [5, 12, 18, 23, 29], [5, 12, 20, 23, 29], [5, 12, 20, 24, 29], [5, 12, 20, 27, 29], [5, 12, 20, 29, 30], [5, 12, 23, 24, 29], [5, 12, 23, 27, 29], [5, 12, 23, 29, 30], [5, 15, 17, 18, 29], [5, 15, 17, 20, 29], [5, 15, 17, 23, 29], [5, 15, 17, 24, 29], [5, 15, 17, 27, 29], [5, 15, 17, 29, 30], [5, 15, 18, 20, 29], [5, 15, 18, 23, 29], [5, 15, 20, 23, 29], [5, 15, 20, 24, 29], [5, 15, 20, 27, 29], [5, 15, 20, 29, 30], [5, 15, 23, 24, 29], [5, 15, 23, 27, 29], [5, 15, 23, 29, 30], [9, 12, 17, 20, 29], [9, 12, 17, 23, 29], [9, 12, 20, 23, 29], [9, 15, 17, 20, 29], [9, 15, 17, 23, 29], [9, 15, 20, 23, 29], [12, 15, 17, 20, 29], [12, 15, 17, 23, 29], [12, 15, 20, 23, 29]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2105353_05 : pool 2105353 false 5 = Pool2105353_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2105353_14L : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2105353_14 : pool 2105353 true 4 = Pool2105353_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2105353_15L : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2105353_15 : pool 2105353 true 5 = Pool2105353_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids2105353 : List Nat := [537002934, 537019062, 570557110, 604111542, 805438134, 537004854, 537527094, 537020982, 537528886, 541198902, 570559030, 604113462, 805440054, 2684488246, 537021222, 537070374, 541199142, 570559270, 604113702, 805440294, 537543462, 571081510, 604635942, 805962534, 537004978, 537527218, 537529138, 537594658, 537004980, 537527220, 537529140, 537594660, 537920438, 537922230, 537936566, 537985718, 538444470, 542114486, 571474614, 605029046, 806355638, 2685403830, 537922358, 538444598, 537938486, 537987638, 538446390, 542116406, 571476534, 605030966, 806357558, 2685405750, 538460726, 538509878, 542638646, 571998774, 605553206, 806879798, 2685927990, 537922470, 537936806, 537985958, 538444710, 542114726, 571474854, 605029286, 806355878, 2685404070, 537987750, 538002086, 538509990, 542180006, 571540134, 605094566, 806421158, 2685469350, 537938726, 537987878, 538446630, 542116646, 571476774, 605031206, 806357798, 2685405990, 538460966, 538510118, 542638886, 571999014, 605553446, 806880038, 2685928230, 538004006, 538511910, 542181926, 571542054, 605096486, 806423078, 2685471270, 538526246, 542704166, 572064294, 605618726, 806945318, 2685993510, 537922482, 538444722, 537987762, 538510002, 538446642, 538511922, 537988002, 538510242, 538512162, 537922484, 538444724, 537987764, 538510004, 538446644, 538511924, 537988004, 538510244, 538512164, 537924022, 537925814, 537940150, 571478198, 605032630, 806359222, 2685407414, 537925942, 538448182, 537942070, 538449974, 542119990, 571480118, 605034550, 806361142, 2685409334, 537926054, 537940390, 537989542, 538448294, 542118310, 571478438, 605032870, 806359462, 2685407654, 537942310, 537991462, 538450214, 542120230, 571480358, 605034790, 806361382, 2685409574, 538464550, 542642470, 572002598, 605557030, 806883622, 2685931814, 537926066, 538448306, 538450226, 537991586, 538515746, 537926068, 538448308, 538450228, 537991588, 538515748, 545264054, 545265846, 545280182, 578818230, 612372662, 813699254, 545265974, 545788214, 545282102, 545331254, 545790006, 549460022, 578820150, 612374582, 813701174, 2692749366, 545804342, 545853494, 549982262, 579342390, 612896822, 814223414, 2693271606, 545282342, 545331494, 545790246, 549460262, 578820390, 612374822, 813701414, 2692749606, 545804582, 579342630, 612897062, 814223654, 545347622, 578885670, 612440102, 813766694, 545266098, 545788338, 545331378, 545790258, 545855538, 545855778, 545266100, 545788340, 545331380, 545790260, 545855540, 545855780]
def ts2105353 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1387233643014898192800282554312399730683396617917747235, 1530900852477531365737186836795318132733217603450245376, 1387233643014538503361597230791071852725678157583552547, 517936401770200080103295325180285198527499316979848085, 901048960338315929977707937512106566115082261916423277, 901048960338181046438200941191608611880937839291143053, 517936401770334963642802321500783152761643739605128309]
def refs2105353 : List Nat := [0, 1, 1, 2, 3, 3, 3, 3, 2, 3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 0, 1, 1, 1, 1, 0, 1, 0, 2, 3, 3, 3, 0, 3, 1, 3, 2, 1, 1, 2, 1, 3, 3, 3, 3, 2, 3, 1, 3, 1, 3, 0, 2, 1, 3, 3, 1, 3, 1, 3, 0, 2, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 3, 3, 3, 3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 4, 5, 6, 7, 4, 7, 4, 6, 4, 5, 5, 6, 7, 4, 5, 5, 7, 6, 7, 5, 6, 7, 4, 7, 5, 7, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 5, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 5, 5, 6, 7, 4, 5, 5, 7, 6, 7, 5, 6, 7, 4, 7, 5, 7, 4, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 5, 4, 6, 4, 5, 5, 6, 7, 4, 5, 5, 6, 6, 5, 5, 6, 7, 4, 5, 5, 7, 6, 5, 5, 6, 7, 4, 5, 5, 7, 6, 5, 5, 6, 7, 4, 5, 5, 7, 4, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 7, 5, 6, 7, 4, 7, 4, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 6, 7, 5, 6, 7, 4, 7, 5, 7, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 5, 5, 6, 7, 4, 5, 5, 7, 6, 7, 5, 6, 7, 4, 7, 5, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 5, 5, 6, 7, 4, 5, 5, 7, 6, 5, 5, 6, 7, 4, 5, 5, 7, 6, 5, 5, 6, 7, 4, 5, 5, 7, 6, 7, 5, 6, 7, 4, 7, 5, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 5, 5, 6, 7, 4, 5, 5, 6, 6, 5, 5, 6, 7, 4, 5, 5, 7, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 7, 5, 6, 7, 4, 7, 5, 7, 6, 7, 5, 6, 7, 4, 7, 4, 7, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 5, 5, 6, 7, 4, 5, 5, 6, 6, 7, 5, 6, 7, 4, 7, 4, 7, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 6, 5, 6, 7, 4, 5, 4, 6, 6, 4, 5, 6, 7, 4, 5, 4, 6, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 6, 5, 6, 7, 4, 5, 4, 6, 6, 6, 5, 6, 7, 4, 5, 4, 6, 6, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 5, 4, 6, 4, 6, 5, 6, 7, 4, 5, 5, 6, 6, 6, 5, 6, 7, 4, 5, 5, 6, 6, 6, 5, 6, 7, 4, 5, 5, 6, 6, 6, 5, 6, 7, 4, 5, 5, 6, 6, 5, 5, 6, 7, 4, 5, 5, 6, 4, 4, 5, 6, 7, 4, 5, 4, 7, 4, 4, 5, 6, 7, 4, 5, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 4, 5, 6, 7, 4, 7, 4, 7, 4, 6, 5, 6, 7, 4, 7, 5, 6, 6, 7, 5, 6, 7, 4, 7, 4, 7, 6, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 4, 5, 6, 7, 4, 7, 4, 7, 4, 4, 5, 6, 7, 4, 7, 4, 7, 4, 6, 5, 6, 7, 4, 5, 5, 6, 6, 4, 5, 6, 7, 4, 5, 4, 6, 4, 5, 5, 6, 7, 4, 5, 5, 7, 6, 6, 5, 6, 7, 4, 7, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 7, 4, 7, 5, 6, 7, 4, 7, 5, 7, 4, 6, 5, 6, 7, 4, 5, 4, 6, 6, 4, 5, 6, 7, 4, 7, 4, 6, 4, 4, 5, 6, 7, 4, 7, 4, 6, 4]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work2105353 : certified 2105353 4 ids2105353 ts2105353 refs2105353 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool2105353_04,Pool2105353_05,Pool2105353_14,Pool2105353_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool268443657_04L : List (List N) := [[5, 12, 20, 29], [5, 12, 24, 29], [5, 12, 29, 30], [9, 12, 20, 29], [9, 12, 24, 29], [9, 12, 29, 30], [12, 15, 20, 29], [12, 15, 24, 29], [12, 15, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool268443657_04 : pool 268443657 false 4 = Pool268443657_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool268443657_05L : List (List N) := [[5, 6, 12, 20, 29], [5, 6, 12, 24, 29], [5, 6, 12, 29, 30], [5, 9, 12, 20, 24], [5, 9, 12, 20, 29], [5, 9, 12, 20, 30], [5, 9, 12, 24, 29], [5, 9, 12, 24, 30], [5, 9, 12, 29, 30], [5, 9, 20, 24, 29], [5, 9, 20, 29, 30], [5, 9, 24, 29, 30], [5, 10, 12, 20, 29], [5, 10, 12, 24, 29], [5, 10, 12, 29, 30], [5, 12, 15, 20, 24], [5, 12, 15, 20, 29], [5, 12, 15, 20, 30], [5, 12, 15, 24, 29], [5, 12, 15, 24, 30], [5, 12, 15, 29, 30], [5, 12, 17, 20, 29], [5, 12, 17, 24, 29], [5, 12, 17, 29, 30], [5, 12, 18, 20, 29], [5, 12, 18, 24, 29], [5, 12, 18, 29, 30], [5, 12, 20, 23, 29], [5, 12, 20, 24, 29], [5, 12, 20, 27, 29], [5, 12, 20, 29, 30], [5, 12, 23, 24, 29], [5, 12, 23, 29, 30], [5, 12, 24, 27, 29], [5, 12, 24, 29, 30], [5, 12, 27, 29, 30], [5, 15, 20, 24, 29], [5, 15, 20, 29, 30], [5, 15, 24, 29, 30], [6, 9, 12, 20, 29], [6, 9, 12, 24, 29], [6, 9, 12, 29, 30], [6, 12, 15, 20, 29], [6, 12, 15, 24, 29], [6, 12, 15, 29, 30], [9, 10, 12, 20, 29], [9, 10, 12, 24, 29], [9, 10, 12, 29, 30], [9, 12, 15, 20, 24], [9, 12, 15, 20, 29], [9, 12, 15, 20, 30], [9, 12, 15, 24, 29], [9, 12, 15, 24, 30], [9, 12, 15, 29, 30], [9, 12, 17, 20, 29], [9, 12, 17, 24, 29], [9, 12, 17, 29, 30], [9, 12, 18, 20, 29], [9, 12, 18, 24, 29], [9, 12, 18, 29, 30], [9, 12, 20, 23, 29], [9, 12, 20, 24, 29], [9, 12, 20, 27, 29], [9, 12, 20, 29, 30], [9, 12, 23, 24, 29], [9, 12, 23, 29, 30], [9, 12, 24, 27, 29], [9, 12, 24, 29, 30], [9, 12, 27, 29, 30], [9, 15, 20, 24, 29], [9, 15, 20, 29, 30], [9, 15, 24, 29, 30], [10, 12, 15, 20, 29], [10, 12, 15, 24, 29], [10, 12, 15, 29, 30], [12, 15, 17, 20, 29], [12, 15, 17, 24, 29], [12, 15, 17, 29, 30], [12, 15, 18, 20, 29], [12, 15, 18, 24, 29], [12, 15, 18, 29, 30], [12, 15, 20, 23, 29], [12, 15, 20, 24, 29], [12, 15, 20, 27, 29], [12, 15, 20, 29, 30], [12, 15, 23, 24, 29], [12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool268443657_05 : pool 268443657 false 5 = Pool268443657_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool268443657_14L : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool268443657_14 : pool 268443657 true 4 = Pool268443657_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool268443657_15L : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool268443657_15 : pool 268443657 true 5 = Pool268443657_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids268443657 : List Nat := [537924022, 537925814, 537940150, 537989302, 538448054, 540020918, 542118070, 571478198, 605032630, 2685407414, 537925942, 538448182, 537942070, 537991222, 538449974, 540022838, 542119990, 571480118, 605034550, 2685409334, 538464310, 538513462, 540545078, 542642230, 572002358, 605556790, 2685931574, 537926054, 537940390, 537989542, 538448294, 540021158, 542118310, 571478438, 605032870, 2685407654, 537991334, 538005670, 538513574, 540086438, 542183590, 571543718, 605098150, 2685472934, 537942310, 537991462, 538450214, 540023078, 542120230, 571480358, 605034790, 2685409574, 538464550, 538513702, 540545318, 542642470, 572002598, 605557030, 2685931814, 538007590, 538515494, 540088358, 542185510, 571545638, 605100070, 2685474854, 538529830, 540610598, 542707750, 572067878, 605622310, 2685997094, 537926066, 538448306, 537991346, 538513586, 538450226, 538515506, 537991586, 538513826, 538515746, 537926068, 538448308, 537991348, 538513588, 538450228, 538515508, 537991588, 538513828, 538515748, 553652662, 553654454, 553668790, 553717942, 554176694, 555749558, 557846710, 587206838, 620761270, 2701136054, 553654582, 554176822, 553670710, 553719862, 554178614, 555751478, 557848630, 587208758, 620763190, 2701137974, 554192950, 554242102, 556273718, 558370870, 587730998, 621285430, 2701660214, 553654694, 553669030, 553718182, 554176934, 555749798, 557846950, 587207078, 620761510, 2701136294, 553719974, 553734310, 554242214, 555815078, 557912230, 587272358, 620826790, 2701201574, 553670950, 553720102, 554178854, 555751718, 557848870, 587208998, 620763430, 2701138214, 554193190, 554242342, 556273958, 558371110, 587731238, 621285670, 2701660454, 553736230, 554244134, 555816998, 557914150, 587274278, 620828710, 2701203494, 554258470, 556339238, 558436390, 587796518, 621350950, 2701725734, 553654706, 554176946, 553719986, 554242226, 554178866, 554244146, 553720226, 554242466, 554244386, 553654708, 554176948, 553719988, 554242228, 554178868, 554244148, 553720228, 554242468, 554244388, 1610617270, 1610619062, 1610633398, 1610682550, 1611141302, 1612714166, 1614811318, 1644171446, 1677725878, 3758100662, 1610619190, 1611141430, 1610635318, 1610684470, 1611143222, 1612716086, 1614813238, 1644173366, 1677727798, 3758102582, 1611157558, 1611206710, 1613238326, 1615335478, 1644695606, 1678250038, 3758624822, 1610619302, 1610633638, 1610682790, 1611141542, 1612714406, 1614811558, 1644171686, 1677726118, 3758100902, 1610684582, 1610698918, 1611206822, 1612779686, 1614876838, 1644236966, 1677791398, 3758166182, 1610635558, 1610684710, 1611143462, 1612716326, 1614813478, 1644173606, 1677728038, 3758102822, 1611157798, 1611206950, 1613238566, 1615335718, 1644695846, 1678250278, 3758625062, 1610700838, 1611208742, 1612781606, 1614878758, 1644238886, 1677793318, 3758168102, 1611223078, 1613303846, 1615400998, 1644761126, 1678315558, 3758690342, 1610619314, 1611141554, 1610684594, 1611206834, 1611143474, 1611208754, 1610684834, 1611207074, 1611208994, 1610619316, 1611141556, 1610684596, 1611206836, 1611143476, 1611208756, 1610684836, 1611207076, 1611208996, 537956758, 537958550, 537972886, 538022038, 538480790, 540053654, 542150806, 571510934, 605065366, 2685440150, 537958678, 538480918, 537974806, 538023958, 538482710, 540055574, 542152726, 571512854, 605067286, 2685442070, 538497046, 538546198, 540577814, 542674966, 572035094, 605589526, 2685964310, 537958790, 537973126, 538022278, 538481030, 540053894, 542151046, 571511174, 605065606, 2685440390, 538024070, 538038406, 538546310, 540119174, 542216326, 571576454, 605130886, 2685505670, 537975046, 538024198, 538482950, 540055814, 542152966, 571513094, 605067526, 2685442310, 538497286, 538546438, 540578054, 542675206, 572035334, 605589766, 2685964550, 538040326, 538548230, 540121094, 542218246, 571578374, 605132806, 2685507590, 538562566, 540643334, 542740486, 572100614, 605655046, 2686029830, 537958802, 538481042, 538024082, 538546322, 538482962, 538548242, 538024322, 538546562, 538548482, 537958804, 538481044, 538024084, 538546324, 538482964, 538548244, 538024324, 538546564, 538548484, 1610650006, 1610651798, 1610666134, 1610715286, 1611174038, 1612746902, 1614844054, 1644204182, 1677758614, 3758133398, 1611174166, 1610668054, 1610717206, 1611175958, 1612748822, 1614845974, 1644206102, 1677760534, 3758135318, 1611190294, 1611239446, 1613271062, 1615368214, 1644728342, 1678282774, 3758657558, 1610717318, 1610731654, 1611239558, 1612812422, 1614909574, 1644269702, 1677824134, 3758198918, 1611255814, 1613336582, 1615433734, 3758723078, 1610652050, 1611174290, 1610717330, 1611239570, 1611241490, 1610652052, 1611174292, 1610717332, 1611239572, 1611241492]
def ts268443657 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900663897394314649119918822676262572675626300905728, 890562864670778208139157211121682477666933421481565197, 890562676090281467612404969627712729548672983998059533]
def refs268443657 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work268443657 : certified 268443657 4 ids268443657 ts268443657 refs268443657 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool268443657_04,Pool268443657_05,Pool268443657_14,Pool268443657_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2415919113_04L : List (List N) := [[12, 15, 29, 30], [12, 23, 29, 30], [12, 27, 29, 30], [15, 20, 29, 30], [15, 24, 29, 30], [20, 23, 29, 30], [20, 27, 29, 30], [23, 24, 29, 30], [24, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_04 : pool 2415919113 false 4 = Pool2415919113_04L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2415919113_05L : List (List N) := [[5, 12, 15, 29, 30], [5, 12, 23, 29, 30], [5, 12, 27, 29, 30], [5, 15, 20, 29, 30], [5, 15, 24, 29, 30], [5, 20, 23, 29, 30], [5, 20, 27, 29, 30], [5, 23, 24, 29, 30], [5, 24, 27, 29, 30], [6, 12, 15, 29, 30], [6, 12, 23, 29, 30], [6, 12, 27, 29, 30], [6, 15, 20, 29, 30], [6, 15, 24, 29, 30], [6, 20, 23, 29, 30], [6, 20, 27, 29, 30], [6, 23, 24, 29, 30], [6, 24, 27, 29, 30], [9, 12, 15, 29, 30], [9, 12, 23, 29, 30], [9, 12, 27, 29, 30], [9, 15, 20, 29, 30], [9, 15, 24, 29, 30], [9, 20, 23, 29, 30], [9, 20, 27, 29, 30], [9, 23, 24, 29, 30], [9, 24, 27, 29, 30], [10, 12, 15, 29, 30], [10, 12, 23, 29, 30], [10, 12, 27, 29, 30], [10, 15, 20, 29, 30], [10, 15, 24, 29, 30], [10, 20, 23, 29, 30], [10, 20, 27, 29, 30], [10, 23, 24, 29, 30], [10, 24, 27, 29, 30], [12, 15, 17, 29, 30], [12, 15, 18, 29, 30], [12, 15, 20, 23, 29], [12, 15, 20, 23, 30], [12, 15, 20, 27, 29], [12, 15, 20, 27, 30], [12, 15, 20, 29, 30], [12, 15, 23, 24, 29], [12, 15, 23, 24, 30], [12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 27, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30], [12, 17, 23, 29, 30], [12, 17, 27, 29, 30], [12, 18, 23, 29, 30], [12, 18, 27, 29, 30], [12, 20, 23, 27, 29], [12, 20, 23, 27, 30], [12, 20, 23, 29, 30], [12, 20, 27, 29, 30], [12, 23, 24, 27, 29], [12, 23, 24, 27, 30], [12, 23, 24, 29, 30], [12, 23, 27, 29, 30], [12, 24, 27, 29, 30], [15, 17, 20, 29, 30], [15, 17, 24, 29, 30], [15, 18, 20, 29, 30], [15, 18, 24, 29, 30], [15, 20, 23, 24, 29], [15, 20, 23, 24, 30], [15, 20, 23, 29, 30], [15, 20, 24, 27, 29], [15, 20, 24, 27, 30], [15, 20, 24, 29, 30], [15, 20, 27, 29, 30], [15, 23, 24, 29, 30], [15, 24, 27, 29, 30], [17, 20, 23, 29, 30], [17, 20, 27, 29, 30], [17, 23, 24, 29, 30], [17, 24, 27, 29, 30], [18, 20, 23, 29, 30], [18, 20, 27, 29, 30], [18, 23, 24, 29, 30], [18, 24, 27, 29, 30], [20, 23, 24, 27, 29], [20, 23, 24, 27, 30], [20, 23, 24, 29, 30], [20, 23, 27, 29, 30], [20, 24, 27, 29, 30], [23, 24, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_05 : pool 2415919113 false 5 = Pool2415919113_05L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2415919113_14L : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_14 : pool 2415919113 true 4 = Pool2415919113_14L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def Pool2415919113_15L : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 13], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 13], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 13, 19], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 7, 8, 11], [1, 2, 7, 8, 13], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 11, 16], [1, 2, 7, 13, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 8, 11, 13], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 13, 19], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 11, 13, 16], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 13, 16, 19], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_15 : pool 2415919113 true 5 = Pool2415919113_15L := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
def ids2415919113 : List Nat := [1610650006, 1610657942, 1610715286, 1612746902, 1644204182, 1611174166, 1610659862, 1610717206, 1612748822, 1611182102, 1611239446, 1613271062, 1644728342, 1611247622, 1613336582, 1610652050, 1611174290, 1611239570, 1611241490, 1619005846, 1619007638, 1619013782, 1652560022, 1619007766, 1619530006, 1619015702, 1619073046, 1619531798, 1621104662, 1652561942, 1619537942, 1619595286, 1621626902, 1653084182, 1619015942, 1619073286, 1619532038, 1621104902, 1652562182, 1619538182, 1653084422, 1619081222, 1652627462, 1619007890, 1619530130, 1619073170, 1619532050, 1619597330, 1619597570]
def ts2415919113 : List Nat := [1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 1529450852890514538049933899462179296013154572290267168, 1387233454434401452273530312818429982565136180434212899, 1530900852477891055175872160316646010690936063784440064, 1385783643427521675674344293457933016005615126423574787, 1385783832008018416201096534951902764123875563907109123, 1530900663897394314649119918822676262572675626300905728, 1387233643014538503361597230791071852725678157583552547, 1385783832007658726762411211430574886166157103572914435, 1387233077273048281781340506309162608370896845132863523, 1385783266266168505182154486948665641811375791122225411, 1529451041470651589138000817434821166173696549439606816, 1530900852477531365737186836795318132733217603450245376, 1529450475729161367557744092952911921818915236988917792, 1530900286736041144156930112313408888378436290999556352, 1529450852889975003891905914180187479076576881789018144, 1387233454433861918115502327536438165628558489932963875, 1385783643426982141516316308175941199069037435922325763, 1530900663896854780491091933540684445636097935799656704, 1387233077272868437061997844548498669392037614965809187, 1385783266265988660462811825188001702832516560955171075, 1529450475728981522838401431192247982840056006821863456, 1530900286735861299437587450552744949399577060832502016, 3045065136907335519945595958061200778683115361329215, 146712274599900197895535201962307480786222561228022044, 146712274599720353176192540201643541807363331060996380, 3045065136727490800602934197397261799823885194303551, 3044687975913854466441112970121704542162240394403903, 146711708858230131595935815719734297452582018610565404, 3044499395237269220346209715488017445042572743872575, 3044687975374320308413127688129887605584549893412927, 146711897438906716842030718974367984549701686261096732, 3044499394877579781660886194160139487324112409907263, 146711897438367182684002733692376167613123995760105756, 146711708857870442157250492198406419494863558276600092, 145262463593020421296349182601810514226701507217383484, 145262463592840576577006520841146575247842277050357820, 1595254130027558920759576597564234219162061350691103, 1595254129847714201416914836900295240302831183665439, 145262086432026940242844699613871017990180632250458172, 145261897851350354996749796359237330893060964599926844, 1594688388357492621160190354991050885521518733234463, 145262086431487406084816714331879201053602941749467196, 1594876968494543709227108327632921046063495882774815, 145261897850990665558064472837909452935342504265961532, 1594688387997803182474866833663172927803058399269151, 1594876969034077867255093609624737982641186383765791]
def refs2415919113 : List Nat := [0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 2, 2, 3, 0, 0, 3, 4, 0, 3, 5, 4, 0, 0, 4, 0, 4, 0, 3, 1, 2, 2, 1, 1, 6, 7, 2, 3, 1, 6, 1, 1, 6, 1, 6, 3, 2, 2, 3, 3, 2, 3, 2, 7, 2, 2, 7, 2, 7, 2, 3, 5, 3, 3, 5, 3, 5, 3, 2, 1, 0, 3, 2, 3, 4, 1, 1, 7, 3, 3, 1, 3, 2, 0, 6, 0, 2, 0, 5, 2, 2, 0, 0, 4, 0, 8, 8, 8, 9, 8, 0, 0, 0, 4, 0, 0, 0, 4, 0, 4, 0, 4, 0, 0, 4, 0, 4, 0, 8, 8, 9, 8, 8, 8, 9, 8, 9, 8, 8, 9, 8, 8, 9, 8, 9, 4, 0, 0, 0, 4, 0, 4, 0, 4, 0, 8, 8, 9, 8, 0, 4, 0, 8, 8, 9, 8, 0, 8, 9, 8, 9, 8, 9, 4, 8, 8, 8, 4, 4, 8, 8, 8, 0, 0, 0, 9, 0, 0, 9, 9, 0, 2, 10, 7, 2, 2, 2, 7, 2, 7, 2, 2, 2, 10, 11, 10, 10, 10, 11, 10, 11, 7, 2, 10, 10, 2, 10, 11, 2, 7, 2, 2, 2, 7, 2, 7, 2, 10, 7, 2, 10, 10, 2, 10, 11, 7, 2, 10, 10, 10, 2, 10, 11, 7, 2, 2, 7, 2, 7, 2, 10, 11, 10, 10, 11, 10, 11, 10, 11, 10, 11, 10, 11, 7, 7, 10, 10, 10, 10, 10, 7, 10, 2, 2, 11, 2, 2, 11, 2, 2, 11, 1, 1, 1, 6, 12, 12, 13, 12, 1, 12, 12, 12, 13, 12, 12, 12, 13, 12, 13, 12, 13, 12, 12, 13, 12, 13, 12, 1, 1, 6, 1, 1, 1, 6, 1, 6, 1, 1, 6, 1, 1, 6, 1, 6, 1, 6, 1, 1, 1, 6, 1, 6, 1, 6, 12, 13, 12, 1, 12, 1, 6, 12, 13, 12, 1, 12, 13, 12, 13, 12, 13, 12, 1, 1, 1, 13, 13, 13, 1, 1, 1, 6, 12, 12, 12, 12, 12, 6, 6, 12, 14, 3, 3, 5, 3, 3, 3, 5, 3, 5, 3, 14, 3, 5, 3, 3, 3, 5, 3, 5, 3, 5, 14, 3, 14, 15, 14, 3, 15, 14, 14, 14, 15, 14, 15, 14, 3, 3, 5, 14, 3, 14, 15, 14, 3, 5, 14, 14, 3, 14, 15, 14, 15, 14, 14, 15, 14, 15, 14, 3, 5, 3, 3, 5, 3, 5, 15, 14, 15, 14, 15, 14, 3, 15, 3, 3, 3, 3, 3, 15, 15, 5, 14, 5, 14, 14, 5, 14, 14, 14, 12, 8, 8, 12, 12, 8, 8, 12, 8, 12, 12, 12, 13, 12, 16, 17, 13, 12, 13, 12, 13, 12, 16, 17, 12, 17, 18, 8, 8, 9, 16, 17, 8, 9, 8, 9, 8, 8, 9, 17, 8, 16, 19, 16, 8, 12, 16, 17, 17, 16, 17, 16, 17, 18, 16, 17, 18, 17, 18, 19, 16, 17, 19, 16, 19, 16, 17, 16, 17, 16, 17, 16, 8, 8, 13, 17, 17, 19, 8, 17, 17, 12, 9, 12, 16, 12, 16, 16, 18, 16, 16, 16, 19, 16, 16, 20, 19, 16, 19, 16, 20, 20, 20, 16, 16, 20, 19, 16, 20, 21, 20, 21, 16, 20, 21, 20, 21, 20, 20, 16, 16, 20, 19, 16, 20, 21, 16, 19, 16, 16, 19, 16, 19, 16, 20, 21, 16, 20, 20, 21, 20, 21, 20, 21, 20, 20, 21, 20, 21, 19, 16, 20, 19, 16, 19, 16, 20, 16, 19, 16, 20, 21, 20, 20, 19, 19, 20, 20, 19, 20, 20, 16, 21, 16, 16, 21, 16, 16, 16, 21, 17, 17, 17, 18, 22, 17, 17, 18, 17, 18, 22, 17, 17, 22, 22, 17, 17, 18, 23, 22, 17, 18, 17, 17, 18, 17, 18, 22, 17, 22, 22, 17, 17, 18, 23, 22, 22, 23, 22, 17, 23, 22, 23, 22, 23, 22, 22, 17, 23, 22, 23, 22, 17, 18, 22, 17, 18, 17, 18, 23, 22, 22, 23, 22, 23, 22, 17, 22, 17, 18, 23, 22, 17, 17, 23, 17, 17, 17, 23, 17, 23, 22, 18, 22, 18, 18, 22, 22, 22, 22, 14, 10, 10, 14, 22, 20, 20, 22, 20, 22, 14, 14, 10, 11, 22, 20, 10, 11, 10, 11, 20, 21, 22, 20, 21, 20, 21, 10, 15, 14, 22, 20, 15, 14, 15, 14, 10, 23, 22, 20, 23, 22, 23, 22, 10, 14, 14, 10, 10, 14, 10, 14, 15, 14, 22, 20, 21, 20, 14, 10, 11, 20, 23, 22, 10, 22, 20, 22, 20, 22, 20, 22, 10, 20, 10, 20, 10, 20, 15, 23, 20, 14, 14, 22, 22, 11, 21, 14, 22, 22, 24, 25, 26, 24, 27, 28, 29, 30, 31, 27, 25, 31, 32, 27, 32, 33, 30, 31, 25, 25, 26, 32, 27, 32, 33, 30, 33, 24, 28, 26, 24, 34, 28, 33, 30, 34, 24, 28, 26, 24, 27, 28, 29, 35, 35, 27, 25, 26, 24, 27, 28, 33, 35, 31, 26, 25, 26, 24, 34, 30, 33, 30, 34, 27, 25, 31, 24, 27, 29, 29, 35, 31, 24, 28, 31, 32, 34, 30, 33, 30, 33, 36, 36, 37, 38, 39, 40, 41, 42, 43, 36, 36, 44, 40, 39, 40, 41, 45, 44, 36, 36, 37, 40, 39, 40, 46, 42, 46, 37, 47, 37, 38, 43, 47, 41, 45, 43, 38, 47, 37, 38, 39, 47, 41, 45, 45, 37, 36, 37, 38, 39, 40, 46, 45, 43, 37, 36, 37, 38, 43, 42, 46, 42, 43, 39, 36, 44, 38, 39, 41, 41, 45, 44, 36, 47, 44, 40, 43, 41, 41, 45, 45, 24, 28, 26, 32, 27, 28, 29, 30, 33, 25, 25, 31, 32, 27, 32, 29, 30, 31, 25, 25, 31, 32, 27, 30, 33, 30, 33, 24, 28, 26, 24, 34, 28, 29, 30, 34, 24, 28, 31, 24, 27, 28, 29, 35, 35, 27, 25, 31, 24, 27, 28, 33, 35, 31, 26, 28, 26, 32, 34, 30, 33, 30, 33, 27, 28, 31, 32, 27, 29, 29, 35, 35, 24, 28, 31, 32, 34, 30, 29, 30, 33, 36, 47, 37, 40, 39, 40, 41, 42, 45, 36, 36, 44, 40, 39, 40, 41, 42, 44, 36, 36, 37, 40, 43, 40, 46, 42, 46, 38, 47, 37, 38, 43, 47, 41, 42, 43, 38, 47, 37, 38, 43, 41, 41, 45, 45, 37, 36, 37, 38, 43, 40, 46, 45, 43, 37, 47, 37, 40, 43, 42, 46, 42, 46, 39, 47, 44, 40, 39, 41, 41, 45, 45, 36, 47, 44, 40, 43, 41, 41, 42, 45, 24, 28, 26, 24, 27, 28, 29, 30, 31, 36, 36, 37, 40, 39, 40, 41, 42, 43, 24, 25, 26, 24, 27, 28, 33, 30, 31, 36, 36, 37, 38, 39, 40, 41, 45, 43, 25, 28, 26, 24, 34, 28, 33, 30, 33, 36, 36, 37, 40, 43, 47, 46, 42, 43, 36, 36, 37, 24, 43, 40, 41, 30, 43, 24, 28, 31, 24, 27, 32, 29, 35, 31, 38, 36, 44, 40, 39, 40, 41, 45, 45, 24, 36, 31, 24, 27, 28, 41, 30, 31, 24, 28, 31, 32, 27, 28, 29, 30, 33, 36, 47, 37, 40, 43, 40, 41, 42, 45, 36, 28, 37, 40, 27, 40, 41, 45, 45, 24, 28, 37, 40, 27, 28, 33, 30, 33, 27, 25, 31, 32, 27, 32, 33, 35, 31, 25, 25, 31, 32, 34, 30, 33, 30, 33, 39, 36, 44, 40, 39, 40, 46, 45, 44, 36, 36, 44, 40, 43, 42, 46, 42, 46, 26, 25, 31, 32, 27, 30, 33, 30, 31, 37, 36, 37, 40, 43, 40, 46, 42, 44, 37, 36, 37, 40, 27, 40, 33, 45, 43, 36, 36, 37, 40, 43, 40, 33, 30, 43, 27, 25, 31, 32, 27, 29, 33, 30, 33, 36, 36, 44, 40, 39, 41, 41, 45, 46, 36, 36, 31, 40, 27, 40, 41, 45, 45, 27, 36, 31, 40, 27, 30, 33, 30, 31, 36, 36, 31, 40, 43, 41, 41, 30, 45, 26, 28, 26, 24, 34, 28, 33, 35, 34, 24, 28, 31, 24, 34, 29, 29, 35, 35, 37, 47, 37, 38, 43, 47, 46, 45, 43, 38, 47, 44, 38, 43, 41, 41, 45, 45, 27, 28, 31, 24, 27, 28, 29, 35, 34, 39, 47, 37, 38, 43, 41, 41, 45, 43, 27, 28, 37, 24, 27, 28, 33, 45, 31, 24, 28, 26, 24, 34, 30, 33, 30, 35, 37, 47, 37, 38, 43, 42, 41, 45, 45, 37, 28, 37, 24, 43, 41, 41, 45, 43, 24, 28, 37, 24, 43, 28, 33, 30, 33, 24, 28, 31, 24, 27, 28, 41, 45, 31, 24, 28, 31, 24, 43, 30, 41, 30, 33, 27, 25, 31, 24, 34, 30, 33, 35, 31, 26, 28, 26, 24, 34, 30, 33, 30, 33, 27, 28, 31, 24, 27, 29, 29, 35, 31, 27, 28, 31, 32, 34, 30, 33, 35, 33, 37, 36, 44, 38, 43, 41, 46, 45, 43, 37, 36, 37, 40, 43, 42, 46, 42, 43, 39, 36, 44, 40, 39, 41, 41, 45, 45, 37, 47, 44, 40, 43, 41, 46, 45, 45, 27, 28, 31, 24, 34, 30, 33, 35, 31, 37, 36, 44, 40, 43, 41, 46, 45, 43, 37, 36, 31, 24, 43, 41, 41, 45, 43, 27, 36, 31, 24, 43, 30, 33, 30, 31, 37, 28, 37, 40, 43, 41, 33, 45, 45, 27, 28, 31, 40, 27, 30, 33, 45, 33]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work2415919113 : certified 2415919113 4 ids2415919113 ts2415919113 refs2415919113 := by
  unfold certified
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool2415919113_04,Pool2415919113_05,Pool2415919113_14,Pool2415919113_15]
  decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids32790.map (fun h => (32790,h)) ++ (ids16777238.map (fun h => (16777238,h)) ++ (ids134217750.map (fun h => (134217750,h)) ++ (ids24585.map (fun h => (24585,h)) ++ (ids2105353.map (fun h => (2105353,h)) ++ (ids268443657.map (fun h => (268443657,h)) ++ (ids2415919113.map (fun h => (2415919113,h)) ++ ([])))))))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact False.elim ((by decide : 1 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 9 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 129 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 2147483649 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 22 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 8201 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 268435465 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : 278 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 105 ∉ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) subd)
    · refine ⟨_,_,_,work32790,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work16777238,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work134217750,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work24585,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2105353,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work268443657,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2415919113,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat)) (hd : D ∈ charts (count u x))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
