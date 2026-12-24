import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem degree (u : Nat) (hu : u = 25) (i : Fin 27) :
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

theorem allFlips (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) :
    (∑ i, flips u x i) = 25 := by
  have uniq (i : Fin 26) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 26) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 26) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 26) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem positive (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
:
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
  let lastV := q x 26
  have same (i j : Fin 27) (hi : i ≠ 26) (hj : j ≠ 26) : x i 0 = x j 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  have deg (v : W) : A (mass x) v ≤ 2 + 8 * hole x v +
      (if lastV = v then 8 else 0) + (if edge v lastV then 1 else 0) := by
    have ht : A (mass x) v ≤ A (fun _ => 1) v + A (fun _ => 1) v := by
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
    by_cases hv : ∃ i, q x i = v
    · obtain ⟨i,rfl⟩ := hv
      have ho : hole x (q x i) = 0 := by unfold hole occ; rw [if_pos ⟨i,rfl⟩]; decide
      rw [ho]
      by_cases hi : i = 26
      · subst i; rw [if_pos (show lastV = q x 26 from rfl)]; split <;> omega
      have sum : A (mass x) (q x i) ≤ ∑ j : Fin 27, ((if seq u i j then (1:ℤ) else 0) +
          (if (26:Fin 27) = j then (if edge (q x i) lastV then 1 else 0) else 0)) := by
        unfold mass
        rw [adjPush]
        apply monotoneZ
        intro j
        by_cases hj : j = 26
        · subst j; unfold lastV; split_ifs <;> omega
        have e : edge (q x i) (q x j) ↔ seq u i j := by rw [adj u x hx]; simp [same i j hi hj]
        rw [if_neg (Ne.symm hj),if_congr e rfl rfl]; omega
      rw [Finset.sum_add_distrib,degree u hu,Fintype.sum_ite_eq] at sum
      unfold last at sum
      split_ifs at sum ⊢ <;> omega
    · unfold hole occ
      rw [if_neg hv]; split_ifs <;> omega
  have sym (v w : W) : edge v w ↔ edge w v := by
    constructor <;> rintro ⟨a,d,e⟩ <;> exact ⟨a,Ne.symm d,fun b ne => (e b ne).symm⟩
  have one (w : W) : (∑ v, if edge v w then (1:ℤ) else 0) = 5 := by
    simp_rw [fun v => sym v w]
    exact five _
  have totalA : (∑ v, A (mass x) v) = 135 := by
    unfold mass
    simp only [adjPush]
    rw [Finset.sum_comm]
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide
  have hsum := monotoneZ _ _ deg
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  simp only [totalA,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    ← sumL 8 (hole x),(total u x hx).2,one,Fintype.sum_ite_eq] at hsum
  omega

theorem charge (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 26)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 26 := ⟨u,by omega⟩
  have alt (i : Fin 26) : tone (q x i.castSucc) + tone (q x i.succ) =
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
  have b := finS (fun i : Fin 27 => tone (q x i))
  have c := finE (fun i : Fin 27 => tone (q x i))
  rw [show Fin.last 26 = 26 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 26) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 27, tone (q x i)) =
      2 * (∑ i : Fin 26, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 26) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 26) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair26.Solo
end
namespace Q6TwoAxis.Pair26.Solo
theorem rotateMin (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
:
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
  refine ⟨p,hy,positive u y hu hy,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26.Solo

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo

theorem massNear (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem need3 (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 26, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 26) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u v : W)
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

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo

theorem toneBound (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 26)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 5 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem neighbor (x : X) (hx : ordered 25 x) (v : W) (d : doubl x v = 1) :
    ∃ w, edge v w ∧ hole x w = 0 := by
  obtain ⟨j,a,b⟩ := stepOfDouble 25 x rfl hx v d
  have key (i t z : Fin 27) (gi : q x i = v) (gz : q x z = v)
      (s : seq 25 i t) (n : ¬(t = z ∨ seq 25 t z)) : edge v (q x t) := by
    rcases (adj 25 x hx i t).mp s with ⟨_,e⟩|⟨_,eq⟩
    · exact gi ▸ e
    exact False.elim (n (atMostTwo 25 x hx t z (eq.symm.trans (gi.trans gz.symm))))
  have hole0 (i : Fin 27) : hole x (q x i) = 0 := by
    unfold hole occ
    rw [if_pos (show ∃ k, q x k = q x i from ⟨i,rfl⟩)]; decide
  by_cases h : j.val = 0
  · exact ⟨_,key j.succ 2 j.castSucc b a (by unfold seq; simp [h]) (by simp [seq,h,Fin.ext_iff]),hole0 _⟩
  let t : Fin 27 := ⟨j.val-1,by omega⟩
  exact ⟨_,key j.castSucc t j.succ a b (by unfold seq; dsimp [t]; omega)
    (by simp [seq,t,Fin.ext_iff]; omega),hole0 _⟩

theorem four (x : X) (hx : ordered 25 x) (v : W) (d : doubl x v = 1) :
    A (hole x) v ≤ 4 := by
  obtain ⟨w,e,h⟩ := neighbor x hx v d
  by_contra! bad
  have t := five v
  unfold A at bad t
  have r := sharpZ (fun y => if edge v y then hole x y else 0) (fun y => if edge v y then 1 else 0)
    (by intro i; have := columnTypes 25 x hx i; unfold hole; split <;> omega)
    (by rw [t];omega)
  have q := r w
  simp [e,h] at q
end Q6TwoAxis.Pair26.Solo
end
namespace Q6TwoAxis.Pair26.Solo
open Area
def perColor (k : ℤ) : ℤ := if k ≤ 2 then 4 else 5
theorem shaped (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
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
end Q6TwoAxis.Pair26.Solo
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
namespace Q6TwoAxis.Pair26.Solo
open Area
def extra (d : Nat) (k : ℤ) :=
  if k=1 then options d 2 4 ++ options d 4 2 else
  if k=3 then options d 3 5 ++ options d 5 3 else []
theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    ∃ l ∈ menu d k ++ extra d k, ∀ i, i ∈ l ↔ f i = 1 := by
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
  · unfold menu extra
    unfold perColor at t u
    have cases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · have z : (a.length=2 ∧ b.length=4) ∨ (a.length=3 ∧ b.length=3) ∨ (a.length=4 ∧ b.length=2) := by split_ifs at t u <;> omega
      rcases z with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [ok]
    · have z : (a.length=3 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=3) := by split_ifs at t u <;> omega
      rcases z with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [ok]
    · have z : (a.length=3 ∧ b.length=5) ∨ (a.length=4 ∧ b.length=4) ∨ (a.length=5 ∧ b.length=3) := by split_ifs at t u <;> omega
      rcases z with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [ok]
    · have z : (a.length=4 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=4) := by split_ifs at t u <;> omega
      rcases z with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
end Q6TwoAxis.Pair26.Solo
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
namespace Cert26.I
def saved (m : Nat) := m ∈ ([4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] : List Nat)
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    (1 < ((bits m).filter a.testBit).length && ((bits m).filter a.testBit).length < 26)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 4 1 t
  else if k = 98 then bad l h 2 0 t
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
      if lo.testBit i && 2 < deg lo i then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 24 else if k = 98 then 12 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26.I
namespace Cert26.I
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → ((adj i).filter v).length ≤ 2)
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
          have small := Nat.le_trans (mon _ _ _ e.1) d
          exact False.elim <| Nat.not_lt_of_ge small (of_decide_eq_true no)
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26.I
namespace Cert26.I
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 27 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 25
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
    ((adj x).filter v).length ≤ 2 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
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
    (one : ((adj x).filter v).length ≤ 1) :
    x ∈ [w 0,w 25,w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 27).val = 0 := rfl
  have h26 : (26:Fin 27).val = 26 := rfl
  have h25 : (25:Fin 27).val = 25 := rfl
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
  simp at le; omega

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
  obtain ⟨div,j,r⟩ := (show sep m a = true ∧ 1 < ((bits m).filter a.testBit).length ∧
      ((bits m).filter a.testBit).length < 26 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  have ht (i : Fin 27) (lt : i.val < 26) : a.testBit (w i) = a.testBit (w 0) := by
    rw [g.fixed m fit a div i]
    have := g.hu
    rw [show root u i = 0 by unfold root; split; rfl; omega]
  by_cases v0 : a.testBit (w 0)
  · let f : Fin 26 → Nat := fun i => w i.castSucc
    have sub : (List.finRange 26).map f ⊆ (bits m).filter a.testBit := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩,
        (ht i.castSucc i.isLt).trans v0⟩
    have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val 27) (g.inj e))
    have l := ((List.nodup_finRange 26).map inj).length_le_of_subset sub
    simp at l; omega
  have sub : (bits m).filter a.testBit ⊆ [w 26] := by
    intro x hx
    obtain ⟨mem,t⟩ := List.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp mem).2)
    by_cases h : i.val < 26
    · exact False.elim (v0 ((ht i h).symm.trans t))
    rw [show i = 26 by omega]
    simp
  have l := (((List.nodup_range).filter m.testBit).filter a.testBit).length_le_of_subset sub
  change ((bits m).filter a.testBit).length ≤ 1 at l
  omega

theorem Graph.zero (g : Graph u w v) (x : Nat) (hx : v x)
    (z : ((adj x).filter v).length ≤ 0) : x ∈ [w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  by_cases h : i = 26
  · simp [h]
  have := g.hu
  have h' : ∃ j, seq u i j := by
    by_cases e : i.val = 0
    · exact ⟨1,.inl (by simp [e]; omega)⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp; omega)⟩
  obtain ⟨j,t⟩ := h'
  have a := List.length_pos_of_mem ((g.nearby _ _).mpr t)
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
  · exact few 4 1 [w 0,w 25,w 26] (by simp) g.tipBound yes
  split at yes
  · exact few 2 0 [w 26] (by simp) g.zero yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
end Cert26.I
namespace Cert26.I
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26.I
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
namespace Q6TwoAxis.Pair26.Solo
theorem graph (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.I.Graph u (physical x G r) (present (physical x G r)) := by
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

theorem massPair (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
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

end Q6TwoAxis.Pair26.Solo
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

def Cap := ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False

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
namespace Cert26.I
def donors : List Nat := [9308267738095433417, 9384806460739304553, 9312486787547544673, 9456598883261626049, 9384734613479373929, 9308242757874104009, 9384806460756077673, 9308242757907658441, 9308242758611384009, 9308242758812710601, 9308267738096481929, 9384735712991000681, 9456598883278402241, 9240409358647704673, 9240409358681257057, 9312486787548593185, 9387389771899997921, 9312486787045272673, 9387352362249241705, 9387352361980814441, 9312464753662377057, 9236187362892986057]
def route (p : Nat × Nat × Nat × Nat) : Bool :=
  let (m,a,t,r) := p
  if a = 0 then (bits m).all fun i => 0 < deg m i
  else donors.contains a && CheckMap t m a && CheckMap r a m && InvMap t r
def rm0 : List (Nat × Nat × Nat × Nat) := [(4423248158396281349, 9308267738095433417, 0x3ce1c67de5d62ca0c26da4d2bee9e6ffedf6aea8e2efacf234c14475c554248040658450b6c964f7cd74a68860e78c70, 0xaea2ca8e20c2a68248860040bee3ce9e61c6b6c34c964144efa6dacf24d2e78658c70450ffe7dedf65d6f7c75cd74554), (12198685975206201989, 9308267738095433417, 0x345304241200755714651610b65b24a61a20f75f34e71e303c73862c32827d77966d3692be7ba6ae3aa2ff7fb6ef3eb2, 0x1c59e50c18e11849a40808a03cdbed2c9ae938cbac288aa85d5df54d1cf1594db4490cb07ddffd6d9ef979cfbc698eb8), (11846327408063505089, 9384806460739304553, 0x2c90c1ae98e16d94d1ef9cf1288080aa88a0698490eb8cb03cd1c5bed9e57dd5d5ffddf538c184bac9a479c594fbcdb4, 0x4c3482ce3ca2441400c61c206cb68aeebeaa649608e69e285c7586de7da6545504d65d247cf78efeffae74d70cf6df2c), (10978284968369015489, 9384806460739304553, 0x2c9ae90c18e16d9ef94d1cf1288aa80808a0698eb8490cb03cdbed1c59e57ddffd5d5df538cbac1849a479cfbc594db4, 0x545504d65d24441400c61c2074d70cf6df2c649608e69e285c7586de7da64c3482ce3ca27cf78efeffae6cb68aeebeaa), (3858567573670108165, 9312486787547544673, 0xb8e986f9ed96bcf9c7fdfdd7a8a882e9ac92acb8c3edbcd3b0c904f1cd14b4d945f5dd55a08800e18c10a49841e59c51, 0xcfb4db8eb0cbc79459869049dff5df9ef1cfd7d55d96d14dcba49a8aa08ac38418828008dbe59e9ae18ed3c51c92c10c), (14023208706420935875, 9312486787547544673, 0xb0c904f1cd14a08800e18c10b4d945f5dd55a49841e59c51b8e986f9ed96a8a882e9ac92bcf9c7fdfdd7acb8c3edbcd3, 0x2dbafb0d38f3259a790518713dfbff1d79f735db7d15597529aaba0928b2218a3801083039ebbe1969b631cb3c114934), (3899770457777252965, 9384734613479373929, 0x3c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2345241304200b65a61b24a20755651714610f75e71f34e30, 0x9e31c39611419a2182920100df35d3d71551db2592d30510beb3cbb69349baa38ab28308ffb7dbf79759fba79af38718), (11326696847106272305, 9456598883261626049, 0xb2da2930d209f3de3971d619925821105001d35c31515411bafaab38f28bfbfebb79f69b9a78a3187083db7cb3597493, 0x597db7515d351879a710592579ffbf71df3d38fbaf30db2d493cb3411c310838a300182169bebb619e3928baab209a29)]
set_option maxHeartbeats 25000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm8 : List (Nat × Nat × Nat × Nat) := [(15178848289519428617, 9308242757874104009, 0x1c39e31419611829a21009205d3df3551d71592db2510d303cbbeb349b6938abaa308b287dbffb759f7979afba718f38, 0x345241304200b65a61b24a20755651714610f75e71f34e303c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2), (13026129867160805897, 9308242757874104009, 0x1e70e31650611a60a21240205f74f35754715b64b25344303ef2eb36d2693ae2aa32c2287ff6fb77d6797be6ba73c638, 0x386282304200ba6aa2b24a20796692714610fb6eb2f34e303c72c3345241be7ae3b65a617d76d3755651ff7ef3f75e71), (4369987566034396697, 9384806460756077673, 0x3c7be7345b657d7ff7755f75386ba6304b24796fb6714f342c3ae3241a616d3ef3651e71282aa2200a20692eb2610e30, 0xd65c61545441d24c20504400f6de6974d649f2ce2870c608de7ce35c74c3da6ca2586482fefeeb7cf6cbfaeeaa78e68a), (11834551733022044297, 9384806460756077673, 0x2eb0e32690616fb4f36794712aa0a22280206ba4b26384303ef1e736d1657ff5f777d5753ae1a632c1247be5b673c534, 0x586482da6ca2504400d24c2078e68afaeeaa70c608f2ce285c74c3de7ce3545441d65c617cf6cbfefeeb74d649f6de69), (4875676603046564297, 9308242757907658441, 0x3ef2eb3ae2aa36d26932c2287ff6fb7be6ba77d67973c6381e70e31a60a21650611240205f74f35b64b2575471534430, 0xbaa9a2b2892038a182308100fbadb2f38d3079a592718510beb9e3b699613cb1c3349141ffbdf3f79d717db5d3759551), (4891658004552045257, 9308242758611384009, 0x3ef3ae2eb2aa7ff7be6fb6ba36d32c26922877d73c6796381e71a60e30a25f75b64f34b2165124061020575534471430, 0xdb49a4cb08a0594184490080fbcbaceb8aa879c38c698288df59e5cf18e15d51c54d10c1ffdbedef9ae97dd3cd6d92c9), (13046015909349701897, 9308242758812710601, 0x1e71a61651245f75b65755340e30a20610204f34b24714303ef3ae36d32c7ff7be77d73c2eb2aa2692286fb6ba679638, 0x594490184080db4cb09a48a079c69838c288fbceb8bacaa85d54d11c50c1df5cf19e58e17dd6d93cd2c9ffdef9bedae9), (4346155651507309145, 9308267738096481929, 0x3cbbeb1c39e338abaa1829a27dbffb5d3df379afba592db2349b69141961308b28100920759f79551d71718f38510d30, 0xb65345b24304a61241a20200f75755f34714e71651e30610be73c7ba6386ae32c3aa2282ff77d7fb6796ef36d3eb2692)]
set_option maxHeartbeats 25000000 in
theorem okrm8 : rm8.all route := by decide +kernel
def rm16 : List (Nat × Nat × Nat × Nat) := [(14096348580660290953, 9456598883278402241, 0x9ef9ae8eb8aa1cf18e0cb08adffdbecfbcba5df59e4db49a96d92c86982814d10c049008d7dd3cc79c3855d51c459418, 0xbac38caa8288bed3cdae92c9fbc79ceb8698ffd7ddef96d99a41848a00809e51c58e10c1db4594cb0490df55d5cf14d1), (11943594973929587593, 9384735712991000681, 0x5c77cf4c36cb58678e48268ade7fefce3eebda6faeca2eaa54574d44164950470c400608d65f6dc61e69d24f2cc20e28, 0xb65345a61241be73c7ae32c3b24304a20200ba6386aa2282f75755e71651ff77d7ef36d3f34714e30610fb6796eb2692), (13551690582902352137, 9240409358647704673, 0x5b64b21a60a25f74f31e70e35344301240205754711650617be6ba3ae2aa7ff6fb3ef2eb73c63832c22877d67936d269, 0x59e18e51c10cdbe9aed3c92c49a08a418008cba8aac388285df1cf55d14ddff9efd7d96d4db0cb459049cfb8ebc79869), (13026129866087064137, 9240409358681257057, 0x5b64b25344301a60a21240205f74f35754711e70e31650617be6ba73c6383ae2aa32c2287ff6fb77d6793ef2eb36d269, 0x39e29a31c218bbeabab3ca381960921140109b68b29348303df2db35d259bffafbb7da791d70d31550519f78f3975871), (3873142244670588329, 9312486787548593185, 0xbaabeb38a3cb9a29e31821c3fbaffb79a7dbdb2df35925d3b28b69308349920961100141f38f79718759d30d71510551, 0xb6f34fb2e30e967147926106f7f75ff3e71ed77557d36516a6b24ba2a20a863043822002e7b65be3a61ac73453c32412), (6025900112008848329, 9312486787548593185, 0xbafaab38f28b9a78a3187083fbfebb79f69bdb7cb3597493b2da2930d209925821105001f3de3971d619d35c31515411, 0xbaf38fb2d30d9a7187925105fbf79ff3d71ddb7597d35515aab28ba292098a3083821001ebb69be39619cb3493c31411), (14499974248376049297, 0, 0, 0), (10634140637880529345, 9387389771899997921, 0x4c36cb44164948268a400608ce3eebc61e69ca2eaac20e285c77cf54574d58678e50470cde7fefd65f6dda6faed24f2c, 0x345241b65a613c72c3be7ae3304200b24a20386282ba6aa2755651f75e717d76d3ff7ef3714610f34e30796692fb6eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm16 : rm16.all route := by decide +kernel
def rm24 : List (Nat × Nat × Nat × Nat) := [(1410838969769931201, 9387389771899997921, 0x8c39c7882986841945800904cd3dd7c92d96c51d55c10d14acbbcfa8ab8ea49b4da08b0cedbfdfe9af9ee59f5de18f1c, 0x3491413cb1c3b69961beb9e37595517db5d3f79d71ffbdf330810038a182b28920baa9a271851079a592f38d30fbadb2), (3373588138959741257, 9384806460739304553, 0x3c77d7be7ff72c36d3ae3ef3386796ba6fb6282692aa2eb2345755b65f75241651a61e71304714b24f34200610a20e30, 0xe69649c61441e28608c20400eeb6cbce34c3eaa68aca2482f6d74dd65545f2c70cd24504fef7cfde75c7fae78eda6586), (15139593525410163017, 9308267738095433417, 0x1c35d31415519e3df3961d711825921005109a2db2920d303cb7db349759bebffbb69f7938a79a308718baafbab28f38, 0x545441504400d65c61d24c205c74c3586482de7ce3da6ca274d64970c608f6de69f2ce287cf6cb78e68afefeebfaeeaa), (15072036438102078601, 9384734613479373929, 0x2c3ae36d3ef3241a61651e71282aa2692eb2200a20610e303c7be77d7ff7345b65755f75386ba6796fb6304b24714f34, 0x649441e69c61608400e28c2074d545f6dd6570c504f2cd246cb4c3eebce368a482eaaca27cf5c7fefde778e586faeda6), (15169025733155152201, 9384734613479373929, 0x8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e189c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c, 0x545441d65c615c74c3de7ce374d649f6de697cf6cbfefeeb504400d24c20586482da6ca270c608f2ce2878e68afaeeaa), (3276475698604353161, 9384806460756077673, 0x5c77cf4c36cbde7fefce3eeb58678e48268ada6faeca2eaa54574d441649d65f6dc61e6950470c400608d24f2cc20e28, 0xd65545c61441de75c7ce34c3d24504c20400da6586ca2482f6d74de69649fef7cfeeb6cbf2c70ce28608fae78eeaa68a), (3274232694883690121, 9308267738096481929, 0x6cb7cf64974deebfefe69f6d68a78e60870ceaafaee28f2c4c35c7441545ce3de7c61d65482586400504ca2da6c20d24, 0xd65c61de7ce35454415c74c3d24c20da6ca2504400586482f6de69fefeeb74d6497cf6cbf2ce28faeeaa70c60878e68a), (15072036438102075017, 9456598883261626049, 0xaa2eb2ae3ef3a20e30a61e712826922c36d3200610241651ba6fb6be7ff7b24f34b65f753867963c77d7304714345755, 0x65d455e7dc7561c414e3cc346df4d7effcf769e496ebecb624d045a6d86520c004a2c8242cf0c7aef8e728e086aae8a6)]
set_option maxHeartbeats 25000000 in
theorem okrm24 : rm24.all route := by decide +kernel
def rm32 : List (Nat × Nat × Nat × Nat) := [(970773426879014537, 9384735712991000681, 0x9c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e18, 0xd65c61545441de7ce35c74c3f6de6974d649fefeeb7cf6cbd24c20504400da6ca2586482f2ce2870c608faeeaa78e68a), (1067465922512068937, 9312486787547544673, 0xbaafbabebffbb28f38b69f7938a79a3cb7db3087183497599a2db29e3df3920d30961d711825921c35d3100510141551, 0xe7dc75e3cc3465d45561c414effcf7ebecb66df4d769e496a6d865a2c82424d04520c004aef8e7aae8a62cf0c728e086), (1067747328769270121, 9456598883278402241, 0xba6fb6be7ff7b24f34b65f753867963c77d7304714345755aa2eb2ae3ef3a20e30a61e712826922c36d3200610241651, 0xe7dc7565d455e3cc3461c414effcf76df4d7ebecb669e496a6d86524d045a2c82420c004aef8e72cf0c7aae8a628e086), (15169010339992330601, 9456598883278402241, 0xca2eaac20e28ce3eebc61e6948268a4006084c36cb441649da6faed24f2cde7fefd65f6d58678e50470c5c77cf54574d, 0x55d459d7dc795df4dbdffcfb51c418d3cc3859e49adbecba14d04996d8691cf0cb9ef8eb10c00892c82818e08a9ae8aa), (15169010339991808361, 9312486787548593185, 0xca2da6c20d24ce3de7c61d654825864005044c35c7441545eaafaee28f2ceebfefe69f6d68a78e60870c6cb7cf64974d, 0x55d4595df4dbd7dc79dffcfb51c41859e49ad3cc38dbecba14d0491cf0cb96d8699ef8eb10c00818e08a92c8289ae8aa), (1414812365078430601, 9312486787045272673, 0x30e20a71e61ab2ea2af3ee3a106002516412926822d36c3234f24b75f65bb6fa6bf7fe7b147043557453967863d77c73, 0x4b24f34304710a20e30200615b65f75345751a61e71241656ba6fb6386792aa2eb2282697be7ff73c77d3ae3ef32c36d), (4333967426616598889, 9312486787045272673, 0x9e39a2bebbaa1c31823cb38adf3db2ffbfba5d35927db79a961920b69b28141100349308d71d30f79f38551510759718, 0xae92c9aa8288bed3cdbac38cef96d9eb8698ffd7ddfbc79c8e10c18a00809e51c59a4184cf14d1cb0490df55d5db4594), (11902100572394829929, 9312486787045272673, 0x8a39a7aabbaf08318728b38fcb3db7ebbfbf49359769b79f821925a29b2d00110520930dc31d35e39f3d41151561971d, 0xa29209aab28bb2d30dbaf38fe39619ebb69bf3d71dfbf79f8210018a30839251059a7187c31411cb3493d35515db7597)]
set_option maxHeartbeats 25000000 in
theorem okrm32 : rm32.all route := by decide +kernel
def rm40 : List (Nat × Nat × Nat × Nat) := [(8938133803418096150, 9308242758812710601, 0x759349551141f79b69d71961718308510100f38b28d309207db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2, 0x5c7de7586da64c3ce3482ca2545d65504d24441c61400c207cffef78efae6cbeeb68aeaa74df6d70cf2c649e69608e28), (8938133801274757654, 9387352362249241705, 0xcd38c3c51841edbacbe59a49c92882c10800e9aa8ae18a08dd79c7d55945fdfbcff5db4dd96986d14904f9eb8ef1cb0c, 0x5c74c3de7ce37cf6cbfefeeb545441d65c6174d649f6de69586482da6ca278e68afaeeaa504400d24c2070c608f2ce28), (8938133801270612630, 9308242758611384009, 0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5, 0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (2568407033549825302, 9384735712991000681, 0xe3ca2cebeaaee7da6deffaef61c20c69e28e65d24d6df2cfc34824cb68a6c75865cf78e74140044960864550454d70c7, 0xcbadbecfbdff49a59e4db5dfc38d3cc79d7d41851c45955d8aa9ae8eb9ef08a18e0cb1cf82892c86996d00810c04914d), (16220107777690212502, 9384734613479373929, 0xc34cb68248a6414496004086c75cf78658e74554d70450c7e3cebea2caae61c69e20c28ee7deffa6daef65d6df24d2cf, 0x31c39e35d3dfb3cbbeb7dbff21829a2592dba38abaa79afb1141961551d79349b69759f70100920510d38308b28718f3), (7795978476523295766, 9308242757874104009, 0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2, 0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (7845604931684451478, 9387352361980814441, 0xcd3c92c51c108c3882841800dd7d96d55d149c7986945904edbe9ae59e18acba8aa49a08fdff9ef5df1cbcfb8eb4db0c, 0x3cd2c97dd6d9bedae9ffdef91c50c15d54d19e58e1df5cf138c28879c698bacaa8fbceb81840805944909a48a0db4cb0), (11030025318468505630, 9240409358681257057, 0x7d77966d36923c73862c3282ff7fb6ef3eb2be7ba6ae3aa2755714651610345304241200f75f34e71e30b65b24a61a20, 0xbed3cdae92c9bac38caa82889e51c58e10c19a41848a0080ffd7ddef96d9fbc79ceb8698df55d5cf14d1db4594cb0490)]
set_option maxHeartbeats 25000000 in
theorem okrm40 : rm40.all route := by decide +kernel
def rm48 : List (Nat × Nat × Nat × Nat) := [(7845604933831394710, 9387352362249241705, 0x79a59271851038a182308100fbadb2f38d30baa9a2b289207db5d37595513cb1c3349141ffbdf3f79d71beb9e3b69961, 0x3ef2eb3ae2aa36d26932c2281e70e31a60a21650611240207ff6fb7be6ba77d67973c6385f74f35b64b2575471534430), (3550641119801991817, 9312486787548593185, 0x1cf14d18e10c0cb04908a0089ef96d9ae92c8eb8698aa8285df55d59e51c4db45949a418dffd7ddbed3ccfbc79cbac38, 0x38a3081821003cb3491c3141baab289a2920bebb699e396179a7185925107db7595d3551fbaf38db2d30ffbf79df3d71), (3274232694615466649, 9456598883278402241, 0x7597db5515d371879a510592f79ffbd71df3f38fbad30db23493cb1411c330838a100182b69beb9619e3b28baa9209a2, 0xb65be7b24ba6a61ae3a20aa23453c73043862412c3200282f75ff7f34fb6e71ef3e30eb27557d77147966516d3610692), (12125494810197910169, 9456598883278402241, 0x34f24b30e20a147043106002b6fa6bb2ea2a96786392682275f65b71e61a557453516412f7fe7bf3ee3ad77c73d36c32, 0x38a3cb3083491821c3100141baabebb28b699a29e392096179a7db7187595925d3510551fbaffbf38f79db2df3d30d71), (3550641118728251017, 9308267738096481929, 0x9ae92c18e10c8aa82808a0089ef96d1cf14d8eb8690cb049dbed3c59e51ccbac3849a418dffd7d5df55dcfbc794db459, 0x39e31c1961143df35d1d7155bbeb3c9b6934bffb7d9f797529a2180920102db2590d3051abaa388b2830afba798f3871), (12125494809124169369, 9384806460756077673, 0xaaea2c28e20c8a6824086004aefa6d2cf24d8e78650c7045ebee3c69e61ccb6c34496414effe7d6df65dcf7c754d7455, 0x39e31c3df35d1961141d7155bbeb3cbffb7d9b69349f797529a2182db2590920100d3051abaa38afba798b28308f3871), (11265230729113586761, 9312464753662377057, 0xcb6c344964148a6824086004ebee3c69e61caaea2c28e20ccf7c754d74558e78650c7045effe7d6df65daefa6d2cf24d, 0x3ae32c3ef36d7be73c7ff77d1a61241e71655b65345f75752aa2282eb2696ba6386fb6790a20200e30614b24304f3471), (4170698575302263713, 9236187362892986057, 0xacba49bcfb4da8aa08b8eb0cedbe59fdff5de9ae18f9ef1c8c38419c7945882800986904cd3c51dd7d55c92c10d96d14, 0xae3a61be7b652c32413c7345ef3e71ff7f756d36517d7755aa2a20ba6b24282200386304eb2e30fb6f34692610796714)]
set_option maxHeartbeats 25000000 in
theorem okrm48 : rm48.all route := by decide +kernel
def rm56 : List (Nat × Nat × Nat × Nat) := [(4957123991471177827, 9312464753662377057, 0xeaafae68a78ee28f2c60870ceebfef6cb7cfe69f6d64974dca2da6482586c20d24400504ce3de74c35c7c61d65441545, 0xb7d975bff9f735d1553df1d7b3c934bbe9b631c11439e196a79871afb8f32590512db0d3a38830aba8b221801029a092), (10648396295220316897, 9312486787045272673, 0xc92d96c10d14cd3dd7c51d558829868009048c39c7841945e9af9ee18f1cedbfdfe59f5da8ab8ea08b0cacbbcfa49b4d, 0x55d4595df4dbd7dc79dffcfb14d0491cf0cb96d8699ef8eb51c41859e49ad3cc38dbecba10c00818e08a92c8289ae8aa), (4882269927063859267, 9312486787045272673, 0xe9af9eedbfdfe18f1ce59f5da8ab8eacbbcfa08b0ca49b4dc92d96cd3dd7c10d14c51d558829868c39c7800904841945, 0xe7dc75effcf765d4556df4d7a6d865aef8e724d0452cf0c7e3cc34ebecb661c41469e496a2c824aae8a620c00428e086), (7220643589766978582, 9236187362892986057, 0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2, 0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (3790523003945963542, 9240409358647704673, 0x967926b6fb2e14710634f30ed77d36f7ff3e55751675f71e863822a6ba2a04300224b20ac73c32e7be3a45341265b61a, 0xaa8ae92882c9bacbed38c3cdeb8ef96986d9fbcffd79c7dd8a08e10800c19a49e51841c5cb0cf14904d1db4df55945d5), (3790523003950076182, 9387352361980814441, 0x9a78a3bafaab18708338f28bdb7cb3fbfebb59749379f69b925821b2da2910500130d209d35c31f3de3951541171d619, 0xaab28ba29209baf38fb2d30debb69be39619fbf79ff3d71d8a30838210019a7187925105cb3493c31411db7597d35515), (2856637409949000982, 9312486787548593185, 0x55d51c5df59ed7dd3cdffdbe14d10c1cf18e96d92c9ef9ae4594184db49ac79c38cfbcba0490080cb08a8698288eb8aa, 0xcb0db4490594cf1df54d15d58a09a40801848e19e50c11c5eb8fbc69879cef9ffd6d97ddaa8bac28838cae9bed2c93cd), (14436892332574167190, 9456598883278402241, 0x4554144d7496c75c34cf7cb60450040c70868658248e78a665d61c6df69ee7de3ceffebe24d20c2cf28ea6da2caefaae, 0x4905944d15d5cb0db4cf1df50801840c11c58a09a48e19e569879c6d97ddeb8fbcef9ffd28838c2c93cdaa8bacae9bed)]
set_option maxHeartbeats 25000000 in
theorem okrm56 : rm56.all route := by decide +kernel
def rm64 : List (Nat × Nat × Nat × Nat) := [(14638194220072609174, 9308242757907658441, 0xc32822e3aa2a41200261a20ac73863e7ba6b45304365b24bd36926f3eb2e51610671e30ed77967f7fb6f55714775f34f, 0x29a2dbabaafb39e3dfbbebff218259a38a7931c35db3cb7d0920d38b28f31961d79b69f7010051830871114155934975), (2568688508773999894, 9308267738096481929, 0xd3c51cdbe59ed7d55ddff5df92c10c9ae18e96d14d9ef1cfc38418cba49ac79459cfb4db8280088aa08a8690498eb0cb, 0xcbadbe49a59ecfbdff4db5df8aa9ae08a18e8eb9ef0cb1cfc38d3c41851cc79d7d45955d82892c00810c86996d04914d), (14436892332507123862, 9384806460756077673, 0xc32412d36516c73453d77557822002926106863043967147e3a61af3e71ee7b65bf7f75fa2a20ab2e30ea6b24bb6f34f, 0x49a4db59e5dfcbacfbdbedff08a0cb18e1cf8aa8eb9ae9ef41845951c55dc38c79d3cd7d00804910c14d82886992c96d), (4369785311745680662, 9312486787045272673, 0x55751675f71ed77d36f7ff3e14710634f30e967926b6fb2e45341265b61ac73c32e7be3a04300224b20a863822a6ba2a, 0xcb0cf14904d1db4df55945d58a08e10800c19a49e51841c5eb8ef96986d9fbcffd79c7ddaa8ae92882c9bacbed38c3cd), (7220643589762784406, 9312464753662377057, 0x75c554658450f7cd74e78c7034c144248040b6c964a688607de5d66da4d2ffedf6efacf23ce1c62ca0c2bee9e6aea8e2, 0x5d6df64d2cf2554d74450c701c69e60c28e21449640408607deffe6daefa75cf7c658e783cebee2caaea34cb6c248a68), (5952846759750480918, 9312464753662377057, 0x9649e6b6cbee1441c634c3ced74df6f7cffe5545d675c7de8608e2a68aea0400c22482cac70cf2e78efa4504d26586da, 0xa68aea2482cab6cbee34c3cee78efa6586daf7cffe75c7de8608e20400c29649e61441c6c70cf24504d2d74df65545d6), (16292130187655944342, 9312486787547544673, 0x45365b41261a04324b00220ac73e7bc32e3a863a6b822a2a55775f51671e14734f10630ed77f7fd36f3e967b6f926b2e, 0x308349b28b6938a3cbbaabeb1001419209611821c39a29e3718759f38f7979a7dbfbaffb510551d30d715925d3db2df3), (16148050183920720022, 9456598883261626049, 0x4554d74144960450c7004086c75cf7c34cb68658e78248a665d6df61c69e24d2cf20c28ee7deffe3cebea6daefa2caae, 0x30838a3493cbb28baab69beb1001821411c39209a29619e371879a7597dbf38fbaf79ffb5105925515d3d30db2d71df3)]
set_option maxHeartbeats 25000000 in
theorem okrm64 : rm64.all route := by decide +kernel
def rm72 : List (Nat × Nat × Nat × Nat) := [(5808732671186252822, 9236187362892986057, 0xd24da6f2cfae50458670c78ed65de7f6dfef5455c774d7cfc20ca2e28eaa40048260868ac61ce3e69eeb4414c36496cb, 0xa79afb2592dbb7dbff35d3dfa38aba21829ab3cbbe31c39e8718f30510d39759f71551d78308b20100929349b6114196), (16439855072102958742, 9308267738095433417, 0xc38cba41849ac79cfb4594db8288aa00808a8698eb0490cbd3cdbe51c59ed7ddff55d5df92c9ae10c18e96d9ef14d1cf, 0x51c59ed3cdbe55d5dfd7ddff10c18e92c9ae14d1cf96d9ef41849ac38cba4594dbc79cfb00808a8288aa0490cb8698eb), (407181689641059862, 9308267738095433417, 0xd36f3e51671e926b2e10630ed77f7f55775f967b6f14734fc32e3a41261a822a2a00220ac73e7b45365b863a6b04324b, 0xb3cb7d31c35dbbebff39e3df9349751141559b69f71961d7a38a79218259abaafb29a2db8308710100518b28f30920d3), (16169639094460728982, 9384806460739304553, 0xc32d36412516c73d77453557822926002106863967043147e3af3e61a71ee7bf7f65b75fa2ab2e20a30ea6bb6f24b34f, 0x51c55d59e5dfd3cd7ddbedff10c14d18e1cf92c96d9ae9ef41845949a4dbc38c79cbacfb00804908a0cb8288698aa8eb), (9486219184137970006, 9308242758611384009, 0x7db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2759349551141f79b69d71961718308510100f38b28d30920, 0xde75c7da6586ce34c3ca2482d65545d24504c61441c20400fef7cffae78eeeb6cbeaa68af6d74df2c70ce69649e28608), (14071102406283305558, 9308242757907658441, 0x7db5d33cb1c379a59238a182ffbdf3beb9e3fbadb2baa9a2759551349141718510308100f79d71b69961f38d30b28920, 0xbe73c7ba6386b65345b24304ae32c3aa2282a61241a20200ff77d7fb6796f75755f34714ef36d3eb2692e71651e30610), (16503760062687647894, 9240409358681257057, 0x8698eb8288aa0490cb00808ac79cfbc38cba4594db41849a96d9ef92c9ae14d1cf10c18ed7ddffd3cdbe55d5df51c59e, 0x30838ab28baa3493cbb69beb71879af38fba7597dbf79ffb1001829209a21411c39619e3510592d30db25515d3d71df3), (2784582014949599318, 9387352362249241705, 0x9ae8aa9ef8ebdbecbadffcfb18e08a1cf0cb59e49a5df4db92c82896d869d3cc38d7dc7910c00814d04951c41855d459, 0xcb6496c34414cf74d7c75455ebe69ee3c61ceff6dfe7d65d8a60868240048e70c7865045aae28ea2c20caef2cfa6d24d)]
set_option maxHeartbeats 25000000 in
theorem okrm72 : rm72.all route := by decide +kernel
def rm80 : List (Nat × Nat × Nat × Nat) := [(3218141164771643798, 9240409358647704673, 0x759551718510349141308100f79d71f38d30b69961b289207db5d379a5923cb1c338a182ffbdf3fbadb2beb9e3baa9a2, 0x3cbbeb38abaa349b69308b281c39e31829a21419611009207dbffb79afba759f79718f385d3df3592db2551d71510d30), (2496633113775055190, 9308242757874104009, 0xd3c92cdbe9aed7d96ddff9ef51c10c59e18e55d14d5df1cfc38828cba8aac79869cfb8eb41800849a08a4590494db0cb, 0xcbadbe49a59ecfbdff4db5dfc38d3c41851cc79d7d45955d8aa9ae08a18e8eb9ef0cb1cf82892c00810c86996d04914d), (8937993063782273686, 9308242758812710601, 0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5, 0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (4082805904947712406, 9387352361980814441, 0x79c69859449038c288184080fbceb8db4cb0bacaa89a48a07dd6d95d54d13cd2c91c50c1ffdef9df5cf1bedae99e58e1, 0x3ef3ae36d32c2eb2aa2692281e71a61651240e30a20610207ff7be77d73c6fb6ba6796385f75b65755344f34b2471430), (425213074611447497, 9387352361980814441, 0x5d5df51c59e57ddffd3cdbed594db41849a479cfbc38cbac4d1cf10c18e16d9ef92c9ae9490cb00808a0698eb8288aa8, 0xd65d24545504f6df2c74d70cc61c20441400e69e28649608de7da65c7586feffae7cf78ece3ca24c3482eebeaa6cb68a), (15719257773089350217, 9387352362249241705, 0x4d1cf10c18e1490cb00808a05d5df51c59e5594db41849a46d9ef92c9ae9698eb8288aa87ddffd3cdbed79cfbc38cbac, 0x345304755714b65b24f75f34241200651610a61a20e71e303c73867d7796be7ba6ff7fb62c32826d3692ae3aa2ef3eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm80 : rm80.all route := by decide +kernel
def mapped := rm0 ++ rm8 ++ rm16 ++ rm24 ++ rm32 ++ rm40 ++ rm48 ++ rm56 ++ rm64 ++ rm72 ++ rm80
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR okrm0 okrm8) okrm16) okrm24) okrm32) okrm40) okrm48) okrm56) okrm64) okrm72) okrm80)
set_option maxRecDepth 5000 in
theorem routeEq : mapped.map Prod.fst = [4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] := by decide +kernel
theorem toDonor (m : Nat) (h : saved m) (iso : ∃ i ∈ bits m, deg m i = 0) :
    ∃ a ∈ donors, ∃ f, Move f m a := by
  unfold saved at h
  rw [←routeEq] at h
  obtain ⟨⟨b,a,t,r⟩,u,rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp routeAll _ u
  unfold route at p
  dsimp only at p
  split at p
  · obtain ⟨i,hi,eq⟩ := iso
    have t := of_decide_eq_true (List.all_eq_true.mp p i hi)
    change deg b i = 0 at eq
    omega
  · simp only [Bool.and_eq_true] at p
    exact ⟨a,List.contains_iff_mem.mp p.1.1.1,_,moveOf p.1.1.2 p.1.2 p.2⟩
end Cert26.I

namespace Q6TwoAxis.Pair26.Solo
def ValidRows (rows : List (Nat × Nat)) : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  ∀ p ∈ (rows : List (Nat × Nat)),
    let S := 4294967295 ^^^ (p.1 ||| p.2)
    let U := 4294967295 ^^^ p.2
    p.1 < 2^32 ∧ p.2 < 2^32 ∧ p.1 &&& p.2 = 0 ∧ ∃ i, S.testBit i = true ∧
    ∀ (w : Fin 27 → Nat) (v : Nat → Bool), Function.Injective w →
      (∀ j, w j < 64) → (∀ n, v n = true ↔ ∃ j, w j = n) →
      (∀ a b, w b ∈ adj (w a) ↔ (a.val+1=b.val ∧ a.val ≠ 25) ∨ (b.val+1=a.val ∧ b.val ≠ 25)) →
      (∀ j, j < 32 → S.testBit j →
        (v j = true ∧ v (j+32) = false) ∨ (v (j+32) = true ∧ v j = false)) →
      (∀ j, (p.1 ||| (p.1 <<< 32)).testBit j → v j) →
      (∀ j, v j → (U ||| (U <<< 32)).testBit j) →
      v i → v (i+32) = false →
      ∃ m ∈ ([4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] : List Nat), (∀ j, m.testBit j → v j) ∧ ∀ j, v j → m.testBit j
end Q6TwoAxis.Pair26.Solo
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
set_option maxHeartbeats 1500000 in
theorem reject (rows : List (Nat × Nat)) (valid : ValidRows rows) (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ rows) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, occupancy D H i = mass x (G i)) : ∃ r, Cert26.I.Supported (present (physical x G r)) := by
  obtain ⟨d,h,dis,i,hit,yes⟩ := valid (D,H) lab
  let S := (2^32-1) ^^^ (D ||| H)
  let U := (2^32-1) ^^^ H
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
    exact ⟨r,yes _ _ g.inj g.bound g.occurs (by subst u; exact g.link) one fit.1 fit.2 ha hb⟩
end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26.I
open Cert26 (bits deg adj)
theorem isolated (z : X) (hz : ordered 25 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (occ : ∀ i, m.testBit i = true ↔ ∃ j, f (z j) = i) :
    ∃ i ∈ Cert26.bits m, deg m i = 0 := by
  refine ⟨f (z 26),List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨26,rfl⟩⟩,?_⟩
  unfold Cert26.deg
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨e,p⟩ := List.mem_filter.mp hy
  obtain ⟨j,rfl⟩ := (occ _).mp p
  have step := (hz.2 _ _).mp ((hf.link _ _).mp e)
  unfold Pair26.seq at step
  omega

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26 Cert26.I
def targets : List (Nat × Nat) := [(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177), (9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857), (9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)]
def maskOK (h m : Nat) :=
  m < 2^64 ∧ (Cert26.bits m).length = 3 ∧ (Cert26.bits h).length = 27 ∧
    ∀ i : Fin 64, h.testBit i.val → deg h i.val ≤ 1 → m.testBit i.val
instance (h m : Nat) : Decidable (maskOK h m) := by unfold maskOK; infer_instance
set_option maxHeartbeats 80000000 in
theorem members : donors.all (fun h => targets.any (fun x => x.1 == h && decide (maskOK h x.2))) := by decide +kernel
theorem pinMap (z : X) (hz : ordered 25 z)
    (cl : ∃ a ∈ donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b) :
    ∃ host m, (host,m) ∈ targets ∧ ∃ f, Iso f ∧
      (∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a) ∧
      ∀ i, m.testBit i = true ↔ i=f (z 26) ∨ i=f (z 0) ∨ i=f (z 25) := by
  obtain ⟨host,h,f,hf,hm⟩ := cl
  obtain ⟨⟨x,m⟩,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp members _ h)
  change (x == host && decide (maskOK host m)) = true at ok
  obtain ⟨r,proof⟩ := Bool.and_eq_true_iff.mp ok
  have eq : x = host := beq_iff_eq.mp r
  subst x
  obtain ⟨mb,len,hn,good⟩ := of_decide_eq_true proof
  refine ⟨host,m,mem,f,hf,hm,?_⟩
  let w := f ∘ z
  have hit (i) : host.testBit (w i) := (hm _).mpr ⟨i,rfl⟩
  have cover (a) (ha : host.testBit a) : ∃ i, w i = a := by
    have nd := (List.nodup_finRange 27).map (hf.inj.comp hz.1)
    have sub : (List.finRange 27).map w ⊆ Cert26.bits host := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩
    have eq : ((List.finRange 27).map w).length = (Cert26.bits host).length := by rw [List.length_map,List.length_finRange,hn]
    have all : ∀ h ∈ donors, h < 2^64 := by
      simp [donors]
    have bd : a < 64 := by
      by_contra! l
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (all _ h) (Nat.pow_le_pow_right (by decide) l))] at ha
      contradiction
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
      a ∈ (Cert26.adj (w i)).filter host.testBit ↔ ∃ j, Pair26.seq 25 i j ∧ w j = a := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨e,t⟩
      obtain ⟨j,rfl⟩ := cover _ t
      exact ⟨j,(hz.2 _ _).mp ((hf.link _ _).mp e),rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr e),hit j⟩
  let ends : List (Fin 27) := [26,0,25]
  have sub : ends.map w ⊆ Cert26.bits m := by
    intro y hy
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp hy
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _), good ⟨_,hf.bd _⟩ (hit i) ?_⟩
    let j : Fin 27 := if i = 0 then 1 else 24
    have one : ∀ k, Pair26.seq 25 i k → k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      unfold Pair26.seq j
      intro k a
      split <;> omega
    have n : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
    refine ((n ⟨_,hf.bd _⟩).filter host.testBit).length_le_of_subset (show _ ⊆ [w j] from ?_)
    intro u a
    obtain ⟨k,r,rfl⟩ := (iff i u).mp a
    simp [one k r]
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  intro i
  have eq : i ∈ Cert26.bits m ↔ i ∈ ends.map w := by
    refine ⟨fun hi => ?_,fun hh => sub hh⟩
    by_contra no
    have b := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (show i :: ends.map w ⊆ Cert26.bits m by
      intro j e
      rcases List.mem_cons.mp e with rfl|h'
      · exact hi
      · exact sub h')
    simp [len,ends] at b
  have bound (hi : m.testBit i) : i < 64 := by
    by_contra! l
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le mb (Nat.pow_le_pow_right (by decide) l))] at hi
    contradiction
  have r : m.testBit i = true ↔ i ∈ Cert26.bits m :=
    ⟨fun e => List.mem_filter.mpr ⟨List.mem_range.mpr (bound e),e⟩,fun h => (List.mem_filter.mp h).2⟩
  rw [r,eq]
  simp [ends,w]
end Q6TwoAxis.Pair26.Solo
end
namespace Cert26.I
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26.I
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
  ids9.map (fun h => (9,h)) ++ ids129.map (fun h => (129,h)) ++ ids2147483649.map (fun h => (2147483649,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(9,758,27,0x4381229b024c08982142850b162d57d92c45db163cecfb93a70cd89d51d8960c1ce8f1c7664d14244675248ec57afa923b09fb2a48ec270b755247613c4aa3b13a3c68728186101010ac7ab142e8489162c5a9f715887bb3eb871e3866c59ad92d89a142ce8f3b3e74e3b326860aab5b2c56570962ac0a18665d00820cc933228c593),(9,2678,18,0x1021d3a742bd8b15ed7ae24561f6c712c23940c1535f8f7830f7a9621a7da9d3864ad8b15ed38922561b1c491c23940c147dc9d6855b1e3864b4e9d7ac3b327efddb6a491c2d0b157664fbc3ab069c1e32bd491c3e15e3cfdcb171c9d3232bb42bf5588f9c2c39d1e7428d14e5b491c2e4cba3460d91a1435512470b62cd4a94233923b15eb2a48ec271b9f2db5491d85b163d51d89d1e343940a5030c271e5c3d08f42d6cf28961afb2aa2585f9d2a7db167870f4e747aff75287616458fba3c39c1c34a053336507a81861991665d1872622448874e9d8b17af372c7fab9b2b0bf3e78cd871b64ac2dae915874b5b2b0967a54edee325617a74fac1a6571e1c71d1a369c7970f62ae98aa5612accba30e7191a262981460446303080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(9,524918,31,0x40872e5d0a142c589bed891b846b93a64e3a34488945030da8302a5ca9d7285da1437b524709222d0b1528ecc9c7e7541818fcf1a3732850a17b6b922b09edd244ac2d0ab63c59f712470bee32961336a892385a953bbbee23877d6d4709def8dd1c265a152ce8dba3c689112871418503052f1abc7272e3c3c7a142c59b0ecd1b39deaca385d9b33aa38bbd54470b936f4e193ad4a91293ad4d38dc435f9d7664dcda8e34bc235f9d7e6df1c3d51d89f1e343940c5028c179d32d5da0aa588034402274402242719124f8b3f2e55e147065e1d30f8d1c3d6acf76d4ce133ddb53585f9e3a6941818bc6ab36bc72b143d18716221cb9722c589f6bd70d2b0b0284bdb8d2b09ef4ac4546bd3a64e58b16b17192b0b022c0a125835e9d327171e1d62b596045e1d29a64b1585a14fb2c438b3a2471d997478d0c9f7a750d9a5617065e1d1870d2b15d41a56118fce9e60446b028c0956c96287c2dcb96b8fceae18f8e1e6045814604873a3460d8a9532eb4c2b08c5e3665d69856118bc69a14bc7272e3c3c79122c5ab1ddcc9584cbc3ab871e3962ccf7a34ebe3c727f6ce2ed934cc3df0c9b84e3028c4a917a746995438d0c566c555b55ae64d2c5e1ef2a16c22863832e0e1634fcf3f3676b597e6fbc59570bb36e0d383865f9d3cdcb1560498116050c17912a45d7066d3311d5e35c1c18acd9a5e38c2b143d1871680410),(9,2918,27,0x43814e9c4a946a559f6d4d9d878b5b2b08a1cf46b63cdcf9d38c8d192d52cde787a7db536761742873a3c69e8d3bc62cab85e9d32dcf9c6e58ab0309c78c2ec0a12a712a54bbceada384edd71b58dc36ae6cd2b08a5838f64e2c6e17c78d0d7274cb73e70b52a95aef15366e1742960e1a79b9f6a74e1a6265b962ac0c271e30bb028c091121428d0a1469ded92c479a1c2ed0b1528e8d18324a852a742973ab08e16870d18a0e4c196854b962952836c248e17468c16af639c18470986870b6b9a48e16c58ba41852836c248e17468c586d8491c262c3438e8c1a6859a97285685cafae692384bb42cd0a9c727520c28e4c192445010081e3d0af5f2c56570b42858ad5b35b2c56570966050c157e75d9a7664fa0084199266447b32e8c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(9,525158,17,0x40a142a54ad7a1de712384c2b062f1e385b70e7da9d2ec2488986fdbbf3ae909851871e2cbcdf55484c2fcb8fb12344c235f0e3ee4d997831e1d3c54e54b9758552470b62e7cf72c248e13b72e5fdd8552c27dc9b6c5c61e7274c959d3af245081e1592284c29cb873e3e72b1e2c55891c261b1c484c36d890984e8f48e344c30d7875e2d79f1e3475e9f3d187176ac92386d612470db3a48e14e1dc9b325ed5954b0b72e547ac1a7de1d5838655d15484c255b177c7de1d7c39e0c3c70b4b9d3af54eea611c371c9d3258fdfeeda91c2b06f76d48e15834a9f7875c19388c38c1f7fba8e2f09fbf7ea9d7470b52a74baf3e3d1871c2dd0a746dd1e3448c5db1ceac2384c1db976edc97db089b87b3711a16e4d9e3f76e435e1d78b5e38f1f1e34c58b9435512470b62c49c9b3c69c983a66e5cbb7dc9b334984b11297dd4c23845ba14f873a24e8d9aa5b60c258494b742a74c5e347ba14f870b7448d393664fb52ed0b1e30d4e95ba89b8aec35e1d78b3e3c6d8a15ebea9223e1d6d491c23d18b7a3439fd51c45c91a7879e183b42f38ca48e1bd6389238473b166cfd7af2922b10a462c3be1c7f64b1173dc38923878d924709e344a95ebd85892384739367c93834f0f18af7b8d574709a2ef4fbc3ce4c1d32d0b342a7120c2812254b962a5cb5d58cc37f9c963309b5a3c6be1cd4bbe3e78b1a6264e95b56ad4facfcbbe2c7ee2b10f5c3958b146de1d3d5aa56b3765f19546e117ff195d8478d7428d977c7d8997874abe1c7b25b17192c8e1e34c96c254bf196232f8f163471812606062008c0a10),(9,590438,12,0x40872e5cabd7f8b5b3f0f16e2327560d395ae91e530bc3852a6f95cb612b6c8799872ba4530ef95d2612ab4e8d28f8e167448f5cbbbe36ab878ded470912a71f9d766578d7e78f9abb6ae5b548a61aa4696c3548ea9877b6a930952458a1a5c78eac38b06af3e38da72e3c3cf9d3e3dcda450dc2d8b147e74b9f3cb0e0db5678b6a67099b36a38ada91330f16d48e138d4bb528548f7c5b5613276cf7c54ce132b4eac3834d2b363ed5a9f1df973e7961c583558f371e7d4d1c5e1766df1e3e5ee5b5623ab8f0f583561c343918716a0c2814221c8953a7cf8f53b60d2f0fbd9a5e13255f9d2ef8b1f746c69ebd73bb58330f76e2327578d3f5ae9de5f0bf3e5ebe995cb612b6ce799872ba75f0e995d3e12ab4e8d2ef8f967448f2b363cd479f76e5ad9848bc249f9b7c69b963c56d60e2f0db51c5e134fcdbf3c74f97b8b8f5ebd7ea9da5b0d53babe1d2daa7c2549172cacd9a5e7d71e3a3d60d1d2a75dbba636ab87bd2d470912a7de1d706559b58347bc3c6960e38623cf9f72e50c1a5617468c1ea97ae77950b617448c1a2cfcf3d2a7561c1a7e7deb172da1d630f76d0c6132dca9d305961c5c7951a3eb068e566cbab1e285ca972255c976badb185c9936bcf9d5c78d18587160d1e3a7cbb17aea182b09e30b0e1b1b7af6975a5612cb069cb8ac4787cf9771d1e5871d183636b64b62b9a5cb1584e3a3048b272f59397caec459d12746dd183c3cd5cb93e5db4305617468d9f3a6171e587160d5c3c70a462c3a42880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(9,4342,29,0x10e5cb812ed271636944e1cb1b49c2c891ac6dc4558917260cad1a3c82810284d0933ec4ab68289c228c3b347ed2710f973efd8a1b289c261d1a3c3ac734144e130ecd1f14b478d1321c897260cb32e804106649991364e9d3814eddb9c89d8873f1efcf2a1468fd05d4491c2d8b291251c9832d4a9710c081223228d8a15ea5d12309724ecf9aa49238b96d2470ce44ec439f9e7e5cf96254f5a97470977449d9f3462850af51e9c3ed4bf2da48e1e77491c27da972ce8d1230d4a152341c917260cab1e808085629589368c98b),(9,6262,17,0x40874e9d0b15ebd89df54e2385f9d1f5238873a1470fb63c5ac38da48e1b35389238540a127dd1e6858e353a54d4daf5eeb43858ad2a248e1bcbc73f3c56c52e248e16854e363c59d9a3e3e937157af7db1e2c5579f1e35c9d7224c946d1c4da58aff4da48e13dcb692384ea814a04962a9238aae0da48e129cb692384ea814a04966d5491c383692384a74da48e13dcb692384ea814a04eeda48e12c54fba34e4c98364a850d54491c2d8b352a50952b79b692384d929d4dd1b7448f548e21c6a6d9a5b44dc26db9f1ad4e95a56ed4d48dc435c9d3cdcb1f726c938346540a5024c271e5c3d08f42d59d6a511c2d4a9d7071c1934a052812ccd941e8c3b32e619922622448a70e9d8b15b2716270967478e1a7264da71e1cbd8ad56c6992c4e13874b332ec4ab3366989926284b028c092010c0c10),(9,528502,11,0x479f3efdf9155271b8442b146efab3624f5f9155271b8442b126efab362add471a5e15428d48aa938dc22158a3722440f295cdc2f4ab02841e1c30a8d2b362aaa4e370aa1420cdb9103ca973b0be2cc0a107870c2910a851a566d4991278e8e1b02850b3aa388eeb4b28e15227bd69470a91274cb52a44a59b352d3c3ce0d1cd51c451a952276d4da4dc435f9d3ce0d195029409302244856284d9b36ab3f3dde4d2d85f1e6e54b1a5628e89b556d3f3c77bc59570bd3a5558914e0d1960498116050c2010426d99c71b8872b14fcf3b34606ab12fcebb326cf979166d775524613466cd9b769f9e3f535a94470947070d50b769f9e3f52fef52c8e13ee8f167070d126a5da942a748dab5536a544b0947072a50bbbd2aa584fb93a44ab62ee0e362858f12b56aea5e4b092707178e3cbcf8d7068c98566d01010ac52b123d187),(9,4582,27,0x10e855ad962b2b84b15b3667da7e79d9a3f693887cbb169e1e397dd1e767cd0a5a3c69d1356be58c8b61f32c64c2d0e1e2cecf9dad6b191e2b08a6871d9f3cd0b157668cb03051997401083324cc8938142850612444c2e8d393260911a34ac60c248e1304aed7d51c45cebb3e6a6dfbe944dc27da971ad4e95234af57d92c45cf4eaa948ec239b1e2cecf927668c94094ecb0304ad59a7ad4ba385a952e75d9f34c0c3024466d3b53e9ff5527612e38f303049c913b49b8a9d47a71e9524e489d1aecfbb34669b024c0894401082b14ac4ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(9,69862,15,0x43812e5d9ab56be58c8b61ff2c64c278b143b6b1bb12e1c78abb3eecd1950619976649991362a5daad5abe58c8ae1ff2c64c274a943d672b712d1a74b3b3eecc9a5061997664999136a0509112644b93231b8d2b0b93acc95f665d71e5e7dc9d664873a3461991326c50dbb76edaa922616850e6e4e22cdcb953f69388ecbb4f289c37d71e1d69e51386d5b4144e131738b5c2709ceeda09c260d2e3c38f8ac6d3c9c2cc8bb3e6e5e36944e1c6d3c9c3de369384f9a72631b711514e48b93674cca972a45f7478c3b32699975e7cd8ebd7af5ce142616850b1c3f71588f5fb375051384c5ce2e70ac273bba82b098327eeacf2b0bb3e6f2b8a270e571e561ef2b8ac27ccba3195d88b3a24e8d9e357efb32e6d71e5e7c70a5a746894020213a74e453b766dd97e74f98356adda7e78f98e2aa48c2e0c1ab7c5549185c1834bcf8d325d00410ac52b12488ab368c98b),(9,6502,27,0x10e053a7528d5a9c52e3785c897a35b1e3875b9f6468c96a966f7fb369613d66d71b270897a35d1e34778c5c570bd3a64e373edcb15606138f2ec0a12a752a5d71b591c3feada384f6b9368e13477871b5b0dde1c6cdc234f70e627c78d393a64e373e5a954ad77871b3708d3c71a9d6e7cd3132dcb15606138f2ec0a302444850a1469d1a17b64b11e6871d1a3065a162e54a12a14a9d0a57754711d6870d18a0e4c196854b9629418491130ba34e4c98af5eed8d70611c260eb438d8f1f2dae692385b162f766d768593971e729371575e7d3971e35c897275c98335ef58db0612c260f3438d4e9fb15dd9f32d0e3a3069a166a5ca942445010081e3d0af5f2c56570b42858ad5b35b2c56570966050c157e75d9a7664fa0084199266447b32e8c393),(9,528742,10,0x10e5cb9f3eedd7ce247c2f8f1cdc9c459b972b69c48f85f9e7e5ce9f9f4312891f0e27144e17e78baa5123e16e5ca907245c987668fb93a6474fbd79f34a1f0bd3a7372b1156e5cb5c6943e17e75f973c7e7d0c8a247c391a51385f9d2eb1448f85b972c41d127461d993ee8f1a6cd289c2d9c51385b2891f0fed944e12e78eded944e13f4323891f0d6ca4389c2802142f92c71387290e270944010b107449d1e7460d50ab57190d2b0e58c86e134c09200850bdcc5c54dc273190e370e321a5617468f3438510042a41c987245c9d323869b137af5eb9c58ac3bdd21585a0429bdd69584e9cdcac45578d2c7ee2b11ebf7b2b962b0ba2458dcbbad289c2264db5944e112eccbf3a6d78d3f2e856cae90ac280214caec45883a30e8909746cf1abf7e4d0af56d75b2b0f18daee134d0e142d8dad95878c6d570de6858a1a7a70a907261c913369389c99127578d36b8f2f3e393971e1e3cf9f6d51aa4dc54ae71b8695f15af295cdc2f0e186c48b1e5469e953a6470d9f36d5abcc2e91d85e957851e993953e6123b0bd3271b146e54b30206093f3c7551a1d66ceb4a26e122f4a9da4dc4f4e991a7d59b2eac4ab1e8c38b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(9,71782,18,0x10e9d3af5eadd8175f44d1f0af1e344340871b1e28da488f867227621ce853a3069f8f7e78e963eda58afb69223e16d5491c2d8a0f3cdac92386c36c248e131a3692384e1e6a50e966d5491c37a46d2470b40870a369223e17e3cf566a51f9e3bbb692384b1f913afd4da48e1a9b591c2d4a163b738a9c4709c7e74fa0083ea3b154da27615e7c78e10e853a3ce8c1a2b226d7af7e96d54b0b628e8d1e2c56f2f1d738a5c4b09c2cfcf3b347d0041f49b8abd7bf4b691b85d1a3c58aaf3e3c6887225c987274c91377adb6962d9b5d2c3b3cda587671b4b0f5b369613070affb369613bb2588a19367afde90e8c5476210e850e376efd3d57491c2d4a917460e99746cf1abf7ef516d1c446452e3696110e44bd1ae48b93064e5c9df54e1d8473a1471d1834d8a372a74db63c5af24762bd766a47144e15020499b6f4cbf3676f4b10d382875ba752a6c92226108f871cd92c4508997e75f9b3cdcad3b376cbe9224e112e041c3152a6a92226108f469cd51c450ef6fa48e1ef5491c274c91a37337124709c74608bb32fce9ba8f8e5def6512c265f1c28fceba3679b9534dcb1f4e3cb878f5ecdbaec8b1a3b7ebdfc6d54fc2f46bd38d8a1e6468b1d3256cd9b3693894085a344987e78ed5af56d79de36e17a34c3d3850b3f3c771571778aa961ef7c55c258a3d3a56bb22dde388a9a327d991666c7a30eccb93),(9,594022,15,0x10e459b366a5a7879c1a39adb22384a5baa9751c2e0e1a5e7c69db352d758470db53a8e135bdab2385f9e3e5adb834f4f9ca96eaa56470d54ac8e1747891a2cbcfbd3835a976a50e953046d71552461356ad54a64512c251c1c3d6aa634aa961bbbd2aa584fb93a44ab62ed8a1e7070b127068c5faef4a9db555339184d5aa52c569b1e2c49c1a305d79f5e38699566d00410ac52b122e04b977af5edee70ac2fce9c2c7eb64b62cae916c250b3a246ae6f15cd9e561ba96cac234cbf3ee8d1e92bc6debd7f2b5b5b0f16b696124bc69d385971e32bcfaa3438da8302a5ddbb777b5c270bf3c70a9fab8ab8b1b64570942ae4899b5bc56b679386da9b2708e34fcfb9327652f1d76edfc6e6d5c3c5cda3848af1c78e155a74d2f3ea4c8d36a0c28142444893225c9bd71588f2f3e64dcb746cd185e3868abb7655d6944e114bc71f2b69388eca9721c9836bcf8ebad289c37d71e5e7c70ac6d244c322eb4a270df5c7979f1ce4d8a7260a636e22ae489d332afad3b7158afad3ae8d9a3cbcf8a5e3868940202272e8c587),(9,16777462,27,0x1021d5ad8acaa184b56bb765c9df1549c22453f1e7c6caeb154ac229d9a3279a166870a15ad2b25902b08ac96c46a55e6872f6f92c5613ed0e0e15279c96270897664d142d2244c9eb878e9fcb651385d1a1cb478d7264509abe62aa184ac8972568d1e2bcb4c270ad1a24a3c3831f9f3c759926645997272158a562558f464c59087419926645997273675271a4611d3aedda77d2a9b86fa513709124fcb9f2b4baa52370927668c9e583961c1836752a92388c24aa3b11aa57961cbd7d491d84fac3858951e6a44ec245d99343074da34a2691848d17245e953236850a95396d2470ba34e4cb52e58a9223429d16a54b92f35511c2d4a9128f0e0c7e7cf1d5629589563d1931680808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(9,16779382,20,0x1021d3a74f0512470d7bb770b1c470ac1834e73ae08e13b85292385c897669c9d32d8f1f2d5efb63c5af5ec2c712c2b060e39d6d82584f615248e17429d997478d5cbbbe14a3846ef8529617668ca814a048c6871b1e2c7da9d2a6c911a342fd1a7b2589d1a3664f362c49a9d2b76eeb4a26e15224c8dd51c54d7512470b62c49c9b3275a952346960a248e124dcb52c14491c249b963a45b953e9c7970f1ebd7bf42eb13245b123d42f3234d8f126a44eb43858ad0af568deb5dd2ca985409503050e7a35e9c6469b1e3274b59ef1655c266f59eed509c225e8d34f4e3f3cf4c9dbd6ae595025e995e34ea8182873438c8d363c58ab3364abddb375f716470be3c7140c1236d5dee9654c2a448d7c70f64fb4b617c78d19b5ae4d2d84d3f3c74b59b53bba9a530be38f8b1ea9ac4f8f0e34a052818258996a74ab336cc9113e3e83324cc897461c988a71ebd7ab69f9bc9a593c2ecd9a6871f9e3a7cb57ad65f9bc59553c2ecd996871f9d3c7da162a3ecdfdb1657c278cdbb3ae4b938449ab5962d2f84d6dae2be13c64ed9b5ded8b384f77962ce13466d77ae4d6134fcf1d3f6afdfd729dac23da1c3a69b1e6e7cb59bf7f6c676708f6870f196a75b9f6858ab3365d18726c09302280410),(9,16777702,27,0x10e855895b159543096195aedd972f7c552708914fc79f1b7717b15fa5e655c38168c12b850f1c35d9f7668c9e6859a1c2856b44b592c81584564b623432d5e6872f6f92c5613ed0e0e157afe4ee2a9d696c38168c14b448d685478e767da1c7664d142d1264c972d70f152f96ca270ba34e4c8a5a3c48e1af0e14a9e62aa184acb9721e6158570e1e2ad90c270ad1a24a3c3831f9f3c75997401083324cc893813675549c6e11d4284ea8b0e529226e17468adfa5748dc2d8b17767cc9e5838911485060d9d4923b14da5238dc234b12a8ec46a850e6a44ec2e4cac1a488a4283074da3cd289b848d17245e953236850a8f0e57e5b491c2e8d166a5cab932488a42831f9f3c7424d894d8126044a59a73aaa4e3708ea5744dc375e6d7370d54ae6e135a52d9b85f1a2cb071c2afcf9e2ec09302846fdfa5940dc3d52c9b84952be2a948798832140610138d60e385989560488d32326e16044a173cecfbb346460d9d129b024c0894b54ea5d23b0de75b5cec3552b9d84ce95367617a64aac1a70b3f3e5d811605095fa9a40ec346a612d510c86028404e35834e322c5497353476160488d52347616049811285dd9f7664d0c1d129b024c0894a9529d36c5c9536a5d8122258ad3604981128f0e0c7e7cf1d401082b14ac4ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(9,16779622,17,0x43a74e054af56a72b223e17e3ce3f3ce4c9d3e5abd6a9d2a90f85f8f38fceba3478fdfe9b552c2e8d1ee5b491c3cb6b2385d1e34e4c9ddd6551c2daa92385d1a3dbd2aa585c897668cf3bac8e17e79c993a7cb15af5ee73ae08e17264eb438d8f1f2d5ee75b609617468f3438d4e9f6858aa4185021b6040940a152fd4b7ae6da384ddf726cc9c3ad8f16bf52ded9b6961377dd1b3470f353adcb152576eeb6226e1389060dd51c54f05d2470b62c49c9b3275a9528129c4a952fddbb8292b10a7c69c8932b070d3dab6b2385c997878e9c2d76a56a5552d9b879a9b270897428d2c1c78e0d6265a9d6e58a8c401181436c0910a951004214b5c12470926040a372cdca9f4e3cb878f5e85f6a74a312056840af72eddb54958b00914f8d195e3869eb5ae4d2d84d3f3c75a1c2d5aed2b3dd4d1387bb8a2708a126978e1a79a1c6265a9d6858aa41810a56ab6b25b11a7e78e966051895207d99b66487a30eccb93),(9,17301862,10,0x43972e7cfbfd3651387a6cd2b0ae1865d1a3dcb65138796ce270ba3c6968c7264e8e1b3e6dd8175c5491f0b72ed0a1520b021c5c78651ab5b25891f096604900428439dc91f095e49c445f977e78ecdbaa9448f85b972b03170a270e32144e129ee251384a905810e3922ecd2e3c31c9d3239b34a270de6ca240c379c6ca270b4285882c0870674d944e13d3af2c5123e16e5cb40c9c289c394851384a7d9144e12c4160438e890c7478d5ed944e1bce349c3720657c84e12051604587063a246af6ca270ba347874ebd56f372c5fd2b1153832ae2a943e12afcb9e7246f38d2b0dc818df21584814581161c19d5e6958570c3ce488e7668cd1ab3af3891f08e5a31f9e7a70a10e51247c245e957e5dc993a34f89377adf5736561367afdea17a0340870a64b62bcd0e1420e8916377edcbb4f289c2b46893275d1b3c6afdfbd7a4b64e212e36b158603408d08147245e957224c96395a840c9d6d6c341c9132d0ab43810a64b62988023438508167448d2e18bc69d36b8f0ebd7aac06811a10296de997e6ce9cdcac454b4cb72e65248ac4490100824cbe2c72e2b10c7e75f9b3d2eeeef944e12b32651449c44501008f4a9cb49c430ef6f944e1eed289c274c8993777aca2709512eccbf3a6e63e39777b8c2b0957c7063f3ae8d9e34bc6af1c7d3971e1e3cfbf3edaa343a7dfa57c51295cd130846c50b3d2af4e2e18a8d1e1c64e8d9b3e6dabd01604b2c08907851e993952a200842059604482c08f4c9c6c51b952c4862a34fcf0e3b66cd47a73547114a88023d38c0a1022f4a9dee964dc2f4e991a7d589566cba30eac78b),(9,536871158,11,0x53a7029d4a16ea3838694093142a38386148932597512470b62c5285bb8e8f38386aa383969b1e2ce0d19503140a5024c352854b8860409119136850a16273a3d6161c1c6ac5a7878e3b3464a1222a0c0c9d55271b84751b0b0e2830468585871d9a22a0c19583860d563d01010ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(9,536873078,24,0x1029d5ad962b2b84b15b56add49051388000346274624002718d12f061c6e55f8f3f5312b1157070ccfba73cac23db9f2d22dd46e55f1c3f5317952b0b73e55c1c339305138666589a5611a65b9f7c70b095c3d70c1c78556a9672c55270896e7cab83879c19b39138ae5f5a3c648f32309c2f870c7428f0d12dcfb838dcab83258d33365d814461c9b024c0890874e9d3e5b491c2e4cba346c9119b3aaa4e3708e1a9c7970f1e752a16999b225accca1e52c9b84a0d7070cb336cc89299428795526e128ccdb832446b838e891a3d6a950b54199136f8f947c70b1eb3552c9d86879552ce128e0e1eaa964dc234cb336cc892b942cb3364ab6552c7612ccc9112942bbe3ef8b117448f3838e0c9a1c3e83324cc897461c9a814a04a81880808),(9,536873318,17,0x1021d0a54e86a8e2a6e4d9930d0e2418d0a972c52854a94db612470ba346edeb9b68e136dcfb63c5ce53a96db9f7068e17726cc96a6c2a92385d1a7264dd4bd6f6cdb4b09b3cdcfa71f6db9f746dc197478d1c6e58b95315ee6b8308e1a6e4d9930d8f34385b6d52470b62c5e9d7bd636c184b0983d71d187478d1f36d0e342cd4b954830a120f423d0af5df616470f9ab08e13dae4c2384d6afb0b61f3bd58c27b5c9f5b0be3c68c9f6870b57a55bceea630ba14f871e347da1c6265a162accd981e906332e51992461c984890e9d3a951c6d6470ffab68e13dae4da384d6ae36b61ff8d5bc27b5c9c5b0be3c68cb73e70b54a55bfe2a6f0ba14f871e34dcf9c6265b962a6d38f2e1ea54b592d89f1e34ccdb13259997461ce312a4d81860486302880210),(9,537395558,10,0x10e5cb9f3e75e8179f58a1f0b72ed0a1620b021c1869448f868626943e120e48b93067734a1f0966ca247c3431b8a1f0907245c9833bdc50f84b0c7e5cf0d3f7ef364e2bc71a5138560c3836f4f6ce34ac2b060d38e4c192c5eb3e9143e125bbe50f84b5ea95100421436d522b092b4c0930304296a96224c081128dca9c6e58b9f9ed9a51386862d9a56120e48b930646b65123e1b13100420e4c19bcd287c235f1c7c59f973eb861e1d42b569f3f5c8e270e56c84e118dca8e3f3ef719364e1383b5c8a270eb95e4e11cdca9f1b7a7eb962be1685471c767ccb0228021729738c9c5b09cb994861586d90c270c8b123e1d72909c25c6f19632613239a15604463438510042c41d127461d1e3424ddebd7962b15559244ac2c08112501a046840a6e5622abc69c2c7edff736561373264bbad289c22423e2c7178d7e6cfdc562187afdea0e8c64b62bcd0e1420e8916372ed7ca27089936d6513844bb32e8c1b5e34fcba15a67195c5613880214cae289c3c6571584cbe3e5883a2425d189775b8968d12e8c0c746cf1abf7af496c9c425c6d62b0b8d940616811a102901b58a130b42811c107224c19385ae508880210a159a1620e891438e8c1a5e3570c36b8f2f3e393971e1e3cfbf6e7d26e25c306993ca8d0eb56af5e8163e91d8560c0870740a94357d24709138dca846c50b302048c4fb365844d2b0b02044c526e2337526958460d9b66fa58370be38629371191ab863e2c38f599fdd2f9b846ba3c627f74e21a6550e347d589566cba30eac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(9,4790,19,0x12e5c0b76ed556051997256b1ba82b09e6048c625622ac48993f5ab59c6e64ac26581128e8c1ecae286c21b268f2b0ef9345616e5cfe571e5617c7cf6541e561ca84cac2dcb9f70658117478c166448d56acc0a125c7ad2e3d94d88d3224597061c4285066488a830808081e2a84a9159814aba658ab84ab02859c19306ac55b158a1b1066858e14c4ac454cd5c6854ac2558143162ad8aeecfb42c70a5ac5954ac33de8d3ab87bb3e78a99ab8d0a9584ab02860756747afd8adc590c2d0a1c1eecfba3c59d997460d0a665d00820cc933226d18b),(9,6710,24,0x40874e9d3e5b491c2e4cba346c9119d4aa9923b092a554c91d8495536234587270c9c7970f1e3d7af7af38386a95caa4361664497775436134fcdbf3a78a9fa142d6551e361caa686c2ccd9f7070d363c508da666db1e6468916b56999b24b8f56af66dab12f1a75991666cf92a142ff7954d613eccd9422c89167065c1c5c78d0e0c3e83324cc897461c9a814229d6ad5a51436215532c551b0f99623613a55c1c7064d33376acf99543613ae0e3832f8f9a666d70a5c3c71e0c5eae9962ae12b6add58fff9963847b60ce0e1d32dcf9e666db952f574cb157095ab93b8afdeca6756c354eeb58570a0c387c7ffcc9dc23db063c35b9f666ceb72a5dc1c7064d16605118726c09302280410),(9,528950,15,0x43b56ad40a952dc6486c41978e3ee0c957874e289628fe6ca2584beca243610c57c4b11d7870a0881423b60cd8b916c50416604091e3102456ad5b2ba71b0ae1c18f176051c1cb395b8af55f32757c25fcd32c70953cbc72f3e35c1c3ae0cb022c0a166048c10a142846a92206c21a7360cd8f162444a5dbabc69fa1cdb523848cef2da86c21bcb711e297a83a2543ce6a470917448a1e5e7c69d7065c1c317eedfbaf8e1e325edab11d5e3579f1c8080834acdab142eb56ad02c58a12e54cda44615e7c71bb9948ac375691584dae1c288997874e4b95d5b3258578d1c6d40a302204b746dd0a10e8c1a60409143d2a54e9741d127460dbe3e78d202022055b4ac556c5b726ccb0304579f1a777d262b095b0d0e30305329962b0d5b196331584cb43875a15604581828c891a2142850bf33691585d1a37324895877994470fdbcc8e1386b7b66470af1a66e3438d4e953ed8f122845418404040abb7efdd7c70f1b2b6cd88eaf1abcf8e2c9c3272e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(9,70310,18,0x10e9d3b76ecddba89b8978f1ae8f381071d0a31aae9238626b32226108d8316d51c451f9e7e3ce9f34ba58ad5e7d7491c2ac78e157574912f0d45d244ac280404d57491c25053e1c7123710d7e3cf6aba48e13a7efae9225e1b57491c2ba489b8468f7428f6aba48e13bdae92384f9a893a72b1e29b1e991384c33248898551a14d8f0e40202360cd8a16336edd9b8e24881874712470847429c0838e8f1834dcb1fb771c4b15af68712c229c083072e5479848bc37b091784775430961148040430e32917865381063d7194b0f54245615020c0a7c38e246e21afc79e3f7efdc7195d2c271d181ee851eb9ef6e2584e5c7461f1c3c7cd5f6c79b9f2c65a9d6a50a97232a44048ec5d4c91d84f5ebd5af6123b0bb325cf9c612c5d3cc2585d9f335fad974b0977c7ce1e4850304303a324762895ea5d23b097bea48ec27ca1e1c90d8aa48e1b0d7a97486c25efa921b09f3c3832008225488131d8ba9923b09e4c182181d3aa9923b08e9d7efa923b09f1cd8f362ed8a0640104169d21d18bf7ea3b1247103616c583200875d997460b881ce8f3b3e6958f5628d8b972eddbab6b1b682b0a81061f9e7a34eef8b2ae17a74a993f7eb40ad66e9191b0995060a08ac90a045c3831f747991634ccb8f14ccda316cc893),(9,594470,14,0x10e3c7816ad5aa922ea0d84a4fa97346c234abf3e6cc1ea92386c3b5490d84f12b4d89363c5aa5ce1b0d4716361766cfd4be2a922ea0d84a3e3855f1f3d95589b122c6950a1122b5aa93d73710d7874e4f7985cdc2db0b9b87dd173709938f30b9b85e1c3a34abf3e6cf5eb579c6123b0bb32fce9c367d74b14fd9748dc234aecc245e17c71f9b3e78956a9238bc2e8d92bfe54b9784ebe38e8dbe3e78d18ad7ad5ea1f712c3430ba585e997a54e9c30acd9f24a8d2e3c292144021316085c35f8f76eddb51ad5d2130b4281093e34f8b1c3254bae0c7a048b56fcb58130f96e228f0e195c18f5fb6a5cec36d531d84b5b54ebe14c58317f2da84c3e5b88a3e2cf0e2e0c78d18096a347b4d89172cb8320087adab11a107578d566d79f562878b972e056ad5ac4cdb0561313e66cd2b08d32fcf97287a648e2b0f53245613c4ab3a24e8f1a99b38ac331c50f85b973f3378ac4cdb056130f8e197c7cf653627448d164c18244ad5ac4f6cdc435e1d393de6d4370b6ba86e1f786cdc254e3cda86e17870e8d32fcf973d7ab5e71448ec2dcabf3a70b9f6d2c53fa6d23708d33d2890f85f1c7e5cf9e256a648e1f0b62e4aff93363e13af8e362ef8f9e2c52d5ead7a47dc4b0c8da89617a65e953a70a272e7c9262cb8f065061004546841b157eecbbb76b4ab5b488c2e0c0824f8d3e2c70c9b2ab851e8112b57f2d508c3e5b88c3c385570a3d7ed99b3b0db54c761356d73378551a146fcb66230f96e230f8d3c38b851e2c50456952eb3a246cd2e148041eb66c45821d5e353975e7d3861e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(9,131766,10,0x408722c58b4c9589e1d3d6a7d6c9e5611eecfbc3a799923664e569795c815872b8c2b0bc38507ba367a5e57143611f599977478d86979346158726902b0b428732b8c2b0be38787de9f9567958479c767dd1e3659912352ed5f665dd9f34b8f33246d70f1c32d5b975b7c932b0967e5c79f3d5af6992c56139332a0c2b08ceb4c8ac270f16665cdda96b879ead94cb1586e6992c56138b862e3c18b332e6c756747ae5cb7950b2785b973e75c1918e8f383859d1b34c0a3024609d3914ec5bb561948c2b0b291a5611ac8d883197875b165c38f1f393ae5eb2c8d88cdab983617a55e8d3a7ce0674799165438d17605158f18c0c12566d1931642850872ec5bb561948f2b0b291a5611ac8d883197875b165c38f1f393ae5eb2c8d88cdaa1e3617a55e8d3a7ce0674799165438d332e3d99b2762d5b9c90d8832b1e7db163ca871c566d51a464c59424a06283080808),(9,133686,24,0x40874e9d69d2ba99b2b08a7468f4cde2bae0e393a66e6b94cb613ae0e3a3c69b951cdcf964e18da71e5c3d6ad5a5143621532a64f183616e7caba1431c1c34ccd9ead2170a5c30f0e0c5e3c79592c50d872b8a1b09e156970a5c7870f0d6a3dab793c79585c1c32dcaae1c287b60cdcf9e666cbc78f739c964f0f3962367724cf1b0ba36f8fae1c78786bbceb93b85b953adcfb3365dc197070d16461c9b028c0910873a74eaf5d51b12aa1e361554346c235e1c2855f9d7e6cfcef1e361aa73c6c2699927e7cb9e9d41b146c49b173c5830fb54a8476c19b1728f8e163d1ed475c18f33363d9972572e5fd6ac4d4a978fdf36d58578d1fad589a952e7ca735623676857bbe7352984e977c7ca3e2ce8dba2479c197070d0e273a7270c3e953af36fa9b4b0b93276ca923708d5e3cf9baa648ec29c7a70c5e9d5324761eaa992c278dd53247616c78ba60c5895cb74f9bea3b0a71e5cff3562367693e2ce891e7065c1c34391930ea05281880808),(9,262838,8,0x43a12e5d0b172c5cd5e50fc33359943f0b60c34b3f3e78d1d6254cdfbef0e9eb539c6941b0ead283613afb8d0d85a9d2bf6ed0d84b063561950f2b0b2a1a5611aca850d843312af0e997c59f1a3c7ce5a5c7951a1cccb941ea060a666c8cb974254e7478d5ebd728d532c761b6a74fc3cef655846862a75c192c6ba99e530d5f3a994c277ade6570f9d6f3613a54b2e0ce8d1eb8fcebf3c7e8dfb2654ec3bd8a8d8432f1ad0b1f7879c1a7874ab832707332e507a818cc89b5028c13a1429d9d51c4775654470eacae8e1b5ab4ca384d32ba88e16c58f1f39aa98ac6ad288e134d8f16d57c56b56974709a2cf0f3d3e70e996a54bd8b13a73c1878e58bfcd4d2384ebb3ef8f1c1c6ac5a9b3ac3710e1af061e767dc9d38ecd19563d58a36508cea73a9dbb6e0c9a7e7cb9e22acd8fb56e9d4c225e19b654697846b93a648af1ef8e1f3d7ae5f5307617264e9f9b7d951b846f3536c617264ecdbcdc435f9d3e7a8f36548e122e0c9c563cdd1a91c54ee3528d4e97b8e8f735623a6ca917065c1c343940c5028c23262d010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(9,264758,24,0x1029c3a73a74ee8ac479d1a1432b48a9d4cf3785b9f2af0e0cea66cac2fcfae1829d1a3d568b93275b956e7cb0e4e18da71e1cbd5ab52e4c8f2170a1ed833e3438f5f8ed831eb5d3ccc2b468f18dcf96b56eb143620000b189b1890009c6f46ae1eb860e0cdcb1f14e0d3c3ce0c9c666ce978f1ecaa362d31546c25afc85c3170a7668fae3c38d868f5b154f1b0bf3e7b4c551b09690b852e18b8f0e0c747d9b77a4798bc6618eb832e1e3863a1479c1c34dcb1d666db9f2f72f5cbcf4f9d2c32e4c7a34ecac4ac42a3ae0cb87ae143861e7071c1a325518726c0a30224274e9d0cf1b157da73c6c25c6d7546c5b2a98d84a5400d10089d12a8109c762a68d846b834736c141b0bc38518992255f9d7e5df9b3e4e1d0a955e1d397263cc1e361e6a3c6c269e9f1a77454f1b0be3ef0e9c6264ab33645b146c5c9964e1c30f3d0e3c7b5428d57274cdce6a6d8c2fcf9db2a546c2d0b5952a6e11af0e9cb8e0e393a64a946644dae3c18793a74f9a9b470b9326c8a3261e1d0b51e8d4f2ea617e7cced53ca616e7da9d2af0e0fdaa506c2f0e2e1e19b163cccd9466449daad54ca1d86caa63b09c2931d88b1ba1b5531d84a55322761aa678ec365531d84e373e570aa63b0942351b956c51b9f7c70b1e4e191934e3c397b972ebe3e78a51a1463c7bfdd4d2784fd7b6a74fc3a50621121a1002138c696767cdae3c187a30ed4b95284ee547c58f615288e16a54a735623644eb838e0c9a1ca05281880808),(9,786998,12,0x1021c78f3e7cebd79f68d1b0ab36e0c1a7a74e0ad8d306c3236b8d1b08a7860e3f37b0d88a3f3a786ce9ef9a60d86e50614361ee8306c268c1dd1f346c2f4e9c1aacdb72ad8a0a6c78b1f9172f5ebf6d4e99879a9d5f0f3a635612a34db83268b5aeea68bc269f9b3e76d5faba62a8d85b962a7de1d36e0cb83471811605171e30b850e0c5e44ab36998968d3ae0cb8386ad59a9d68cc2b469d7065c1c34b8f2f3e39811566d81430ac50f172e5cf9f62c4ef5f34ac29cb86f7a34ac27bd2b11532f4e9cea830ac3d5069585e1d39d1588f181b6274fb2fb86958581422f4e8d4e5c31c7665d1e7460d1fad5af5c7e74fdfb38ccc9585d9a327de1d6854e30225d818297e7dfbd73599d6f0e880448480688044e36044cb42a51d18347561c1a5f79961f0b72e7cb2e3cb830e362a558b17ad56ae658ac259e9d367eb5d32c5612cf0a3c3a78c9cad44cb1584b302862e5d6985613d69988edcbee8daf3e7969d1b5b49962b0b4285ab3c28f8b3e3e78e5eb6830ac2bc69f7479c1c3068548ad32d898142cb8f2f3e6170a1c9c3272e3d18b0e42850872e5ca9d62eddb1c14c490000b189c763029892000163138cb0d2ae4e997e7de1c3c6ab58aa6696c268b2e3cbcfac3839386369cb8f0f62c5eedac47e7f7534ce1f3ba9ac2747f7534a617c58f9ea9ac5dd4d178570f3c39d9b346675a9cd0d8aa6911b0b42a5832b36687bc3cb071c461c59128a05283080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(9,852518,15,0x10e0488f2234a9d76ee969e661d31655c200008b92000170338c88d3257cb4f330ad1a75f1f7870f1a2d5ad55334b61345971e5e7d61c1c60ba4289030c091224c9d5e62f1a7f61b1176c58f1cb57e76971b0b62c5cd2e3cbcf8e281ad46686c57bba9a1b09fe2a686c270b5d5343613c1aa6b12e3c38d28303100410acdab142e044892e34a9d76eef69e661df1655c2000098b2000163138c88d3257cb4f330ad1a75f1f7870f1a2d5ad55334b61345971e5e7d61c1c6d41828a050c112244c9d5a658a130967851d1a3c72b4cb6298bc6b43850b2e3cbcf8e302ab4a58ac57b79962b09fd2658ac270d5d32c5613c2a65b12e3c38b242831008089cba70c8c587),(9,1049270,11,0x53a7029dbb3ae152384c6a8e23aa851ad59491c3ad4ca38550a35ae092385c1a316b55d2470d87a70f8ad6a5d1c3deb52384feb5621ca851a7260e99b36ede15248e16e58fa81468c5ab76ac7bb329613879b963e2afdfa995d2c2d8b1e1fdd4ca585b963f7efd4cae9616c58f0fbea64bc2bc79f1ca851ab76b6c122f0bf1ea06383879b963ea05383460cb53a54b886040911910245360498113040650a3429d1bdb2eaa584f5f6c78b393a54bbb3ee0d18324a9509ca06735227617479c1c50307383260d58b55f6cd74b097767cf19e70491c2e4c98b16afb93ad8bbb3e78cf38248e17264c169ce8f5fa91c57da9d2a5dd9f747873b32e8c1a244501010ac7ab146d193),(9,1051190,19,0x408f1ebd7546c579e9c7e78eb12254fcac96286c395c50d84f64b14361cae286c279811302a448cae286c23054cb4f306c357154c1b0955a7468c7071c196044c1a6448b485c2970c1c187dab3962ca184c9ab56a7dbc5e3cac2e0e191f18a1b1066e59f8f3e7ad475c1970f5c30f0e1566f5e8fdeb90d8430e7e3db953f21d0af3278cc31d7065c3c73a1431f9f3ce0e1db393b8afcc9194cead85706143968c1fe6b93b84f0d7071b953adcf967064d18666d9926644b908f1ebd7ad42f5e7070d18664492a362a14bba951b0a814a063838ccdb13268c332445f9d3c54fd0a13ad6551e3617c7cd33367940a22a0618bd6ad28146199b3ec8d363c48b5ab56999b246171ea1419912572fd06649991376d4d2787bb6a1b0b22c4bbe6dab0915e35d9b3ee0c9d7070c2e3c6970a5c307061f419926644ba02021187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(9,1573430,11,0x11e3cf9f3a75ebddbe68d85e9d386959b502060a346c5b3c68d87bd8d1b09ab4f0c3e347361b11218fcebf367869f910245acaa5c6c353458d85d9b3ee0e1a6048c105c78652daa486c24a850a91c536a3710d6a74ab83245c1c5030c6d5243612469010117ad4090c0c1024acd9f546971e5c31508143a7ceb50274fef2686c3de540d84c7796232dca8d184150834acd8a3f7ed4091227dff39caac2e0c9d1ae0e0c304284fb2a38dc235c1c5030c202020d2b146ed655345e1766cd5a566d51a14dca9f1cd8f362458b86910245ab3e656998568d3ae0e3832698126044c10193ad508d3a3b62e78b1234a0c0ca54274caf3bcb8d84baf3e35c1c3ca06183490d8a854922361eea486c2648ce5031d1e306895aa13a66551a361f32a86c2746b62ef8fb8387940c306ad5f9ddd4d0d85418187cd363cd8b922c1ad5ab51f6a974b0978ed8b965c1979f3cbc6a81848c50a166da912309deea648c3ddb51184e99224aed4ee2bf6d4eb586a7574b0d533a7616c18b126a44bf96d4ee13c55c1c3ae0c98bf6d588eae3ca0c0c5e3579f343901010acdab143d187),(9,1049510,19,0x12e5dbb76af50bdbbec9585e9d38619976440b33224aaaa5622b4a86ec1e56181bb0695877b982b08c0835f1c3059992624189522fcbbf3a78c9fbf7a833236f2c4f2b09966448166648bd0adbe4b1584b332e46b56b38b250d84cbf3adcaa008199912fbe4b1585b972c4283a30cc8b22048fd08d95c50d84320096f8c8f2b0997c7cb107461d123c6a256acccb92996284c36e658a130b32e7c96532c2616448d20205822e0cb862e3c3850fa15afdeb55ccb158455a5c2830e1e5ab4a286c42a5ae14b878e0d3e5e532c5615c1850e95956795845445c317061c3cb1eb369f9e3b56b56df1546c219f8f3dbab88b15adcef92d84b3f3c74c3b327eb59af962aa184a9d7665d183d7efe4b62c963c6c3534b21879caa5b0985c3170a1c1879db333cc903308c7c39d0a7c70eba3079d992cecf9a401199720cc933226d18b),(9,1114790,27,0x43812244ea533091d87a9984b09e2559d127478d4cc62baecfb93a66edb54c7613aecfba3c68b2c1ab0e0e4818c0c093a25ab552470d86fdf5247613ed8b96246296d524361254db126c5cb52bea486c249f163e78344bf7ea5ce1b0d3caa44ec245b122c5cedc997d46918469d7c71d183cecc86767cd0e9d3a924362255ea9171b097767cd536c49b172c7835ab1769ffe5b5612ee489d5835706767ccac387aed4ee2bf6d4eaf86da9d6b0d533a7616c189166a44bf96d4ee13c5560d3ab0e3b32ecf9a1ca0c0c401042b1eac50b812244c997a756e1a5617a7479faaa9588abc3a7869c9955857115e5b60ac37b06958578f3fd72c1584f1d1b5b26162b096e9b60ac2f8f9e39571571157275d9f3239d1a302ab4aca658ac22a56532c5611594d88d0e2c9030c0912b4c9929e34a1b0bc7943611e68d89e9d7e3cfa8302a5e479036170607bb3ee851a1a70f5696b87ae147874ab52d70f3c3ad4c9f59e50d847be3e7170e3ca0c0abf7f258f1b0d4d2c461e72a96c26150a1c3cecc7c71f0e3ceccbb3e68b06976acda7e2cada8fc23968d3aeccbb3e694181ea050c401043324cc8b32e8c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(9,1051430,17,0x43814e9d7af5af261c1a7245621532a90f8474e48ac42920c4c3833f1efce9e2a7e74e9d33692386679b4b0ccda47e15835c9d38e4c197e7c78c3d32c91587a9922b09e15336b258665921f0af1e7e66f1587c71c9832f8f9e1c983169d3920c0d5aa9b1164c1873a14e8f3a3068d929d3a75248ac4d8b12a0e8c3a246851e194af5f3248e16e54fdbce66d2c26f6be64b09f3d54c91d876aa64b09ebf7cc92385b953ee8dba30e8f0a344afdd7c70f6b3623adcab73e587271e9c317094e2538d3a7eada26e1bbc6ad9b85f1a38679d5b470b93275b951a79b9f2d4ad5a5c28f16ad334b1d84b5df39a9bc2778d6a5f0b12ae4e997c71f163d7d4d1d85f1e3f5b5ca65b0b72adcf965c7851a1c6d8184e3c6270c5d81240108078f1e050b54ad5cc1e561aec4a9960ac5ddcc1584cbe387cf16157ebdfe7260fc2e4c9d7c70b1ead3bbc962b08a2d33b60d1b08d7e75f1c7c58f5caec4abe2c79c1c7274c9f355971e4c58718483025aaec4ad7b3ae4d2d85f1e3a7d8952c69818626500420ccdb3243c3332e8c393),(9,1573670,7,0x4b973e7ce9d7b790c2b0c8f9a5617a74e272e592041818d2b13c6943e1dcd287c25a434c2b0a4081a3486943610cb023c30f8b1c7e5c63f3a7869f9f3a74f8194850d8729162b0967449d99746080d48106272e18fba3c6afde897a7ac1a7065f99bc57a7bd1a71c9832742164e18bd6ad02f247142615830e3f3a12f3891c56171b48ac3c3891584cb72ab06a00831f9d38c0c10245e658a1f0b72e5af5680fb891585c6d22b0bd32758182048e2e18982272e98b063f1294c914261248084cd942617c7cb045c317063d42b564e5c364b62893f2996370eb94cb616e54eac383462008dcf974c18b107449d187478d0e146eb5fbd3b2ad62b0ba2428d1b2d1ab4a48ac42a5ba14e8d9a2480804b72e83a316f8c962b099746083a2428d4a6cac55bcd9586b71b2b0dd5b65611873aadb2b098feb6cac274c8aa0e8c4eb563ccc3936b19878c96330995a746a00831f1c746083a24e851a3658f569d3b7b562b08a185a5db8d5922b120204825ddcac455f1c2c66b3a24f8b1a14fcd9e9d5a5ef6ac56114fcd9618fcf1d5e34fdfbb12fd93362617c68d847c58e2e187a25697fdb30984dae147ad996130d8b66604c261f1a5c29f1c3c80816095afc0b56c56ccdad8591a244170a376cd882165c7861d5e3579f1c9cba70c3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(9,1116710,23,0x43811275ab562ef96d4de13ab06997e7cdac387ae5eb6a98ec25afb6a3b09f3b76df9c5b56133ff96d584dbe2c75f1f3cb06ac386872814a0c0c113a448a5324509849567449d1e3460548917f598e1309db733650984dba3479b953029b9f2c3a74eb73de2b14cf365612cb0e0d374922b1126e58f9e9d4dd12746dd183c6855ead7aedf6cc9613adca9a247e45dbadca9fb66798c3e5b54d84d3f3e74c2e147961c5836eeb6ccee16e54eac38b06b73e5870c40202271e9c307812245a9966662c9a5611b89588a997874e1eb51d70f5c18f0ead7bbc8a1b09fbf67bd72630fddeb96138dca9dcb17d9c331e8d3ae0e193eb878e0ce8f5fbfae4795872996130a60c38eb72a3db9f7478b1a14623c69592c795872b8f2b09e1591f8afd9cb164fc264f2d3a34d373e5ad565c7aa99a5b0ae3c58d2e14387a40c302449932d5e9dde538d8479f356ad2814627e539e3611ef8f9a3c34e5ab4b851ecaa686c3b6550d84f2a146875a6c7afdfca73c6c39558950a1c75b951edcfb63c68b06b5678cb16709934a0c0c401043324cc8b3368c393),(9,1638950,15,0x10e0488f2254e8d772b4f330f9de4be1cb1c400008b92000170338c8951a67ccb11d7871b122cfcf9e356af5ff2daa6c2b069d2cb0e1a5c7979f1c60ba40c30244993abed3ae3612f7e6577a54e1d6c5cb1e5e7c6da5c7afdf993b8d1185c18387578d2ebcfae3c68706b51aa91a1b0dd5483613d548d0d86a91a1b0b63c48b06b96d58960d3ab0e2f3eb8f2e0c38d28303100410acdab142e044972a746bb6ac79986eef92cae12a34cffe64b613af8e3a2459f9f3c6ad56b96d532d8560d3ab0e1634b8f2f3e38da830a050c112244e9932db669426136f0eaf3e34e1e9ce8f1aad7eb9961309b2cb8f2f3e38c0a957ab6f32c5612c7eddd5b6561376eb245622575b31584b197e7578d7e6cf9ead92d8afef32c5613ee8dba3048b56ba658ac259d12746dd183c68556952e44cb627448c1b345971e5e7d70a1c31008089cba70c8c587),(9,536871606,16,0x48910ecd8b15b2716430b42859997767dd1e38c891a372d92b1658b25616448d2e1c3f167115b16b16502b0bc287ad2e3c38e3324ecd1b3362c56c9c696c2f8f16665d8956050e30246999b6264893a74d81222acda326ac78b182a9d5972eddbb4fcf1f336ea3838dcb1f7064d0f14ccd97ada658ab84b5b6e7d99b6e58be2ae2b6dcfb834ccdb72c5cc95605118b26c09302261008),(9,536873526,24,0x1029d5ad52b5b9450d8853e1c7cf38347035b6e7ee5fbd54cd2d8570a5c1870f19223f991e6611e31f0e7429b063cdcfb83868b5aa9962c9584b383829c1a32ccd97ada658ab84b56b7962a8d84d373eccde2caa361666cc866e58b95605118726c09302242a50a152e439d54caa5847360c1db177468f16664c9112b3a64e9de2868d85b164e1c30f1a7ad5e8ed8bcc762bcbcf8f0ed8316254a3b62f491930ed8316f2a512c2d8b123d46851bd53eaa984fb32ec8b33364c915a7ce152384956e72a9ac259997461d99227cd588d91a1e73529848be2ce891e7064d0e29428d0b4f0f14666c992b769992274b96d247092664cd917065c1a38a06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(9,537395766,24,0x1021cb973ab52ea66d2c249d1a3d3378ad99b3b0ff6ccde13ce0e19b6a98ec2e8f1a5e34b2f3e39386369cb8f0f3a74ea490d88954f2a506c251c1c34acd9e9d41b126c50f160c3e3c79f53e71786d5491c3616c5891ba5b5490d849362c78f978f65471b86ca8d1b0b62c78bd86e2383435a8f6bfa974b0b62c48bae0cbcf9e566c7c78f3ea7ce2f0bb36f8f1f2f51b88686b97afdb54c7616c18b962953cb6a530947c597063cbc6af3eacd8f7065c1c343918716a062814221c78f5a7cf346c5e1a60d85e1c1835f9b3e7ab485c3170a3c3ad5a566c5363d7276541836115954d17867f39546e11aecf9b54287383231c1c6c78d160c5e45ab4cc595b51984738386959b951ab657183613c1af55c95c457ff32330973cbcfb832acd967070d2f1c3462b143c5cb973e79a562a0d30ac35b2a0d2b09639d5069584f0c1a7e7f2d9a5611b5b9c9b2b096eb96cac278fd4cb198ac298316c55c58cca95853866e58b957070c8e7468d8aab5b4cb1570962a9cb8f462c3b024c08b02880410),(9,537461286,12,0x40872e24b8d2b2b714e6c7891a2d5ad55334b61b6a994c3bdb54d84a92345971e5e7d61c1c6d397289c3448d3a54bffcc94c3ff9be584a9b5e7cd3624793972c5161c58393861a3c3c79f1e7daa9f68bc2ecd9a5c78f975870706b51ad1b15b534361b6a686c2d8f362ed8a122c1adab10e34acd8f8d5141b15ef24506c278a948f39b1e2f6b2a9a1b0dc6c79b14246959b1e5832c1cb0e0d461c5a830a0508871e3c88d2b2b714e6c7891a2d5ad55334b61b6a997c3a5b54d84a92345971e5e7d61c1cacd982eac5488d1e74affcc97c3ff9a6584aab36bcf9a6c48f172c6161c583958a1a3c5cb9f5971eb93e67d61f0b72e7cc2e3c5961c1c2ab4ab4ac56ccb1586d9962b0ba3ce8dba3048d0ab66c438b272e3e55860ac57bca182b09e32625ce7478dd6ca658ac371d1e74609164e5c79a14b072c383518b0e90a240c80404),(9,1073742518,8,0x50a10e8535d4491c2d8b352a5ec58afb66ba584bbb3ee4e9cbee4ebb3ed8b96333ac5d58367ac1aecf957874e0ca91c561c44e230ac1871a9d2a39d9934ac7ab146ca0b664c911872e83324cc89b274e9d3b7536c144b0947072e393ae0e362858cceb77578d98bc6b83855f9d3e3ea4715c6a51c1c6a74a8e7064d172446752eaa48ec24a87352276170648ba246872b1e6d19316a06281461010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(9,1073744438,23,0x10e050a1435512470b52ad8b142446752aa648ec24a63b116502872818604489162c53a6e3291585b5d22b0bd3e774c522b095eb498ac259814364a96932c5616050b302444c9ca74eb6532c5612cc0a1b234dd1b6045916246a953acc0a11354fa9922b0ba346d8146044953a7d4cd9584db234c0a12a7336b158666d6470dcca6716c271c9d3268db028c09116e55b9f2c3850ca6c09302261008209c3271e1e859b5962d3384d19ab52dcc8f200002c626c624002718a0c39e8d7e3de0c3ee0d1cb6dcfe4ee29131d58e370cd1948c482e4a224e30d94cead857061e3854f8f954eb58570a0c3968f1835b9f7070d16a96a66341856119332c4d2b0ff9625611e372c682b08c1c29b9f2ce0e383464ed9b75a665898361192266589a3611ab878af32c46c2307067070d373e76b5a286c4caa50d8663d1a7570c1c283373ee0e383465b962ac0a18666d00820cc933228c393),(9,1074266678,24,0x1021cb973ab57ad33691d85d1a24bc695293378aeb838e4e99aa658ec2e891a5e34b2f3e39386369cb8f0f3a3c7a552470d849506c51b122c5c3478f76a74e2f0d471a5e11a77ba8e2f09fbbff351d84ebb3e6dc192e19c1c343a752486c44aa4ca94346c3e54a0d84eaf3e34a3838e0c9ab54184911b0b8922361e52446c274e547070cdbdd2446c27ee393ae0e192a45b176c5094cbb42a50e6a446c244ab62e4aa7541b0d06c49a912ad8b943abcf8d7071c19345835bbb428796d49612451c913abc6b8386579fbb53b8a85b53a8e123e5b53b84a155e34eaf3ee0e38326872b363d18716a062814221c78f3e7c89593458d85d9b343261a3627a74e5d4143611993e68d87bc971b0bd2a75c1934acd8a1a7e454aaf0e9cb58b0a8d879c581b09dd31546c2f0e9c3796350d84d5ac57546c2ecfb93ae0e1b7068c951952adb0000b189b1814c49c6f469f3ae0c9cb78bea8d8663d1af4e1d3f8b2a8d8663d1a75c1c325559b5c3151a143a548b557ce72630bc38e4c9dd32c58c3a658ab85e1d39a658ab85c9d7070c95363074fc9f286c33f260a1b0bd38f4c8d3adca9fab6e6657b06e11a00016313638298938de8d387e6658ae6e17a7c6b83864edb6e7f2c59570cc7a34eb83864aae183959b15227b4616361766cfd5caa68bc3e7395584d9dd32c6ac25470c9975060d8462a1c29c1c7064d160c5e45ab395ad198568d3ae0e38326959b18ac50f172e5cf9f30d2b13d3a73aa1b2b0f58d0561323069f9fd3669587ae5b2b09d1b5716d52b095eb96cac274fd57277ac552b0b93a54c8e7468d8aab5b2c56570962a9cb8f462c3b024c08b02880410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(9,1074332198,15,0x10e440911eedd94b07383470cc6babcfac383aeb73f2aeb73ee0c9a5838e162be5aeaf87ff31b70b52255f9f7870eddbb1a5698b2ae1d32696c200008b92000170338c911345960e325569d5e7d61c1a5d2063090a04191a25a5062eaf3eb0e5b5623ab06a8306860eb512d57486c4bc71fd92c45db16245140c311264caf54eb8d84baf3e34e14baa686c2a0c0ccaa686c312ea9a1b0a83031b14245a24ce2a688c2e0c1c5e3579f28b860e341900410acdab142e240892eedd94b075d767cd1c331aeaf3eb0e0ebb7652f1cecd193ed0e162be5aea987ff31b70b52255f9f7870eddbb1a56f8b2ae1df2696c2000098b2000163138c911345960e325569d5e7d61c1a6d40a5060a08192a4564852eaf3eb0e5b3623ab06a4285860ead22b5b48ac4bc71fe92c46dd1a246120c292264c996284c2d0a2f3e34e18ba658ac290a0cca658ac322e9962b0a42831d18246a44cd26584c2d0a1c5e3579f30b860e2c29008089cba70c8c587),(9,5302,23,0x4381428505d4491c2d4ab62c50911a366dd3d5244bc35305112f0947071d1e3449f8f3e76ef3aae8e13b3513710d7e74fab1e6ecd0eb3491c2e8d126a50db53a548d2bd4bcba5869d4c29512c2508bf3a7fa4b11b3ce0e50b751c1c6e54fb93645b146c78b127068ca81260448a74d81222acd89a6c09302261008202e5cba166dd97e74f98b5962d2186b658b43610c532c5a5f0bf3e7b26b1658b48616c50f373e58d5bb4fcf1f7068c5bc5ac5962d3387fcb16b09d3ce0c1a6e59b9f2a6500820cc933223c4b3368c593),(9,7222,24,0x40874e9d3e9b491c2e8d39326c911a546de6da48e136466d3726dc913b4a588699a36ecd4c14491c250eb72a7dd1b22e0c9a253a83628d891e98ec541b146c48f0e6e7cb270c9c7970f1e3d7ad7af38386895c3623d5a857b3de348d84cb33654a33224971e1c7e850bf6acf9de4d613ae0e383268fb336d8f142341b1466449160c3e83324cc897461c9a812229d6ad5a7d57e75b953f70d887dfa98bcc0d87ccb11b09a9ef46992af0e1da8f8e372af8d1f666d70f1c78317aba658ab84adab7563ffe658e11ed83383874cb73e7999b6e54bd5d32c55c256ad9ca8749c225b9f666ceb72a5dc1c7064d16605118726c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(9,529462,24,0x1021cb9726f52eae99bc25ba6f1123cbc756bf7978e7070e967478d2f3e36856e92c47af3839d4c91d847506c50f1624e48b83465386369cb8f0f1e3cf9e68d8af3d38fcf1da46c46469f5ce2c6c2dae70d86f383868dbe716361b289c58d8489da5d2470d8493b346cfcfa57346c236cbf3afcd9f3d367d2716361726df9e3e76937152b9a3617a7ce8d323a83624d8a160c5ecd9af52db834735471142f5e3dd6a23615e3833f3c5978d7e5cfc7a15ee4911b0af1c7efdd6a23615e3978d7a70fb63c589066a5da942a748ddbb7a3f77523610cfcb9e5e38a9fa17bceeda709fa1d5b4a58493f3e78a392275c1cbd1a3d06c49b142e5aea71065e38f3838bcf8d7068cab363d18716a0488871e3d69f67bc6e1b0997e75f9b3e7ab54aaf0e9c9ebaa68d87cc571b0bc38746e2f2e3617071c1a3256a62c2a3617e77bc551b0bd3a64abe38fcdbe347cf0eb526ce4db06e1d326cdc271f9f3a36f3838ecf995624db63d72fc99eeae71b872c4e370951c355893767bca86b089766db953e75c1c6c79c193458317b356a5aabe658af84bbf3e78b383876d56ad3bcb8d8433f3e5f2c59570f9a658e13a58f383855c1a32acdab123c5cb973e7d5c68549c2579b682709d1c7e7d0d9a4e1e686c9c274750d9a4e1e686c9c274fd6747b2a0d270f39504e13ae0e3a3c58d0d7264d89ad574cb1570952c9cb8f462c3b024c08b02880410),(9,70822,17,0x10e9d3b76ed5e8179f48e2f0af1e3823810e449c7274c2e9225e1baba488185c5d2470eaba48e12811f0e5220e3930a4689b93523710d7224c4d81ee8e258422910e4c09f52c434e352855f8f7e74f1f336ecdd5d244dc23558f13aae92384ed9b371f7124709c7478c3528ac7896a74a9fbfaae92385a953bdae92386e7bdb896138d4a15d57491c2d4a9d3f7785d24709cd57491c276fc8657488c2215891ed4e95b8ba892385a9528fc7be38fce9f7460f193512748b72578d3f7ee4ce2226138dca9f7274c9840215891f31d8a648e130cc89c261beba270985a953a64d2f3e3c7046c19b146c78b122f3513710daeba38b5757470eaba26e11baa388a162f5e9c9a911c491230f5ca48e13018e4e44ec439b062880208bd244dc23493b34fcf167e5cf9d9b66fddbfd3689b85d1a3c70bdec226e1f6f44dc273abd13709ebcdc439d9a3e606d3af7fa6d2470ba3478b567e7ac6ec248e130f4e3f3c59d9a7a34f926a51a973a566df90e4c526e2105c6b93aecf99563d589362e5cbb76eb59bb5b2a18270a81050abe3861f9d3dbe4d23877cb1157c78b1a3f7eadaadde4d2985f1c3ddef93584b1a7260a1f727589532cc9332e3c4a316ccd93)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(9,594982,14,0x10e3c7817ef5f9eb9c68d8469d7664d2b126ea549ae1c68d846bd3a70aaea1c3619b21c68d846b53a54a5aeda386c269418526559b127ea48ba8361293e95cd1b0a91234adaa922858d84a3e38a0498a8f8e6c9622849f1a7e6cf9eb56af64e367619f4b671b8469d7064e4dbe938dc235f9d7664f9b5024c5fbf3f2a4e3708d3aeccab126fbc9a3b0bb367cd3624d8a363c58456bd7ad485624db8c2476161748ec2f4a9d7dc48ec2f4e99e9848ec2ecc9b3070fdf90e8c2b126fb48e2f0f6d24761ee848ec2604f691c5e1edf48ec3dda91d84ea91a24cbb367cd12a93d73715d52644d87a65e183a3574b1127c68e4fbf21b617370f54ae6e13291b8893a3460ddf566c4d8f1e617c3e62c2f85a91746cd187a65e9c3a34ad8b352edf4306e11a544bf3b53bc58570cda5834bc235c892255f9d3261f1c7c69f9b3e792144021316085c3498122fddad1fa5d21309724f0a3e2ce0d1c5c18f57c6d5cec3fe36af84f636cebe10d8db32f853062c5efdeb66384c2983166a50bf98da261f31c4517063cf4e157244e9808663c6897f5b573b0b52a75b1e2858bdfbf6ceb8d86d656ced6134d89362858b9d5c78320082178d562559b5e7c78b972e056ad5923b15e99c48ec2da471385c993a72648e270bb327dd183448b949f31c68f85b3891f0b9327666ce270e331c6e17245c987274c971b31c38986b4c91c3e124f8d147e5cf9e98ec53378ac3e38e4c197c69f1f3c593060912b5648ec4da891d8786d23b09cb9c3891d84e3f3a7cd122f33670f85b3b14cdb47616c48d17de6387c2dcb9f2c5223cda8761bedaea1d86cb52254bbc3a72ef8da87613af8e1aacda470f8493e34fcb9fb0f8e3e34f8f96287afdfb159b4b1127850e1dbf53c91b530947c70e9a3d5ab48da476191448ec3c4891d84e1a2452c3e38f8d1e3e9cba62c1a7d5ac91d889372c9c33f3c5f157162faa761c55387c3be322b8431ec52c44b7c711628dcb957245d9a3ee4ea91a65418401041b1302256af5adb6962c52c5d3691185c896a74899e92c460ddf976f1b7135226449d746cd122a7afc9976cc71185c983666fdb5cc7613624edd93e5b311865b93660cdb33a4e1b6e4d997c694181275f1c3c58a08ad26edfb6b989c26ccda4e2b66244c35f1b71352254a393664e894020f49b66389c375f1c3d6cd88e894020b045e353975e7d3861e8c587),(9,1049782,27,0x4381229b024c08982142858b362fea8e26a54b9c7478ebb3e6a6dfea948dc2786b93aecfbb34649119b45137152aa26e1bb65289b84e17be944dc27caf34a26e13a469371393a646a8186101010ac7ab122e8489162ce56a04e15a34ebb3e6aae2ae22ae4ebb3eecd1918264d5549c4567d6d9e4e11f5b7c96270967e79f8f3e76ecfb6b3c9c23cebb3e6aae2daa4e1df1549c27cadfeb96c9c27a65ec1c4e11cfcf3d387d68f5a30ed6bfce4b1384e967479d9f34344d5c55c455c9d767dc1a7224c98665d00820cc933228c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(9,1051702,18,0x43a7029d8af5ec388e2b2a048c9d32c88f87028121960d18fc79df91c438e167478fd871b551c2e2a89185c551270d8e2a8e11a26ca81230fd7bf336b23853867a347967a7ce9c7478a9a9b36bd332c7e1ba998fc27aeac3838b56a66592c259f9e766978e3e9c30f197ebd7bf4b6aa585d1a3c58a8fbe948dc2ecd2f1e7c6b93ae4499c1b491c2e8d393260d8860408cebd7ef5f9164ce1d84440916cc713844b0224160d582061d38e8c1b343a74fbfb3cda585d1a37e6cf2586dd3db5797c2d4a9132e8c3a3669e1c3a3465bda66d2c26edd0bf32e92385a953a44cba30e8d9aa7b4cda585d1a36c08901c7a74dbb02f99c3b0b030416083832f3b15c80c0818582161c1834753db5491c2c08117e6cf4ed6f98ec239f9e3adca9f9d7efd1a3accd9d8591a206759b1116e54e9b1cd8f373e593864e3cb878f1ebdf6c78b5081666ccee9486c201460113469982938de952c39f9e7071c1a3bdd2c9b85e9d1a654095030418bd676c6e1b0996060f323569818646971e1cc8b103e1999b66447a30eccb93),(9,1573942,27,0x10e04b913e7d8b167271a270b0244663891f0e56b44e1c0f4ab0224833f2e77e2711638f8f1a1c7ec4fb13acbee344e160488a72e19f1e347d60e38b4e8dab3e7dd587070d9d73199c3b09c1cfcf372c7d3862f8ab8a7cfb9631995430ba249c3372c68f2c38386b73e5cab93ae4899193e7cdbb7686d5270957069e1e3832b6f92c4e12cfcbbf3c758121cc089f9f7fa6d8270d8d9a4e15830e1ee5b389c3d72d9384f2d1874736c1a4e1a1b609c231c6cd270deca86c9c25960e1872ae2daa4e12afcb9ee5b609c2f4e3f3c74fd6ac9c317bb7287d6270b72e30fcce72389c23968c3ae0e167478d3024c088d7264c099122dadb270db5984e1b6b709c359e6138570e3c71c9d32b468c135b299b5b0e4b627478d166049811315a76f32c6615e346167e7978e3e9c3272e3c84ba162c509d63889d8473a3c48e1a72648a818a0c09a142c5699b591c259d1e357ec57e9b552c254e753369612ce8d1e7275c8932488c99d4ba99b5b096e9bc449d1a3cbc70d9b3a979b370b83479c1c5e386b93a6540c5024c569d277996330ef338b6138fce995e3540950606167e7978e3e9c3272e3d010101e3c78122449b33ef79936c61d72757c3a40507121a0210138ca9a2cb8f2c3839f9f3a367cfbeb8f0e72746bb3e658126044618213e7ddb0dc472ca4d230d949c6e1f2ca4dc278c594ae6e17a54e1d583074fa4dc565269185c983ab060e3236ccd9d65271b8473f3cecd281834c3f3aecc9f40404062eac4ab1e8c38b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(9,1050022,18,0x4381469d09aac7f54a46e1563c6b93a615897668d99bf7efab1e6cbcd9b4e75f33e7611c5d59b129030c9d39206197d871b8560c1c366d3b36af614cc9612c63ba5a670f78526617070c1a32903175e3862f1aac4ab363cfd3b15dd9f33d2588c1bb1636712130ecf2e9619baae92384342400274a886867195566c4bf1e7d60d583861c33d6d82584c6c9620c5e9d9da9652c37e6f7b246617c7063e1c7d48d563c499b3738d9c4b09c32906067460bba366a9dfb333092385d1a30ecc9f563d58936d8bdfa6acd8f6c5df1f7c687360c58f53ae9238ac60c248e130ac4967e79d9a563cf9bd51c45e9d8bee8f3b3e6b0612470ba3461589563cdb52e569d2ba48e1d69991c2d831672635a710d6a54bb912e4d993a44253a7666cd9fad2ba5871a574b095a6638cc3c5331d84e360cd8f161cecd1d767c65ebd4b8c9b85e9d383b6a574b0b62c79d9a767c699562558f365d8114011818202e5cbb36edd0a3bdaa9384a98645991034fcf1f3b7efcca0e4c202012d3f10cb7419107260d0e3c76aef8aa4e12b71c987a7285a646883930f4e0c7e79e953a7ccd5b30285ff77c55c27cc04c55c440cad185569d1a2599766447a316ccd93),(9,1115302,25,0x43a74e9c09122ddf7478d4dbd79c1c35acc899875992470b83471b952cfcf2f1c3efa4d2f0af1e34fa40ce4e981922fced9e48cc3aae92384342004274a88686719539dec91985f1c34d8b1eb0b0e777cc961357ccf9d85b1e2c392063eac7b93aa468c72604849b375a57470bf3e3da953b6ed6d4b29617e75b163c7eef7c52ce13fc6b4a385a953b378a593f0f7c52ce13e3f8d71352a7560e386941819136a521b0b62c1ae6d4b29616c58f6b4e26a54eac1cb0e2830306a008a4488245c8c89b2205eea960dc27961c08306b93a626cd9f7a9d3f3aa52c248bb922b831e587072830746526e2b94bc69186fa4d2308e3cf4e393076f52f62bf4bcc9b85e5d1370e02a45b126c18bd3ffca5ec25dc913a5961c3cb072830306a00821d9a563dd9f5624d8b972e048ab76ddd7070d0db5de58b584d3f3cdcb1f6648be2ae2b732e4cc66544c2b83372c38f0d7070d373e5cab93ae4898bf75a79384f5b31e4e11d69e61386d70f270db41e4e13072eb4f2709eb96d131384c2c38b8f0e3e9036369e4e1ad6ccb1384b3f3cf4e3f2e7d206c6dc455c917260ead1a3024c996a22e0c7b8731716b8d613af8f1a38a0c0e523540c401040f13565d7916bfcb13f0ff9634e11a8021e10e4c3b34cc9161ee449dc55c5265ccc6d54fc231e9c7669c9840107887a35c893a55997767d991368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(9,1051942,30,0x10e9d3a75ec58afef4aa584a9c7274cf496230fc79fb162bf4daa9612ae4ebe3e70cb6c248e17264c360c59d1a36c0812233a7c6a4f258aff9b3c9613ae8dba306892020b0e04a74eeddd696cdc2f8d1c7224cffab68e17264eb72a44db6245868ca54e9538975d6d7470b52a76eb12ae4e99188023e38c0c1b344485beb66d2c26e9dbbfaae92385a953ae8c1922e8d9aa7d6cda585d1a36c0890254e953b0f8e3031758957c71c9d6060c91206df1a6c48b0ea74f6d52470b02045b957e7493f36dcb1f4e3d3862e1e3c7af3285f9941e18387599b22808362412bd0c6e54fc242fb33646650a1e5cc1f84c31324501008f4e1d2ad890d2d32657b953c6c255f1a08f8b1c995fdb951b0957c68e57b38dca8d84cd2eee546c2699924041899225424ca142eef730ae12a4685d4b06e17224899308083e34d89047c70b0d7e75f9b3f70d8a06574836120d8916481062e1c3c3508d3ee9cf1b08f9f7ede4d20361f36c86c2e0e1835ae2b8d85e957a70c9d1ab862e1e3835bb51a3c45c3078e306633e1c69b062d1acf7b6236132fceb72afc7dab3ded88d84cbf3af8e185c31f1a5c3c7066e58fa008ccd9066499912e8c393),(9,1574182,9,0x43973e7cdbb02eeefaa4e16e5ca905811f1e3832b2c7123e12d02b586d2389c323691384636aa44e12a72670e1c4e1396c8613878b642709c186981160609104c113160cfcbbf3c7471fbf76fcfbad9c6938560c3975f1c34dcb270c38f152f56ec0b11349c2b06043975c44d270bee224e16d1247c2da248d8433e2cf8d1e5838630248021c6060811b343755227092df1549c240c6eae22dbbea938775491f0eea9a4e1dee549c2337bd52708e0c7b77d5270eedaa4e17c69f0e3c588959d79c69386eac38307270cdcb3f3cdca973f3ef58d9c4e1396396d827098b112bbd2a9cba62c1900420f0c1c3d11b38913084be9cb86b113275b270b6aa04e1e726c9c244aba249cba62c1900420e8c3e3878d0e9d79c48f86e7379c4e130982262c1873f3cf4e3f2e7d68c3a36855893e7dd587070d8d738c5c3b09c7e787372c7c620089c317c55c53efcf898bcdab872c55430ba246961c18802372c9c30e3c35b9f2e5483922e4c393a64dddb76d6d9384d9dbf771ad5270b92254ddfb7128392280804bad3c9c2b870c7260d1e726ce99bf12fd6d92261a0e48b93065010361168c3cbc72d3a36ed6b775f1c34fcd9edc9c458aceb49c431f9e7e6ced6ddf589c25a356792244c2e2448987a489130983975a9138464cb52309c231f1c7460d12404025d996aa613846157c71f1a2c7ab6f5ac4e12cfcf1b9d5b7b562709618fcf393674caf1cbc69f4e5d3861e1e3c79f7e7dfb7b6aeaf8686d962be120d4895b16581120e8c127c70d2d18d8b1e1c754991b66cddbb035b11370a41810e0d8135f44d1b0ec89a3613d7d889b8470d48302372c5581022627ccb97bb60e270a02068c04d57389c2f4a9cb64246c29020c8166d6b9344e134c09182102d6ad224e134c0c1022dcaa6085874eb9475bd83b0e57b476134c092008435bd13b0917a54c0e5a31e9c1afcf1d9f36d40b4c0910309022e3c32d3930fcf1d9b03891f6b0b830412041972d91a330a40831e9c7260ebe3c687291a64fab365c3230eac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(9,1117222,6,0x10e3d7af7e64c98804043971f8865fc6e54fc2cc89b9153c6c29020c1ab871ebf962b2b85992c4fc5313047a7170c1cf46996644dcc99310080872e3f10c993100808f4e2d183570e3c74a96ad7acd7ef1546c254eb323d8d88cb3366894c9922f76fb8361766cd187a74e0d402120c096ad5eb3326200821e8d7831e953b571571157a74cb32270c12ef2696c2c891ab57aae58acae12acc89c30fcebb32cc93b346cb4c993100808f8b1c9902bfb72a3612af8d083932448afedca8d84a897c68c1c402024c98804047c70b0d7e76e1b140cae906c2d893e3420b240831f9b3d5abd9c55c466f5999310041060d3d38f4c9d2acc8b3364a04cb5699923735409316ad59664492812e0c987e6cefd9626448d1c10982165e3570c5c7871f1f66cd98132d4c9f3b4793847f79344e13e38d3c3c7120c09027dfb7b64c1385e1c347874cbd8389c239f9e7a70fad1e1168c1aa04093076fdfdb19d7c23cf5ab5ded88d866ed8de6e11ab863e3838c3f1e7bbcb16b0f7b658e13c68fdacb1697c26b6d715f09eb5ae58b584d3f3c7cedfbfb633ab8479e9f89f8af3d38b8f0e1ef469d6e7ca99b57efeb94ed613adca8f34d8f373e59992664599b2e4e9d3a75efb63c5abde8179c5523b0bd3ab061cbd2c434426083bad954b0bf3a78ad77d5491c37af4913b0d8be4491c28022c1a2060e7a70e957461d997478d4e816646d2470c8ea2661e35911c270d5f4c88e11bbc889985e9c7a34a9da647d2c2e4edf4c89611aecd19502541810313044c39b1e2c7c911369c7a72e8c987),(9,1639462,27,0x4381125c98d7787163f0f17367e17c68f1cb5d3ccc3c6369f84e636aa7e12ae489db9c6ee2d84e3f3cfce9f2d76b5b336b61e2d996c268b2e3c7561c5e7c7198d7acdddeea55c254cad3a7961c2cbcfac1c354184e5c7a812325cc9f326d6712389c249c44e270917a55c993af8f1c4c58f8e9f32738d9a3617c69f163cf4e9c3f7efd8aef4a9caf962dab879c9b470912ae893e3868f1db97d8e1b84e5c7e79e9c3a7d3161ca4c8d506139750304a71e18448932e4c8bd73cdb185d1a3cbcfad3ab0e1832b070f1a3244c998244c331c48986b9891308f989c458e0e9d31c48984756c12261adb244c2bcfad3a7178e1e35c99313e7ddb66389c2fcf1d58726271163e3adadb270ddb6b549c2553975e38fda4e23a3eecfc6dac9c23d60e398ab8a7b73e9c7972ae48b93ae4c199f3ab74f243e1746896f3123e1aae4899de6547c254b3f2e7961c5a74fac1cb478d182644c9f3a6486d8349c2e8d393261e9d38793164e5cf8d4e3d30e129060640202078f1e04f9f771a55370d289a461bb65289b84e1822575a57370e349a461c6938dc3e6349b84f3d3861a912a7693716b4ae6e17a54e99583070d9b6675f49c6e11cfcf3b3462ca830306bf3aecc9f112120c4020217562432b1e8c38b),(9,536872118,23,0x10e050a1417512470b62cd4a9424469d3b76ee6a8e26a54a1f7479c1c357aa614a89612879c1cb8d8a3838d8f167068c9223368f34a26e12349b88c8d563cda818a049811229d360488ab36269b024c0898402080b972e859b76eb3028fcf372c7cd18b5962d3384d5bb4fcf1f7068c5bcb1699c2e0c1a6e59b9f2a6500820cc933223c4b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(9,536874038,28,0x40a142843b14f5512470d7acfb89118697d21b0ac1c3138f0dd5291185e0c3d4a5886b9127ca9bd52c4d4a9733aa8923869d7acfa488d86f7d24708e4e3c33b327dd1e36575512470b52a5cd58a75fed66470b60c7cd9aa75f5992470b60cecd1f3665b1e6855b172c1d9932444a51a56f96d24709b2446859666c952b541e143c59997666d992228c3937069409706540c3022448874e9b02446756a763a79b4b0bf3e65d1a36c0892a7fe933784db73ef8d362459e143d62d98e270be3c6ad98e270d6b66489c2f8d302249e143c66d98e270be3c5960d1c9c3271e5c3c7b49c556bb42c531b71156244cad1a3ecdacb1699c268cb336cc933225d1872624653b56eb469048d88000346274624002718d12fc7867c39b952ef8b1f7830f55ada2b88b15665cdb8348c3936049c1960458143080410),(9,537396278,24,0x40872e5ce93ff4d9b846ffd3cde17070cba34fcf9e935bfea66f0b8347af7fd4cde13ce0e383458caf1abcf8e4e18da72e3c3cd8f1cd1b14e6c78b5949a361b2938dc2d8f16b0dc4707062f49b88c8db332dce446c569c4911b0b62848b06a8f8b3c2878fb83472bd4d6c5d1c2735471142ebcf8eaf4ae89b84baf3ebc70d996e75ed1c446c2d0a160d1ae5511b0867c59f977850f1f7068e5bb97da97291ea3528f8b175c18f38386979f1d6ef50f2944dc251d123ce0e1a5e7d78e1a548ccbd1ffa5e5f0d06c49b142c5d7063cbcf8e7071c1abd4bd8a852f246e125e52f1b84a165e7cf3838e0d2f1c34cab363d18716a062812221c78f5a7cfb2c9a58d84cbcc1a3610000d189d1812a09c78aa68d84a9c798306c2f0e0c52644e46963619975060d846383825c193435f9b3e7ab48b732f60d1b08d7c70fccc97346c235f1f7070d4c5235c1c7068cab362570c3c3ad48bd3e4e991a3611a7dc19392726d8370e57b06e13eb0e0dbcecfb8386470c5624db63d727bed18361766cfd993a46507121a0210138f2c55370951aecf9bbf950fb584fab36247383231c1c6c78d160c5e459b58dcc998570e3ce0e38346559b18ac48f172e5cf9f33970e270be3c739b682708c1c7e7d6e726c9c25bae5b2709e1d5bae5b2709ee726c9c258fd6747b9c8d270f39504e118e0e3a3c58d0d7264d89ab5b4cb1570962a9cb8f462c3b024c08b02880410),(9,536874278,23,0x10e044a6c09302250850a142a56a96fa4b11b6e7ce1eace8f1a2b39b1ed6644ec2d8f0e6e54b18244675248ec572f5f3247613e62c9923b09c35b4c91d84f1298ec4d8f161c9061440402271e9c307a112254ad8dca8d84f565c78715b4d8f54c9ac4e0c1c6c78d372a58606b36b2c5a6709a32c0c14666d00420cc933228c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(9,537396518,12,0x408952a56bd5af62e2a3616044d303048fc39f5b17151b0b022c0c123eb068b5c3c7270e5e3cf876b6b921b0927e6df1a786059f2f70d887cfdee546c27d18b4e3d3970eb871e2a721c7b56af4f9f95268d8469f7064e5ea8dca9f9e046545333382b0938db953eb069ca99634ab84ab8386473022ac49b313f27da1b0bb367ee54bf3f1a553708d56258117064db73e54c71938d617060e0e34d8f36245ef5d6983615e34fdfbd74ed0d85912345eeb4c1b0af1a7ce2b12acddacae306c2f0e18566f2bb11a6c49b173cb870f173e5cf9752aeefa24e172648be3c73757173baa4e162648951234d9f4e5d18b4e3d30e0e5835aad23460d86f6523ed61ca4686c29c3973eb878e0c6ac5a8d1ab79ae2a612e1c7798c8a610d1a356ffcc5ec2dcf970e3a478c1b0ae1c18a9b331a356973e5f99364e1f38cb1c26448d36f8f97462d70f0e3ae90c1b0ae1c18d1eb562d47f32c4cc3e658cd84723161db176854d996c18f64d62b36b4613861ce99a389c23b291a270860eb478d562c4f1962d61326e34ff32b8cc23d18b7c7db170ef87360c79a15345ad56e3291ac218d3c3cd0b1c60498116060a10a142854acf0f1ca97a75e8fbccb2b843b72e7c79a8f1ef43b66611c3ddb4cd84cab12b06ab362cd373e3cbef32cae16e5c38ef3a612c2e8d1e2b3a1c7b58491c36ae89f87bd6d4709f35a5a89f85b9f2b6d291f87bb694b09f7068cab365c5c996e4d99462c3da4e2726558b12b068f5839e1e385891130903242880804),(9,537461798,8,0x10e2468f12347bd9358959b6c48d2f3e5d71e2ca0c2c385160d1e3940919126cc997e75d41b0de697206c2e0c1a2ad8b17566d79f5c78e0e1f1cd1b12ea1a361c69346c2d4895a4dc4647362c5e652690361bce0d3c3c6159ba46c466bb42abcfb62ed8f1638bc70f1a527dc9f1e45d41b0de6942c6c2ecd9a2ad8b173e5171e5870759b69646c26559b5c387d9b13dd9f34b0e2b1e6e91b147b8d8f36285ef2f3f75388f0f2cb0e1958386a83032644993ed3ee3476134f8f1f566d4995060e141cac7a91aa06090c2e24b892e4c6bd75a79984f5e7669f9e3fc5ad9f877cad5b0f1bda961247ed6963f0e36b27e1d6d44fc245a1524ecf9a7878e16ad7ad99a5b0f16cca61e37b66c25491a2cb8f2f3eb0e0e331af7fe657616c48f165e7d61c583869b5061397283d409192e24b99327d67dc48ec249f1e4c58f9c1d327ce6d4346c3bb668d84ab691a36124f8d362c78f9cb96326d4370ba24f8f9a3ce3671b86c6d4370d8daa6e1b1b44dc244ab696224f8d1e7dc38dc2f8f1f3898b0e526469b506139728a06094e3c323161d004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(9,37046,23,0x4381428505d4491c2d4ab62c50911a36e9d9d6a44bc27491aa49238b3612470e73248e16c18e363cd8a16254a85d44dc43754711d2859d12346ecd0cd8491c2dae923873712470bf3c7d23710d399b692385b9f2ce8d126a50db53a548d2bd536a544b0943ce0e5aa0d8a39226db1e2c49c1a32a0528126044890ac509a6c09302261008202e5cb8166dd66051d1eb6dcf963462d658b2861a9c658a184e1dcb1654c3c658b384e658da4e1d72c54c2f4e0d3a532c5a670e58b28616c50f656e2cb1690c3ae58b584a7f9628616c50f3d3834eb73e58d556051c9d7068c5bcb1699c38b2aa1871b59270e58b26e11ad0e143d8db89e8d3ae0c1a6e7db962a65992664482810284b3368c593),(9,38966,18,0x1021d3a75ebd8a16297dc4b0fb4a43e1ba9486c219f0e3c91b886b91270a393a65b612470beda48e1e9b491c278e246e21bcb692384ea814a04b93260f95af42bbea248e17dc491c271a9d2a51d993ee8f3a306a84e992287c2e8d0a98ec532470f8551a1439b1e6c18a368e2ba89b886f2da48e13aa0528127eeb66e21bcb692384ea814a04eeda48e13e55d1a7264c163646858a1aa892385a9528648d1b79b692384d91bd536a544b0943ce0e19502540a314286aa248e16a54a11ad47051247091bcdcf957070a3a3c60d50a152dccda48e136d8f383472a383865b952261b142c9c3170f42847af5ecf78d236132a049f2ad8b06666ca230eccb98664498891229c3a762c55c5c54ac255c9d3865d1a361cbd8ab8ab8ad54a270bd1a74ab32ec8b33366591a26284b028c08a010c0c10),(9,561206,18,0x102850b162cdd9775c44d0f0bee226e1d5c44dc25c3ba3c7cda916a050d13aa8923863eb3223e10ed8316d51c45de1e3a68e4b9762ea89221e1714491c3d2892384f6aa248e12e1df712470b62ed8f163f4a489b846b93a71d1a362aeddee9651c2ecd9f39adb4a384ea30f49b8b5a513709d1a2e5b936a05291624cd8b172ff6fa89613ee8dba14d8b1e3466c5ef5f712c27efd797d3690f87ad9b4b08648dc43452316e4487372bda522308b8dbdc90f843dc9620c2a52916a05097c3bd4b10d3e78cd9b2e3692385f7124709f747958b36a0509bfc3ee2584fdf746df1f3c64d342c71a9d6a5ca94232e3247628f52a5d23b0d0a9244ec2e0c912a736a923b0942e78724362a92386c35285492236122e0c9cdaa486c250f0e0d1e7553247611cd8f36285ed50a95df712470f36a48e17a34e9f38c2488d8744911b09ca9244ec238ab93244db63cd8bb62818b599d52258d8433a3d52271785d1e1c45c19746cd230e2d40a5024c0891221d8b2e8d9aab56a636ae4e17a7ce636cc4e12c9c3393752c323459e9c1a74bd8c5c54ac2f4e9cad593862ee8f322ce8d9a2a658140eac58a12c0c2010c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(9,39206,27,0x4381428506d8491c2e8d393260911a55abd3af6306121f0986871a9d2a44f9ebd475cd2470916e54fffb369617e7cf17ad435cd2470b52a45d182ee8f1a2546eeb3223e1d51c45ceb43942e363cd0e362e49c987274c916854b240c50244a74d812229cb86a6c09302251004201e3d0ad5f19151b0d8cb1906c269a1c3ac0c57767cc9529572c55430d9cb1549c224c658aa861cb1615c3a658ab84e183b8ab8b2c55430b93074c95b4c0c363cd0a94af92b8b2c56570ff962ae13c75a142aecfbb3268b20084199266443332e8c393),(9,561446,26,0x40895aa7195c3617c39c183878346ad5a34bff2a8ec26ece58aea61e32c59c2d4e9532e8d8a462df1f7c7071e2e1e1e5548361cae906c2285c3caa906c2a850b1d5abd5f32914c275f1c3f672c64570f99632613a6f8cb1930996870aa316793970e198116060a4487954b0d872aa71b097caea86c27b2ab10ecae586c395d38d84bab12acde57623ca870a172e5dec9c696c2e0c1cab92c89385c9923be588a9fa9be572b87fdf2bb09d2af8e3a30f8f9e126f2b962b0e57623c2918b4c393970e1ae59b36938a1e4b123e1c9d6c9c2dcf9791d6c9c3be521384fa61c9cb860e3558b126e3f1ae58e12f962b0f878d72c7097462c3f19632610c64ec6ab2fff321f09bcae287c22918b3af8fb62e1df0e6c18f342ac08b438c0c142d12a54e31715c366b7fc62e612ef4fba3c6cef18e23255811381991660518182442850a15ab79aa88e16a54bba14f0e1ebbae4c2384eddef27d1c2f8f1f726dc9d32d0e342a592062250c50a11f55d2470b52a5e5ceaa648ec239d1e375acea8e23b2f5512470eae248e138e4e8932d4a977479d1b148c5878f3a644a1f0a3162a644e1f08e6c79a1c0ed8bb42a5920622525cea152a4911b0b83272ff753e8e1edfc4e4e993ed8b962290a06747aa3b154ad54e91d84b9c48513160ce8f0e461c5ba36e85182480804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(9,626726,10,0x1021c9912e49a5621ae4ed6add4cc1585e1c287ba9922b0929331b886b93a5873a346cc19bd7b498a130b42870b56ad73ca1586c5a79b5cac2fcf9b7874c9c79850ac2f0e1878ac4dcfb43854b9448ac44ae98a130dd3143e16c5ca163d5ab5ebd5aca48944e123df091584cba36e8c123ed0a9c2e52658a130de996287c2dcb9f6855a1c2961c289130b42872e4ce142613972f5b3144e17a34f9d6870a19746dd18245b2b8a130e57143e1cae289c395cf1587bcae2b09fe32b8ac270c972995d31584b3a24e8dba3078d56ad5a648e2b0cc91c4e1bddcc91d84ff13247613865d1b7460d122e52b56b162d4cdae5617c7cdbc3a64e4cc285617870c58a2660ac261a1c2a5ca4c914261992287c3b4c91584b942562b56ca65d4c396333385a912bff994d84e9728e893e3e65f1c746dd18347a638a130d899838ac261a1c2994d8ac7d31c4e13972670e1309cb97e67ce1f09f6c5da153ad0e1432e8dba3048d58a2660ac261f1c7c68f161c26f564e5d214357158ab3a249cba42868f262c987060f22cc9b2c238adbd3e7235c89a3610d92388b3a24a873a3c6adbd3f7950e7a7dd1e34f4e35285488d3b1e356ade3cc2f87b617530f78b2c616a44a9ff2960dc237c7985f0bf3e75e1c287af56ed848ec3dbe91d85e1d3850fae962c52c5d2e90985a946a74895efa612c2f8e3f3a7cf121d6af76c242613fa389098745d2130bd3e774712130bd3a54e36284aed2c1a2611be64c0984ef79302613fa64b89872b8a130be1c55e1d7c7ce3624d8a1e2c5eb56ba7286c25d70e3d7ae48a1b0d6bd3bee2585e9d3e5c71cb92c4b871e257af77a5c5613e732b982b0e995c56138d89362e7930e2c90a06bca875eef2c4e89165438fb838e8f1a32acd98562518716121cbb326cd86d1c4f4f9c8d72268d843648e22ce892a1ce8f1ab171d1e34f4e35285488d3b12356ad7786d7530f18b6ce16a44a9cfe96cdc237c79b530bc3875f9f2e7af56e1b48ec3c3891d85e9d3e5ce28962c52c5d2890f85a976a74895eb86d2c2f8fbc3a70f121d6af6efa43e1dd4487c2f4a9d3fc3890f8786d21f0bd3e75a1538d8b92bb4b668f846f99363e13bbe4a0f872b8a1f0be1c55f9d3fc64d8f85f1f38d89362e78b14ad5ae90a1b0945c38f5eb92286c35af48fb89617a74e141c7ee4b12e1c7895ebdc6f71584e1fb973cd9585f9f3bc6571584e3624d8a1e4c38b272e1ae5e5439d9f3b7b8cb13a245950e767ce3a3c68c9b0f66d46b86c595d48d85b122c1950e3c6559b461d51a16a0c281280208),(9,1052854,29,0x10e5cb976938a0636944e1c6d409c2c891ac6dc45589120e4c195a347a810284d0933ec4ab68289c228c3b347ed2710f973efb68144e1a1b289c261d1a3c3ac734144e130ecd1f14b478d1321c897260cb32e804106649991364e9d3814f54716b4a48e1aa9448c2a851ad69c4354897260cb52a5c43020488c8a35ec52d70491c248c3b347f547117a75efb6922461c1b491c261d1a3c5ac738248e130ecd1f24d4b952341c917260ca020ac7885629589368c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(9,1054774,18,0x10e9c0a762bd79d54cb23853861f523887167478fce9c9c30fb15398aa71b470bd3e74e0e7478aba146a6d7af4ccb2b8666d54b0ba3478a96acfcf5332c9617e78b3b347d3861f49b8abd2aa46e1bedaa91b85d1a3c58aaf3e3c6b93ae4499c1b491c2e8d393260d8860408cebd7e43a3151d8843a146cd0e9db3c91585d1a156f699b4b09bdaa98ec2e853a366871e9d76f99c3b09cbe638dc234753db5491c2c08117e6cf4ed6f98ec239f9e3adca9f9d7efd1a3accd9d8591a206759b1116e54e9b1cd8f373e593864e3cb878f1ebdf6c78b508166d777523615c38f2814e0d195024418b35fbc551b09532c0c3234c8b103e1999b66447a30eccb93),(9,1053094,18,0x1021d1a7428d39aac7d26e2563c6b93aac49b3260b959d4e73cba42617e7f6a921309a6c58f17566c7d5324261aa6484c354d88d161d4e6ea8e2d69444c265a953b4a26898693715289a2616a54e991a5d59b563c54eaa6384c23958f56284d3af5ec60c248e130ecc9f563d5892aac51bbd7af5f524761daf712c3b617a584c2b362af4b10d5e3cf9c1db2588f17a75dd9f37b5490d84bd3aeecf9bdaa48ec3b5588f17a7b54ba58579f5c78bab363c753d97486c37b67121b09c7461589563cfba3c5d59b543851aa739b1e563d5895628da61cd8b960c445d0972eddbabbe2a9584ab93a7ccba34284b3368c598665d99126129c3a766d6d4ae9616c58f2b14ecfbb3465589362cbcbb518a1b10696b878e3c2918b666d91a665d91626c0c302280210),(9,1055014,30,0x10e9d3a75ebc06d5491c363d7154b09c7260c847e74abf1e7e04c90e26199b484c2fcf8f992284c22a66d2130be3e382360c59d1a36c0812233e75b6cac54958a9f4d9a56124e48b93a24c9ba6e893a366850da54e953bbe54d9d84eeb52e7616255c9d328023e38c0c1120e851b356e04cda42610967fd9b4b09d606366d74b0e2daa9612bfecda584ea008c0c19604481bb77e9eb5626a5489d32e8dba1468953a54ec3e38c0c5d7c718957275818324481b7c69b122c3a9d3db5491c2c08116e55f9d24fcdb72c7d38f4e18b878f1ebd7b4a9f8aeb553f09d6644de57547e13456bdaa18dca9f8487f72a7e13acc89bcaea8fc268a8d6c48b5aafb5ca8d84ab62c4bbbaa1b0be2c69f9d7e6cfdc562a195c50d872bb11620e8c3a36e891a14b870f0d42d5a8d74850d843475c3d7061c28c46db2906c21a33e1cd83373e58d2008ccd9066499912e8c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(9,1577254,7,0x12e5cb9f3eeaa4e2bafb8a9385f1e39b9388b116e5cadad944e1a15b22711620e893a3069f977e78e8e3ed9589b34a270df6ce289c29c3176ca247c3fb651384bccd944e12cb831e3a39b34a270de7a71f9e3b7b65138471fa15ab272e1b26cd270cf6d6389c29830e3bbe4b1385b973e8021620e893a3ce8c1a1b42acf9f7f16cd2b0ba347868e8cdcb5cc5c38ac271f9e1cecd1f40113862f8ab8a7cfbedaa69585d1a3c386b73e5ca907245c987274c8a126eb5fbd3a83a3192d8883a2428d1b2d1ab4a48ac42a5ba14e8d9a2480804b72f2b962b0ba2428d4a6cac573cd9586e71b2b09ceae6cac263fb9b2b09d322a83a312f26d6270dab1e4e1cb1590c2e488d7274c894011f1c746083a24e851a3658f5fbf765ddc6d549c2e489512b8519367a4cb975a0636ccb617245c98216ccb09842165c7851b336938afcb5c28f39366449d5e347569cb158aeeee2c56139b9588a92df258ac3bbeb1585d1b2468516976eebe386a5dd6944e114644bf367ab4bded589c225f9b2cfcf1d5e3578e3e9cba70c3d18b),(9,8392886,29,0x10e5cb812ed271636944e1c6d4c9c2c891ac6dc4558917260cad1a3c82810284d0933ec4ab68289c228c3b347ed2710f97627d8c9c409c394c713875c891b0866854a38b204e16850b1c1ce8f3b3e6b9a0a270ba346052d1e344c87225c9832804106649991364e9d3816edd0a8e0e18d51c452854a9f44bc354cb2386da911b0865e347be89c5e15e3c7167479c1c5024c352854faa146a86b4a48e1aa9448c2a851a6a54a58a14a889185a9528a851a7a706a912e4c1910c081223228d0a9435cd2470927068e18d51c452850e73491c2e8d1230d4a152341c917260cab1e808085629589368c98b),(9,8394806,18,0x1021d0a162c59d73711c2e8f1bd51c476ce6e248e16859d1e36d4e95386ac5acdc6d2c39d2e2585c893ee4e9bb76a96522b0a81229f0e3fb674a585c8937b258833c3a78e5ab19b892385a157274e1b6c78b5cd54c4d4a9dbfc3ee2584feaa248e16a54e9c9db54a25878daa4b09c1fb553258473a15b5490d876ab10e742831e9d3ae533288e16a54eeb4cc8e16854e533326e1d69c4d4a9d5e7c6a8123c55536254287360cd8f16ceaa48c2e8539126cd1928468dbcdb491c26c8dea9b52a2584a1e7070cd1b79b692384d919b76f53a66491c34ccaa584aa70cd8a117e6cf2f1c7c7d3726dc913b49b8af50a5e48dc2bcfb93645b143cbc70fa2f4ab922746b83864b51b36e74e4e187d4fa27615e3c71f7479c1c3ae8d917064d2814a04980f42859b5b52a2585b163ca053838e0d19502599b2861991461c98891221d3b162ae2e2a5612ae4e9c32e8d1b0f62d588c50d883475c3d7061c70f322c8c3b3366591a26284b028c08b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(9,8917046,18,0x40a142c58b367571b470cbb5c449c30d7871a3cfba3cac59b50284ea8e23b66ccb712443c339c4913b08e4e1838f747958b36d0b281425a9d2a70d58b57a5cbbd0d7873e3cdaa163940915aa8923865cb872f6b922b0ae1c3c39b151f6a52230ab143d187172dc9b502948b125764b1067874f1cb16ad6ae248e16855c9d562cda81228e363c5a5cb746c577552461766d50a172dc9b502948b1268c91292e3a4362a92386c3b5490d84f0e0d6add97e74fd4da9512c251c1c327959b1f1e75491c5e1a152489d85c99226db141cd8f06b542dd97e74fdda9dd2aa584aaf1c7e9792370af3ebc70d7275c1c3245b066c50f2b363cb59b33af776d48e15e34f8fa91c552a44e2f0db53a8e15e3579f1e59a942a39d1e7070e91746dc19348c38b502940930224488762cba366aacbc6d289c359d1e6458d270cb468f726cee2ae2b171d1e34f4e1d2a658110ec0a2b16284a010c0c10),(9,8395046,21,0x40a1421d0b6db092384ddb9d3938f0d322709853061ce851f7479d1b35369552130dc7479c1c349c30fa4dc54aa91b86fba3c6979f1e35c89726dc9d32603b326488c38d1eb5ea17bba983b0f7562327d99b7428c1a6644952a1b54c2584c33224a85d6265a9d2341d18664493e3e6970a3c3c713a57ac79b30961307af55324761a171a9d22e8c0a1d42c4edaa792c3ded52584f8fdaa992c239d0a746da9d3245d183c68923261da1c68592062812243b366caa4e2c55246c3962a9384b658aa4e1343449b6048c54ad8aa80d85e183c732c55430e58aa9e1cb1615c3a658ab84e1b31962aa1872c56570f9962ae13ce0e18345acb336c0c322c48ee2ae2a9962b2b867db3aa7e11ef469e7a7f2c711a6448b3d3874cb1224e9d9b9c62e2b84e1960629d9b5b549c3538b552709c6458d58a8c8b1a7a70689a971b1e2cf4e1936c0c1d254e95ab5634b9b2b09c149871e2d5aa715363617429f1f7c38e1eb9a64e2d84e5c9ffe553785d0a1af8f9d7c70f261c58d1b606189960488a71e8c9870d4e36322a361b196320d84d343875818c46c58c8a8d86f6d8c83613cf4f9d1cd0e3030643342c8c39360498112880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(9,8917286,18,0x1021c78d3a850612444c34a4889869552130957276948d130b93abcf8d32e8d1822d8a1e2d6ad5baa9484c3b554a584a195e7cf55324761aa6484c2d8a2f3e78b2f1a62fdb524761b6a98ec258ed0a1b54923876aa94b09922f8e147461f163cbcfaf1a6872b36ac52b123e850a952f5e7dc552c2f4eaf1e7c76caa4361daa552c2b850e7874f1c2b52a4eaa7486c23ce3a3d52a4913b0d53a48e11ee0c9c7478715746dd0a357a75eaa7611c3dd53bf85c9d327d59b1ee851a9f39f7122b0cf7a34eba34acd8a3f6aa9dc470eb54e8e13ba553a384ab8326959b562558a1e71b1e4c38b182290a06172e5cb48ac532450986f3438d8f142d3369158579f5c7a66d22b0af3eb8f161ce8d1b1e2a5cbbb39f9e5e38fda4e23b41c987244cca9ce8f1a5e3869b1e9158a648a1f0cc9144e1b733691584daf3e34796992287c33245138578d1f32450f86648a270af1a3cb0ea12e85ed5244ac2d0a9cd6644ac2d0a96b66489c2bc6db3224e1685578d2c39d1e283dd1b22e8c1a1426854969158a83a30685271e987152290a262c1918b0e12243a952d5a566c53234d8f1c2d66cab3627157154b8d8f167a70e992a2e5cb973e7d4ab51e9c3ad8f1654ac4f4e953e36a62aa45612a98b0e7468d8a129c7a3161d8180cc0a302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(9,8460326,30,0x1021c68f1a25ab5ff995584c3e386df1a6c48a3e3e5970a1e3a7cf346c567ca4d1b0987a71e997e6ced9b35141b1147a548bd3876d3324ecd1b5265418502849f1b52a5d3aa361b575538d84d3336cc9113856e9e41b094b86c4287dab552abc3a732c551b0956644da812632b8a1b08aa93ee9cf1b08f7c7cabe3869b146c48b5ab53e6bf3a7eaa4d1b08d6644da812636a921b092b552d658d4ae16644d955025f1c30d8a36245a7d4aa4506c251f1c1af8fbe2c6970f5c287062712352a92387c36f6a9b4b09b5e7c792a94c54e9d4da88e1aa9508c2e44996a748ba306f6a944b0927c7cabe386a94dd94487c2f0e1da52347c235418502492a34b878a1d4e9ddbaf8f9cd51c4775a54470f1ad28e138e4eeb4a26e172746b930e4499bb76937152f366e1e32a4dc269c985e3878d7224cce6d1287c33693710d5024ca83029f1a7c39f8f3ed4eb43854d916c48b14a74a9cfa4d206c353688d854991236ebe38fcedda91346c235f1c7e74abb327dd187428d9a2352a5a79b486c2e2a90d85e9d3e6f65521b0bc3a62e48a1b08a38576a921b0ba146b69121b094254e9cfa5b44dc349b89c9d3369418caa6d1c269499502848da971b615470b932a05187e74abe38f8d1f36d8a116c48b52a952ded53696136f8f9c2bb2588a12a9b5522984a3e38f8f9a4c5970a1c9c786464c388871e348912b23f164c1e4e1cb14cfc2e48995a75f1c1af8fba36c891a3026e58a130d8cae60ac261a1c2956e3ca130bf3e76e54a13095666d9916c5096571e5617c7dd1b6448d0a2d2245dbaf8f9cb49c4771b4f270f78da4e13ee4ee36aa4e17274ab936e4899bb77157162f30ae1ef1a95c269c9b6858a157244cd6612244c3571571156644cb33649f1a7c59e1438b4eaf3e34c095c2870f9122554c554c6c393048d858992256ebe3ef0eddc95246c255f1f78746b83271d1b7448d18133ee78a1b0da798286c2f9a50d85e1d3862e34a1b0bf3a6ee48a1b0923e372b8a1b0ba246ae9ca1b08f1522454c58549c38ab89c9d336999bcaa609c26989966488959f7db60d270b932cc91b78746be3ef8d1c30b87895c2874a9f3ec6573056130f8e1f1b7158878a9f95d39f847be3ef8e1a4c39b122c90a062722452a74db6112b0b93244d9648ac5d4c91584b12a532450f8494cc143e17c70b2e1e39d1a302a44aa6e8dba246a953746cd4c91c3e1b66489c2bc68f746894cc62a6e48b93665f1c7c68b0e314a9d36d1289c2e4c91365922b14c9142616c50b12a6e8dba246a953746cd4c9143e1746895b99b287c26df1f7c68b2e1e385099122553746dd1234604d248ac44a9ba36e891a1490a271e98b261c191930e80404),(9,16781494,18,0x10e9d3816edcda59488c2ac53f3c3ef3d38fcf1da52c435489327e74ea97488c2ac4bf3e3cf54d24361daa486c278354d2e961a9a48ec2bc79fa97c551f1c6a50abe3e7872a146a74e563c555324761aa6c46950a1cd83363cd8a16105d8102322f4ea92388c238fd7e97488c25e9f492246176648bf2e7cf4ea92388c23a8753244616c19b1722d8a1e2d3afd1a91388c245d992e39d1e767cd2b1e808085629589362e5cb816eab32f8d0a95859972ac0a322c65811646882810284b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(9,16783414,18,0x43a74e057af5af56c1c486c37bee258538f1c18e353a52774aa4361db0486c2503757d49611dd258853f1efce9ead5b07d2470a71e19d996a74a3a3c68a9faf7fa6d54b0ba347b96d2470df99b591c29c30f7478d393276fb63cd4e942b3a75ee9c48ac271b14141a648e1f0a60c3a775324561149c32f1c3e74e4e187d48e21ce854e9c9c30ffb7a91c239d0a2aecc9aea6487c2d833e1cfc7ba3478f96106d810233af5f81598142151d8843a146cd0e9dd3c91585d1a156fa99b4b09ba76efccba48e16a54e9922e8d9aa7d4cda585d1a36c0a30224071e9d5a65123b0b02050753a982892384a302045f9b3d3ab6b7cc7612839f9e3adca9f9d7efcc762ea66cec2e8d0a6c51b953a6c7363cdcf964e1938f2e1e3c7af5ef50b3e76a0d85e9c3bd8d88c946440d59b99546c265f9d3c56bd6816bba9a1b09a5c284302050aae3c38fd06c519102c1999b66447a30eccb93),(9,17305654,6,0x438f027cf346c579e9c7e78ea91234fd2a92386c3b5490d84f12a97386c353470d85d9b3f52f8a7ae69036152246957c7cf1a54287506c49b142c227cf9c68d8af3d38755891468d8a559c9a346c2c091134acda932ac5097e74f0d3f22fcfbf6ea7571b0be398d4b8d85a916a50a9a5264e8d3d6aa68e1b09ab55315521b0b02255f9d7c7181424f8d1e3eacd89bd6af3ee24361717486c2f4a9d38c0a12566cfaa34ac4ae3c2875ab4acd8a9f954d1d8550a1d9358bbc9a1b0aa1c29d9b3e69b1e6c49b142c804102f22f5aa9a206c268fd79d7206c25ecd2c9036132fceaf1afcb9f3d6aa6881b09aa0d89362878b5abf54ed1184b9a5c7979f1cacda0202158a562478b972e04b9f7d71e1d3ef5e7dc34ac2f4e9cdcac454b757505613c367e54144e174486bb32e8f1aad5981228b8f262c38f9b4e5c82810284a71e8c587),(9,16781734,17,0x10e9d38152ddba8e258a97194b0ced9c486c21958a137b891b846be1cfc79e3865a9d3f52fd6b2fb89238558f13ef6e2584c863ee2e92386fd4e2e9615629f0e1e65f1f3c71a9d345674e56287dfb73347098550a343ef98e130af1e7c7363cd8316c17491c2d4ab62c50217604094dbb7eeb86e2a5c5cdc339b067c38b1e38d4a172a367f3536761e6a6d1c34a9ffcd4de12e59812207afbaba27616a54bd2a7ff352f84b907c59d123c6874e9dcd2d9b879aa93709a0c7afaa93708e1a766cea7d5f49b8493f2e7af3710e1b3b9bea3b08e7e78ebb347e6d26e21ae4ebb3e6558a562558f362e5cb976efb93a66840adbccb15877ba62b09edf298ac269a15de658ac394cd2d84d2e3c38b240c10a5bacc0a6f9344e17c78b1a626481f142599766487b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(9,16847014,4,0x43972e5dbb77eea0f2b0ae1c7ada0f270ad1a74d19b76af6f8d056166459972c4ab5d4245612575131584b5c5620cfcbbf3a78cd6ba8286c21b2a1a2b0b2245b2a1a2b0b324dcb17caea0ac2e895d4143610cf8b3f2e78d56accc917b68989c2bc6b72e597065c7871f1e284d6ac90314957aade6870a6e5622a7e7e571e5611fd6f91584f9eca658ac3d6531584f260c38549c89c57eebe387afcb7428f2d1e746897665d9f34599926645997364e9d3a76eddabd36f3d3876f4b10d563c72b122a6a46e21b2af5d2470cc91c2610c080509c2a24a59c619a942af8e291a3958a12fc7bf3a78c9f917eddf7274c9e9d53491d8474e5d2446c3b2488d87bd921b0996a74abe3890a067c38f1f563c4de9d79f7121b0ae9223616a54e9c485032b1e7d50e5625d1e146a74e563c55f90ac4ab143ef98e130af1e7c7363cd833628589112f2158a5624da3262d008),(9,16783654,23,0x4381129b024c08942142854ad52db8da4261377dd1b3470f353adcf959d322709847363cdcfb72a58911a57a75f3247611c7edf5b36961374f5c12470b52a45f9b3e7a754762bf7cc91d84fba3628753d70491c2d4a91746cf1a253a86b322761685488e6c79b9f6c48b1440402271e9c307a112a569f3a078d847e2aa0361b796280d84d4f7a34c9d5c3c71e6e7cad5b553271a4309c34d8f1d6e7db952c1a35eb5948d0d84d1fda45c6c36719191b0997e75f8f3e7af6d8c83613cdcf95b5948d0d84d6d5483615c2970f3d6719191b0996a75b9f2a3835abfe6b93585a1c3a69b1e6e7da156c18b14666d00420cc933228c393),(9,17305894,15,0x10eb56ad025a45625c3854a976cc9138578d123ba4b10a361204b7429d1b08698102478a408956d79936b617e7cddbffcc9bc26df9f3cd0e1d6855811abe656ad86f2f3ebc70df32c479a1c3ad0ab022698122842850972a73a3c68dcc914261996284c2e8f1a14488ddbabc69f9d7bcde62b09f1543cd66470916c48f1d6871a152976fdfbaf8e1e36565c9976ccb0987cb66770b438d0a94724571e1464ddb362127578d5e7c7202010b272e9c307b366054a152d54e348e1351db176c18f1c245a3a40daa388b940902847ad72488d84f5fded491c36d4d2384d3d38bc69f6c78b565c7aa692470ae3c693161c19a972411a942b12d65534361c9ac5e6553585f1c3c58d30241900460508113b6ad40a942a52e329617a74e112b1e36d5529611c5d20628131a594b0b022423b62ed8336285891eeeaa4fc3dd54b387bb6aa709deeaa59c3ddb55384e971d3a33e2c7bbaa9670f76d54e13a1978e3e6a75fa675c6c34cec9b86f3d3874b170d1e346a0d892020d8a042c5e91b150ba9486c249214404025d4b26e1aef4a9d6c5cb063cbc72f3e34cab14ac4ab368c38b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(9,16848934,18,0x43a74ebd7ad7ab5f23e9616a75204289c78e0d3a574aa4361da4486c251004101af6d2470cd7224cbe397a58868ee92c429f8f7e74f56ad23e92385d996a75204289c7867478d153f5eff4da48e1e9b487c3d36aa585b141ed83197468f72da48e1bfcb6b23853861ee8f1a6a51c993a5674e81d4c91584244bdd2489585a15385100410287cc91c3e15e3c74e817ba7122b09c1029b144c1138f4c38355bb3a67113b08e6c18e149d7d489d8473f1e75d0a9d54c89d8474e4e3d30e0d3afa913b08e7e3ceba1455d99353ba48a1f08a7e3df0e6c19d1a3c7cb11377a724762ad7a891d86f7123b0eb7a47613b7a58869c6e54a0a1c7edb69629dd3691d847749621464ddba71a7749225611412ebe397a58868e2265b957e75f9b3e7a740aa648ec212a3b108bf02f9923b0845420fba362874e8154c91d84244daa48ec25100410f8f8e7429d1b3c6a75f88d8a5f98ec491c50985d1a148041d6e55b14086c7363cdcf964e3d3862e1e3c7af5ecd6c64506c2f4e632283617a707240851f9e3bde2cab85e9d3254fdfabbe2fab86f5a5c2873d38f4c9d2ad8a1f6c7991a2ccc8b3363c3230eccb93),(9,17371174,6,0x438f3e7df5cdc575499127afdea9738dc26958a5624dc8a57348c222dc0a8f8e242810d2b36a4ca9102570a3c746cfbf2295cd230885c2afab3624f5ea922df98d4be16a44d2b36a4c89402170a0879e9c6a50e8d2a3a75e80a84599379e9c1a767f749a3611a65589402121408acd9a156ad4d48dc4355897665f9d364bba9a3b0bb366ad40bce258a4b8ba46e11af4cbd2a74e242811589542092b36a8d0a1d3cd1b140522048d9f66964d1b0999553154d1b0f689a3612255f1c348042b14a4c891a90a04b552a48bbb5e91b846e2962c04548d3225008085764b1147c7093e34b850e7e75f9b3c7ed5a566c54fcaa68ec2a850ec9ac502ce48e223de588cab12115086e5550e14ecd9f34d893628d8f162f22f5aa9a206c268fd79d7206c25ecd2c9036132fceaf1afcb9f3d6aa6881b09acae206c2d89362ed8a1e2d6afd53b44612e6971e5e7c72b368020856295891e2e5cb813eb4fac915889657505617448d1f3c9cba42898b0d4c3822810284a71e8c587),(9,134222006,18,0x40a10e858b1369652230ab143ef3d3ef0f1da52c434e29126674ea92448c355291184cab123cf54d24361daa486c278354d28961a9a488c3534923854991272a531577c7da972af8e1e1ca851a9d3958f1554c91d86a9b11a54287360cd8f362e58a0b664c8cbbd7a8a48e2bc9227178578f7a74f9522e0c9c1d3a8d0a5e512c2e0e14329238ab759a48e12fd6092384a15ea9792c2e0e19223d21b106eaa48bc35faa974b0975e7c78e3d3af51bd39c4911b0da9223613ba2488d84ab62ed8a065e34f917064e0faa648ec342a612470d4e248e1e6a491c274e554a48e133530923874a924709caa9552c2e4eb83864ab62e45b140c3a84eea6491c3d4c92387aa664b0992a3faaa64b08e6c19b1722d8a1e2d4675ebd779b6a4709d5e34f9670707d48e2b9770a9f4709f6a5ca5499644ec352271786da9d470af1a3f9dea4709f0cd4b966a50e95707073a3c45c19348c98b502940930224488762ab32f8ab8ac3d38759972ac0a322c6581164689ab16284a010c0c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(9,134223926,6,0x43811ebd7ad4285ebce0e1a30519912572a98d8551b16d72a361284a852baa686c3754a0d85c1c3068a332446e1b10a7e74f153f5abd0a15ea5121b0beaa43617874e3eaa8361f2a506c2754097065c1c34a051528619913e4971e1d42850b5954d0d86a694470ddcaa7dac27da9d2ae0e383238d2814a04b63c50898a0d8a332248b0fa0cc933225c447af5ecd87a70ee2aa636160518123188d88cb12254fd6acc0a125c7875a917158852e1c7aae58aa9e12ac0a3022624657143615c38555cb1553c2558146044c1a6448b0f9050d8a464d14361cae286c27849a155aa557874e4fba73c6c23db9fc46c464a9e6050c48b593480d86464d12361cb1686c2672c5a1b095125170f34b8f0aad22a557874e4f54d246c3ce248d84e8d6e7f17951b0b73ee4eb83864ae55123617064d095c2970f3cc0a181d56d5ebd6a7e991a561ca8289c2246ae1e287383270c5cc9c690c272f64ee275a38dc3a46507120b9288938c57393a4e113fe53bb8478d1ce0cb83860d363cdcf9d6e55b142ccc933225d008204e9d3815ebd07d2c5b3ea258767d21b0be1c70f353a52754fa47611d51f5521b0bc3a736c121b094eafa92c238f2812a0518a171f7121b0defb89611c7367d44b0be3879a9d295b07d44b0b838d4e947478c1a3e56fd09ca05186c50fb63c9871610c0812229c7a72e8c987),(9,134746166,6,0x43811e7cf346c579e9c7e78ea91234fd2a92386c3b5490d84f549163615024c12a1436a921b0942552a50b1b0947071c195024c1a54287506c49b142c5e850486c552440d84d12297af38386a9243622542ea941b0b83851d123478c50a0d8914b57af50712446c36a488d84ee89223612a4578d7064fb62e71b14257aedb53a361deda86c257cb6a1b0947e5ceaf1a7dc1c7064d506c49b143c60b5abd6afdeafa5b52584ab62870eb62e48b2f3e62a6b150692206c2d8b142576da9d1b0d4ee2a16d4ea3848f96d4ee12854b383875c1930bcf9a5c7978d1cac52b123c4479f3e748bd79c1c34615891468d8a44aa98aa68d858112ac0a38386949930ac5097e74f0d3f22456a955e1d398b0a8d879c581b09dd31546c2f0e9c797546c268a94b12060214138cfa91ae4eb83864ae552e361cb1a86c255c1c7064d3022798126050498917ab3028c091f5468c2b12b8f0a1d6ad5ed32286c272ac97585cdc395ec1b84fe992e6e17a7ce0dbc00014713478298938de8d3ee0e193ba658b1872c5c570c97a34e9cbcdcfb83864a8e60455891462448562455c9eeb4b9d8550a1d224a91961c482808604e31aa870a9d954d1d8472b1424fcfc6a68ec2a850e6e7cab022e0c9d7070c1a6c79b126c50b1790ac52b123d008202e5cb813e7d87cac573e69584f3d3a66b6f9505612cc0a302462e3ee1a5613961e9c7a64ee57143617449f163d43e6958687ca270b83275d1e306869fbf5ab302450fae3c98b0e4e5c82810284a71e8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(9,134222246,28,0x40a142843a95b37174b0e6e24261cdc486c37bee258578f1c18fb53a5ebd6e95486c219f0e3f9b092387ace94b0b91264bf496214f0e9ead9b892385c196a74bba3c68ab8c248e1e58491c276ae6e248e12ee4e99d1c552c3a3092385c993ba66e2585a9d2e56a991130d5aff7352384f9d6c5c3548e21ce85553222619d538aa3879d2a4709d56247b62e1bed2a4708e7428ab8326abf5a2a9617874abe3ed8bba3478b0b664c911315ab51cd7491c2459932e4a850af9ae92384bb326488bc307ab56a39ae923848b3265c93c3c75a154819a162812254ad5af38362e1c5c6c2f4f9d34c0c33265d81124a8d8a9ece2a3616060938aa0361c5e546c2e0d18c46c465b9f6648997a74b87171b0be3e698996060bb126c09119f75a78d847bd1af4fbd32f0c1d3c56a56ad65c6551b099717486c3c38b8d84d3d3ef4c9d60619932ec0892974abd4ba43612e4919316b853e34f8fae1e78a8ea74ed64e3436134c0c17236ad5e593286c2dcb9f462c53832c0898c9c686c2e0c1a274db176045913254e9dae3271ac2698182e46d5a973fec8a2709f70d289c3ce451384e8d12b87a31629c196044c71938d617060d13a6d8bb022c89921d4e565714361148c5be3e4db177c69b127c38f160d4ead67878ed9e31719c32f8c592b08ab5c62c95845093dc658b384d19b5c6b93584d3c3c74ba316d0a93604581268598182880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(9,134287526,30,0x1021cb971a258b9e3cac3be571584f99cae3cac2f8f9c5061b17c8fc595c79b87ccae3f09d7c714181af8fb62e69b12285ae1b165714361caec469b122c1970e1e2a5ca8d1323f15d526569d1af8fb62ef8e146448b65734361b368d8968d3bc6370d84cb322ccb92cae686c2c89160c6a25ab18bca258716544b0bf3a7ccd57874e58b2f0e9cb59552c38db88ea91a64ab322ccbb62c4abff52ea612f954d29871a95530f98d4a613bc6352984cb3224b2a9a530b3245cabe3ef8b3e3868a2e0c394181ea0509273a344a6d8bb62450b0fa54e9d4b96361a922858d84a3e387eea971b0bf3e3c8973490d8aa4881b0ba30689536c5db122c1a252a9238bc35f6a974b0975e7d78d1e4a9b62ed891629369536c5cb549163616c5895f5163617c59f973e76aa4d2f08d5c3c354aeba98aed2ba86e11ad4e952e51f167c7df1c343a344a6d8bb62450b52486c44a9b62ed89160ca0c2a34ac7aa1c2a74fa74d21b15492236134488dda490d8893e3471f9d2f4db126c5cb1f0d6ac5d896d490d8433c2875f1f7c58e12bb53b8aa5b53aa6128f8b157c7cebe386872932a0c2b1ea46a8142519316221c8932e449ad73cc1585e1c2995d31584b19e8ac448c487460d5c56290e8c1a0cb870f1a2a54b9522b56ffcca6c2f8f977870a3e2ce891834b830f1d5ab4f9f61834a27098c5934ac38d069584c197e7469f7973cac2fcf8fb143051384c6256232559912e527cfdf298ac2dcb9f1b75731584796b162ad57874a332f89588a9c6644cf4562304a7cfad71a50d85f9d6e54bdc91436125be571585b176c48b24287c6dc5621e1ab56c94289c365e1d39962a15878cb12b09c33962513872c592b0b53ad0e192acc8972995c50d843589f756795847be3e65f1c2ce8c3a246a7d8998289c262c4cc144e130f8e197c68fd6ad32e6958759972b09dbe634ac2fce9fca65d4c2f8e3a30f8f9ac66349c38ccc9b871a26370986870cb53adcf956644b94ea648ac2e8d121b3ec5133056130f8e0d7c7df1a2cb87ae0c385092722452a7d4c50985b14ea6604c2f8e3628f8f8e6c18b96e92c5d4c91587a9b10e6c18b127468c2b1e2a44a9d4e9f2ba23616c58bd3e58446c3ce888d84e353ad8b172a90a393245d120c6a975324761253318aebe3ee4ea91a65f1c2d4984b174f30961eaf612c27dc9d5234cd7eb65d2c25df1f3890a124c58353a7530ba385c9922f8b177c7df1c7448d0e30ac7ab14251931680404),(9,134224166,23,0x43a112a56a93ee9cf1b08f6e7ce54c6a406c38d4a8d85e1d30b853e3471b9f5c3c71e2b56a5abd6a7e549a561e72289c2246ae1e287383263271a430b83069b9f6c78e1d6e54b068d6b291a1b09ab450d8856d948361347acb53b88d88c95b5948d0d84d6d5483615c2970f3d65a9dc64646c2d4e992a3835a6c7ae468ffeb9358478e6e7ceb438d8f1a6855b062cc0c14401083324cc89381129b024c08942142850cd2444c35bacd21309eace8f1a2b9cc88985b952c60911a53af5f3247613e3a7245621547699e4b0b438d4e95db3992c2476be64b09f1c7a754762a19cc91d848ba3028750d73491c2d4a917460f1a2539b1ea1acc89d85a1522dcfb63c39b122c51010089c7a70c8c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(9,134746406,22,0x40890ed5a8f571b951b09560455895c387b62e78c47b57a7bee143619ef469d6e54fb83272a559f952b9b8468119514cd8e0a624e37a34f9d7064e5ecb1715c33de8d3a71b9fbcdcfb83864a8e604558930d8f17563c50b973eae4fac561df2b8ac27981823b9588a9f4c385271e8c5a72e1e1ce8ed8b9ecaa686c395d50d84f2b123f2ab10e8f3ea64e343617060e372a7db1e2eac7aa1c285cb9f93eb1585f1e3e9870a4e3d18b4e5c39aab634c5c570e98b8ae16c78e9c646b15715c6c79e9c3ac8d196060ab62ec08920d6a3d8ab6bccb12b0a31628e990ed8bb60c79a1cb99358acdaeb44e1873a668e2708eca4689c2183ad1e3558b13c658b584c8a3b1aacfffcc9ac3e657158450f462cebe3ed8b877c39b063cd0e1a6061a1560458122842850a11e1c79d54c709847363cac52b123c5979732450985d1a1533088986af33222613a72ab93a677996130ef3242617468f6f32a261ded984c27578d3e553971f2e648a130ba342aadb3222613bbcca89877b661309d2abc6af3e9cb8f1c8c587871ef5e7dc491c36b092385c993afb8aa585e9d2abc69f3952bd4fb88e1fb9a91c274f9ca8e0e19bdbd4c2384fd4e2a8e1e74a91c2777d2a4709f3971c9d7070c9534ac4b63cac5261c3c5b62e9838630449508f428d5f26612c339d0a352fcb66770af1abcf8f462dc891cd8f1d32603b62e4ac5de75611c274c508f62e5edf5991c27e66913b0cc89c3e1b66751c2bc6af3e3c52316e448e3ad8f1a0ed8b92bb0e9991370878fad289b84ba30e2c6b912e4e983245a1c68552062880804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(9,134289446,18,0x10e9d7af5af3e962acd4a1d4e3c706ad19f5121f0af1e3ac79d3096130804048cf87340870a3ef2a9617d5486c3a3eaa58421c91f486c290214bdf552c323ea2584a2608f8e0e4e3c356a961e612470987a6530e0819e9c6a51f8f3a78fd7ad5a048fa4361be47d2c2384240852b35287538f0d22354914486c25032008f8e087461d0a7c38f1f3456bd5bafa38aeaf1a3da0438d8f149d2624eb5244ac36baa23878d6d4709c34a0c0a2880208b51c42578d1efa270f8578f1d126447130847c71b147e3df0e3c74fd7ab39f44e1f08ebb0387dc470b83021a0438bc6af1c3db1e292226b4a88e128802087225e9c7260e9f33134996130e932a261d261c4c3fe9309847efa4c2613e74f6932c261d26484c2f8d1e39a4cb09874992130be347b49b11c1c80404bf3a67ce1f08ebd7273a1460d2f1c3cfb63cd0e353ad02142b7eadcd1f715c270ac09d71c4912b0f0fb88e134f46a812f4cbd2a714181420e9f4e3d30e6c79b144c10316233af24762ad7a891d86f7d23b0eb7a47613b7a58869c6e54a0a3e3a34e48ac48040a091206d524761d9e512c33523710d7874e2812a0c0a105247532476131d4c915845201012ede9621af8e372afce9f1c7a7488154c91d84218a8ec42204c91c261917af9923b09f99748ec37cc91d84fb42a7049408e8c2a102874e9112a5123b0944011f1c7c7c40e7429d183c6a7446c52fcc76248e284c372670e1309c7460d0a4020eb72ad8a041cd8f373e5938f4e18b878f1ebd7ad8dca8d8570e3d8c8a8d85204295af63228361481073d3851f9e3b8ab8b19151b0a40851e9d327cad5bfbe2fab84fdebda62e2b860698d4ae1106170a4c10e0ebd637c58570981cf4e1fbcf4e3d3e64e956c5191a6c78b33223c3230eccb93)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(9,134811686,15,0x43911a3448f69b12caac4d891a5e7db1e2e50b2f1a3af5ebd53440d85c1838bc69f3552a57ac90d8893e34bc6bd3a7ee9d71b0bf3e5ca9caf748a0d86e9141b0dd2103617860e2f1afce953f74f20d84b943d5efded2d3c6c2f469c3a56aeefaa3612b52ab8890361e6d446c2608bd32737b481b0ef6b0361deda86c269e9930f4e153abc69fb554ed0d84d36245ed5523436134d89362e532b881b0d4cae786c3be570d84f95ab95ca8d84abc3af8f9c3195d50d84d3624d8bb62878b5abd7aedab6a752c3a5b52584ab62e49e143ae0c9c2cbcf98af54eb8d84be5562bf5eda9a230db53aae1b6a751c245c1931f696d584e156c50eb62e48b2f3e6971e5e34706401042b14ac48b8112356975eeddad6b2aa58701124f8d195060e7fe5aa617870eaf1a544af3eb851e1d2ef5e92fb8c9585e9d32bc6b42a7ce5edf2696c27f8c9a5b09cbd724f1bdaa6132bc6c95e35e992a74fd9b32702f3e34e91bfbbee3384fe36b27e1d6d44fc245e8d7a7ce996854e1235632b9e2b0ef95c5613e66ce573256132d0abc3af8f9cbb677cae670992bff995d84ebe3ef8e1a6c48f5ebf272b665b0f16cc961246578d6854e9c5e7d51a5c78728302a74abb778df26b0992bff993584ebe3ef8e362468f5fbaf8e1eb554cd1d84d7fe5b3617870f1d5e3579f1ca0c281424b14115ab56949158970e1521d187428d123c5255ebd32c50985a1439b9588a9f91d5d31584c5d5cc56113bdd31584f9eca658ac395d31584f48bce2c50985a1439bd731584f897461d1e2468549bf75f1c3d6cd88e895e3579f1c59008089cba70c8c587),(9,536875190,19,0x12e5cbb49c5031b59270e36d04e1318db88ab12240cc0b76ed556051997256b1ba82b09e6048c625622a7d891335ab657144e1c6e64ac26581128e8c1ecae286c21ace47944e1df2289c27d997625581423962c95858913395051385c193059912356ede58b4ce15c799127060d31226579f1c4068f5020509a156448b159d1eb0d0e163562bbb3ed0b1c7668c8a12c0c14ada658ab84b49b0d0e3030264586871d9a12c0c196858a15665d00820cc933226d18b),(9,536877110,24,0x40874e9d3e5b491c2e4cba346c9119d4aa9923b092a554c91d8495536234587270d45137150a5244dc249b966a50a91a4dc4646a71e5c3c78f5ebdebce0e1aa572a90d8599125ddd50d84d3f3678a9fa142d65534361666dc1934d8f14236999b6c7991a245ad5a666c92e3d5acb336cc892a143ccaa6b0b336508b22459c1c706571e343830fa0cc933225d18726a052812229d6ad5a51436215532c551b0957071d0a7064d33376bccaa1b0b838e0cbe3e6999b5c2970f1c78317aba658ab84adab71fff32c708f6c19c1c32dcf9e666db952f57257115b39138afdeca6589c354ed138570a0c387c7ffcc89c23db063c344b73edcab3365dc1c7064d16605118726c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(9,537399350,16,0x10e5cb97627cfb18b869587170d2b0e26943e1b8d286c2198126858a3f2e78e625622a35c913f62acce1c5614e18bda6048a633365615c19f1f3c72c62e2a5616850e157244719ad5ab270c5ca3a3d3f7c9f2b0b72e7f29b1260c39d1e2ce891aa1b289c2e4cba3460d8a135ab302452548b16958af5bae66cac26cf2f3e34c89ca658ac2c0a30246245b3144e1ca658ac395d31584f2f3e344e532c5617478c322468549b66c42578d5e7c7164e193971e1e3c79f3cd1b14e912bbc8d1b0b024a4cab3668c1e562848d3f22456b5954b8d85f1f34acd9e60498141262f5ab4c0918566cfaa34b8f0a1d6ad5a566c5186c7ae64e62392723710d9d954d1d8559b1cac5096045c197070c363c69b126c50b062f2158a56247a30e2d008),(9,536875430,27,0x10e855adbe58ab84b15ad5a514362153ee90f1b08f767dd99352d70a5c3c71e0d6ac5af32c4ac229b06767ccb43879a15b39138afdeca6589c3548d138570a0c387cff323c9c23df0e6c18f0d68704bb3ed0abb3268b303051997401083324cc8938142850e58491c2e4cba34609119d4aa9923b092a554c91d8495536234587240c502449d3e9536045f9724ecd1f3d3a9b62ed891e2d4ad536c5cf16b3552c9d8696521b0b62c78cb030c0892bf52e70d869e553476160608b22458bd47c71f163cecfbb3268706a6c0930225100420ac5518089b8a850e6944dc260952a5244dc249a166a5ca1508469d9606095aaa968dc34ffaa937097767cf546e21c6981860498142280210562a9371191aac4ab1e8c98b),(9,536940710,27,0x10ead7ad2e5d8a18289c262b2e0c394081425f8f3cecd3b327e04bb4a0c09b36a5ff962ce11ed831e767cca830a048a112b29962b0f994c5613d6329982b0981c290086871206097e04bb2a0c0ab5a3c9c3934a1f872a9a5308ee3271ac2706a830a05091194cb1f8729b10e481820fb1665f99287e11ef87360c80228142443a30f8e1e767dd993458a56df2c55c25ab6322a361481036f962ae12c53157156ad8c8a8d852040c7b7cb15709628ecd3b3e64ab32ecc933224e44e9f3a924362254db122cfcb9e7669d993e1ad24762aa648ec258944a55ea5d23b097254db176c48b52bea48ec249f163e50f5aa56a9b62e78b18a92386c35ea5d21b097bea486c27cf5fa9f48ec27db176c51b1e2c48359a91c5522711869ba247a22e890361a91388c2d8f160cd4a172a46a3b153e6a44ec245d120ce8f18767dd99343acd3a34aa91b85237152aa46e16c50b172ae8d123089b8a75289a3610d55289b847152349b88c8d563d00410ac52b128c98b),(9,536877350,19,0x478f02bd7546c58c8a8d84a312254fdab5571b951b0956044c36287b2b8a1b08ac963c6c393eb0d85d9b3f95c78d85f1f3d94878d8647d31b0bb367d8116855b1e28699122d6ad30304971eacb8f655622cc891a5c28710a1419922290a202010786a15225a6c7aa64e627060e363c69b9f0c5acdad72c59c268cb03052cc4a96db9f7068e066e59814311b11b156a8caa80d85c1838b879ec64646c2c0c141c19b966e7cc95666d00420cc933225d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(9,537399590,15,0x10eb56ad02c58a15e52456214bc71f685489939e2589e1c301205096e853a3645d1808698102478a40896ad5af32b8ac2d0e1eca658ac2b8f0e146d8186855811b366d27164dac4e1f326c9c27978e5e7c69b13c658ad87ce32c709e32d0e342ac08b030698122842850a12a648a1308a9ce853a3c689113142c50bdbeb32384fb63c48d119de4cc1586f79bcc5613e68550f35991c245b123c61a156870a4b932ed996130db336561cad996c2e891a6871a1528b8f0a326ed9b1095e3579f1c808042c9cba70c1ed5ab502a50a91e35b5242615e34717b95486c374e90d84bae1c18a9139e2589e1c28120476c5db0608d8a1660409183d1a34e8f41b126c50bbe3e78b202012cd98142a4911b0d4af53ee2384f9c6c5cb54922361bf53eaa384fb62e58aba3c4921408c0818236d549f87baa93708deedaa9c2bc69f321afc75c18f59b35238a050a91384c36d53a38433a3c4823528558103047bb6aa70992ebc6af3e38d2b14ac4ab368c38b),(9,536942630,18,0x43a74ebd7ad7af7d54b0df23e9614810a271e383568d3ba48a1f08a09e5e90f85f1c1c51e5521b0aa90c061715486c3d2a90d84c08392922b10a402026d2243614810a40bea552c3548a2584a3e382170a4c107067e3cf153f5eb577d5491c323e923852042855d18766538f0c7dd1e357ef4cda48e18133691d8624cda48e1bcd0e152828448722500808e4c191c9c30f9d3a05e592284c2d0a1c0912f389225616854e14401141810287be91c3e15e3c74e7d2280c371f7122b09c506040a6c513044e3d30e0c7e24a992284c22900899b484c2f8f8e08d8a360c7a44e9c9c786a8ec512a9913b0db54c7615e35a1c2a510045e7c7a60c3843a14e8c3a3c68b11373af24762adade91d85b952828f8e8d3922b120102825b6d2c523a6d22b08a89fecda584a200823fe9b4b098326edd3d6f491c2dca9132fcd9f1c7a748bf53e91d84fba3662a3b108bf7be91d84fba36e8c2a102874e916f8a923b0997c7c40e7429d18746cf1a9d7e2362931d89238a130ba34290086e55b14086c7363cdcf964e3d3862e1e3c7af5eb6372a3615c38f6322a3614810a153f7eaef8beae12ad8a1f6c7991a2ccc8b3363c3230eccb93),(9,537464870,7,0x40972e5cf9f3af262c1ab245622531a50f84b5648ac4492144c5833f2e7869fad5ab7f3365617e7cb943d32471587a9922b09e2533671585f38a1f0b72e7e66f1587c71c9832f8f9e2c9830ead592140d3b29b10e4c18b3a24e8f3a3068d8a135ab56949158970e1521d187428d123c5255ebce2c50985a1439b9588a9fb774cd9584def74c5613e7b29962b0e574c5613d22fef33e5613ee8d897461d1e2468549b66c42578d5e7c7164e5d3861e125cb50284c48d5a5cbaf5ad4b13a34494182a6d78d12bcfae147874b977af6f6b85615e35a15387ffb9b2b0bf3e7a4af1b7b899c6f09c32bcfae3c3af71938b61392578d7664fba3ca873a2468da8302a5cab569b123c3b2b714eb6a98ec239b1e2468da8313a54bffcc9bc2f8e2932a0c1b6c48d2f3e7978e1aa05092c9cb944e187a0082118b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(9,1073746102,23,0x10e050a1417512470b62cd4a9424468dba7675a97470eb5225e17e3cf9d246a9759a48e125775a974709d767dd1234ac79bb343acd2470ba3449a9436d4e95234aa6d4a896128e0e529621b42dd47071b953ee4d916c50b127068ca814a0498112242b14269b024c0898402080b972e04bb36edd97e74f9a316b2c5a430e58b4be1ef2c5ac27ca658b4ce1ff2c5ac275b9f2c6add56051c9d3ee0d18b7962d3387fcb16b09d6e59c1834dcf95323d992664482810284b3368c593),(9,1073748022,17,0x1021d3a742bd8af54c88f86eaf1afce8f991c439d0a6c18f9a2d62c38da48e1b35389238540a127da1638d4e9a2b369512470d7a66491c2ecd1f2d5ec7b4b896138ecd1fbbbd332585d9a3ed0e162a9c30fa4dc55ebd2da46e1a66348c2e85270c69a1c2c5579f1e35c9d7224c94e9b491c2e8d393260d92a1435512470b52ad8b14253a9553247612531d88b0e5029409309c3271e5c3d08f423dabaa686c367cab11d7070738326940a502433336507986649997461c98891221d3a762c384e2e6d709c274e58ace2c69384b270dab889385a953a7069a7264da71e5c3d8ad934b1384b332e8c3b3366989926284b028c09303080410),(9,1074270262,11,0x478f3e79a362912bb7cd1b09a30ac52910acda93226a6aba836128f4e3d32fcdbd2a7469f910245aa9a386c26959b604981430404d2a92386c24aa68e1b0d491c3612552a50e1b0947071c195024c1a40404409166a38398b2a8d87cc571b0bd3e75c1c2a65811566d81254698143041589542050ea12242b122a548b4acd891d66af9962be1f3bcb1c27dc1c3b962cab867bd1a75b9f2a6559b562453022624485624548b2acd8ab393ad2f87cef26b09fd32c5ac254eab36ac5096045c197070c1a402083624d8a160c5e459b5552d1184d19b366dc7bad446c21978e5e35f973f535a94470947072a4710e351e857486c4bc71fa92446c26adef6a48e15e34fdd522361b6a751c2e0e2f1abcf8e34589066a5da942a748daa9e52a2584a383976eef4be9616e5caaf1c7fcb694b09d7070b12b54a58afd2ba46e165548dc3808b60c55b142f41c91f29c450eb8385892f1cbcf8d7068c98566d01010ac52b123d187),(9,1073746342,19,0x12e5cbb76ecddded7c9c2ccbb120559922369388ed9b373e5138578e6040c332ecc9115a7469f354285bab8bea9584ab32ee4e9f7468c12ab571b4f270bf3e5d68d3b6b8cb16b09a60618122880244c6ec4b8706b5c658b584d3030d0b3024510042a4283930cc9312044c8a123e855ad962b2b84b15b3667d8ad6c848d843342cd0a9c7668fda4e21f2ec576859e9f395fcc9d270b43859d9f358b651387ccb12709a6871a167a7ca8a5a3c69d1356bcbffccb1c23dc896870b3b3e75d9aad6b190a1b08a0cecfbb34d0b1532c0c14401199720cc933226d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(9,1073811622,17,0x43a74eddbb376f7d13708d563d58a13aae9238626b32226108d8316d51c451f8f3a7cd5bb36df692470be9220617d2449c2fa489b846845020c2b1469a946e5958f127da9d2b2245b9a91b886ab1ee4e9fb7d3e9238558f6e55c9d3e59d1a302a6ddb74b4c9185c183456eb8ca24617060e44ba9486c219b966a50aaf1c7d58a1f4ae923862360c597512470b62c51a953b49b8adb4c9a4617060d2b14bcf8fd695d1c2f4fb52a746a0082243930ac5291024c922f226a26e21b5ffd5747097a69238a254712448c3d7292384c3d1a7034e44ec439b06285893b34fcb9f3b36944d230d2da26e1be944dc27eaa513709a3036253af51e9c7668fb6922461e5b491c262a4481b0d489c4611ce8c1add2448c3bb092384c3d38f46bb347cb120cd4bb52874acda4dc435c9d767dd9a7260ca008ac7885629589362e5cb9702ddbad5920629be4893877cb1152c7cd5fab6bbc9f6b09a7260a1f727589532cc904665c7a810284b3368c593),(9,1073748262,4,0x50a10e853a932c889853062cdb092385d1a2ae4c9ba96f36d21309b6e7efb53adcfba3668addd66444c275b9fbee4db73ee4e996e54b271e9c317301d99324461c7a0cc933225c9d3a74ebd7b1d60c2584c3438d4e9faf61a1c7664fba3068ad7bbe6b32384eb4393238871faf61a1c7669c983ee4e996854b1b2446951a1469f5b369616e7cd9930576d52470b52a468d0a6e8d982bb6a92385a952268950bad0e6a8e2a0e4c193adcfb42a45b122c9c797464c3a40c51010),(9,1074270502,27,0x438112356972db38a270e27144e1c4e34ac235c9d32d9c5138716ce2b0b73e64ad9d72389c2778cb13b099cb1389c3c6589d84c9534245271e5c75ab1962b15867b73e9c7976854cb43994cd95872c662b099687070aab67cc9627089e32c56c264ecfaa668ec32e7e531c6e1d7298ec274689143938f6e7cbb42ad0e1a2cc0c3024c0894972e7cfb9b289c373e69585c9dc4ac455c987244c8dcae286c3be571584b3a2468fcfaf7ea48d944e128f4e56ca46c9c251d1234e4c9d2a36a56df1549c38ab89c9d32c08922b5646ca270b932777c642b095ca47c9c395b21384ee57c84e11aecc9a60618116048a1f4c587272e284a71e1884b974295d32c5612c63ab922b092a0e8c3a246ab4cda45617468949a141c98237683930e489d6854a195e34b2f3e393971e2a8506d8489c2e8d12308938a7cc89c4e11d6b6893877b512709fb49c4753971e548d0a0db091385d1a24625a2562a0e893a306a644e2708e157579f5a747cb6d1289c341d127460d4c89c4e11c2aeaa8922616850e2f1cb4eaf3e9cb8f2a446d07261c9132265cb9f3e9245622498b272e7c689a090a3a24685271e9870640402078f1e7cfb3669611370b02061d9a22eccbf3a7c6c09f35f9d3f55271b84690a1b5491d849202090a262c127d549c6e11aecf9a1c5c32b1e8c3ab14ac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(9,1073813542,18,0x10e9d3af5eaddbafa268f8578f1ad83340870a498939244a1f0ba342a644e1f08e2951c6d2470d4e224617428d72da48e17068c1c4c39b140c80208e6d449c2267248943e174685544c11b140cf4e5e8e21c35f8f3b56452a248e1a5c491c27294913708d401043912e4c3b34d83147274c9f2d5eb467d2387c2bc78eb1e74c2584c2010d0e046a74a40a8fb8aa585e9d39b48fa585a9d282252456214804261c90a044e3c31faf223549223610d52489d8578f1c802087429d187664f9a8902edda4dc54b691b86aa4d230ba146978e1e35c897260cdd7d1347c2bc78da5f487c3bd291186ea522b08a5e387ef4a46e11ae44bb34e4c193e21a9d6870a6932c2616850240bf3ec36c248e130da2691879a9b470897429d1834f4e0d7264eeeda48e1ddf552c2e4e99ddb491c2e4c98a9f551c3bd489186da91270897a35e9c3aeccba306b7b922b0ba3428f884e3d30e6c513040c58a9b231923b124714061893755123b0b52a76948e3708d5025418282050e9491d8872456299238ac2385201012340a8ec42202a102874eaa648ec23a453b6fa48938754912709d6e54fdfedf491c2dca9f7274c9112e8dba3029008086a24e992284c34e644a13091746cd201029b9598ec54d238a130ba346e644e1309140205372a3823628dcf964e3d3862e1e3c7af5ecd9b49c5654181025e8d3bde2fab85e9d3254fd5b7be2fab877c6d570bd1a74fe2ae2c6d54fc2f46bd3e74c956c5191a2cccd8f0cccba30ecc893),(9,1074335782,27,0x4381125cb8d67fb9b2b09db9b58ac37369158491993bdca15877b9c2b09cb9954ac395cb15877b922b09268708957e74caf1a7f2b9b5b0f195cb6133be572d84fba2468b495e36b57c52c5d36a2587871b4b09c6a748952577899c6f09cfed99bc274b2f1a6579f5468728309cb8f152e34acad696c3936d2d854995e7c6ddbb75d992a7f8b5c270d57244cb42a72d6cf270b932fcf9dbb75a1538b4ea932bcf8d2468b5dbae36713878b5c3b0996858a9cb5b389c2e4c9d5e7d78d1ca0c272e3d40a12525cb50284a71e18448932e449eae6cac2bcf993121d1834bc70f1a2a54bb66389c2bc68f1d3e7d648ac44b798a1f096ad61b34a270fae1a5613273aa0d2b09828915889372cdcabf3a5cf8db6b289c3756d958579f1a9cb8fad5a66ce2b0cc7144e198e34ac235f9d6e54fa71e5ca753245612531c50986c4cc1c56130d0e14ae6289c2bc68f2c3ab569f65f9dc91289c245d996e54fcfca65cec394c71b85a9d2a37298e270bb32dca9f1c9c7ba305ca4f9f94c51385d993e36eae62b08f746329b10e2ce891a14265ca9f3eb2428915889262c9cb9f1b3eb272e90a262ce890d34284a71e987064020207911e3cf9e68d8acd289a36122ecc967e74f8d9f35f9d3f55271b846cfaa938dc235d9f3438b86563d00410ac52b128c38b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(9,150995126,18,0x4087468cd9b429b2962aa9652c269b162e5078c2b4b3886d0a34da972a50e999b36eddbb3921b13492236135a3888d85a142c1ab3f2ef0a243620cf8d3e2c78f9c2b3baa594b0d54b2961347a96521b0869d4b288d8696551b0956c5db140d4ccca3869999570956c19b176c50f16337579f587171e1c3c65dbb4a26918560c3e72944d230dda5134bc2bc79f587160e1856964d230dca59512c339b062c51948d2f0d2f329615e7c7d23620d529999570b60cd8b956c50b1e587160e18646d4a93a74ee6d446c2187ac1a32647157fb9a91c27db170c3a7360cf873c1878e16e75c11c252a54af9d2ba384bbd3e70b6b8528e129530a54470947a7de9c1a66b54aef4f9c3d3a74ee6d446c2b46861e3274ee6d991c2b468f18d831ee6a991c3cd4923879a9a4709a6c7830ebd7a999a5b0d54b4461aa968bc2b878c0c6874cf2998cc232aa664b0be3439b063cf4fbd38f46992cd4bb52854e91bd7a72b1ea061c2dd258a7360cac7a81858f2a1ca8d0a9b4794714ee6a491c3cd588d352ed4a0e2a454993aa46ab1ea062814245d0ab5e8debd5aa6941b0aa1418d0e992e5a8122873f1fe298861e7a34c9faf45e993ef0f3c1870ed6972d409153a5a81231e5122b0ba342a774aa4561746853c18f0e9c1e7af5eddf546c2f4e9c3f2e5a81229e5121b0cb99b2aa0d8569d1aa060935b5ca0d8454ad953c6c2f8f9adae546c229e0c7874e0f3c1a5cbb9771655530993d338a9d86c7151b086eac552c2f8d1e397ada9a5309af2d994c2b831ee6db09c2f4cbc3c70edcbabcfa9327aff562a9617c694993cbcf9c5a7468f137badd44b0f5bd8961387e5ae1ea049e546854b502540a587060e2b3a74e503050fbf7aad933a7e1b2664fc36d931f84499b26c434eb42a707d5a3bccca98779943b0a81425e8d7a70c9dde6c454fdeabe6f32984eef3622a7d61c18c8d0e6c19b1e2c51991665d18b2622ad58746a5ebd5aa6971b0aa1418d0e992242b122877ebe21ef061e7a34e547a70fce9d3958f1432664e2f0c8ea664cc3d6933384e5f4ccce11a3054c762b6638cc3a5b31d84e0c562948d132158a562578d1ec8d0e6c19b1e2c645b3265cec3a75a448562454e90ac48f79748ac2e8d0a9dd2a91585d1a14fc7bf3a7c61ebd7b47151b0bd3a7ce4890ac48a797486c3227ecbaa3615a746ab1e24d6d72e361152b654c1b0be386b6b951b08a7e3df9d3e30f069122e5dc5954cc264f4ce2a761d1c546c21bad154b0be3478e5eb6a68cc26bcb66330ae0c7b9d2d270bd32f0f1c3b72ef57aa9617c68fa9327961c5a7468c137bad174b0f5a5e9613e7242e18ac49e5468548562558a5e7c78eb972f3234dcf9d197991ad26c439b066e7ce363c58b8bb35bac55270b2347918b138ab88cd6948c5f58aa561462c5323478eb22cccb932ac0a302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(9,150997046,6,0x43811eb57c533c6c35a65c99836118d0e1e3e54a0f94d0d8a448c9a246c3962d0d84c891878d14362c9a286c3327ce7943611ef8f9ccae286c230f1a145e3d65c787c8b5954d0d84d2e3cb878cad22f5e70a246c3a9448d84edf6143611a7da153993448d8726941b0e563436139962d0d84a8d3424a2e3cb87ae1828b8e8f2a42e183b24ca1b0ae1c287dac90286c37327102b09c5c3070a6c79b956c50bc7c9ac593498d8570e3d92650d8570e143f26b155690286c37170c1da64d2184e1d6e7c5363cdcab6285cd16ab6715491b089af1eb3f3c3cf9dc55c55de9f3a64ab028ccbb22c4abd593223ad1e306f24e28eb478d12758996050b312accbb024448508f42bd7bd79f6951b0bee2a361503053d3a70d6caa8361d95486c2f8d3c1871f9d3d52890d86ca921b09c5c32a6941b0d953436138bc6ae186970a5c7871f2ad8b141eccb928f42bd7ad4aed2a1a361a9a506c2a0509f2e506c2306b132d4ebe3868f565c7871f2b5ed655343613579c3ca1b0ea7943613b65250d8469cc9a3c6c3952d0d8469a502540c156aa6b11a5c2871fbf71f3cc1b0ef4be36150246ae1c318993ed4eb43855b1e2c507b32ecc9114040413a74e057af5aa4e7d5486c2f0e8c7c38e749621479f4b16d83e9613cd4e94ad51f1c3d83ea258707d21b0e17be9611c736c1f4b09e6a74a1a3e56fce9ca060a3ed8f261cd8a1610c0812229c7a72e8c987),(9,150997286,30,0x102244a9521aa362c55406c2cc91762449957874e438f71e60d872ba91b0ad12b4e8dbaa686c26b2b8a1b08a1ed8b936c48b53a6c09114e3d1934e5c3ae1c30310a1421d6a95276754c9611dd25885271e71a9da939d0a4e3df0e38d4e9a6e7ca97ab52bbe3e72a577a7ce193b3a775324661eb4992c273a9954b0ad3a3478ce8ac42a74eaa63ccc355332b856895a7468f18e853e3ef8e1a2b53aaa64b0f536214f8f957c71f1a1cd8b96a93938f483122b10aa95df1f389061a2a98b272e987060ecc9922280804814e34c995679a3629db1a50d845093f3ae78d85f9f1e5da151af0e9cf24306c2f0e0c8f326bc3a736a941b0ed65436139b6350d84a8dcaa686c26970a2eb87ae18383230e4d81260448478d0e83322cc9131c5e94eeaa992c23ba4b10a9d5f6aa64b0977c7df1c1ce851a248c987481920c4040247a68c9876c49b066c5cb14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(9,151519526,15,0x438902254a95af4ee34361345f1b951b0d6ba75c6c2fcf976049899227af3d3ef0f1d3856a5ccae306c2d891ebd53460d84d5d6983613c74adaa9a306c26af55c55306c254fb62ec08b2344ae3cc1b0be3e78e5dbb8d2a8d874ca91b0b02444e155e7e9671654b236160488995a746965c386100d42854b9523b62ed83163c5674d5e3474db2970dc234f469d1db173c59206583861caf1e72418d8f261c18b7faae8e16a56a352ad8b1e2f3a724181978e7e7978d3e7491140402408d1ad445c30f65562345875a686c46a659af4ceb8d84b9da46c46579f1b74860d85e1c187ad363d954d0d84d16b4b8f54d625c78d0e0cc093022423ce9b6bfa923b092fea68ec26bfd6a5f0b52a78eaf1abcf8e2e90324188080428ac52b122eb56ad0254bea6489c2bc6895e7d20c1dd258854e9754c9138578d12bcfbe3839d0a4830d04604091e2912044ab6bcc962b08af32696c26bccad330ad1a78eb42ac08b024d0e1420328509d2a5cea931e6138568d2af8e0c12f8f9a3dd4c91586658a130ccb2256199644ac3bccb1584a99996289c226e2d3ab0e0d18e8f1a14488ce9d33a99e2b0af3e35b12994329912b0b42a446b624f8f9a147920c6870a202176fdd7c70f15a1424cbb9338b0984e2e1828cdb32c4e113d4c90985f1a5c30f122333b8af4ceb476175a656c3a146741208a989338c96b33a8e1222ad99d2708935ff933b84f194831a156870a1d5e7d0105e347042c9cba70c8c587),(9,553648310,11,0x53a7029dbb76af2a1c2a6d2ca45e1502863f1e7a94b10d5224c9f9d3a77f52e9617e7c7a81230f54d24361daa486c278354d2e961a9f692c2bc79fa97c551f1c6a50abe3e7872a146a74e503055aaa6c46950a1cd83363cd8a162e21810244644e9d3a92436274689506c51b122c18f0ca57aa48e230de58706554a46e11a7ebf552e9612fd5f52584f9eaa648ec3d5532584f50bf7d4fa584fb62e45b146c783162546a4715fa1ce752384935285e93e2ce891e2a45d99767cd0e404158f10ac52b126d193),(9,553650230,6,0x10e3d7af432c55430b2244283624d0814a17db1e666ca3324c48112a5abd6bddbea8d859916440d12546c54206caa4361ef6546c268412c554c6c2c09102942979da83617c70d146649890626489e2b6b27da1b09ab4f9430185910bcfb850d84e281820532344ad4c7c72e2b10c9949a50d854091af8e28182053e34d891e2d6bba9f6b09a5c2971e1d42b5abcb2050d85a14388042e1c28b3f3cecd1066499917664d9f1f42534362912326891b0e2d32361322461e3450d8b268a1b0cf9cf286c23fbc8a1b09f3c6855acaa686c26ad5fc9f686c27cd2e3cb87ae182875a6c7b26b15fca7690c23c5363cdcf9a6c51b952cccda010419926644b93a74e053af7db1e2d5eb54e95486c2f871ce92c428f60fa4361c2f7d2c23badb04b09e295b0a9f4b0ba1451d1e345674e50305363c987362858f9b10c0812229cba3269c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(9,553648550,27,0x10e855ad962aa184b15ad5a514362153ffc8f1b08f767cd1ead2d70a5c3d70c3c3835eb57a26f93e5615c3c379be456118ecc8e147e2360d2bac8c2b08a96b852e1ef8f8e6c1861e6872fde892f2a9a270895c2837994cb615c1860e1f11b06f32c430f3438eccbb3e69a152c51997401083324cc893813a74ea9529f4aa43617468952a7fd4b8d85d9f2e698122254e783627870a1e9d4db176c49b143c5830cb54a9c46c19b142ef8f963d12253a97486c37d490d84fb62c5d71e0cc088c605095fa712a5f154baa3612a198146458956e72a9ac2598146048897a751f1c7c5981422e891e7665d9f343884e9c9030ca542a54b2a712c2b061c2a46a9923b0a41890314a154c91d87aaa64b09e2354c91d85b1e28983162546a47150e6a551c3ce752384bba3c4abb42cd4b942a45d99767cd0e404022b14ac4ab1e8c98b),(9,553650470,23,0x10e044a6c0930225084ea142754a93d60d38dcf956c58f122290a0ca55a854b79ccda584db73e5489ebd7cc91d84fdbda66d2c26f6be64b09f3c90614aa648ec351f1c3d54c91d8520c295afccfa47613ee8da41851d1e1468951a17f5ce64709b6c7896b3622845b956e7cb0e40402271e9c307a112254c55406c256d363d53271a4309c6e7db1e34dca96181a35ad72686c26ad1436215b6b90d84d1ebd3f19cf1b08f3cdcf95b5ae4d0d84d6dad43615c2970f5c30f5bc6a686c3962d0d8571e146af6d8b23613cd0e196e7ca8e0d69b1e8d1e254d625c2860f1cdcfb63c69a156c18b14666d00420cc933228c393),(9,554172710,18,0x40872e5cb9d3920c0dd1588f753245614c1873a342849bad5a524562156fa99b4b09b5e7c724192dd0a746cd1e2942a4ce2c8e1b7cccda384dbe3e78e5499c591c32a64912b08a7c69f1f3c70cef32cae1de6544c3e6f32b877d265709c187b7996570ef32a9617c68f2f1a7ca919c906363c5285fb933988e4cdac961b6a996c2b851a587061ba9bcca8984abe38b861e237afcbaa6389c225d0a3669a1c4831b1e28bc6af3e38b272e9c30f0f1e3d4a152738962a9cc4a851a1db3890d876b1c4b08ed9c486c2f871a3c708956c58ba41890a06b51aa50712446c2e2a90d8677121b0972a44e241890a068ffd4ba584baf3eb830e3d6a3b62ed83362878b469d1db173c5a754a9c486c271b163c90624281afd4d2e961a133470986daa66b08c22d8a260c58bc7fea5d2c25d70c7c597063cbc6af3e38d2b14ac4ab363d1871612244875151b162a983619f3f17151b0ed8aa3613c34fe33aa3611f88d88c9c2e56a47a98b8a8d84a9738b8f2e1e3aac7bdbe2a8d84fb234d8f2e1c3cab62e585d5972f9c5527089c55c464d954e5d38f462c3b022303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(9,1090519222,27,0x40872ab6532c5612c50d8bac8a1b0960d5b29962b096913e63ee144e1eb9289c274e1feb1289c266b57eaf286c27fac4a1b09529d6451387acb12b0992c3570f12b86061c2ab56935f2c491b095767c4bb3250349c89c594cb13865c85a307cfbf92c813879c9d270b438537cb1270953ab860e3ca246c2b870f14186bb3e25d992c699976649991272158a562519316421d06649991274a7553247611c90d8baa921b08e0d3aa9923b08ea13a7f49223617664ff54a43611a33aa92470f55248e1eaaa52c264a8e6c5c8b62818b129d3a8cfaa9446c235d9f22ecc8c0d46a47155322761a741a942f52488d86fd489c461e6a751c2b0e0cbeaa51c234eb6285974911b0b62c5c9062aecf91766471a563d58a56251931680808),(9,1090521142,23,0x10e74e814e9b0224a9753365616e7cb74562246e9d3ad94cb1584b1b60508d3746d811645891a20a040a194a9d3acc0a1136804108091d8ba9923b08aaa648ec2a050caa648ec2a851a114ead19152475324561746852c1a706391264ef53369619122a98e270df54c7611a304ba1469b9f2ac0a1b6045008204aedfbb76670e370ac1870c9b1b469d3a3ff53378591a32c0a12364264716b32c8e1604885381ad3323844302049c89726cceb3622844eb73edca961c9c3271e1e859b33244c9ee2071385c4091b0866e58fdae204e11f1f6d491b0867573c9c2fcfae0c3da156858a1c143a7c7b4c246c369a2711a5c29b961c19b953f6938878c911ca1b1345123613551c4091b09cdb5246c2507648144e1c9a409c269b142d8a048d85b966a50a865a3c52d1834e89b53244cc5c64ac2f4e9c12363e37143610d1b2c6e2b096b8ac41878cbbde2c9584fc8993ed3ca2708f7a7ce098eb832e1e30ee34b2561c5940ac38b269586ed8e3256138bcf8fc6864ac230a09c5740ac396281584b79ae256128f4e3d3e7468e15de58b584d5f9ef469dc59c58b2aa186362c9e4e19178882392017200138f2c5a6709a14b460d6870714c67646c2184ff8a07e16a51e8d3a3db9f6e58a99402083336cc933228c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(9,1090519462,27,0x1021cb952eb44b66589c2b468c2d12655e6d246c275a153955c9d98d0e15335f16c91b0e05a75a1c325579f1b32aad3a35a1c6854b145c3030f1c2637592c5612c50d8bac8a1b0960d5b29962b0969713a2891b0d7eaf286c27fac4a1b0951b32af9d645613a35a1c6854b1412b87ae181870aad5abe58aa361f32c46c275a1c2aecfbb3250344abe64ead84eb438d0a94972ee3ca1b0ae1c3c5644e296d2c81386aad3ad0a945a307cf89579c9d2709d6871a1528b860e3ca246c2b870f1434486767dd992c699976649991274e252a712a4d6a74acf9afce9f394a260d85c44d1b0eb4a23613a7296cd1b0b53adcf95a94b868d85c9d38c4a991b379d6a470b932d4a9dbeaa51c37d549b85a9d2ab0e545871895323470c2e583302846244a7d6c90d85b162e3033028c08929d3a7d7aa95c6c25eaa5a1b0b224586bb3eecc8c0d12253604981128329d3daa5c6c25d916254e254d2e3619bce553584edf552d611a58630285d8122219d9f766471a563d58a562519316421d06649991274a7553247611d42a549d53891d847241870a91485034eaa648ec23a72418987062c4a74e4830351a91c554c89d866d289c6e11a906062aecf91766471a563d58a56251931680804),(9,1090521382,7,0x14e9c0a75ebd69c906271e987069d54c91d8472418d0e353a90314e92c428f959dd4cb258521419d553258477532456114983169d3ab5532c8e1aa6595c3e5532d84ee954cb6139bd532d84f952c90a0f19527271e9061548513160d5b0aa64b094aa6c4593061ce851a36118102446240894d8126044a10193a8509c9158ba9922b096a97da9d6e7cad49eb069c6e7db952ce8d9a14488a42832950a96f399b4b09b6e7ca91da648ec290614aa648ec34eddf997491c2d4a9d337cc92385b953e45d1b1468951991c542a3889c2615830e12a775a1c7274db62450c916e55b9f2c39010089c7a70c5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(9,1091043622,20,0x1021cb972e7cf9af9848f86ab42a7170619139b491f08c99cb6513840002e066f045132719a6854e262cb86063b75b957e74b9f1dd3651386344f32509c3e6589384aad3ab0e0c1d91448d86ad7e72bc9c27cee2a9a4e1e72c49c275a1c2ab860e4e5c35df39c89c275a1c6854b1a1b5624ff31309c33fac4a270bb347da16383a3759625619edcf9a2d77cc6f530b72c7d61c1c346270c5e24c997ef7d53709f1a393970d5a34feb16cac3608910b2016201138cd0d6e7c717f31915c29cb8618d0e342c55c9d322849b0f1e3cf9f676a4d1b0ab126e91b129126666d21836118f4e3d32fcd9d3e36d4ddaa906c2336aa91b08d5624de553436135376a4d1b08d5c31589546959b1439b162e19187170e256ab95ab198568df32c468eb438d0a96189c3272e1ed46686c41b26b116a9ac438d2b14ac4ab368c38b1ec093022421c78f3ad6d5247616c5894dfea68ec27579f34bc68e5629589566cb8f173a75bb72e65248ac449a16382578d327e852ea658ac2588f4562246eb4b48f289c3328a24e222d0a9c3f3123ca270f69144e13ed0a9c337d69d5e7c689746c94cbb2fff262b09b5a24eaf3e35a1c6854b1a4e5c50f972e5cde66389c276c98e2708da132471585d1a24e48b93a64509375abdbea66d2c26eec9f31992c266d992270896a44eb43868aaf1a493975e7c7ddbb76c98e370af1e7cc8d972e63b17331c4e172645093733b8a5db33a4e113ff933b84d994e5d78d5e7c79d6871a152c3918b0e906240c80804),(9,1610612918,11,0x53a7029d4a16ea3838694093142a38386148932597512470b62c5285ba96db9f2ce0e1aa96db9f2ce0e38346540c502940930d4a152e21810244644da142858b13dd9f5838e1ab13dd9f5838e3b3464a1222a0c0c9d55271b84751b0b0e2830468585871d9a22a0c19583860d563d01010ac52b126d193),(9,1610614838,24,0x1029d5ad962b2b84b15ad6491b14c9050d8853834727be6123619450d885383471b953eb478c1a2651436214e0d19b33243851236114e0d1c9f6be48d84fae1e3241a512361c8d246c26970f155315491b095587168f18344daa8e0e62a943612a29c1a323835ab7332c4c2b08c91332c4d2b0ff9625611e344f99625611839c1c32dcf8a6e56ce44e29131638d270cd1948c482e4a224e30d94cb13857061e3854f8f954d138570a0c3968f1835b9f70704b72ae0c9a2cccd97605118726c093022421d3a74f96d2470ba34e4c9b24466ceaa938dc2386a71e5c3c78f5ebd0546c5b3ea8d8599b284a852a9f686c2ccd9a6264a332444a9fa142d6553436134ccd942341b14664591a245a950b4ccd912d66879552ce128e0e554b26e11a6599b6644950b2ccd92a1534a0d87ccaa6b09628ccdb32445c1c7064d0e0c3e83324cc897461c9a814a04a81880808),(9,1610615078,23,0x43a15225ab751c1c3262a64e348617060e1a6e7c316b36b2c5a6709a32c0c148d66de58aa36134c0a18c46c5127d458706ae1e336c591b0b030507190cdcb373e5599b401083324cc89381129b024c0894213a7d4a8dca9658712141a3295bfe66d2c26ea9923b0d3b74265d2470b52a50cba3045d1b1468951a151c44e130ac187096b3622845b952c3a954a3b6a923848946e549372c7d010089c7a70c8c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(9,1611137318,24,0x1022448752a79962ae12c56cc79f3ea0119514ccce0ac24e32d8d4a8d85b962a7c752b9a361a55346c2572a4d1b0965838697563d58a376959b56284b834e0c9c172e5da6144e19773651385c99372dd1b343570e142538f462c38c0cc0a3024c0890871e3ce8d4285aba27e1fed44fc3fdb49f84c9522492142c32d7f52e961fea992c25897f534761a9748ec3fd531d84b12ffcb6ac2b0e0c343a759d695d1c36ffaa94709a2a468548d43ca584b0f9dd54e13448b152290a2c386462f1c36746a15285ac248e1d6da91c26b5b69470992271b952490a1618bc72f1a7d59b2eac52b123e850a95264761544dc2c2a91b86aa553709a566d79f32ac52b123c6a61cd8b962b523d7718491c353ee2384d2b374b892385c1a32ac4af1a7d58a1e987362e5a730922361a5c486c265c48d1b08d566d5891f654e258474d48dc43558f566d5891553890d86ca9c4b08e7428d47d1c551c3a52e2b84cd2e2a6e11aacdab12ac50f4c39b172c54e122290a2418185cb972e97532c5612dd15889753365615e7c73a346d3971e2a5cba3cdaa9384af24e223ff2d938579f1ae4c9b4e5c7d0612289c2e8d12449c4c22513865f36a24e11ee891ae49c46ca91a1d2451385d1a24e48999d6faadb2b09b5e7e8728944e172648ba24687d931c6e15e3c750a8c2251385c992a45214587168f583860d14265cf972e82429d158891b96e8d9a12345271e98724181918b0e80804),(9,1085590,31,0x43a74e9c0b166ceb5348e17e79a953aa0509354a459186d6d4b29617e75b163c2aaa4b230aa146a93713289a2e16a542bd3a3548933824897870a912f09ac2948bc2e0d19502940930218102444bc8b1469248e2bb4a489b846f38248e13b9e092384b96c1f491c3d6092384f738248e13b9e092384bef8248e16e5cb152444c20202158a76695897664d8b972e058b36727da270d87c70f3ed2c4e17c78b332ec4a9d604889ab58bec9586c3d387599725de58a185912358becab85b977a74ab12266dd9f32a09c2e0e3a3c74d6343e561f31a0ac2e0e1e7275c1a32c0930226082810284d0b1265574144e11424c20104199276699917665997368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(9,1087510,27,0x43814e9b02446448b14eb6532c4e12ce8f56956449c259d1eace8f372cd4e951a45d12354eae32aa5612ae4ed595548ac255c9daae4eb72ad8f161ce8d127244c8a134d8126044c270c9c297214e9d8af5ea996470d5b1f54e2384e1d4e143548e21ce851f7478b4eb154ae2384e270a1aa3b1549227614c5830e7479d0a2a6a6d29222e1a66445c25abd6b1ed2e2584e1e3f62999c4b09c2d7dd1e767cd154e182d26e2af4a489b85d9a3e94a851ae4eb9126706d2470ba34e4c982446850cdb491c339d1ea91c439d0ace5491c2dcb153535c9dce994dc235c8932488d1a583692384952aa6591c2e8f167448d4d94dc435a9d2a46851a65552c2e4eb72c5493922e0d195029409309c3270a5d010101e8478f5ebd8ab6b258a1708a7e78e987664fd7767cd16b196280d872c55430c8cb1409c225d9f3a58d56af6715491b0897e74f9eb3962a93844e58b6b61ff2c5bc27b7cb15b0bf3c7ce96ace8f658acae1f32c56c2e0e1d767dd1e2c68c57cb1590c3232c55430b93a24f658acae1f32c55c2e0e1e7274c16767dd9a3254305402083324cc8b32e8c393),(9,1609750,7,0x102448932e4e329a561aa9cba52a15c9d1ac0938346d8113260548952e51c4e2ac9cba62c19d1e1d2b298e270d64e5d3160ce8f0e1ac08b8326d8123462c58b366de56a24e17a54fb02446d271053b956e1385d1e7448d9cb166dbd3e772adc270ba3ce891b3834d55ab8da513871b4a270e36cc4e11c6b1b4a270f78da4e134f4e1fb77b19a53b08effcc65c279e9c34f4f8d4e19c9b3a5eae36922e15a34ea72e171955270e36ca4e13b8cb886e36aa4e14e5f1b711d4a34295b55eb55ac9c3057c70f1fad7729573708def2b8ac2f871f3c9c3270a5eff7be4fe13f7eebe3879b9f2e59c9d6254d3024e4d91336e86ca2709bb395b41384eba366add0d944e137672a25270ad0a75d1b3436d637505613d6b1a262b0ae0c7873936e0d1960498113028490974284bb161c4b15f71b491c2dca97ddf712c2dcb9f2dd38da586e7122b0be1cfcb9fe9c6d2c2f8f963ce4e9c32e8d1b2445418154284bb161c4715f71b491c2dcb17ddf711c2dcb9f2bcb8da386d711270bd1afcb9fe5c6d1c2f4f953ae8f1c34e4c9b244541850284a0202118b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(9,1085830,18,0x10e053a76edd9c1f611c383ee2384e3a3c6355d2470eb3222616c18b6a8e20afcf1d3f66de0fa48e16e59d1e3e61a9d2a6addac1f612c383ee2584e393a6365d2470ed2a42616a14aec9620cfce9e3f6ade0fa48e16e55c9d3e61b1e2d7f65d2470b62c7ae70fb88e139b2e92385b163c7f5a57470f7ad28e13f4ca89b846b9136d288b875a710d722429d9b7ea9574b0b62c7bbaa54b0b72c7ea95a3b0dd7c70f4afb47617c78f8e56284ca6e252246b50ad4e95c2aa4bc2e85391260d192e468d8c18491c2608deafb52ba584b9e767ccd1b183092384c119b7675332a961a66792c34cce2584e393045b173d4cc91d847240c542d07261c913b49b8a8d29226e12294a85a2f4ab922746bb3e64b51b35f3a9747097767ebd8aa5711c2d429c2ce8f3b3ed4b953ae8c117664d2b14ac49b094e9d9b5b52ba585b163cac53b3eecd1956258182e6d811401080b972e050b76eae2faa5612ae4e9f32e8d18096eadbb557cc4a170857a719163c7cedab6fb2a9585e9d3e799162a80230306591a20284b32ecc8b3368c593),(9,1151110,17,0x43a74eddbb37645d7dc440c2fb889b8757dc4708508e8f1c30ac52910344eaba48e189acc889842360c5b5471057e78e9a3f2242e9625d2440c2fae9238765d24709e08e4e9fb6fa48818667d2470b60c11b1e7274f967468c0a8bad288b842d26e2d6944dc2775a51170851a8020890e4c2b14a4409336eddf91b54ba58443a30e85362c78d19b77bd7dc4b09c89b4a9098426c9620c78cd9b2fa48818657d247084747940830ac50989b3e90d843772be96109238daa4b0887429d187c70f1934dcb1f6a75a852a5c9488a89b8a25289a361aa944dc23831d1a88b8a944d170eb4a22e13a342c49b4ebde7a71f9e7668fb69223616d244ec23aa4481b0ba3152271185d181c6b7491230f3ba48e130ecd1f6c78b126a5ced32a26e11a1acd3aec2488b85c491170f49222e13c7294913708d3eda488b8774911709fa5244dc234b3a3448c353ad4b852b6a6d29102e10ae4ed291a46172746927669c9832802085629589362e5cb816eb5bad71448d8570e3c7c35bc9f589c2f8f1f2c6ad56aae4ea40a1aff7be4fe13ee4e9634e4c312a6599708a040a12ccda316cc913),(9,1087750,31,0x40871e3d7ab95b20b872a64170ad12f4c8d3ac8916c647d5c38db20b85e8d3b5b19151b0bf3a7b7cb1930967669992378c8fab85e9d766cc95af6bbca41709a6061899666cb3024c4a910c162c69e4185c219b960adcab324cc897274e9b024462270c9c297464c390871e3a40c1683324cc897274e9d3af322389853062d365551270b93226c612b08e130f4e5b2a24e112e4c9d94dc4aa269385c9912f4e8d2b5eeeb6cc8e13a946d33248e17669c98722528d7274c9648192950a6c911a349247159d52444c277049113098cd2444c26cd5ad92444c27b049113098cd2444c26fb491130bb3668c926e588b72a9c3270a5d1930e80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(9,1609990,9,0x4381122d5ab5eb58f32449c269f9b3cf4e1fb59225138454be72449c26ee44a2708a4c38d167264eb030c09111aa938b1b552709dc65549c2371571636aa4e17a34e99ad2e565712361346ee2710a976b2a9b270be3e68dae1438f5adf2289c22b22711a2cc0c30255ae9491b0cbb595529384d1b5c2871edf2949c25981860486b13244aa72e1aeddad8daa938581125b9388b1f2b69388ee36922e1c6d549c256edae122e138c0c312a471b49170e36e22ae489d3356b5ab5956b1584d8ac96c575f1f7c70f1a6060b30244569d4a546a72e9c30521468505491c4c32a448985b962e48c15449c52a248984a91a1425a4512261746853936609509775c4491309c48a244c37257091309c7478d1572745393649c982266855a146ab93a64c17252a248986544d130b93a648d69521c4c24a694713096ad4285296e853a3668c353a44f4a962972a450986548e1308e747855e952384c239d1e36689373edcb172a365caad41d183d7a858712449c27254912709522e8c3b327dd1e2468dd648ac57ae7d22b0ba367cd12b8ac541d187448d1e149cba62c98706aa8938aedafa24e1726cf99229cbda4e2a0e4c392264ea52a903251a15010081ed5a816a347daa48ec25c747481764b1170c7ad476c5db063c5823020609468f1a747a1954ba385a9522f8fb6245cf164040284811e2c5cb1a86c3954d0d8581822a4c951a5f2aa41b085b3c6350d84cb022c0c128b1f2a9a1b0b63c5c6e55483610ac8916211e850a97446c352248d86544d1b08d6a74ab932608ed52436125428655348e17264c116c79b122c5d0104814206a8ec5032a9a3b0d4d1c361606191624423d0a9ac553489d85c9930476a923b0924040ba62c902840d5ea5f1468f6d4b9d8528d0a136a971b0d0f36a97c261010481426d5622418a977c59f1f7c70f0e34acda30eac50b),(9,1153030,29,0x10e9d3a75ebb6b248e19c89d8873a146a045bd4a26918402a000e6b1108f271897461d0a34f4e261c344270a982062cfcf1f6d2c4da488f86f261cd8f062d79e9cddb491c259f9e3f22254922361bdbd489186da91270897a34ff15388e13858344a9244ec298b061c802087461d0a7478d350a55c992444d878f1e05b20c2e1af6c8f8b86d916170b324ecc9bb64185c2f873f367ad171093e5b1b64170b522569906170d7a64585c34c8f8b8599b25e5320b84f3d387cb59f31a64c2f4e186a44ad77a7de9532b448d10902060a8c3938712ddba721c897260899357a66ce1308e9121d0a31fb64898449a90e44b93067f6f1487429d183521c897260c9e375af4c91c2611d4f5491130917e6cd126e59f9e6e54fa010113864e143dab56bc2b178c62f3160ac2647281029e1c307a3568f1a448f32b49c2b468915e6551d85d0a30f8e0e0a790080966cc08b96369384aa40be64c138725c91b0b4b9c4e1ca85c9c22873d3ef4abc3c712051a114083027bcb15f0c5c6d9c5c215e8d7e78fc5bdded96384f201011e8d7a71a856e7ca990d163c5bd67271a270e51122d48064002ce3ba8289c228c097a64e261c350086c78304b36ba48b8568d13deb96384c856e7db952c69992664599b461c997)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(9,1675270,27,0x10e044ab562cb75b44dc372268d877b91370963f73889b84e5c8e23cda38ac3d387d51a1ca0c0a6d1c55f247172eb68e1e1c6d1c27130e6c789163562f648e2c048b735227611cfcf1a7a70fa830a05091a76ab93a648d9b2a0c09938caa9b846e36aa4e1c656d5c2f4f8d506140a127715714bbd8dd88f5e5c7951a1c29e9c7261e9f7a35c893a664caaa26e195b44dc2f4f9d1b2ad36922761d9b491c279316243aeb8aa24e139cda89384ecaaa26e1e656d1c2f4f9d1a6941850284cda6554dc235c9d7261c893244aa72e1ab568d2de6d23b0da91c2e1ded48ec254fdae24761396a588eb6962b0f8e1f52646a83025b4b157c52c5d3cda587871b4b09c4a35a9d2254cd8bb8a58b0112bd5291b846bf3a65f1c3ea0c28122871eace8f1a256ad28302a56532c7611d95cb1587299b5b0be3e39418502451ec96c52eee56e23b7569d52646897c71d187c7df0e7428f1a9532c91d8666d23b0be3e78749b2da489b8756d24709d4a5488dbce2c91584e757245613d32c91d87a99b4b0be3e78752ca46e1a5244dc2471a5b4b0b922f4f9d4a546995061409153aa9963b08e7479d187428d122c9cba70c1444991224e329a2617245c9d32625371497a64e9514365489594c70985d127478d1898ec529f1a3c58736512261cab244c2e891aae8244c262b9491308daae4ee35ca2612ae4899142655e4c5ae2b11eac9cbba3c98b3a24685261c1a4dd4a56d2711daa9cbb93a94ab922644a51a9030540202079116245c6954dc31e944d230dda5b44dc2e0d1ca51346c2dcb1f305c8d26e2331ffc69370b5225de9f7a64e950c36346caa58ec31ea48e230dea9b48ec2e0c9ca92385c2dca9f305c954762351ffcaa3b0b6245df1f7c68f161d5ebd5b64205c36c8b0b86d9121709230ecd3f3c751171117664f96917185c394f20b85b122c5ebc840c2e1ad74830b84f18486c449d9a7664fcf20c2e12f8c830b864446170d320c2e132d4e919e4185c25cb635482e1aa4445c355320b84cb53ad4b91bb6d520b84ebb3eecc9a1c569906170d7a64346c2f4e9f2b4cf20d84bd3210361a64346c34c830b871a641b0953a6299111b0912d55321186aa64370d54c82e1c6aa64c254ed54c88e12262aa64230d54c87617478c3b3e6875ab54c89118491ec6990dc2e48b93a61d9f7668c8d0c1500410ac52b128c38b),(9,536907926,23,0x10e050a1417512470b52ad8b14244695ba5948bc36a95d22f0f94a45e17070f9e22668f39a48e1234295d44b0f94a89617070a947244c9bb5439cd2470b93245b1436d8f162546a6b5288e128e0e548e21d42a4912f0db6e7cb3838e8d926a50a917064d2814a0498112242b14269b024c0898402080b972e05ab7532c682b0967071814b6dcf953262ce58b2861cb1699c3962ca9878cb16709c3c532c5a670ff962ce13cdcf9533598147479c19316f2c5a670ff962ce13ce0c196e7db952c69992664482810284b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(9,536909846,28,0x102850a10ec57a74cada58657dc4b0d32a43e1a65486c219f0e3c91b8869f7225a8536575512470b52a5ccd7a75df712470bb327dd1e36575512470b52a5cd58a75fe7dc4709f366a9d77dc491c2ecd1f3665b1e6855b172c1d9932444a51a56f96d24709b2446859666c95a666d992228c3935025c195029c1a3022448874e9b02446956a6e8d9e355ae7122b0cce245611ce8d1e6050955d26716c3a4ce1585f1a3cc09116e55a142c9c3270a5c3c7b45c58da48b858912b1ebe2e2a3616245a142b6ae2b12e1c7b27313428f8f1a6448b061a16d59e32c59c264d3336cc933225d18726284d3b566d5d4144e1b6f8f8e1424f56aba658ab84a96665cdb8328c393604581270698143080410),(9,537432086,18,0x102850b1625d2c96461766c5cb746d50b152dc9b522d40a1268cd8b32ea711230ba3c2dd0a372e1b8a248e1e66711c2d83362e583ba3c6e2a30f6a3882a91aacd8b502849a972d44910f0b6a248e1714491c3d2892384f1fd54491c25c3b89221e199c491c2d83076c5db1e2ce8d1b1516da5117085461e93716b4a26e10a345cb726d40a522c499b11e5cb95c6d2c32bee2584ff52b6961eb7952c27cf1b152dc9b50284a3172a5886876a14cc7972dd1b152e5491270b9326d40a128c5ca6e295244dc2a4c891a1da8534d4bb42c54e14232e3247628f1ea48e170d291c6e11a14b9e1c90d8aa48e1b0f9524361a152488d848b832f0a1c3c383479d54c91d847363cd8a17b51e8729222e1e52446c352489d84715726488536d8f362ed8a062d667548963610ce8f5489c5e17478711746dc19348c38b502940930224488762cba366aad54e5c2d8d3170ac272e62e6238e8f322ce8d9a2a658140eac58a12c0c2010c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(9,537497606,5,0x40871a246b51db172551d88d476c5cf1628a850ea952aa22e2b69445c2648db3b82e16c78b963922830b872b64170b6245ad9e4170972952d706170dd68c2e13d6ce30b84b9cb64185c252d546170e568c2e1bd6be30b84fdae0c2e138d8f12236ce30b84bdb20c2e1285b1b6a170db50c2e1b6a385c395b50b85b123c59a976a508db5102e1b6a185c39558ada8b170ba36d8b922d6d520b84a3838e0c983438ad268c2e1a94b868d86ea4d1b09ea67346c25ce15a64346c25293481b0d2696361ca9346c34a468d8495d49a3613d55268d84d1b314a268d84896aa9348c355269786aa4e370d54b06e1aa96cdc2f8f9c3d55291b849554a26e1226cc5549a461aa934bc355271b85d1e36e0e183439934b230daa52348c249d9a376bca4d2f09ec69345c38d388ab9226dc1a7070c191b6959bb86c56959b6c48b1e5469418543855a2e2b36ada911709a6a5da9422acda932a0c15502948d12185c4ad1ab28962aef8f9a3d5abbe3ef8d1e383894b932f1b59170eb6a22e123c6568b85d12346cca8302a5cacadc539b1e246ad98e1708e36a0c2814265cbb3ab689b8724713a24688e34b26e1d6944dc2478ca9370ba2468c9b506054b953bcc9b530be3ef8e1e9cd8f12356a66963b0d5328761aa670ec27091af2650ec2f8e1e1c6e5cac91c539b1e246b59913b08e3645499506140a1234b49972e356c52c44951a1dbe36b384b1b50605196a465c6df1b49c25b1b4e2708e5060de36e232a0535222528d2a9cb94462d3860e221c7ad1aa38ba47615d2c4f8fbe3478e0e2522449c6d645c3ada88b848f795a2e17448d2b3664c0a912b2b714e6c7891ab66385c23959b30ac5099122ceac226e1c91c4e891a238d2c9b875a5137091ef2a4dc2e891a32acd98152254ef32617c2f8fbe387a7363c48d5a99a58ec354cc1d86a99c3b09c246bc9983b0be387872b372b24714e6c7891ad6644ec23959b22a4c98562848d2d264488d5b14b11254687698dace12c6159b1465a91911b4c6d27096c6d389c23959b318db88cab14d48894a34a97172518baa8938ab5b3224e12c648a72e94aa3162528d0e90a201090304),(9,17830038,5,0x10e5cb976d048b8568d1ea040a1342ac9b50245c2265ad1eb448d3b271409170e2aa04e15a74689958958b15502b0c97a35c893a3853b34ecf992a804332e419926644d93a74e9eb8222e16a54bb020488c89b47544817091a6d4bb52254ed1a51205c34a269185a9d2a46952962a52348c34a440b85e957244e9624ecd3b3e646a020ac7885629589368c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(9,17831958,5,0x438f1ebd7ab76d5d7c70f762e234ccdb120659922369e30b8645b5102e110b850eb45c425f9e7e6ce9f2c78d8af383623971e30b84f5a78c2e13a7efdc78c2e13d69e30b84eee78c2e13e5abd6b553430b84d3336cc8923f7efdab1e2e16648db52276eef8aa2e16244cfdbb82e139e6f68b85e9c3a7cb2e3cb850e2b5ead7b34b230b84cb336cc91622bc71faf7ece34b2ae132cc89b2d79c1b11cb3752c8d84cbf367af6f92c3616448d7bbb836139e6f70d85f1c3c5978e3e5569d5a2468f0d424e2ca02e13248b8b1409170991366965017099b38b280b84cad3ab47891b65a9dc59c57d03c9170ad1a3c4b73ed4e996e58ab3368041066499912e4e9d3814ebd79d84c92385d1a3d85f3238471f2d7e6f38224e1726449f6a7528d2a6c43020488a72e8c9a71e9c307),(9,135270550,26,0x102448875ab64d203610ccc897ad920513872c502b0996644be57143610d3ec658cc8615c1989132f8e0d7c7d70f1c7a7cf7da58ac2dcb9f1b956d15847e5362c89c58b48138589133934813872c5a43099c9a589c2ccbb132446ae1e18758cb140ac2c48997c71f0e3c5991226ac589154e4ddf39c89c275c1cc89c45aee32aa4e1979634138452d1e14af9ce44e13ae0e5dc554c9c2dcb95f39c89c275c1c2c344b8328c59360458123042850873a754d103610cac48fb153889186a491230be2d52489185f167a34a9d3955259186aa59230d549e4617e7ce8faa92c8c3552c9187faa92309d5e7c78d333ec3e387d48d563d499127aa691230d54b44613353489d8558f52644d8aa9488c2a44997c71f163c3950a16cc991252e8ddf39a91c275c1cbb4ca89b869e15528e124d4b851be7352384eb83856a4715da5134bc2bc78df39a91c275c1c2a388b8328c98b502540a3080808),(9,135272470,5,0x438f1ebd7ab76840bae0e0830c481966488da78c2e1916d4b0b86da88170d1b6aa45c2659914040c12a85c46842e143ad171097e78e9f2d7ee3c61709ebeb8f0e7cf185c371e30b84f6e78c2e12d59f546170b3224a45af922e113bd4f8b844165c2971e1c7e4d9a169e30b86a486170db51e2e1deda85c27cb2e3d6d430b85916343940a2480818118da78b85e9f336938a82020a0c08c6d3c5c2f4f9912d489d2b5ead77d6185c322ea4617088b8a185c229f1a3ccc91622bc71faf7e45d49e3611171e50d86ea4f1b08814d892e1c78b56b2fb2a8d84cb3224a45d4aa361ba9206c34aeaa91b09a6649010304691b1191170d8851e9173e50d8456f4be36111237ba91b088dee286c229f1a6c48f165e38f955a2569d1a187d09048b8b1409170991376eb838664922e213235c4a1708a7069c893274c48b38b280b84cad3a26cdd8f7651436214e0d1cbc9185c2383372c7d68f1376f47db1185c219f8f3cdcb1f7071c1a331e46a50c2e1d4a185c3ae430b84d6b9142e1d72745c2e0e373e68b2e3c3b5c691709914196895a3ce981b66ed9bf767c7db1246c2187383470f2d1e246b73e62448650245c37e7c75c1871e5a3c68a137bcc5e170e2f628fb62f0d8437fe62f611e386b83879c1a30dcf996a75b962a8041066499912e4e9d3815e7579d3248958453e347cf577d644ec2f8f1f1c5afcdb8fb988e4eaa67cec23940a3ca0c093ed4ea51a5538610c0812229c7a3269cb87)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(9,135270790,23,0x4381129d2686c5b54d0d84f4d346c4ba268d85a953b48d88c8d563d5891469818237af71b3836138c0c1a604761b11e254b6a921b092a75358b6a9a1b09e60608ed534361daac479818246a6df49a3611aac4ab1e28753b5954d0d86a6b10e9b4b468d846ab1eac4aa1c28d363cc0c116c48b06a74591716b4b22e13b6b65d2170b62c7a75520c2e10d50b8871a563d58a12658182576ef1ab82e138c0c19604b51711d23475a5117091a74b38b5a591709d606096b4b22e1d69c4758182266ecebe4185c21a8df5222e12238fad3aa4cab14ac7891b4ece34b22e1a59c436d62ca42e16c58f635322e134ac7ab14a468932d4eb03049a912a14850a3428d32b2ae19bff94cb847bd3ef4e1d9aac7b93a2699712912366ceda9652c2d8b1eaa9999c23958a1f3aa9923b0cc7626c78b0e563d58a12946a40cd4e853260a92a542955334b619dff954d847be3ef8e1e9cac7ba3c2aa9b12a143a74dd6a691c2d4a9daa995ac2355891f369951370ca6e26a74a8d563d58914987240ad8f063460b66ba48e19d3958f14d8f4c8e21cd83169bae74a384ee74a22e10b9d32a3875ce9470851b766e6e222e10aac79c727548d726158a12666cd563c4b53b9d329b873951370ab1ea4c896a746b50a54911404020ba1122d5972d6891e50d8a7de7a71f9e3f95c50d8479a152e5debd92e48d85e99386af2891b0e579236134f4e3d327d71e14265ae14b448f1d6af4bbd938815879c8a270b83260e095c3c70a6c7a7cb97934813879c9d270b838632c5a430b8306448a1d2ee3ca1b0ae1c296891ed8f1a6e7cb1d1b3cf1b16329e3611a3db9fc46c4665cb5c287cfc4f246c23f19491b08d12dcfcfa65346c32e554d1b0bd3ab8f0a1236f635343615c28d2e3c3db9f3239b962a1a5c99789e50b86b6332c2e12cb8f2e0c385191e48b8a5cf9f89c48b871289170be347a4246170866e58f8e158da48b84799132e5d9c69645c26569d1e2a5ddb3763143620d79448b847383470c372c7e7ddbf8ae50b85f1a5c19f163c70746bdf385c38de50b85f1a3c3b1906170866e58f995a7452d1e246d9badcfdfbb8b8813865f58944e114e0d183879b9f5a3c6896a76b469f2e5e2ca0561eb178ac2e0e18cb1650c2e0c1a14246cbb4f245c2b46895c2878e3d88d8a7c8c9a361bfb6320d84f091b7b191c1b09c5c7878e0cdcfb53a65b962a1500420cc933228c593),(9,135272710,15,0x438f1e057ca43c5c394898b86eb132472b641709dc85c468fb2245b1915170e36c82e13b6c848b844e322a2e1c6d905c274cb12256cd960608e34c8ce16244cad12b4e8d20902060b422c48b7b1b8f1b09e6e7ef635343615c28d2f3eb8f0e1adcb062b7634f20c2e10cdcb1fd6d3c5c2fcf9db38d2c8b84cad12b4e8d8d8cf20d843372c542a008419926644b93894e9d7af566591130bf3c74fd75e7c716af5a5552130bf3a78fcd2aa2619a53c4c3bcd28984f9d9a5544c334ab0987f9a51309e3abcf8e2d5e6955130cd2a22617a64e965e7d78e1a5491140402270c9c2a3269cb87)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(9,135794950,31,0x438f1e3c09f36edd7dc385c2f8f1ca85c46958a322645c6170eb9482e16c48b6a2e222fcf1d9b54830b8558a12dcb353a54748b8c2e191f185c2d8f16be47c5c322e30b85b163c3a990d1b0d99db6320d84f2b14604e236232d48e37c83616a447372c575a64170ad12d4a9d1a412040c14bcd9c30b8aed320c2e1325af5520c2e13523e30b85b972c552040d1ee906170a40819f973c16747b64185c2902057e5c33f3c7558a5e395895e3478b972e7cdbaf938aebe38792844e5caa70c1624c712261091777ca270d67d2240c38bea938581120e8c1234f4e262c9cb954c1035af9c4e14e5d3860b5ba48a270927c69f977c597063c766d67d6389c25ab3e9144e124f8d3e2c793974e182d08b8da48b842a008f4e107261c917a54e991d39f2b1272e1a24a6942610973e695853970c7a7557d534ac2553970d4225c6943610c802107449f167461f1c3c6aacafaa6e12b7be71b853866e54bc49a5344c2117063c3a75699f58ec258740ab5b7c9f5b09660498182240f270c942272e94a85ab63947118b1139c91270b0241900434c0c10237a24a712261089c30e6e59f9e2ef4e3d32f4aad0a7468a1312aef2aa2612b5b7996130967e78ea020bc7044e1978d4e153971e8c587),(9,537923734,28,0x10e5cb9702d56c9c690c2cc897c9cc459912356ae70a270dce325616044c92cae70ac2c891a5c38f5b7065c1a30407a810284d09122d56c9cc458d388144e1c5c40ac265d1a3c284ca93cd0513844b83229c1a30ccba010419926644d93a74e053b53aa71a230ab123ea7310e5428d5ad9c491c34b8ca585409322b6a9c4b0aa1469b163d6dc197068c1710c08122322850b53aa7310e34e24891869712230997468f12234a8f38248e122e0c927068c2020ac7885629589368c98b),(9,537925654,18,0x10e9c0a762bd7b0e258a57154b0d2e24461a5c48ac2293867c382bf1e78e529621a55c893f629712230d2e36961a5f712c34b89158578e1e7c552e369617c7cf1cb14b98a971b4b0be3e78e0d7224b199d393861f62fd7aa6c4983161eecf99a9cc47073a3ce851ac1b491c2e4cba3460d8860408ce9c9158ac53eb648ac26ccb022c0c10a1b24895876a522b0a812648a83080808746851ebd7cc91d84fc880c0818a8ec420d5ebe648ec27e053746d81120e8c2a106855bda66d2c26f6aa63b0ba14e8d9adaf992c2f8d1f3c3a7363d7e63b14cde2bd338d9d84e1974685372a6db9f6c787164e193854e3cb878f1e3d08166da59170daf29c4e0e1e50286b834654091062bd7b38b2a8d84cb030c8d153ec8b100c1599b66447b32e8c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(9,537923974,10,0x10e5cbb76e21e5123615c38350a0e8c12a1cdaf9385d1e665cc332445010096938829a3f10f2891b0ae1c1a850b4f289c3314489857061ce8d182541c9866498952280804b45c58da48b858912b69e51386b56665c92e3d6cd88b0e40412060814cc4b8a246c371e50d86d1436280c88162571588f1f3371e50d86f5ce14361387f2b8a1b0b2245ae1b1657143612ce891e34b8706a342ab32e48cd0e65449c2e4c98665d9922280850955c4ccb92b7439955270b32e60d3324c4c914040a845a1468f134232c5628992c50b8715952b0950a78b14362c96286c395c50d84f160d5b29962b096ad7f27d62b09f2cb8f2e1e18756747ace4b204e17479d9f12eccba3058d332e802106649991364e9d3814eddbb2e8c1a3f375a51170b52a1693716b4e24a5428d325c23020488ab368c9ab1eac48b),(9,537925894,7,0x14e9d3815ebcaaa4261bc987069b2aa913844bf1e7a54b10d4a14a9f9d3bf99b4b0bf3e3cf4cb24561ea648ac27854cdac9617d648ec2bc79f99bc561f1c7260cbe3e787260c5ac57bd54d89d0a1c98316767ccce9c9c786a9cc439d0a38e8f3a306821b6040911893a75248ac4d8b12a0e8c3a246851ea53247098769921309e992384c332470985d1e1468951d66444c245b956e7cb0e404138f089c3270a5d193),(9,538448134,10,0x10e5cb813e7ca694261bc98b06ab2a2695848bf2e7a52b1154a1469fa532471587a9922b09e2533671585f58e2b0b72e7e66f1507245c9832f8f9e2c9830ea0e893a306824f9f3af6ef9a5614e5cb270a1a25c694361dee34ac258346ddb289c3e6f89585c9133e1588c3e3894a964e182bf2e7869f897ed6ca270d799b289c259295af8ccd9584b252ae48b9306469eacfac71584b56f3a48ac2f8e303049f163c7d3970b7ab5e7dc48ac271818249cb9f4c593855c7830ead593970d3b29963b08e9f93eb15853973e98706c9cc470b3a3ce893a30690042024dc4ad32c50984b5248ac44ae98a130963d5a658a13096a0e893a3078d565c7afccb62592284c2e8d125e34daf3eb8f161c9cba020113864e147878f1e0479f3e990d1b08d3f7ed5a6048c1f5c7951a1cac4ab365c82408182ab1e8c38b),(9,545263766,11,0x14e9c0a16ac5ada9652c27ad363c59409322accedaa491c2d8b1e563c4d54b24615224cd9a91c561c6913b0be3c70aa91aac789aa9648c2a44991ca851a296ed54c29512c251c1ca96fca664b0b60cf871f2ae0e362858f199d6ea7d2470d533e8e1a9f446c218b3838bc69f1f6df44e2f0af1e7dc1c1ce8f38326940a5024c0860409119142850cd2448c39d291184ce75224617664d142446951e73491c246851f29512c2e0e15a52c434a3922668f39a48e123427554a47611cd8f147244c96254273a3dcd489d85d1e1c45c197448d18563d01010ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(9,545265686,17,0x40a10e858b16b3a5c4b0b9126ed6d4b2961502456d9d29617224dec9620c78e19b162d673389616c18d9938d8f16b1aa892386f552a896154287350a54cb8a248e195c491c2d4295a9c692c33af70fb89613e3c5713389611dc6ce25843719b89613664e4edaa491c3528923876aa54b095329c28fdaa992c239d0adaa486c3b558873a1419d1b3d3a759a66651c34cd2b384acd2b26e11a654094e15d1b1e2aa9b12a1439b066c78b1a281d993254ad33364ede6da48e136cc9929d7af4e8753ed0d8599b64489a70e18b1f1f429c6daa506c21a3f99547e17c7c7b60c5918726e8d947448f383942953f39a91c26cb79534a61f32a9ac259187666c994b753f8a1af0e3cfba36cc992a1e5588a3a2479c1c1c6ad5aa9852a2584a383952dc3f29992c21db067c38f957071b142c7999324e4db8346540a5024c089122c5a726ccd3b15b2716270967478e39326eb58c9c289c2f871c3d634c9c2709c6254b3336c4c9334284b028c092010c0c10),(9,545787926,18,0x40a142c58b57a5cbbd0d7873e3cdaa1639409151a3c3b4acd8b5c2878e972e5f5b369617e7c79b152dc9b50284a3161f64b1063c70cd8b562d6ae248e1685558b36a04991471b1e2d2e5d8e75711c2e8f1cb1cb892385a167478e157264d899d1b61b1066c58f59aa9648c26559b56247c7daa486c2d8b06b3552c9184cab36ac48f1c8c38b96e8da812a858a3444a4b8e90d8a3d491c361daa486c27828e0d6a3243620d6ffaa94b0995e7d7061c7959b1f1e75491c5e18f42a4913b0b9324429b6c507363c1ad47a1aa488b86dda9222e15e34f95b69485c34a488b87ca5e4b0af3e55c1c1a66a992170af1a388856c19b143cacd8f2d6674ea92446c37aa7d11b09f7071b142c187d48e2a9138bc37965513b0ed08915482a264a4e30d6d488b842f98548e128bc6965e7c795707073a3c45d1b7064d230e2d40a5024c0891221d8ab2ed289170ceb1d62e1584e1e4e186e3324561b18cce1584e164e1871b4e3c2e2ae2976aa5138528d369c7852a66e59e31719c265d1b38e8f322c6981160503ab16284a010c0c10),(9,545265926,28,0x40a142843a92b8aa5865552130ed2aa9610c7a54b10d4a14acce2c9619dfcc90985f1f4e1479e71648ac3d4c91584f0a99c592c2f8f0e4c18b5499c591c29831695c551c294295746dc197478d07664c911311e8d2491c5ab8923876d524709ed70491c260ceae248e1db5491c27b5c1247098e35491c2e0c193449a16228c9874819a154814a0489121d4c9c585c33e73c61708f7c38f64e2c2e1710185c392630b8726c6170be3e6dc193171430b8453e1c786e4e2c2e17c78d32245ace2e2a8616648de2e2a361c554c6c2f36a8d867d2a9a361c55246c22469fba7546c23cd94362158aa98d8716d51b09b7c7d70f1c7b4cb157096706981231c62e2b85c183256a6b9382e16060b3024c4a91269c3860b4e2c6d64185c219a160a8c3936049a1560458182880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(9,545788166,10,0x10e04b9741b60a270b932e8d189f29a50f846ccd923e17ce247c2d9448f85d1a3c7e83922e4c199a5347c236638a1f0ccb1c3e17449d1835e4c50f85d1a3cd0e342a587240c90294126e85048ac532450984b12317af34385a9245622542e9982b0b43861b122c78a50a0e8918ad7af3ee245613ee8d9c746095ea163b99f2b099746c97933e561746cc2f1a7da1c6854b507449d183c50d56ad7979fbd6f899c4b09938bcfba36e8c1a245265b150592284c2e8d18257a858976ccc9386d991270911265d1b25e6532d85d12746cc1a6871a1528bcf965c7978d1c9c3270a3c24b97122270c16d4f9f623365123610cd0b1c898dc69584346d72c4ac2593860b89588a991a7cf5a896b65138756ca270a52a36d289170eb8a8561e35c4ac2706e36944e14a34a99d7298ac2d0a960ab831e1d5a7e46943611b172c5527095c94349c393869384e4aa9a4e12a362f19626e11bc658ab84a991c9c286747b22712c6923e1c8d289c298706d72589c29c3051b3f19963b0a60c39d9f32d0ab438e8f1634c093022c0c14126e2270c9c28f40108078f1e04fb365811313e97cd1b09f3236fdab4c09183eb8f2a3439589566c82408182ab1e8c38b),(9,545331206,8,0x10e2458f162634aa6e1b36b2aa93709a664940a30ccd91c69c4c4899b36b2c6a5709a6648ddacaa686c2cc954d625c799921c6999b22a4ca830a0509285478d0d1a3c48d954b1d86d7fe655617c7cc3e387ad3336d8f12caac4c891ab56999b24a0c2a34b8f0a2c5078e9f3ecd2fb22e13366a7ce170d4914185c251f163ccc9187664dd42e234f8b8aca830ecc9b5c7851f1d39e30b86daa7170ae14387d4a9ae4e0b86d28146321711a666ce33245b5171142366cda9f39e30b847cfc6a185c2f8b1f5c3c71ecb1a85c2699925028d989f3e97d9170bb367c75b4ce2e11e66cdacaa185c395430b872ab10e7070b1a664940a30ccdb132d4a112b66cda79b346c349a30b871a4d1b0953f75338d847e548c2e1c69546c255b142d552d9b86faa93709f5c3c71ecaaa46c395548d872ab1161c699925028d98b36b2aa91b0e5552361caac45871a664940a30ccd91c69345c38d338b847e34e22b535ca9170b3245b5a711462548991b3ed5a666c9542e29f6d4f8b85d9b3e54d0eb45c539e30b86daa71708e2a3e7ceb5dd4f8d84d5a6649d9a3769b127c68b1e3f6ad33246ece5534361caac4599922353470d87fcaa1b09ecaac459d9f6649991366872932b478d506140a121829389126c59f3a96d5283617c70d6c962daa486c2689362c78fd2daa48ec3b2588f12a74f9a91270b9326c8ed524761daac47891a4c5872830a0515134699553709544dc54ca89b84a91a4dc466752daa346c26b648d1b0926c58f52bea48dc24addf5366e1377d588f9a4c5872932a0c2814246944e3c344a34e9d2a242e19d4cc70b847363c5891b33aa38b5a5117099234e9c648ec5b5491d84f59c69652c2654181551d89d1e5428d0e9d54c91d86a3b11a99b48ec333e91d84faa34287363cd0e163649a912b3ad5b5247612551d8bcb6a3b0be3878d28303940a134e8d3a5448dc33a998e3708e6c78b1b5224c92d51c5ad38948932452951a5138f4e182a3261d004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(9,1610616982,28,0x43972e04bb363271a270b024688d5c5c650c2cc917c5cc455891336717192b0e2e34ce134c09196044a5b7069c19303c82810284d09122ae2e2a8612b5ec3b34ecc9f6859a1528284c995cd0513845383425c1930ccba010419926644d93a74e053a0ba892385b166a54a5b7069c19305c43020488c8a142838922461a9c448c26a9712230bb3464a122346975ca48e124e0d117064c2b1e808085629589368c98b),(9,1610618902,24,0x40a756a55b5e6450b845333767cc8917089666dc193414b17ad962b2b84b56b3e6248d844b33619b962f6b12b162aa6561ade6250d843372c5c70aad962b2b84b332e6dc1a3256cdaa1c289c2284d5d31715c25599736e0d38327118760509b024c0890a342cb336489d2b4ccd93b7cb692384db3264a854a94e1b70e5cb15746d993254fce6a4709b8fe54d0d843332e8c3b3364fcc2a470b3264bcab10e28e0e1a2342854a94e1b70e5cb15726d9932446853f3aa52c26e3f94b22e10accba30eccd93256bcc294b0b32649c9b23e53886947071c1a32a05281280808),(9,1611141142,24,0x40ab561c9a9e6588b84b3838667c7b5f185c36be70b8558a1c1959b3eac789170e447b34b268b84cab361958f151ed34b8c2e1f32685c2e0e1634acdab141958f526448b1a9c3970b26459566c50bad5a1cacb1686c2acd9a8f6aa68e1b09a566c2ab1e3958a169c3970de69963874cb17309c2c26548b4acd89175ab6236287e62c8d8559b562458e4e1cb86f34cb1c25853834e0e192ac0a3024c08909742854a91e3c7bad185c3e5b50b847797523615e386ab363c3058ed83350a5cb1524463c78fe6ca0d85b162e3c3782e2f29505c236847d94486c2d8b066a5c9352254294a1668518fd6c90d8432b1e568b42a58a1b251513715b5e7d59b1e35117152e222e1d69445c2529491170921a168526858a4671244ec239c4911b0868ed42b52e534712470b4285891522e0d38327118716a05281280808),(9,1610682502,27,0x10ead581265e369e2e1767c79996a055a2e21e24440972ece34b22e132a0c0f152d68f502949912206a408502c9976541814220632aa4e19f8daf9384fda4e21e14240c65549c2942841b6a5ff962d611eecfef962d612c694185028409952ed283024462562818caa9586b633622c90305083a5dcc9e561895b19995b0960ab830e40107a830a048814ecd3b3e64ab32ecc933224e44d9d3e8a22e222ecc9f0c70b8a9d491c2e12552270b848d42e2341874e9f4921b112ddf185c2dcb967669d993e1a2536a5da91294e9b52e46a48e17092a7fd470b84bd489c2e122eccbb3e6830e2a16244346c54db176c48b5549c6e11c529371190d3a9d291a361254a268d848d3a6d8b92a51346c244b06aa938dc23a752362a7fd268d84bd291a361245835549c6e11cecd3b3e6428d563d00410ac52b128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(9,1611206662,15,0x1021c58d75a30b84357b6a5c5c25d79f1d1aeb4617086b56d490b8495b51c2e1c6da85c36d430b86a696170db5222e1b6aa45c2649166a51a972218d2f3e38a858d66ea511b091a46c575268d86ea591b0e5752361a51185c375290d86eaa91b09a6a50ab62e488852c6579f0cbc70d566d58a56245c44e19385462c388872158a56245c99575a5138455bb666c9c26d79f1d2aeb4a2708aad6cc9138495b31c4e1c6d989c36cc513866696270db3224e1b66949c25491a7261c9b2228b2f3e38c899556e9512b09194ac574a69586e9552b0e574a561951289c374a91586e9a52b0967260cba3648889345579f14bc70d4e5d3864e1518b0e80404),(129,382,31,0x11e8d2cd2440c2488d1a749d9a3756a3d38758186050919a55aa3e3878d3030c0a3024448372cdcab7265e4cb94ecd1b9b31e9c3b7185018464d98f4e1db8c280c231d9b3428cca9d31f1c3d6984818461aaca240c22a54e98f8e1eb4c240c231d9b355944818451913265ca7668dcd98f4e1dba030ac23265d01856119c40c9585e9d38ecdb83068519953a63e387ad80c2708c355c05138454a996c061384640fb44e17c79e9d38ecdb8306ab80a2708a322482f1cbc6af169cb8f),(129,2174,24,0x408f4e8d57274cd2ace8f1a6e58a9ba956b3c3c75c1938dcb372a4cbd3ab5b15954f0962a4d3971ec0a3024c08908f3675549c6e11c34bcd9939e1e395ebd7a141a942342f363cd0e14b6ccdb132d4a112542835284591234589955e7c71daf5ebcea141b142542eb53ad0e14b6ccdb234d8a122278b1526bcfcea5ec55ebd0a0d8a126244a932cbcf9e7071c1a32bc70d4e5c7a818a05281280808),(129,33554558,8,0x142850af9a892385b162f5ee363cd4eb43859a972b1ebda6c7991a2d7e5cd503054a99ef7c1384e28186940a12bc72f1abc59f6a74ab3363d9972650911972e6d7af5e84aa18badb185a1c283991a2541a9466488962a4df9f3b2a73a3c6978e1a6d3971f3664d9cf0f1d38bc70f9d49c6978472f1e345a818a05281261010),(129,2147483774,8,0x50a142baea248e16c58bd7b8d8f353ad0e166a5cac7af69b1e6468b596a758992accd8f665c99424465cb9335c9d332a73a3c6978e1a6d3971f3664d9cf0f1d38bc70f9d49c6978472f1e345a818a05281261010),(129,2414,31,0x478132850a1566b8a92261552244c2e8d3e2c79c991256a57616444c2c8d132cf0f3932f4a9d2444c576859a152872850a152a5cb9854cc3730a9985d1a327ad616330b932fcf1d2c56ad6d1f595c3a30b2b85d1a376aca93844fba2cae13259e1e2af0e9c30488a4283024ca952e2a662b8c0c113cb198ae303049f9e3a58ad34ccc564c271097664d9360498116060a55ada2ca9984b56af8dca99849927c58f59b55309c2258186264895a956be56ac66126c09112cf4abc3c76ab022d0abc3cf0e94383100420bc72f1a3ea40a34b5cd2470922210a54a74693b3464db024c089440108372cdcab7269c797)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
def b72 : List Entry := [(129,8558,31,0x11e050a142bd7b76ee393ae0e3a3c68cb6c248e17469c993658adbacc8b3a3c6aab93ac4a99666c9982446f5eb93a9e4b2656126e890a3068b5cb2c138aed9b6018a01038a7501238d84ca2708a6859d122644a9a132addcc2656179850ac373099585b122cc4a91262a950aec4a9126e893e2c68c987e74f576859a15393af5e6858e507461d123429f9e36906140912a54b9716331302461e997e6ceca30ac429f1a7e6df9d3c58ad694b158857d92c661352ae58c2b08a6468916957158853e34fcdbe2c78e0ca766d719629e1346581895698187e7853b34ecc9b26c0930225100420bc72f163ea40a34b5cd2470922210a54a74693b3464db024c089440108372cdcab7269c797),(129,65902,31,0x11ea51a749d9a37b2890184919d54440c2468d3a4ecd1bd94480c249e9d33aa88818489c28dcb372adc99799265ca7668ddc6140611466d30903089932e53b346ee30a0308a7a74cda612061127062f1cbc6af169cb8f8f469d27668dd5a8f4e1dbdb4091d8520c1db2588f14ab51e9c3b3b68123b08e48338da04b0ba3078a3b3668919a55aa3e387aeeb0226e148306ea8e23a50d670248e1254ab547c70f4dd6044dc23520ce35811c2e4c1d28ecd9ace0491c248c916e59b956e4cbc99729d9a373663d3876f5d02c5614850b5c5623c326cc7a70ed6ba058ac259214e2e80ac2e8c1e18ecd9a146654e98f8e1ebb6c0a93852142b69388e8c355c05138454a9d31f1c3d56d8152709548538b60270b9307463b366ab80a2708a322578e5e3578b4e5c784),(129,524654,21,0x478112cd9c6d549c2b46893126ce36aa6615e38daf3e2f1b55270895a34ee2ae2c6d54cc2f4e2d1a74cd6b16b4cae5b0ae1c78e64b62cae58cc2b873e3878d3132c0c16604888caf5a66374866118d0e2f1c78fb024d0b302250850a142a56af2922b10a5e2df9b5e3978d7831e1d3e78e567478d30aa48e1616491c36db6124709b7e7cf1dd18491c272fcbdd6449c22578e742978b3ee8f3a366afcd97bdca958452f1c3178d5e2cfb936e44b93a64b182446bcc687178e5e3520c5e2cfb42c51010083e7cf9f7efd9bb11a94b0dc410e5d5870611a4dc5536a643709458716041866ed4d9c6e15830e5d7c70d2b14a4c89367af54a8808043cf4e352875b961c345b73e9c797),(129,2097518,20,0x408f3e7cfbd72fdea8ec4a851a3674b52b2a50ec2a851adac50dc363ca2586ca943b0aa1468e926c58f0b1c3694ed9448ec23b64b14e7429f0e746cd1e24dc9b72c7e74f9b6287db5876124fcd9a7a65e183a7ec3b15fbd3d50b3477db0e370bd3a7c50d1d41e189b3fddac3709fdacc4386bc3af0c123cd0b1c2f5ebdebf7a85cc9d616c275d9930c891a363a850b77797584709d377dc9d726ccccbeeb09a385c993a35f0e746cd1130d891e265a62f1cbc69faf5eb5e9d424d68944e113c3ee1585e9d3245d1814ecd9a252a96d7245612429f1a7875f9b3c4d78b5e3978d3ed0b1c4e5c7a418123d3b33e7d99f6aa3b17f53a7617870f1a562872d182468b7e7ced2b4d8f169eec5bb3e68c9bb33ed6d8bca61b2f0e9c3cecd0b6e7cdcfb5c658a784d3b362db9f32dcb132f4ecd9af962ea785a1ccb1753c2d0e1a2cfcf9d378a78abe58ac9e1b58d69958453b16d0e1e2cecfbb346cc934e5c7b022c0c302480210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p72 : b72.all test = true := by decide +kernel
def b73 : List Entry := [(129,33554798,31,0x11e8d4814b5cd24709208508d4a74a7cfb963871b8560c38c0c0d7e7473b16fcf1a36c08b0245100420dcb372adc9978136657a15e52c994261591284c24453234fcd9324d0a167a55f9e3876850a152a4a60ac4298595330dac2c6613ae8f1a2c56b55f74595c255e1d2cf0f1c3044924283024ca952e2c662b8c0c123b2ee3310a7e6df9d3c58ad3c644ccc24d8116049818295aae8b2a6612b5f2b56330937a54ecab9630ac22991a245aa7b72a6612af0ebe2c7ab3024d0b3c3c50e0c401082f1d02650a142b4e58a244c228b309122617469f163c44918aed0b342a50e55549c542830a984e1f6d549c270c122256d2711d4850604986138aadaa984e12b6c861384a1cb49c474620084178e12bc6af169cb8f),(129,268435822,21,0x11ebd7a18acaa785a1421420340851910250285fb6c8d31327599b24d0a04624089627364c0f7154cc2c489033424d09772a6158453126e4d983245010485020cb36ecb04e2813954c913080628040e29d4048e36858a3a247ad60c2708cad8289c22821a30c4813232a75b5984e11869f9eac9c428dca9d6be61384657c554c9c2c48937c58f1af6b289c22a53b35ed65138451b32264cc9d6d651384504b49c4304bd32fcdbf3c7578e5e3578b3e3e7cf9f7efd9ceca4dc302cb03041a945810611a4dc55526978570a5810619a553cda584959a1128d720244028c020718c40118142045d187448d2b14a4c89367a844b366b52f36c617468f302460dbd32b448c401083528d489d1c345b73e9c7b72cdc997),(129,2147484014,18,0x408f42866c248e1cd7491c352dce742be4710e16d8f1c2d9b092386de69225e1a9244bc2e850916e8f353a71b962a6a5cdce934bc2345b912e4e996d8491c2e8d39326cc33264675edac48ec2727ed6547611b51d8859abdb5891d84e4fb8e8c7db58761383550b342876cf629ce851ab1b3cc2584c4b746f6ab10b7429d18343a866ba48e1664c8bc30d0a9c3c906362c50bd0a15ebdb6d8491c26edd4b2226161644cc3a54b2384e2f1a31d0a5e39d1e16e8d9ab74aa909858552330e94aa96138bc70c5e345dc7479c1c34e44b93ae4d992c56a54b77665aeb066118bc71d5e345962b6eabac222613b35854913089ada30b0984b3c3c74ad5ada30b2b84b3c3c55e1d18bc72f1a2ce5674799163555c9d6254cb3364cc11af5e85ed9e612c27acde92eb0993844af16bc68e7478eba366ae3cc2a9617468f4c96c2691585d1a14e44af16e4d8e7a34e993176c5b5e2d99bb8e8f1a30358996a748b438549d7bd62e3ac627584cec2eb09958453912bc5b936e48993abc6981cc8d363c4da156870b2418513971e12254a91ee5cf2a6615c38f32343d9136e5cb158f528d59f6a7fdc674e1722459b1cd8f3234f469d325accfb33ecdb51c4e1562848b36f0f0e7a34efbc62ae17a74cb72c56a322cdca932f56cfbc62ae13366d27159566c5895a35e993a553971e7181860446302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p73 : b73.all test = true := by decide +kernel
def b74 : List Entry := [(129,67946,2,0x479f3e25eb4d8916a8ec46b6a8e0b0d4f28761daca8ec2736ab11a24d8b1ebd4b6794370edabca613bb58a1b85e1d38dca933d7afda7860e9c6c78b2a348890a297eed4daa914c251b962ab851ebd52991d530946e54b58f2aa58c262a554c8a6128f8b1a5c28f54d69914c251e9532b449d587060e1b5295ea94c4a850ea7b6aa23848bf3afcd9e357b6a943b0a2143b65311e254a9eafa88e1d51c4f4c9d23475cd4470917665f9d36f8f1a9db54a1d84722153672214f870d7831e1d3c48e146e59b956e4cf97af5ebdab57a22e183851b8995cb05872b962b08a5c3861ebd7ede29e232d489dbb32e91e3308c5e386ff9629e16a44e9b3cd0e14c96c512ea960b0e57621431f0e3d7efe58ac9e16a44e9b9995d2198463e1c79a1c28699122c549ccbb76e5454cc572e615330be34608dc6621458f5eb97b2916330b22468c16ba450cc374860585b127c68b3f377198851e2864adebd95ab198591234fcdda6621259f9e3b56b68b2a6612c56d7154866134f0c14ad56e59533095ba458cc250b22242aadca98161b4fcdbc30f8d127c58abc2956b2224f8b15785051ea95f2b5633093aec89922cf4abc28f0f1d383178e5e34fa72e3d004),(129,82282,31,0x4781265144e21576ddcb96b0993879b58270913052d2710c7e789bf3676bd7acd0a1527f1388b3e3c70d09955ebd2d2248ac2d0a122c56bddb56a26132b0b922e449824fcf1d2d895898912aecd93af5f42b1342854b57c4ac4c4895aba1588ab42859d9b26f4e9c155ebc2ef24cac229912265abf78aa9e162449e8facae17c79a142cf4e95aff77c3f849fdc622cf8f3d3ae0c1c766cd190926dddbb6ad56c2a4e1e6b609c244c12ac9c429f9e2a71f9d3730c2710caf5991227f1388b3e3c70d09995ebdbb9724615330b922e449828fcf3d3a6cb15af9266058724cc2b08a6448b626626244abb364c657af13dd153308c6850a96afee2aa7858912b93eb2785f1e6448b3b364de9d3932bd7c8cc4c89132d5f133131224e9e466226c89167a74a8caff77c3f849fdc622cf8f3d3ae0c1c766cd19401012f1abc58f814a8a48e22352f6c9623c5252456215366d5e33491c2e4c114850609a52c4a448d766c5bd3a70cd1b7775cd24709dfb3491c2f8f1c179a388d91a9b3ea25876d544b09d97528917845ba147920c29f70fa585f1e7a75c1838ecd993448254a2a23888d2bdb2988f1298a198864b974f8d54470b930451121426953129122de9d1aecd9a3346edbd73511c26fed54470be3c686ea8e23a4696cfa8961db3512c26e6d8a246e11af061e442897dc3ea617c79d9b7060d3d3a64e1440101372cdcab7269c797)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p74 : b74.all test = true := by decide +kernel
def b75 : List Entry := [(129,33620330,31,0x11e940bd7923b15912476114b061c1c12054ab3e7d491c5e1542870b7a35f9b3a7276ca24761dac48ec27368923b08a1c906140868954bd7943b15522876118a851a1d4a9cf9f5287058550a1c35d8b7e74d9a9db2891d876a943b09ada450ec2307221448e144010153aafceec962d94c5c6ca2585e184428e20080b65314bd9448bc22dd0a400823e3869f9d2849f9b3cdcb52491c502a708e2979a4897845ba1460e6b9a48e1281334711b344aa288e2a5c238a6eaa226e11af061835ae6a238496a8e23a70a20080a96d9a48e125536d54470947c70d3f3afcd9e6e588b72adc9979502f5e58ac5a44b15849342870b0481326d7af92c995859122c4de957e6ce9cad72c615874b962b09cba258ac248b24283021a1532f5e58cc5948b1984a322468b4a975ebe4b181616448b15764df9d366ab5cb18561cae58cc26ae916330942c8890a3831004052e6bf3b7158ae3317171856178611123880202b8cc54ee4cc2b093744900208f8e1a7e7460a7e6cf2f1d28a2714099c138a9d69944e126e8918396d651384604ac9c46cd0a986138a5704e2ab6aa61384abc2860d5b5984e11569388e9c1880202957565138454cbad309c231f1c34fcebf367978e12bc6af169cb8f),(129,67174762,31,0x1023d2a356a3d3876724762da248ec22872419b2588f14329238aa70962974a4897845b912e4e9839ae692384a19cd2c46c8926e59b956e4cbca933663d3876b2c562ba258ac248b242971588f0c325138a670562a75a6513849b922e4e98396d651384619acac46c48a5e3978d5e2d3971e123d4a77ae5db8c298a4614370b91264c0d18fce8e7e78ddd511c5c6aa2387561447098323755311d233aa5123b08e442b65311e254e8cf9ff7bc298470d762e5cdf6950dc23453b16e449832fcebf3c6eef1aa88e1d58511c2606f1aa88e1d5f511c2f0f393660cea8e27a64e919d52891d8472215c6ca2585e183c48e146e59b956e4cbcc977ae5db8c198a4615330b92264c1528fce967e78ddd309c5c5a61386d60c270983256d3311d135ae58c2b096444ae3311e152e4d7aff7bc1984b15764e9d5f7154cc25493b26e489832fcebf3c6eef16984e1b58309c260af16984e1b5f309c2f0f393660cda4e27a64e89ad72c61584b2225c5c61585e183c28e0c5e3978d5e2d3971e80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p75 : b75.all test = true := by decide +kernel
def b76 : List Entry := [(129,2147549546,15,0x16edcc992a6d9613284c31305098493c3cf0a183aac48a4008e04bb66edab2ac48a7879e143860ad9b5d60cc2f0e18b52aeb4c270a00808f2b1424e8c5e3978d164ebd7952a4b64e212bc68e40101496cac54eb6d12b091444812f1c36b6f1091458aca9526eddadb242c35b6a93859912470adb5b64e13a2578d1c802029302f5eadb58ac2d0a1c2d756d9584f04ad5b6a1586b56f365613c54a655b65612c80222240978e1b5938ab6ca270af1c3448a272a65860cc462ed9615302c3658551330b3264493c3cf0a182b69e187878e9c1880202562978e562578d166eedd95325d9615302c323060584a3a3ce891836b448c4010140b972a50986e3a3030f5cb8e8c1e4830a049972cdd5c866136b4494b2b44ba3678620088890214bc72f1634ad7af02149749c42665d6ba66118ac4aa1c2c504c9dc4099122c4e64c936ba48986be36ba4e16a449b42c504af1639002092605b53a6615428156b5d48cc3ddae9985d9b264b4b5d33096400921408bc70bb49c56ba6138578e5628589185664ab76584ca130d961344ac2d4a9128e8f3a24609dc7461d1e362900208b462f1cb44af1634ed7ad5eb406810a156408913af03ed325b082d16c410ac0fb4c96c21325b1022702bb42bf64b05864fd92c9e1fb2591c2472ba45b08c1b956b13844aa1629a152609a042902bce95f68b2b87ed1647091d2d589c2245ac1a33ed225b08a6850ab226119022527e271095e3578b1c5abd7ad02659b3c65593844af166de181af0ebc1809a04292acc0b3df169384484783178d3ae8c0b746dd0a640891526f8b3e1c78e1abd7a55ab56abdc6d854cc2e48b9128020c2ae4e98644cd920532e5cb95dd6132b0b922e4493726cc342a74a20041170c14bc6af1638b57af8bd898912a4e54a9973c60586a5d4bc661bad78cc2259132ad8a1218bc68b401014c994ae7932b0dd4bc561bab78ac225895224ee89e2b0921b3178d1680104b8ac573c61585004057198ae78c2b0a0041178d163051695310045c3178d04b852f1638f57ab5eac0b569e183d6b8cab5b0cdcaba4dc235c897830f0a7261d8b36c89026810a16224e9d7f74c55c258962ae2275e240f7454cc36fdd1b5709b5e2d70a1c08652f74552c24900208598932302bcc9bee2a93844af163bdc645708c62449b42c09a04292bd2b152a7a2ca9585a14225b15532b0b1224d112401010a5e3978b1a56bd78502d698ac9e17244de2b26261d164c4c2e4d917830f342810544b4f0c3c3c538cad5b0bc30f0a3c3c310040502adae34896c3c6910985e0c3c29c98666c8b4281190224589bd2af469d395e9d7a702e5c7460f5ce34b56c32f4b692f08b7225d0a3c31c987a34ef1a627060e3428119022458895afde58a784b629e22b5e140ef24cac3de4b278571e5e3570c1c1057792c9e19995c9998463e38f871e401011662548c0afde2aa7865e36a64e113de31278453d38f469d6244ab22c119022532677c627060e04ed3c55e07792c9e1485027796204598952302bf78e26244ab22c90a04640890c5e3978d164ebd7a7034c56570846409d1e2573de345709c72608dcb98dab2b85c917448f0c7a71c987a34ec0a7738ca45b0f19481617428f0c7261a9d22c89026871a042858abb26ec59b3465397)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p76 : b76.all test = true := by decide +kernel
def b77 : List Entry := [(129,33086,22,0x11e850a17a95aaefb088184fbc3ae4c9b685499cbd4d8511030bec220616a74ab9326f27d3030bb364cfd7af93e88184fbc3ae0c936854e1a3044a50a17af577d5480c2f4e95aba3ea8184abec220617a55c993accd933e72bd7b9a3ea8184e3ec220617a71c993a7dd1b2ac899a3045b142541b146c48f5abd55811d20595c2c08956050e18a75e9dcd32816c2718146061d99227cddfca07d3c27efded32816c2d0a383070ebb32ecf9b266a9d7ab7b45713d3a70ab0287cdb022c89b2344ad5cba030ac230553ab8c0aa784a936044c577c7ebe302a9e162449be3e54e577c7ebe302a9e16244abe3e4df1c34d8a3624788261c1a8dbbbae688184e9bb76e85f6c7a8393074a5fd73440c275b1e242cd50726283930d8a127274d9923469db6468955bad0e14b57bfe338309c25ff19418591234e44b9316ae3c8185615c38671a40861382b8ca04309a7225c986c51b123c74d99b7775ce04709d376ae71ae50613bc6994184e1ab9c699c184e393a6ccb030c0a3024448373edcab7269c317),(129,34878,8,0x11ebd7af42850b366f3f3ce8d1b7870ee34a6961766dc1a32a052812a0618284a850b2ccdb53a5094db3499927668d8da8d4a3d387540a503140930c4c913e549d0a0d8a129d41b146c48f2814a06184c38b068d42850cd4491c2d4ab32644a12bd4aca923b092394aa54a247612965491d84e2813436a923b09466449923d51d8a852a94c4dca9328e89383878d2814a06181d46ed0a942de68e23649e1e38635471143adcfd0a0d8a12bae0e393a61b9f3245b956e4cb270c5d010),(129,49214,28,0x409122447af5f4c551b0b122d0a152756ae96984e172648ad1a76c7da64b617c7991235a2b898917a74c956850b06ad5ac55d3154ac2558117874cba347895678798122976adbe3499cc2f8f1a726c899d2d98cc2b469d6e7db936e55a142c9c3171424656aba2b8a9e58aa9e12674a96ad45b956e4cb270c5d812706981170658143042850a11ebd7b2ccdb53ac4c9526d8b06cd4491c2d4ab326d8b172444a4da142d676248e1664cda814f0f1270688bc2876c37150a942c471577a7d99726f0f383448b3d2a45e143a35409706540c3080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p77 : b77.all test = true := by decide +kernel
def b78 : List Entry := [(129,98366,30,0x11e356bb4ffd544f093fd4c46f5531113b76c50d030d90286e11035e1d7830e53a576463540a6110ec5ba3065a9d7c71d0a346db936a44a94b7fe6ba587fcdb4b0ff9e29613257f4b11dcd2c444ddba922c0c35409178440b746dd0a3556a5b918d90258443d1af0c197c69e0c3876effb6aa613b76c5123708d7875f1a7830e14666db956644992a56edd4512c451f1c32fce8b24f8d3f36dcab7267c753ab4645ab9ff1a4184e28182bfe328309a10e4c391264e9bb777f4711d376edddff5c91c275f1c7c3859abbfe99a384e393a6cc916e55b146e4db126e7cb17af5ebbeaa6361b38aa98d8715131b094613486c2e8d1230f4e1db38aa98d8715521b092615506c2f0e1430ecd3f3a6f14f13eaa63617a7493b3666cd97c9180c2f96301845dcf8c06114a0418135a65d69836118f46926a51e9c3b5a55d59436114ec5946649d9a7e74db13244a933f5e9d7a772569740ae11173ad2e570981431f1c7e74dbe347c895952b28132f0d7b5a65017854093055d9f362c465714061b9a6574184e2830232b8a030a81030557cb1553c376e65718061d32ba0c22065bd324cbc22dd0a746cc1d62648be3855f1f344db146c48b57915ebd6b56aec0c286e11aeccbf3a6cc14b972dc0c245e116f4cbf3674c6d0289612849f1c7c68a9310b862e147d3161c9cb86),(129,557118,24,0x40ad593862f1eae9962ae12a1aadbff26d6c393adb185e1c3c6ef48b7fe58978458a7225c9b3ce0e196e7ceb72a9c3178f574cb1570950d5727715cc9d58cc394cead8472d1232cc8742968c12e8d9e1adcf9d6e553862ee0e383268b3024c08b028423ceaf5e94a48bc5d2458d84d8b25525d4a1636116e8db832e89147070d153f41b126c50b1eaf5eb56bd63e91d85e1d3952891d85c1c3448a52a93523710df36512c274a3e3849f1a3c7caa62c3834ead5923b154a247617070d12297ad593247612472a5532876128e0e1a6e55b9f2d4aa6ca24761293523710d7875c197850e12a941447111a0d48957065d1228e0e1aa0d893628f8e3e3458f0e4e18ba818a05281280808),(129,4227134,24,0x1023d3b56ae4ca1b0ae1c28f649e235572c554f0959122e656e25a34eba3c304ba14e0e1a364c353b56aaff93c9e16e7de1c3adca8a3d66cdbb5d4c9c333299d4f08e5a306b72a2db9f1275c197070d13ab72e7fa3cae16e7db93746861eb376b6d5270cad266d5c23958a16dc98d6e7c4b832e0d1c2b2247fcda4e15a3448cbd7bfd263b0bc187073a342bf7b17f33cc611cf0e3a3479f9f7264e9b4e18bb028c093022423cb9a697886da9d5178871aa1429f8a265e1265095050bc4d4a9448bc4f309178584912f0eec245e12ac2891784a1f26e8d1272648bc3878e8b9b727586e21c7285048dc557a552370952648a5048dc4cc99250dc4f30a1b858511370eec286e126c2891b8491f2af0e1472648ba34786cea1428d161448ec2f0e3a3454994254355113b0b52a5334913b0b3264888eaf5ff7981b0fef36c61a9e60bc22c71526fcfbc38e8d1e7264e9b0d3a59c5e21734e3710da14599325ff331d848bf3ee4c9d372ea98e2f08b9b64c71b846ccf307617871c993afcfba346cf0e4e18ba818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p78 : b78.all test = true := by decide +kernel
def b79 : List Entry := [(129,33587262,24,0x102b47a755d6d85b0ffa36b6139fe4ead85c1c35fbadb185e1c7468f1d6e7cdb72adc9972d5a9d5cb1553c2549964e5c33028c093022425cab51f36d23b0b3265c947a59b691d84950664599226fcf973d4abd0af5d85123b0e362476139d6d8a584f1f2a5199126493164e5c30ea13ab4cb1c3e1aa66cec2dcfb7265cb564e5d3160c39d1e28e0e3a2468dcdb56a6554b05e11cf0e1e2532a2f10e7070d1d9b32aa582f08ea13aaa4e2f08e787893c287265549c5e174787383868e9ba4bc549b8a960d2f0d949a5e13955269784d1d36345a818a05281280808),(129,67141694,24,0x102b538f572c554f0950c4cb56a3569b93675c1c32dcab726593862ec093028c08908f3abd7af5263ca1a3611a526d8a9a3611af0ebc2870a933f41b126c50b1eaf2ebc9b2a60dc361b88e577a54e8d7664f9b275ea2f157767cd931698b0e0d3a5d6ac91d899932452a99b3b0b726dcf969b65471b846ff5367617264ebf3e78dd45e2a8ec5fd471785f9f3c6c58e4e18ba814a06281280808),(129,2147516478,18,0x408f5ebd0a166cde798512c279e1c3ae8d1bbd8bca2584f3838e0d19503140a5024c14b142cb53a50d59a959e1e38d4a1d5024c3336c4c912a4e84e6c7940c4c3940a5024c362858346a1417512470b52acc991295af24762b4ccd937064e28762b8d4e957065c1c34a0494a8f2891d84a50b1244ec245c197850e281341e5123b0bc385199126e8d1e503140a303a850a96f34711b7068e547070cb72a44c3628dc9964e18b889122458b2e8d9ab11eb5cf143613cb87068d5971e1c9c317ab56d363ce4dad1a753862fa2b89e9d6e5cab22658e57ace8f270c5d9136458d19605181118284b03080410),(129,35118,31,0x478112b57a952b6372a3615c38f3d3a70ab0224c954b972d595330b024613884bd32c08987a34e95a75f47d6570bd3a548dacae58ac22bee325b0b830689d5d1f715c2c0c3d3a55811644c91ca96a9dcaa666126c0898b8ac429f1a2ad893e387930e2c329d9b5c658a784d196062c576855a1638ecd3030ecc9b26c09302250850af42a50a959f6154b0ba3479e9d3861899666ca9126490104851316081a346a5528eb9a48e12251b9524dc98e40402372c9c317),(129,41262,24,0x1023d0a152db73f59d1e3456db73f7db1e6e7dc9d32dca96cd1c59a589d1a6e58ab9326d9932446356b1848ec37aca923b0b7267dd0a344a952a1654a1d85a95224dd0a35b58c2585d1a247ab58762bd62589b933ee8d0a7875a1524f0f1c1d42e363daa389c993ad0a916e4db126870b241850bd0af42a57a959f6154b0ba3479e9d387d99b6264a9126493974c592140c12244ab5a9e58aa9e126598122ac088c4e5c3302880210),(129,49454,20,0x102347a34ed5cff8d72c275a1c34d8f373e6ccb42adc9972d4ecd7b592788d16c53c454cd7af61a1c7668fd7767cc95b4d8f57767cd342a58d934e5c33030c093022423d2a142956bbe6af2984eb73ef0e1e3461a95224e8d0bdb3cc2584f343860aeb9a48e16a548d1a171a9d7479a1c30575cd2470b52a44d50a379e6144b0bc387af3838e8f1a6e7d99b3261b956644992a142e6a8e27264eb63c61a1c68548b726d89164830ba02090304)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p79 : b79.all test = true := by decide +kernel
def b80 : List Entry := [(129,98606,21,0x478952b57b95180c2f0e9f5c38f1cb972a60184f5eb96b060184c3d327eeb4c0309eb4cc424edcb95300c27af57cae300c24db12af95c601849b62429e995a24f3d3e746dfd2d300c2f469dd1f540c2f4e9fd2e540c2f0ebe3e78e261c58657aefaa981871513030bd398a898185e9c2476b62aa60617e74f62aa4061c54480c2f4e3f3c7493b34ec59b7d54c0c2f4ebb3666b59b2fb090185f614030cea9f380c239e0c38e851a3024959b2fb0a0185e1c3024f56b175850d030b0a120611234c59b5594481845097860e3b1679d9a6648db132d4e913e4e65ebd94860184d1f18d0e363c987362458a56af5abdc98f469dd31815c3a40fab8599b62648bd3a70f9e4c3920c264931648502068d1ab56b7fe702584ddbaa048bc22dd0a746cd123d7aeddc6c80dc2646b53a79a1c4831a9128dcfb726382372c9c317),(129,557358,18,0x102850a952b5e4c38330922261615491c29cba61c1a6a46e21ae44b93665e0c7874f153952b564e5c33a3c70d47a97674c89c2611cf061d6e7db1e3952fb936dcfb63ce0d393a70cb72a5d3062c44c478d7ac5d23b0a4762bb36c7123b0d8fa4761726cc0933ad891d84ed89621a28fb42a72c30962d98512c3b3cc2585b9f2be6cc2584e9931b58ba585f1f7875a157860e1eb97aa7d23b0d4a247616a54e9f746cc595247613951d885dca162489d848b42a71d18157355d44b0b52a75f1f7461f1c3c687362c5d20c4818a048912ad9b3671b55270ad1a24d9dc55c552e363c59e9c3a64ab022c0c272e3032008c0a10),(129,2130222,24,0x408f1aa56a162e90985f1fa0cc89324f8d2c1878e5ead7aa5123b0b726e8d9f742891aa5b30a2584952a9850ec352899d865b91244cd4a1c5e116e85373ee8d937448d1ead36f247626e4cfd951c4e17064d5e612389c3ed891d84cb7267dd1a1426c37158762b1238dc2e8d0a1235e1d24f0f1c4830a0ea14a75ca154c89d848db542dd1b147472418d0e363c68a50b79a388ddf7275c9b3245b1e6c509373edc9962f52b50af5e83ec248e19ae44d8fa46e11a6599b22f0e9f26e8d124c3920c3c712144c593970c12244ad4f2c564f0e58dc9e13d8b0999874cb14f09c379278b2c53330b8386cd658a66617070c93604530e2cc090c4e5c3302880210),(129,4227374,24,0x408f42866c248e1b79b092386dd29225e116e449c7275b953e6734b11b9d54c91d8473a3ce853a3669993224a74e78ac531e6313cc1a5615224c8d16f30a1585b953ee8d0a3d46851bbaccea98699943708d7224eb73eccd99244e6614470ddb2650dc234cccc288e17264e91a146e4cf309616e7dd1a3cd4e9924dc9b5225474ebbf5931d84fd931c6e11a39e1e7875a1538906142f42857af71f7154b0bd3a71e6154b0cc7a34eb0aa48e1f74552c265e1d3878fce7479d0a3456a57ab3984912b0ba3429e8d7879c993a7ce5c798c5bbcc2584f9eb7be8c2584f9c9ce8f3a14698992accd9322987241849397485030489129d5cb1553c2549b022318124e5c3302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p80 : b80.all test = true := by decide +kernel
def b81 : List Entry := [(129,33587502,17,0x40a142a548f5eb577d8552c2f0e9f666d30e4831d1a3c4c366c248e1ace8f1a664d3862e54e47a99b092386feb9a22617830e9acd1c46db9f6c78e372acc9974c18b18251e96b9a48e12571b1e6870b6a8e23a90652ad1a86ac288e1309063e3838f1a6649b9626d4a974818a048912b5ca972bd37e6de8d3e758932a7ad5aafc65715849be3e28f57e34c96c2578cb1137c78d1c606130e2cc090c4e5c32008c0a10),(129,67141934,4,0x47a142854a95a3676242611cf061e38573612470df6c79c9d6e7dc9b32dca96664c898251a950ad76ed0786069cff5794c2f0e1d666db9f3cd4a912746830962b9b3cc2585b9f3cd4e9930d0e15d73491c2d4a91a14585123b0df7874e3cc289617870f373eccd9930dcab3224c90ea142e308e27264eb63c61a1c68548b726d89164830a17a15e854a15eb547d8552c2f0e9c3c7d99b6264c15224c9272e98b242819010),(129,268468526,21,0x11e044ad5ecd7b359f9e367cee2ae2aef4f9d32c0c13604492a662d2d54cc2769d7b36aa613844e96ac6617e78e9f36c4cb030c49b024469e2aa6661275f47d53309f6c79913255f4c55330937a7ced3afee8a9985e9d3e6d8996061893604888d4c38b0ca766bd9acfcf1b3e7714f157767cdf18e2346581826c093022d0b142142857ad5e85b79848bc2f309158450b7468c3132ccd9f3c98724184c911404131648502068d1a95eb7fe6f2584d9ead41d183d42ca923b0ba14e8f184831a912869b9f24dc98e40402372c9c317),(129,2147516718,24,0x40a142a548f5a3676242611cf061eace8f1a664cbd7acf30aa585e1d666dd1a3c9872418c4c934e5c315391ea66c248e19ce857c8e21cd8f1acd1c46ce54b74a4897845b912d8f3936e0d393a70cb72acc9974c18b12231e35ead735a943b0b52a76a3b10b746dd0a246a96cf30961254a86ac288e1d6a50ec2e8519758511c2e4c9d666da95224dd12347ab5db1748ec363291d86d247144e1eec48ec22c509666d99126e0d19b0dc561d8ac48e370ba342848d7875a1524f0f1c1d4a750d6644ec2d0a911cd8f1a6e4db126870b1748312062812244ad4eae58aa9e12a4cb272ec0930223032008c0a10),(129,100398,20,0x1022468d1ed54d287616c48d2830d8f2c38dca972ca050e195ebd7c5f553c366ca83024ed6b36540930fce9eb361e9c3b6716144b0bc38754093049d9a378beaa785e9d766ccd9b2a0c09ad62d59502453e1cf061c798506c33296143708d502540a1ca063c3860f3b34cc91b6265a9d227c995993abda5062be4fb49e1766cfa830689b42a28e5aaf955235854186870ae5548d61506099a50286363c9873624593970c223c8912234c6870b4cbd59d1234c1a51387c60a2709d61434ac38b069584ab922e4db93a65d1a3c36b5e48e289c291c695846b7267dd1a24f0eb42af0f1c9971d60e270b932dcf9d68546b63cd0e161c605092e906201090304)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p81 : b81.all test = true := by decide +kernel
def b82 : List Entry := [(129,106542,4,0x479122446993ab289130db6e7d59b6e4db1216e8d1e6850e16ad8289c36edb73e4cd564e2376edd37448d372a7f1aca270dd7070d373edca937275c91726ccdbb6dcf93b74eab0a24761d98512c27ac7d23b0bc3c70a372c49b953f76fd57850f1c6e7db9526e4eb9226559b546858e30284c6ad52448ad6f37984b09b6e4dd1a2425b9f305570a3cb0e0eab469dbb77243a14e4498912302a1c284b830705b63c689487261c893664eddb7ae6ea384d9dbb7f4cdc470b9306e45b7c69c9b12f0c1e5838e487261c89726ce9922dcfb726dca964850617915e656915b4b922b0927468c1e38552144c5939714987241819008),(129,114734,12,0x1023c6896a5e5534a61e32a9ac271b9f6c78db7275178a8d48e222ecc9b6e4c59a6c49b952858bcb9362cd9af5de9f2b5ee54c0c89163cd4a15767c9913a6961c1b6ad57aeecf936c58f12aeecfbb2668c9bb56ad549163616c58f12375178abbb3eec9bb326cd0b4e5c32830a04a814223d6ad51e4b1487429d1834dcfb72656424562916ec5aca4561b5244ac245b955235e1d327d59b122eabc3acc8b72a4dd1a14f0c1c3c4aad1a76eddc90e44ba1463ee349b0b8307059a6c789487261c893664edbbbae732384e9bb76ea9912f0e53225e1cad991c2a46b93ae4c09917dc9d6c784ba304851a17774ce64709c7274d9922dcfb726dca964850ba01090304),(129,622638,9,0x408f2244c8d327699142616c49d1a3cd0a1c2c36b60a270dbcab389c2e89372ce8f1fb795671385d126e59d1e3e34d5599771ad4370b72c7c6e359c5617879c1a6858e147276ddf7479c9d34dcf957244cb6c144e17469c99376eb56badcabf3a51f1c3cc2589848e130bec247617874a3e3c709372c7e655bbde2f9d85e1e3e534c55130b42855c917274e291a6559b546858e302a356a975b9f916bac1385c9930dcf9d2ab851e587160d1d76d7715cff1b5dc2e489e7260ccebd95b8b4b5d270f1a636e17244cba3648d3c302960e7878e1dbab0e2d3a35b9f6e54b242830bcc915e668e2a6e1d2e54dc279e9d38552144c59397143530e4830304891264c953abbe3ed8b1e34a4ca91634e57af72d5c98f469d24f8d1eb5f7151d84d3e3c70f954c58728305140a4e5c3281880208),(129,2195502,14,0x478902344b5534a1d85b1234a0c363cb0e142ca05081922448ad8289c36edb73e4eddb6e7c98d356e9ba246addf7275d1e34dcf937244cd6c144e17469c99376edb73e4e65bf717cec2f8f1fbfa62989874c52130927851b963cdcf937244e393aa4699566d51a166048aad2245dbb2ab5ac245e1242dc9b7c68c9fffcb5dc2fcf9d302570a3d774b667709d6e7db932cb0e2428b068c4020217815ebc49972b5cbd53ea1d85d1b5028d182476d5a50dc4a04bf3a6cc6ca246e1b0f4c9dd9448dc2a049824f8d2e14786d6b4fa891d85f5123b0bc3ae0ca812ec59b31f54a1d84d5ac6b512c2cc8bb32a04aa166d41854685127c78e14ad5af48fb4a61766d41834a052c385092e3c30f931098b272e98206)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p82 : b82.all test = true := by decide +kernel
def b83 : List Entry := [(129,4292654,24,0x10244899323ccc1c6e199e60dc375b953e7af5b6e4df9b3ffccf3185f9f3c74b8d4c18756c144e1b76e3cc7d834ac2f4e8d4c383372e7c98bad8289c2ac59b396e64ea69cb8638a870b9994cc1d853061d3affd93e9e13e9cb86fb298ec29830e384dd127479d1b3532b60d2b0a9163665bc6b34ac24c6dbc6b98ac24d3061d323d3b733e91d85f1e3e4aeb73edca932e9830e523459cb8e8f383869c917275c9b32284c7953a548a793089785c992377cc9e2f09d6e55b9f26e890916e8d9e357ae7982b09ebd729eb9308e172648ba24dc9b72a75d1b3ee8f1a1576eb73e564c8936ccc1785c9b54685ae3c28cdb3304e1726449d583474ebb76ae8fa25616e4dc89726c8b83464fac1a29e1e7876f4ebee8d8a34dcfbc3cf0e955838e24285d20618122449931437157af2d42f10b61438dc2fcf3b346c9bd327ce8d9972ebec286e161550dc2c2889b87761437093226df1a3f2e9554370b9226e93710b7068c9eb35f1614370e35286e1344cdb522f4fbd32746951d36ccebf63e71b84f8e7878d8d7875c1a7064e144e5d40a502432008a0608),(129,33652782,9,0x1023c8913234c9da3050985d1a3cd0a1c2c36656c144e1ad5cc71384b3a24e8f1aac9c46ce56c144e1ad5cc71384b3a24e8f1aad8289c2e8d1b1b32f5e6e58fdba8f30a1b85e7585309d28dcab72c4ee52612c449b936e54a372cfce9f3c36d3091c261b6fb091d85e1d6854f94bcdcf9399848ec2dc996255ba612130927851f167c7cf1c566d51a16385188d5a4304e2ace891a3122b5ac244e1256d4c1384d1816b851e587160d1d56d771696ba4e138dcfad1a76eda8e23b7561c5a746b73e45b936e54b242830bcc915e67ba2a6e17a74e1548513164e5c50d4c3920c0c12244993254eaef8fb62c78d291634e57af5ee5c98f469d3d6b8c711a7c78e1fb95f87dc3b0be3c7ce353a449954c5871450294184e5c3281880208),(129,67207214,12,0x408f1ab549177ff1e6309d917560d727449930b85373e54f2c383aede9322d99d63098336bb8ae3930644ac1a3add3ff5c91c245b123393ceb78643912e4c3922672b66770ac1ab850e6c48d9e3b7643c313ad2b15ae944e1e34b4ac2e4c39226559b16284bc3c7560d5838e373edc9b72a592142e903048d1e344b9ad4a1d84eb72ad8f145870b171d5ebd7a95b8b951b0bc3a78e5e91e506c27b891f1b0bc3af0f1c287ca93b366cd7b973cda385f9f3cd4a15a973fcae7b0bf3e78ae52288e16a54a33244e4f16d45e116b06bc3cf0a1c226cedcb952eb5e330bd1af4f953a7ae5eb6450cc2f46bd2a7ceb63c52ae98b2ae1afef1a2b84fb12644ad7fb891fc27db1e6854a577a7de957850eac1a70c96a95ee57b2d48bd327ce955c78a2c3898b0e4e5c32830a05281280208)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p83 : b83.all test = true := by decide +kernel
def b84 : List Entry := [(129,268533806,12,0x1023478d12d7152876134d8f372a50b17583474a9726cd9af5de9f2b5ebe9934b61e34caec279a942ccc915767c9913a34dcbaeecfbb266cc9ab36b82f11a3366cda8985e1b5d30bc2ecf93af5de9f2b4ba89786d3324ecd15767c98d3a478a4c2f0d7767dd931aecd19362ed49975dd933666b56aa450bc25090b34b8f262cb068e4e5c32814a04a830223c6ad22b4894c258ad6122f0b93666d6122f0b3364c5ba3460909583570a3c3aad1a76edc8e34b5dc2a468990e8539126059a6c789487225c983664eddd74751c276ec8bef3089b8643a1468f393662da916e4d8958386c87225c98726ce9922dcfb726dca964850ba01090304),(129,2147581998,12,0x1023c6ad52448bb4f1b554b092726db937244cdaeb04e17264eac1a24c155c28f2c383a75eb9729eb92c8e12275d1b7448c1a152ac5cf30561302a44a914f26112f0b9324448b746cc58b94f5cae470913a65d1b746051a6c48f5d9322449b6674bc22dc9b5c785392260cdaee2b92170a3ce4c19127560d1d56ec89127444b2b08b726c53834f0f1891a5a895878d2d4709a726c5393024c9190f0c4ed2d749c36bee34b709a726dc9132f0c0a12f0f1d583560e38dc9b72a592142e903048d1e344b5f54a1d85b9534d8f145870b171d5ebd4ad678b951b0997874f1cbd23ca0d84f5aca4686c365e1de31c4c48992469e1e3850a93b366cd8b4f0f1cb923aa2385a9529532b9b470dd5225e1172700d762c9b62455b143d278b6a2f08b5835e147878e1a2274ddab4d891eb9738ca46b0b62474a54b9c5d69985e8d3a55b143d578d1c57095ab5f2b5a5b0b2244c8bd2a76ad7e32c4c891322d0abc3a5160d7c78e1a325aa5aaf72daa4530ac1a74a9a5c78a2c3898b0e4e5c32830a05281280208),(129,100650,2,0x468f12246bd69e18399547058550a34dcf8e6c79b1228dcab72630b96af5ab57af32e9143308cb4f0c3e347110a3e54a1e44489a61c9cba62c19004),(129,114986,22,0x11e0260898106810a15bbda6691584e1bbf6eddce34a4bc3f71a5b844bd1a71d181664eba36685363cd8a12091225dbdae4a1984d1dbf76edae32a4dc3f71957844bb1669e181a64dbc3a706363cd891440101373edcab7269c317),(129,622890,4,0x42851a347b9a5870984e5eb8e8c1a58706373edcab63cd8a172c38512ad5eb4aba248ac22a557b8e8c3e387dd1b16e851a3c549272e98b2428987241819002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p84 : b84.all test = true := by decide +kernel
def b85 : List Entry := [(129,4292906,31,0x11e05cb932bd5b929e6112b08a84e893a1468c1126fcdbd32f4a8d3a7aad5af3b47d12b0fda3e8e1342a56972256114f8d1e95a5689585d8b14ecd3f3c6c9917a65e8d3ba2b8b47dc570cad2e54ac229f1a3c45e9d2a712144c3920c096ad4aaf4ed4c79844cc23223c28f061c3044abf3aeccbb262cd9ea74ebcec9f44cc3f64fa384e0c9995c8998463e387a6656a26617a3463d38fcf1d2a45d99762cde49e2c9f693c3332b933308c7c70f11766c99a444930e4429004041a042851addbb4fb091d86eac1a32c7d23b0ac1870c5cb9d30a2584c145c31f1c3d6a96122f0b912e48987a71f9e3a645d1ceb48ac2ec599cd2c445f9d7e78d8e150a35bb972e242830efdc6238e8c19542dd1e1ce8d8a3448244891aeddb8fb0a1d86daa162aa7d43b0aa1468c5ab5e30a2584c125c29f1a3d729614370b912e48987669f9e36646d1d6d50cc2f4699d54c445f9b7e78e8e191235db56ad222428dfdc6234f0c195835e1e1cf0e8c385100404dcab7269c317),(129,33653034,14,0x47811a142ab7ac48e130ac1872daa16e8d9a3b6edaa166b34711b22dcfb72ad8a3726d8f12145824689129deb4f0c1ccaa382c2a851a3776eac1a7354711d22dcfb72adc9b624d8f141859004045e0260898106),(129,67207466,2,0x11e344891aed1a7feb92984d99d72511c244edd5835e1d38dcfb63c3863726d89372a50b17af5abd6af3247943308c9965e18f78c8dc2f0c09c554cdc2c48991af063c3a7110a3e7930e2a509a22498b272e19004),(129,2147582250,6,0x15ebc0ad5a544f245611571d18352a27922b08a95df1a1785d1816e8dba1468e1e4c3920c2490a04ad5a648f286611969e18393247943308c99ef191b85e181af0ebc1870d1e4c3910a28802222408a9380982260459397),(129,35132,21,0x4781069d7a34ee68ae238e4e9b6060cb02858956af5acdae32c53c268cb030d0e1e3e534c954f0b4285ab57b0d0e3b34c0c3b327ca6992a9e16850b1bad5ecbecaa9e1766ccdaaa64e17e6de8d7a64e9f3cc8d3030c0a322c48989af4ebdcb8fcf1d7dc595c2f8f3d3a70f9b62658184c398142cc09312644850a15e857b2c289a587b6144f09a7870ef78a6961c5f553c2f4e9a337b66144b09e7d8552c2f0f3c3a71d1a7664d9f304db162452bd7a14e9509d53ec198463a14d0e1834d8f353a6ca50b766754fb066118e853d3874d66db09617468d986c79b14247d30e62650892cc499140400868d5ab40bd42fb53ae8d98a0e8c0a3405a916040a1281068d6a74ae5b5184e1004e00c300b10081c6346353ad0e3030e851a3652df1532ae1b96d58968d1875f1c7428d7f9b69617468db030c0a123226b3028c0911214adff9b696137428352845d18746dd0a34490100279b9f6e4c7372c9c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p85 : b85.all test = true := by decide +kernel
def b86 : List Entry := [(129,49468,20,0x408f4a850a56755313c387599b34618994225895224e8d0a36ef6d9bc9613c6db9f6a74c982bae6a2585a95234685f6a75d1b6e7dd1e30575cd44b0b52a44d50a376f6dabca613c76fbc3cf0e9c6e7d99b3261b956644992a14295dbee4d99b7ae732384db93275b9f6c78d184225a9522dc9b62458bd7af42857614486c2faa90d85e1d38faa98d8585131b0bc38f4c9d746cd30a243617871d1a3c7cc126244995a142bd2a75fea9f630ba14ec5b53ad0e1f36698992b5ed5de75614c276d56fb056114ec5bc3a70dfd93e9e1766cd1f626589526d8f1842248b624593970c060d1a31ecd7b0d0e3b347cd866859b972a4e3d6a34a9ffc56f61762da9d6871b9f3668adabae4effc56f61762dc9d386f27944f0f19329e17874e3b3669b9f6e5499ea2d0ab72658bd3b5c6498d8724f116356ab2b10a762dd9a364d3970c6581860484b02280090),(129,98620,29,0x11ebd7af264c09960e16245d9b160665bb5f240c2f8f1aa8b240c36be4818571e142f1b604f0a12206dac9030db5c04e102ec59b1d6998ab5eb6a50cc2b851a6a44a2e3c386097a35e9c7a64f95261a356bdad8a1d85e0c3852a7fabaa61ff5500c3feb02984099d54c444a56b76ffe2c4b0bc30cc8992649f1a7851e0c3953579d53094ad636ba58599324f0a3c1872a7ea6228f8e1a83fc0f0387fe200709cff8801c2680b930e48b91264d9ead7a8d1a7ac0a258490132dc9eaa6222fcd9ad6c50ec2f061c28fcf1fad6e9dbb7fd4917845ba146893d3866b7e962746891b3cd4a3726d48b73e547270c5e3debd5e4c9b503e5958453b362c0ceb6b289c36be995874b5f2b0b6284959b162aadabad30ac229e1822f0a0c124de957a35e99387e9d77e7cddab52bfc9e630bb3e2cdda726cc98b995cc1584c65718561182abbe3f6b4cae2b08a7861e997a7ca9c26d8936287abd3a75ee6992c66118f4e3528548bb326cfe49e2bf93e98187281f4f081ef27d3c264f91bd5f4cb1342855d8b38ecfbb326c9d7af724e96c066103699884bd32f468c7a70ab6287d913255df1fafa64aa7864e4996061766c5e994206112c40b13245b142af8f936c49f1c3c6930e0d6eddb9d3bfa8c2f08c7c70f545e21d07544b030919dfd301784f530185e1197bfa602f09e7a7068154385517245481122cc9aa3feb9a3848d1bdff100384d7f3400e11ce4c391205c913347fd7347091a36bf80a070ff3400e11c2b8ca00709a7261c8902e48996c51b123c6db934e19b9f6e54b96)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p86 : b86.all test = true := by decide +kernel
def b87 : List Entry := [(129,557372,24,0x408f5ebd0a179f5521b0be962b1f552c2f061b1cf0e9cd98512c2f0e1eb38beaa584cbec289617871e993ae8dba3c68914b352b50e98552c249d1a3c729309622559d127478d56c1f612c2e8d127878e143751e9c6a50ea112c4c913e56f5ea141f612470bec2a9612b3984912b08a61244dc235e0c7a54ed56255c9d32844912542d5a7d844ac2290897264d916855e1d6c48a1f394285e7d8511c3be4fb184ae4c288e16a54e9faff64fa384fbc3ad0a9cafde4fa985c9b3ee4eb12ae0e194224a11a12eff753e5e13e2dd1b4225d0a22d8a123541b126c50f261c58346ad5af5eb1448ec2f06372af0e9f392ea5123b0d96a74ad4a247617070cd4a2476178706212226a48e2f08b746dd0a3448a52a9b30a2584a50a96fa6d84b09b6e7da9d6264a917850e12a142ebe3faa988eb52a44a3e38e891a3c3a8506c48a5da9427593227611cf06127878e3ac288e17870a1dbb7e83624d8a1e726ce393a6508922dcfb72a593862e060d1ad1f4c98570e8ae2d32595c2f0f1d3992b8b4c96570e992a4e1caa54bc22dd0a746df1f3c9871d7070d062d593866e58b95ab5b4cb157096ac9c3372c5cab93ae0e38346581260504b02280090),(129,4227388,20,0x102851a3423b0a26961615512c37b76144b09fe98512c278e9b6154d2c2c2a90386fbec2a9613ef0f3c1824dbc3a72cd9befb0a2784fbc38e85097478eba36683372e48a933176bd78f6185314bd5f614c2e8f0ad5850bc22dd9b346031f27aa988b9daf5e3d9b2f0e989362868d86c3710ea0f0c0c7a746bb16cc93b346c3133f775b14370d9786060db1667593287611c9c33c186de1e34f0c1d2e72cd9af1e9678309612525f614370fb63e6e138fb0a1b85e1c1835d8b7429d127478d063ec499b30d4eb52e550892342851614481c33523710d7875e0c38558512070cda52341c235e0c7874e13974a8583845ba14e0e3a3668c12af775a543708dd54c474bb1275eecda1ae6a258493c30f0f0c3fad2a1b846a70d6e95d42f08b726de9f3a5d89338c4a91a142ddbb4fa69158453e9a43e16144d2c2f0e063cdcb933f76edc7d550cc231b977478a9f7070d393ae4d9824a46a9168488932060dab56ab2b147feb98ac2fcfae185d7061cac58a3c6e9d1a746e7fc655e13cd0e353a55d8b767cd992f9278a8f19289e1e32c470ca70cdcfb72a5ece44e2a395699385a976870a8d767cebb32ec59b266981260604a002c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p87 : b87.all test = true := by decide +kernel
def b88 : List Entry := [(129,33587516,31,0x47af5e041ad5ad719629e134c0c34387b1ad3270bb166ca56b9c698ab84e3030c8d1ec6d549c2f469d60509092142850c584d2c3de2fa785d1e358b0a2585f6154b0bc3af0f1c7468d9828490100301890620489527020d3b592788d5aacac4ac58a7668d93a34ef68ae27a74e32346cab028c8992136ae71a64b613869818605181222428506c50950a15e9539c011a010200e401878df60d3308d18ec5ba14d4eb4386cd15b57ad56fb0561762c53c3a70df793e9e1766cd312a4cc14a15ef3ec2a9617a74e4baa97cbc22dd0a746cd15a956d0058804080270061e37a35e0c7d82cac22c51d38ccdb234c4a9330d8a1242248a0200685ab96ae3f3a6c60aa75716154f09526c08984005f1c20d8a3e34d891e4c38b068d5ab51cd4491c245810284a951a99a892384a11a2800b0224093e34fcebf3679b956e4c7372c9c317),(129,67141948,18,0x1023d7af42bd0615512c2c2890386d6144b0897a34eb0aa69617d8552c2f0f1b7874e3eaa6961766de9d3260f946244a93a142a5caf7183313d1a30fb12674ad7aff68c2584f95ab5e4f6fb05e116f46bc18ccd9f3ac4a93395d895624cc986c7930e42248b62858346a1468d0bcf30a2584f5fb12381c2f0639126de1e3861b9f6a74c95296eceb9a48e16a54e9fa9ae6a2584a312a6734b11b422488ea14685dd58512c276fbc3cf0e9c30dcfb33665b9528cc893a152feb9a48e1a0e4c193b41b612470b93260db73ed8f1c6e548b628dc9964e18b8183468c7b366bd67e78f9b3a19b972ac8b13b972e5a6628f538b52330b72655b162eb830e5a3461e726ced5e15c4f4e95ad1aaf1a2a9616e4cad1ff8b6cc2f46bc18ccd937a54ebe3e38f516e559132c9c317386581860504b02280090),(129,2147516732,16,0x418f5ebd6ad66d719629e13466c59cab4c9c2ec59d358bcaa785c9d7668c9b3cc0c343852b59b9c698ab84e19b1674b55270bd1a6ce62f2a9e1726de9c3274f3030c8d302848a93a3474c954f0b42855912274ed5aab8bcaa784ab028e0e1e3192788d5aab8aa9a184ab62879c987668d93a34ee68ae238e4e9b64698182ac0a322648ca61c58346a345b95275ab52b56ab7942b0f165656138b862b1629c9d36dca93a34f8aea3b0d75184e1f78aeac23463b16e85353a6caf19289e1766db9526f8e1a3cc0c14ad52e5ab8b860a726ceb726568f1a2a9617a74ad5b565651387be2db308b7a3570c147599b6e5499ca372e5b5184e15a34677c545e116e851d746cab226f8e1a3cc0c302848c8ea2dcab726593862e26b564e18bc7af72e58a7734cae3308c7428d9a3c769dab5a5cd958451ee34c96c2f8f1a36718992b6ad58ab6b4cae2b08a3a70f1bab72e6573a661187b8d325b0be3c70e9a62658952698706b5634cdb4709c3766ceb9428e13a26e6793a8e13ba6792384e1b356ae699b8b61b5c699958453e1c78e393ae449bb9ae4d2d86e71ae466118f87391279c9b3bc6992d85f1e3868cb72adc9a70c5cb3030c0a302445001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p88 : b88.all test = true := by decide +kernel
def b89 : List Entry := [(129,100412,9,0x1023d7af5f17d54f0d9c5f615c2c2b8b1615530943da62c2b8717d8570bc3c50e3b3460dcc7a731b4c270bd3831e8d3a7ebe2faa9e1766de9d3e64a93992245e98fb069585e9d1a7e9e49e264489ba36685183962f5eb58309c355f615330955a7469f3462c48b36985138568d3a28d55d15c4d0a157874c1c194e565726561159278a43a14e8c1b344db123d32ae36aa6612b6998aabc28f4abc3c70e8c5234ca61c58346ad5a8de6e7ecd9746cc353a68ade6e7ecd97860eb33671b9526509489132ebcc1a5616e7cafef305617e7ce8dbb67a6d82b09b2af8fbc3a71d1a146245dbadcf95b58c4b469db3ff953184ebe3ee8d9a7870c2e1430f489922f527d238ac249b933f6eeb72a4df1f3ce4db83429c9d3862ed5bb22b5aa24561e2d512c26890a6e4cfbc30f0f143976fde9159d121469c98372170a7860f1c6e7db932b22d56ad6a989a957870a1234e4dae3c29c983a3148d323a8dd90e4c5ba722e69698561e34b66c238e362829b1e2469c9818e4d9d5235b9f32dcab726593862e848818f3abd7af6ac59b4cc9117a74e3b326ee4c7a34ebe3868a933f6ae3628f8e1a6c48b1eb55ec5caef4a9d32f8e1f3d5ebd7b9c5951d84e3e3c7ca933498b0e0d3ad5ab9fd951d84e7f5367617264ebf3e6cf54762b973fa943b094feac46cebe3ef8e3e2c78d0e4e18ba814a0c281880088),(129,114748,12,0x4091224c960c2cac2c1a61585830a070f2c185612274db069656160d281c375f60d2b0d64e19b962e7f460d2b0957851e1e226de1d3965830b070db7d830bc3593866e58b9fc9830bc24dd1274788bc3875d1b34345c9b76f14ca070b72e7f12b11562449d66940e17245c9d3635830b2b0dfb4fa45958747cb2b09678509527d22cac249b936e58b9f7879e1d395d830a070ded26281c2f0a372a59e1e389c317767dc9d764dc91362e4ddedf30bc27ed30b070b92275d12177eb64f9a6612d593866e58b9fbd7e9b922dc9972cf4f9d74486ba3ce0e3a3668c8a3162cd8b322b30a270ab1629e1e366968d3a72eda6623b76cddad854cc2a45b72e7cdd9bafb0a9985b973ee8f1b345569d1b66ad6ac9c317d15c4dcb962af0a3c3c6de1d3862eddc6d54cc2dcb9fc4cc44cac8b6b30ac22a55741856114e0d39366148b396998aada916d66158548b1469e1e726de9f2ef0a3d2ae4c1c3aa469942444818326cd892b069c375178a4d489a5e1a91c55dd9f6a5ca9d58706bb266cd0bb56ad57cd2c45e3b60cd8b96664c91e7274dcb9372bf19d46e12eecf9e764c6b93a6ea2f13b362e4ac1bc558859c346540a50608a002a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p89 : b89.all test = true := by decide +kernel
def b90 : List Entry := [(129,622652,24,0x408f22446bd7aeb832f0ebc2871d1234f3061585e1c7468f373edca96ad7ab3c2871d1a257aeac1af0ebc28724dd9396330385c911a75c1c32e8daa16e891a6e55b9f2cb8f0e182a354ab59e1e3a72eb0a627585d4c3ae4c298756144b0927e6cff9ab0a613c68eddb1438dc2f0f0d7875e0c385075d9932d99d3b08e7879e14396bb89e1c196ffe6b6f09b522d68c1a75b9f2d1aed9918d6db18561c195b789d1a14a459b1b5add67448d7fce2c6136f0e1e6a50eb73e39b962b76add8d8bea1d8473c3cf061c28dcb2916e4d9f5235c9db775c1c34a45b936dcfa91ae4eb72c54ca12224bc8917ab3a246ae60c2b0c9d2e34ac2f0ee85622af0a0daaf0ededf4b8ac27cabc282ce5fc9fc595cf9985e1c3a7dd1b7448d16b9830ac2f0e3a347970e182abd5ab5e678c2866118987363c7de1c3a50b57b35ab2a96224e8d1e37671615530d6c5f552c249e0c7878e1b2931e9cc6d60cc2f0e0c7a34e9fd31615c3a2b8a63d1af061d39331b58330e2c2a6615a746b63c31a1c28987162b55c9dbf8ab8b17f162faaa617871b163c50fb936a45a91ae4e9532848894e5c301832649a5e244bc56ea44d2f09a7a7da972a751371226963e19cda269785844d2f0d889a5e1387dd1a3d52269784706bb62269784e373e5caf289a5e13a6c68b9734d2f10d7275c1c16e4db8346540c50288a81280088),(129,4292668,10,0x1024489326f3cc185613d1ef5abadcabf3a6d84b1126e4cf975c1971e1cc1a59586f306940e1d1834ac2f0a3091a5612445d933ef0f1b787560e3966cdec9830bc2e8930a185e128f4a9f7479e1c2275d1b5438d0d1630c59b162cc8b6bc4b468c3ae8f1c34ac59bb36edccb58c43148d164ced6c62562cddbb76665bb5f613c2dcbbd2a7de1e1cf06291a74593acac533071586af35b05613b5b0a9586b6152b0bc3a50aa72e1baad82b09eae860ac23072b166ce59a79278ade56ba9e152345b73edca9726e893a3c75d1b34610911322418562bcf3061584f0dbcf3061584f52c185611a2e3deb5566614070946e55c917274ddc99848ac3330917845b9367544b1146e54937267cbae0cb8f0eab56d699a4561d3348bc22c93936c49912fa62a83858912af0a3c3cf0e9ca74ee6b928661d7250dc234a393ac4a912f9629838589126e893a3ce0e3a3668c0c9922ddbadf4cac2dcb9fb7ee359584f9572749b83460e5b5985618f7edae67f09f5c78bae0c3adacc2b0c7b6b98ac36feb6b9b09fc6dae6c24cd2e3c5d7061ce4c1d18a46c8b6b30ac31edae6330db5ccbe1fadae6c27f1b6b9b095c6dae6c24ce2e3c5d7061ca468c7261c9d36a45a12224c818372e5caf5eccc8eb830e7a34c937e6cfeaa622ed4a943c764d9b326c6d1370aa342de9faeccbbd3e4cdbd2a746cde2c70dc31f8b19370f19d86e13691b889716326e1666c997bac346c218f586e21c364dae1e44bc35f8d5e2f09726f4f9e54385b936f46bd2a764f06e27a746aa16a871a327141822a062002a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p90 : b90.all test = true := by decide +kernel
def b91 : List Entry := [(129,33652796,8,0x1063d7af5eb56bd6ad281460e4bedf506c3ef6f8d84e2a1c2bb7f10b3452b35287599b252ad7691636124ecd8b97d97885bb366ae4c7a34efbc5c3617a74e77c5c361746df1c34a0c28182a5daeea48bc2485cdaded8a1b84a3324ec58d7e74dbe38b863e34b850e3c7ca939d6af5cb9c6aa2385a952874fc9e0bc5c5489785d93362d60d38694181972f5ab5c6692385993246cfc9e0dc5c5889b85e953a3550b34714185030557af4ee6972a8e118fce9b7c68fd77c7ce15b52abe993c5e1e34c8bc3a64a9785e1d5030c1c2aecf8b37738d32bb09c506140c155ee4cd32348c3a6499b85d1b3034ef1a657615060671a65761506140c1455f1f7c70d136c51b123c987160d1ab248e2acd4a15a9244ec2a851a664c95a491388c2cc992a4c2489d8495a666d99226626d8ea27616a54ed86e2fec38dc2746be3e724dacea44bc2cc99b16b06a830b0e0c979d4da385993375178b3a912f0b3266c5be3e6a4dcd6c44dc2d4a9d5062c3716b6226e16a54ea830706aa16a062a3428f0e9d3940c1489d8aeccea27613ab0e0cb79ccda384daa342875bff36d1c26eeeb93a8e13af8e1a6c51b123cdcfb72adc9964e18b91b56ad5caf1db062d9bcda5859936c58bbf3e7654eaf5dd9f269cbb62c185d7e33b12c25ebbe3eccb937c5871c246cf5cb97264eaf5de9f2a9cbb62c186d7e35a94c25ebbe3ed4b957c587143a7a7716547611d3abbe3e9cbbe2c19f0e3c70d2830a06281425001),(129,67207228,22,0x11ef5faf7ebe9962990672814250011165e18d2dc42463d1acc892266de996850a9d39024489326e7cd2b0bd3a646c8b9830ac3f5cf9585e1d386058a1956cdcd15c472c4c7d854cc230c343850d95a35724f14aacac429d8b36d891427626306625a346187a70a9d954eb7d32b093acac46c529166509112060c99373eb1f3709cb2a0c0cafdbe89785d9b26f4e3d2a7468baf4f47d54b0b62848acb92f9b886a8182bb7f10b62549d79373d3711cb8a0c2c38306bb1655d933772e6b6a866128f468c7261e9c7a54e99233940a50304a00220fd7a75e9dcd32b95c231f9d367c8d77c7ce1599720ccc8dc526a60d2f08b7264e8d22800a812a051811232b983309883724d9ff2b9ec2fcf9b1b5f8cae4f0b9367d89532748a002a04a830232bb10a195df1fd32c454e136c49b143c98706bb76ed5bf46448786062010a448136d8f14bf6f4c8d2f0a9122db127c39b143d23837138302243930b040c7224d911a70cd1a322dc8a721848b070bc3831b146c7890a16e4d98b6a45b936250080266deb9b68e1376e46b5225e14004448b8a0671ae85e13821c98142dc89726ccded72994c23a76b94c7611cf061c6c49b1e2844eb73edcab7269c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p91 : b91.all test = true := by decide +kernel
def b92 : List Entry := [(129,2147582012,24,0x1023c8911a8c9b75b650384dd37449d1b34369a45940e1746895550c281c2f0e147275d1a362ccc99365844b2b0eb9225e17448d1d6d844ac2e8d1b1a2e4dbc8d30ac2e0e3a3ce891a1b77430b2b0b834f0f3c2872934b2b0f749a5e134345b93ae4d9922dcab7265ab5eacf0a1c7468951a7566614070bc3851c9d37566612070bc3875b1425f6530385d1234664ccc225e199b611c26d51a176ed673245e1242e4fd94c6e174486aa16e0e1a7275c9b3245b956e4cb2e3c3860aa31ab53a559d1e346ca5bcdb612c26edd491c5e174785ba36e851a2439b962b1ab56bbabac2984ebc3878a59b76bac258548d1759d6143b0bc3851d1e7428d1d666c90e6e59b95276e9c895771b4e330ba3c55c1c1c31d0a246aadd911b1ad43b0bc3c3853c1870a372cdca93727548d726d48b32848892f2245eace891ab9830ac3274b8d2b0bc3ba1588abc2836abc3ba5ca9585e1d2af0a0b394dd1bc93c5272b932f08b62648ba364dd123459e60c2b0bc38e8d1e5c3860aa34ebd3adb612c32930e56285ba3448b1b2b56bd5b5d614c33130e5a306bc3850b1db35b16144f0bc38537cb14f096c584d2c35b16144f0bc3851d1e7428d6f8b09e16468b123b2b2c6b4f0ba246ab6d82b0ba342a548c6d615c3ce36b184ea91a3073b34ac50b36549d3aae4ee29e2c55c58aa9a587bc554f09a6c58a125235c9d2a4dc9b522cca122253970c060c9926978adda8f69848d2f0bc38d8b1e0cccb92273a75489a5e1a9334bc24dd124e5cf06a8bc439c1c3475844d2f0dc60d2c7c371850d2f0b62c783352e50ace9d62269786c54d2f09578513973c1ac3710e3971d1e7070d72c1a5e1e6c34bc2739a8d2f09a3a6c68b9734d2f10d7275c1c16e4db834648a818a05281280088),(129,100652,19,0x47815ebe2faa9e1a95ab59c58552c26093b3478e1bc5f553c366ce2c2aa61c5f615c2f0f1c30ecd093652a4cb6450cc231e8d28f4e1d3f5f157162faa9e1766ca3d3a7ccb12256644af3b27d32b0dac9f60ac2eccbc3a60d8aef27d3c2ecd9a6c48fb42a50e5ebd93e99985d9b6448d1fab7f4c5f5709fd31553c3a62dab8715954f0b22468dbd32f4f9d2b56bd9b575a6158453b346de187a350896264f9d62548d5af65089b5748f958453324ecd1b6264f917875a152870644b56b2b98330bc3860ddc5621552e553330b12255f1c34d890c6c50f261c580d7ad5abdc98f469d83a2a913874c554b09912a958853e35a3eaa585f1a666d89922f4e9c3e906261c7891548510014c582068d1ab5ead7afd1ef5b0ec264eb33669991249061c29460d5bb778b19370ffc586e136f8d3c303520c3852d5afde48ac3c5891584e2e1828954ef8d54c251f1c34e4c393674499ad76eda7861f1a38675754470dae35c94c269c987224ca418f0e1d28cc9333644f373edca8e40042372c9c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p92 : b92.all test = true := by decide +kernel
def b93 : List Entry := [(129,106796,22,0x11e044a972f5c60cc4fb0a9985f616330cb30bc42dd0a422493126472616330ba24ec99b3461e993e74ad5af56bd9b4cc93b346de1842258993e74991bfa3ea9984fdfafa62a998499b7a65e9f3b5f47d5330bd3a7d8932254e0cbd5ed57b56b2ad82b0987666b2b109762c51f364da15394ebd3af33291f3308c6871a9d6264a913e6efe49e2c9fc5ae4fa784eb132c4a913f7abb42a71d9f364cd362452254b4c198ae615330b12264c577c7f23311334d895c6621456be972a6617874abe3e70636287930e02982068902344bbabaa1984edfbb6b2a59070fdc655e113c6b9e5848bb1669e18326de1d38d890c1c05b1e2946dddd73751c274ddbb77f5a512f0b9134ba89785c896870a1dbbae4ea384ebe38d8936287859abbc699a385c986850e5dd33711c2e4c363c71b1424e44b93a6cc9140042373edcab7269c317),(129,114988,4,0x47ad5a8dbff3792c26db9f2b6d247166f248e1b7c669238734912f0b9126059c7e74cb72a7f34b11b236e5d47c71b95127ea2f15be2a48bc266a372af8e1f746048b7429d1b3546ad483fdb609844bd1af061c3a6599b6e7db95664499e25460d1bb76ff16326e1786148b3c706dcff5794c27b8d6db30bd1a71c983b76ed6fecacdc279992522ce0d7274db73e64493bbad8a1b846cdb21449c3c6b64385c983226c3716b6426e11234e49b9abcea985f9f3ce4c19d6d854c2275b14370eb642a611236b676248e1664c93c3dad98869c3a46e5d8346e5b522dc9b306448d6e7cf353ad0e3726d48954830a51b7775ce64709d376edd53225e1ca644bc394d0a3844dfd73991c275b1e2428d0bbb9cc89b846b9137739913708d72249393a6eeb4396f59912f08b7225b12726ce9432dcf916e55b932c5ebd6af5abdc83a58aa585f1a1362b8869c836aa99385f9b7a644bd1af4e1db6faa917864bd1a76c42f3096131a590a584e091771d187c70d3132ccd913e789924830aa42898b272e19001),(129,622892,31,0x47815eb54898dca8d8570e1912ca112f0c3132b870c22f4e9c3d66cd9c58554c35b17d54b0927831e1e3860d89996c8a198463d1af4e1d9b8c8a8384652a9a0e11b8bf8b17d5530fb8beae1387ad39318a58893b358d78851b522d48d12f4e99b366ebec286e160dc4e8d1e91850dc2306cdadebe91b8490d7831e1e3860da112c4cb53a44a15893275a9993e695846bc3a6054e99f64f9b85e9d1a28d3624d0a9c295377d5330dcded60cc261e99b4cc425e8d3a56ad5b5f44cc326d44c2f0da89856114ecd0b36f0c3d32844917a34eefa3eae17a74a9cbd69e18399198b291f330e52286617a54e8dfb8ca4c2f0c1c34d89141912a6f95c6616c48abe3831b143c98716035eb56b931e8d3aaa58a53eaa45e1d15491c2ecc9b1772a915845117a74e5c7461f1c344920c4c38f15485131640042068d1ab547c70f56bc91d8a6d891c4e1b1c48ec363e91d85c9b310a489d8489913ad891d84ed89621a28e4ba9448ec365491d84e09a9448ec365491d84e3f3a6ea3b10bb9c5891d84e3a30a85ba3628d12bb06c51137091bb72c614370be34e4db92260c891afcebe387920c28dca8e40042372c9c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p93 : b93.all test = true := by decide +kernel
def b94 : List Entry := [(129,2195756,31,0x47815eb62a260e1c5f513c2a278acbc3070e892966cd9c584d2c35b17d44f0947478d183a24956ad8a8983871ad44f0897e74a1eb38b090384c4aad8d6a2584a44c6b512c25170c3c3b1ad22b08a1249d9a762cde29e2ad53dc5f4f0bd3a70f62a62c5f513c2f4e9c2849d9b3366cc9b72eb3a3ce890a3436d3ec245e160bc4f0e1e25dd458d86a2f10e3551853114acf0a3c3c73bc932f0ba246850b3076b56b0c2988c597860e3f3a79d9a28cc93b166d89942248938972e5eb5d60cc36be60385c91726cc9a31699884dcbcfb060385f611330eefb066126472616330ba24ec5ba146cd187a656891a76cfba3e66133a5af99844d9b284889f5fc4646c9d1f301c3a3e89985d93222fdd1f33099d2d7ccc227dd1f370fba56fe1522c4e94be6e15224c8d37a5a603874b5f330c9d2d44cc2ec98b3645e187a674b5f330d3d2d48cc3c6969984d12d31b4cc24cdbc30848bd3225e8d3a7064c9d32cd97cdc4fb069585d1a36608fa6e2335be6958548b12f4e8d1472f65228661356b8ca47f09a7861e1d3831b122912d5a954ee61133091764dd99166cc3624f8d5c562b8cc5752615854891a2db127c6853e3831b143c98716035ab57b932e5b61234bc2f3091785e6122b08a122dd1a30f4cbf3634ecab50747d22f0bc3a4747d22f0bc3a24c0bd2e48ac22acf5a3096130eccbf3acc89b7c68e1324906261c792144c59001081a346ad5af247629b63e91d873b123b09b1369e187e6ced89621a28e4ba92389c352891d86ca923b09c85244ec244c89cea48ec26ea3b10bb9c5891d84e3a30a85ba3628d241850952b76ed54c245e13172e6cc28961305170c14f8e197e745927c69f9b3cdc98e40042372c9c317)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p94 : b94.all test = true := by decide +kernel
def b95 : List Entry := [(129,4292908,19,0x11e055ab5d44f14c98a2668386cb0a62a98513c2e851a3025e991a3944cc1b0c8fa89e15c7870c25618531187669d99367ced5af32cdafa89e1b6b509c2ec59b12f0c7d962e1f513c2ecdbc3048d0e7a35e0c7a64fbc3c74e14b78beaa786cef8b09e13074fd8b36624cb55b65138558b1439e1e298da60d86d2e1439e1e18f46897a7ce9c8932630a1a0e1c6b614c2a45891c34a62c18361bd962c27877c584b0925c29d8b3eb8f0e19a62c2b871615070dfc5f615c27de1e7830494d31615c2f0a3c3cf4f9d3860de49e2cb1553c3962983872c6b4f0893aecfbb166ecd9b37f7c5f4f09f7429d1e3024edfb372b74c270ad1a331b6b270bd1a704ba30ec5ba1475d9f7478d92358a78b15715fc5f553c27ca5f998da9998463d1a79e9c7a7ce92bf8ab8b17951b0cda55341c236b795530f18d6ae17260e291a2570c5c287143d331b4c0708c7a35c987a71c893aecfbb16ecd1b3256bd9b351853164a62d5f614c2e8f12345223c18f0a3c3c70c1d936aa30a62296a53e1c78e18cab286c39566958570c1c299921aec5bb346cfb12a844b132440dcb97263cc62b745844d2f0c2f308e112445bf36f4a9fc93c593099b8728584f08974288ba36e891a82e48b912e4d991a60e9eab56bc9b61449c225e8d7a64f9d23a2b8a4e86e21b7f485c570e90aa4e1b2154dc234f1bdf4855c27c4b132464e84e2bfa5af13872b53270db5164e1742891a3d3b4b5e2709e5629d9a362c4bd1af4fbd3274a9c485130e400520c081aeddbb1232c1c327419d63c6958723711a66485333644f4e9d6566958548b14784d86e2e2c98dc36dc1a726cc29162472c18800841a70cc4890235aea8661d5d501c38d2a0384cad123476aa6222046447830e148346d5ab76ad79d4b0ffc5a961384bfb5e770bc3890a0c523458a3d95aea7878c9a4f0ffc649e13cb460de32c4726716ccee11d73fe2d7709e485065cb9ff1aa984a1e5a306ce9ce851ee2db26c23b8b710c7a34e1234e4c3936644dbb4e4c19b7ae4897875ca14708917c6b93587fe35cb09ee32c471c9833ae588a1a664999b22800843a9c3373edca97),(129,33653036,23,0x102344891a9deb4f0c1cbbae4ea984edd5835e1d7860e1a3776eac1a735754470bc38748b73ed8f0e18dc9b624dca942c06356ad52e5bb8e8c1aff3484c26db9f6a44eb72656dd8da42613757fb121309d6e55991666c9be34f8f9c247a8c1bd76c74e2709dad7f5b123b0f16627860d1d666c90d3977fd5d5309dbbc5899b87fe2c3709bdac48dc249f1a78606bc3a70f373e249eaa22761d57511c376c5113708d3e7a6d90a24e1136238869cd51c476b5dbbad889b8469cd5d511c2f0e1d666db9f3ccc9132372ec1b963cc1b869ba36e891a30246b73e79a9d6871b936a44a94ad52ec16a47fb5d270893ab06ae14dcf953cb0e242830751b76efeb92c8e13b775c9d4709d7c71f0e3c2cd5dbb6226898560c1a73fd734709d376efdbd73751c3ae99a384e0b3ad8f1acd1c46c95d687354711d6c48a373e45b956e4cb200211386)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p95 : b95.all test = true := by decide +kernel
def b96 : List Entry := [(129,67207468,23,0x11a044891aed1a7feb92984d99c9d511c36f2a542f08b726cca11244edd5835e1d38d893726dcfb63c386372a500968d5ab54b9fbc90985b9f6a44e95b17484c3a5890984aff6242613b625886be3e72a55fec484c2dcf9d38dcab3224c91ebd728b727aa889d85b9322d4a9d3f76edd83ad8a1b84899bb461511370916e4df9b322469fff5794c2fcf9dbb06ed3fec78dc26ec792370926e4c68932d48b73ed4e953d36edde2c70ec345b937244c3e3c7cc89a3c6b61d85e1833a9d8ab6b62476124288bc3c76c37158762ad62471b8490abbc5989e1832f8f9e1345e99d6cc445e9f7878e8d6854e14ad52b5dfed792c27560d24dc9b73e54f2c3890a0c1d46edbd736d1c26f5471143adcfddbae226898560c1b7e6d889a2611af06391279c9b30d0a1cb7ad4897878d512f0b930285b912e4ddc726120c7225b1e6871c9b2875b9f3245b956e4cb200211386),(129,268534060,20,0x408f1a344b56ad36c62baeb6c2984eab122eed2c286e11ae4eb91264c0a377fed725309dbbf71929872a943b0ba14e449833f6b92984e9b34d890c6e7db936c787372a58bd7af5df5544f0e2a260e1c6d513c2f46893b66b62a240e1c6b512c2ec58924fcf1dc58501c38d6c29844bb1661d9a378a789f5544f0bd3a49d9b32c48953e4ef5ab56982b156c140e17244c98acac426d5361444ac33183710d7d830ac231a9d2a44c3b32ec9ab122cd8a3f5e9d3af27dc9f3708d762d0896a74a917664d9fc93c5675c944f09d626508962548dfaf962983872c6b4f0896245d8b2a75d99767cd9334d8f3624987164e5c3018f1a7363c5a4c98336ca8e2f0f1ad85e1726151a14e4db52a7488b33468ddb6c754c275b9f6e58999b21449c3775b21530b72c7dc9b33adb64384e91a34efed63c961dac652c2e8c1a3c4a9719d896125c5959385d8b34e4c1b6e7da9d32d48b726d0b1513460d1b7c598ac50e370d4a1c6e17428f393a60d595a86e17274db73edcb13522c499b0dc5ad909b844eb6623a468c1b7ed959b84db73ea458932d48b726d4eb42c5468e48310012e90304)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p96 : b96.all test = true := by decide +kernel
def b97 : List Entry := [(129,2147582252,28,0x11a3c693360f1ad8261e35b0ec2f0f1472608bd2a74cd6ad62e909874b1213095b21484c246adb6242613adcab3224c93e347a8d1b5c5891d878dac4b09e25df161387be310b355ad247144e1eec48ec22c5393a49c1a7878c716564e17261d8b364ccd90a24e1e35b21c2e4c19d6db21c2748b42a504d86e270e344c35ac48d130927c68f51a3ef161b87db0e370bc3ce4d9826a4599d6c84dc245a1528268d88e2d6c444c3ad988a1322f4cbd2a746ac188008e2e12bd78166259ad65e183c6c609b366cd6c58552c2e8d127879e0c306c494938a658386cc47851e0c30ecd1b1712656b38db593871b6a3b0ab142cdbc3049e1e1c52b3c3cf0a0c12f469dc55c5ee2aa78657b8aa0e1f71ad5c2247635aa56114ec5bb346fdc710d28f4e9962440d6ada3caa5864daf244e112f46bc30f4c9db3c68e2b878d2d270bd1a744cbe34715c2f4e89742bbe310b32e8c3a366891e485130e400520c08549a72e1a3c48d12d3c30d895d5835e1dfb8c465b127860d0c1cd8f14a3264d889a261583068bd21444c36c28938560d1825a149d3b444a1308a7c68f593222611d278d112f0f1a2256115c6889785d9b353b444b2b08a7069e1e726cc0bd2d851c22560e583463428648a00211b956e4cbc0893a657b595669586b2b109376ad64c1a5617874c3b326c5e46e2fb8c8dc2f0c1dfb2acac2a4589344da156c4868a6c78a57ab56cdafb8c96c26999236f0c2112f0f1d6264893b366ccab5854cc2a468bb9854ac22b4c96570ba2469e1e3024dfba62ae133a5aa9985e8d3b6ecd97860e8bb3a36c2b874c96570ba2469e1e31274b5b330f1a5a66134f0c0b7a35e1e3a6d89342258992256bd5b4f0c7dc652617860d3624449b42af0eb63c506014c393974c10316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p97 : b97.all test = true := by decide +kernel
def b98 : List Entry := [(129,8421662,28,0x50a1418491030dbb6fb058185f60b030bec220617d8480c3a3ec0184b151425f612030be2c79f611030bd2af0f1d3e2c9b0922061664cdd4ad7ecbea9206195f540c23449fbd6d244b030d45e2a8b240c225e8d262c73d3e753850c56dd489606117a6688184ab22659d0a7479d1b3552adfb4fac2818697d60308d147eedb4912c0c34978a92ca0308a7c3898b1af8f9e4e18296b74a4581845e99a40612cc49957225c9d726dc1a3248898a142c59d73440c3aa88818591678789b52a773471669220616859a9d2ae8f33266cd5adb3480c3b289018589578749b62c7b34b1669220616855b1e2ce4eb3266f8cd1030f19a40616858aeb9a20616a54edfe1f500c27f8d940309ee35500c27591662549f19a2061e33480c2d0b157429d8b7225d9f7479c9d664cd9a32488dbb36b07d803092227eedebb79a162a386dd9b41f612030b42c49a910a56c7d80308d3e6efd9b2fa2481866b50a56758f9a0614e14358fe21c344913f4275951c0611ce85117448d9abf6ad3e9140619cd83169b63e701853860b63f8868e1448fd09b652681846b91249c9136e0d197831e1e7874c14b366cdab55c05138558b147aed5e2c81cc2b46051bc699c1858932a684b0246c8d9b356d809170ad1a174ae0270ffa404e17a7c5bd1a5449bb56ad57036561fe074ac3653015846ab122eb2e0cf8b0e783053f3e78dd9e20449c36e07da470be3c7c5f19409e126278ce0470d6ff8ca0c2ecf9ee34ca0c25899b355a3cda5c6901384d312625e0c0cf46b50a7a3dbff4ce0c26de9f4c398930cf46b50a58ab02444edab56b88122b0db81f652c2f4e9f17c63027849db7c7d9132c29811247ad55c60715c25581125574c6057095ff8ce0c2c49b024c4a918d5748151b0954e1433e1cf8b1f3d57fe20170bd3ee44bd1a15e957244e9bbfc3f88fc6aba40a8d84aa70a19f0e7c59f1f3d16b6902c2e12dff100b84f270c15e8d7a7de953bc398aae3038ae12bc670398488cadff100d85f0e0cf8b3a247aaffc402e17a342bd2ae48ffc623c75d9f764dd8b3668cd3b369e1e3a4e8d2d15c5a40b2b853864a342e9036b617a7de1e3a58ad5c60553c256b6502c9e12cf0f1d266d81270698117064c59b5668f19409e1266cd3c3c76d5aa5c630278499b7874f55ad19f0e3c9c305ad15e8d4e1433c3c74d19685981268558116060a10),(129,8423454,24,0x1023d5b95b457116394d54f113912152b12e1c284ca54ac42970e18e8d1b3d5af6992cae13531e0c7a34e261c5a9d9c554c9c22714f11927fb6c2b85d1a7265f9f36f0e1e3a54356b95745b115394d64f113912162712d1a24549589c42568d18e4c9b3b56ee98acae13331e0c7c38e251a569dac964cac22b24f11a27fb6c2d85d1a7265f9f36f0e1d3c593860ac0a3024c08908f36cd9b93aaa4e3708e3941b491370b3264a9614a46e124d8b147468f113749b88cceaa938dc23a850a5444dc2d4a9423536a54370946c5893c387a850b5b5389b163ce4d9228e48b83464e8d0d3ad5ab936aa4e3708d3941b4913b0b326468e152276122d4a947264e923751d88d4daa938dc236850d6a50ec2d4a9425535a943b0946a548bc3876850b3ad589a953ae8d9128e89383268f0e4e182a814a04a81880808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p98 : b98.all test = true := by decide +kernel
def b99 : List Entry := [(129,8429598,24,0x40ab56b4e9cb1989e1c182a8ccb262e12769c9b7068c8ea2eac98b849d3c564c5c24dc9b7068cbc3878b270c742d6ad22554c1b08cba5546c22a42e18b850e992aa60d846485c2970c1cf0e1d3c9c286956547c37163316932c6611c3244ad2658cc23864c91a4cb2b87fd265b0be3e7448eb9630ac2b870c154dd1bcb1593c24cd1e0b3349553308c4c393850d4f44f113b521e0c3da2d8b42b14ab2a5614e145a61c1b42b175a2a56178745be1c7851b7069c193858ab028c0930224274ea14a5d549636116e8d9a2952a6d64a361385655291636116e8d142541b146c48b270a78350a172a47a898b066a14a9d2446e47b14385c2d4a853b1ec50e170d0b32eca543b0b62c6eaa4e2f08b32d4e926a44a853d428ed652a61324a9595288e17064d6d858a612445385a56552a984d6d64aa61249c2954c5831497617885d0a3468597874a15264ad507850f67662664c91136e0d38327072818a04a81480808),(129,41975838,24,0x1023d5a772b68ae22c7294ac6e54ac22930e2ce8d1e378ab889d3ada62b2b84b7f8b6ae17469f9f3c6f14f156c56553c25bfc713f3e78d933a54356a6b27889dcaba2d88a9c9122d5b12d1a24648ad6c4ac589936b0b1985e1c176ad884ad1a31d1a1474dd3cb1593c24eae98acae12b23fe985b08a758589c2b46897871f9f3ae8d1b3c593860ac08b028c09108f365dc9d61b8871c954aca52370924c5873a3478dd26e2172e75949c6e11dfd2d9b85d1a7e7cf1ba4bc53a938d2f08efe9c4fcf9e362ce8d0d3a59c5e217726d87621a72850d4ec4d4a91294333b13326468eac2876178709ea76222d4a94746891d372eaa4e2f08b9b65271b846d0ffa60ec249d6113b0b52a45e1c7e7ceba346cf0e4e182a812a06281480808),(129,276856862,27,0x1023c89122eacc2b0ae1c3158b1426ad6a5a62aa7849ba347ab68f30ae17469f9f3ce4c9dd15c52b46152b08ad32595c2e8f3a1469c993a987162ac0a3024c08980d22448b6b309c2b468c562c509ad568e992c9e126e4c9dd16c527461627089d31595c2e4eb91265d1a3c946952cc0a3024c08984e182908f42850db3512c2d8b14664c9119b3a55949a5e116e8d1e9d63cc1b85d1a7e7cf393276c37152b1848dc24aca8e370ba3ce891a7264ea62c386a818a05281260350a1435cd4470b52a51993244674d93654717845b93276c3b151b1844ec246ca4e370b93ae48997468f252a3472818a052812613860a80808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p99 : b99.all test = true := by decide +kernel
def b100 : List Entry := [(129,2155905054,5,0x409122458b9763342c54a198da5a60b86d716330e975a6613c55a142c72e58fadac9c2a859ab5571b5c57095605181125c5b5938550b3464e2e3c3ad33146d2d305c3a5b88a967850e5ae984e1b16d66138550b3466b696ccb612cf0a1c5c7871d5a3460a135aadc756305c2b468ca3a64b27849b834e0c9c3b7163316932c6611c9468cd16c470ad5a393ab27849c890eac60b8568d1829c897068cbc3876668b2a661d2d58cc27749963308e18946cc4a35f0e7831c1a3854f1660518126044c10a142858b97632c1c346198dad8a0b86c7143b0edad8a613c3560c1c72e58fb5cd1c2c899ab536ca5c3708d503140915c6b9a3859133464e363c5b553146d6c505c3ad98868e7830e6aea88e1b1ae6a2385913346676b64c7611cf061c6c78b1d6a54a12233a6dc754385c2d4a9493654717845b834e0c9c3b7143b1593287612c94a94b0ec4706cd9353a717845d0a0ea870b85a952849c917068cbc3876a58a1c6e1d6c50ec276c9943b0962894ad44a55f167851c1a3834f0e503140a5024c202021386),(129,8423694,20,0x1022458916cdcb95306c2b871e33656897a64e8d18d0e342c54346891ad5cb56305c2b469d356970a7c68f0e18d0e342a593860ac0c3024c08908e903240a80804),(129,8429838,20,0x40891a246b592c60b84d5a5c29f1a3c3863438d0a960b1625edae306c27ad5cbd53ed1986cd4d184e112ec5bb266de993eb851d34b8f0e18d0e342c553850cc0c3024c08908e902a40c80804),(129,8487182,31,0x11e24589154306030faf8c0617878e5ec9f300c269b126c79a1c2d7aa7d40309a5c2971e58713161cf4e9528346459b31e9c3a56ad47a70ecb02a6e17a74a8d4c592144c3920c081a24689194305030fcf8a0617874e5dc5f300c265a916a75a1c2b7697d4030995a2569d58712951af8f1628386469d31f1c3c5ab547c70f4d02c7617c78b0e4a552144a3520c089c305),(129,8945934,20,0x408916245b36569d1372e54c1b0ae1c79e9d32d0e0d18d0b150d1a246b56971e1572d58c170ad1a75f1e34d0e0e18d0a964e182b030c093022423a40c90284),(129,10518798,30,0x408d12246b4b853030f8d302459e1c28307448972860d8570e787063024d8b144e143108f42850a932e4ceb08e13b71c9d3238b4d612449c36df6112709f666c9b93225e1d3845d1a304928d48312140b528509b64a91b846bc3a902ba346091c4c59214483130e0c80804),(129,41976078,14,0x478112246b5738d725b09d356970a7c68f3030c08b42ac093438586142152a5932c7617c78b1c4a5528d483121440402058112245bd16e5e7a7ce956060d302498b2e3cb0e0d18508270a98206),(129,276857102,20,0x4089162c4b3656893bef18ab85e9d32306b42c543468d12cdae982e15a34edab4b851efb8c96c2f8f1a32307342a593860ac0c3024c08908e903240a80804),(129,2155905294,20,0x1022458916cdcf76c55c278cd95a25e993a3463438d0b150d1a246b573ed725b09d356970a7c68f0e18d0e342a593860ac0c3024c08908e903240a80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p100 : b100.all test = true := by decide +kernel
def b101 : List Entry := [(129,8423706,20,0x1023d0a1ab0a2386ece787b5b113b0bc3c39e0c1a735a54170cd7830e52a5ad2b278696144f0bc3878996a54c5775a5f5309f2ce0e1a1ae44b93664c50d58511c2f0e393260eb52a4635eb57aca9f3b09f7876c3b10d7830c1cb1b54c2984c6d6547617831e18387aa3b154a62a1530a1d86a50e330a51ad4e9930d4895a0a2270b85a9522f0eac1af0c1c19436cea530917461f1c3cc899a1d3ad5acea98ec2c899b3039b1e6468b2214482d2a14295e9cf061cdaa513c2e8ded530a616264abc38789914c3910a30693854c591120c0a142a569b1e4c38b558b668d9b9c5899384e2d1825d1e767c99bbd7930e2dc6d4a985b163cf4fd3ef8c53c24dc9b12f4e191a76959b379d9f7478d9dc53c4ecd9926d0e342c54d0a60618114e143302480110),(129,8429850,18,0x1023ce8d4285b9549789c891667acd8470b9326d9132261b142c7ad5abd64cc1d84b58762397a660e33096ad9ccb1d859132cf0a1c186cc54a15285beac60ec26f3b123b0b126e4d997c7da9d2255e0c3072c6cc282e1b3d6cc2984db53bb30a258716144f093eb6614c26da9d32d48953162d50cecc4cc9913665e187830e14a15285d7c7da9db6f8fb126e4db53a6489530f8e362858f0e8d6e5dba9f389c2f8f1f126683a3159444e170b52a508ba3c6d913a8bc55aa3b1287185e1a9a38bc2f0c1c1852c50a19d4a1784a1132f8e3a30784d074633ab1117478db2262c7322c6910a0a883028d0a347b9478d1617099b5638b1d873716570e99b6b617a7cee99e2b613230d95397170c7c70f32261470a6468b55b3734c655709c3366cd72aa4e1b1a4aa9384e672aa4e1644d91634ac50b126ee6d8caae16c58f5cdb1955c27991a64589bd3864e954e1433030c0a302280110),(129,8438042,24,0x408f4286ac288e1bb6238b5b14470d932c8e12cf0f13783069ca54b59964f0ccc289e17870f132d76b52d69513c24cf6b4cca612c35c1c34e44b936675614470bc38e4c9d6a54a11a95aa509b6ecad82709bb2a609c22dc9912f06114a35e1d2a78e5ed9e614c27ad5e9b63ec1385c991363ec2987db1f530994a546bc18f0e9f36f0f1c296ed50b79d5317845916c50f19a3428dece67d8c27db1e6a75a1c2a50ce73308e1726489b644cb56b7470a9447091b771f3310c4a34fb53ad48957070cb2275178a8e15225e1235298af54fe23ed4e957245c1c322591316e8d94747991634885120b4a850a52d44d1270b0a264e1b2a4c9c2f061c6a74adba9f4c9c3cd499384e9f1ae4c89bd76ed954a6e178306957874e3b3ee8f39326ea2f1289a25e16144cbc353499785e1e38d4e9572644bb362c9914428a1a4c5938544483028556159a5a30a958745711c2ce8d1ba58ab889b83464542a5a30a958745952b0bc3c70b53c554c6c38acaa784b3a3c4dd1b7070d52c554cac24dc1a3228e9560518114e143302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p101 : b101.all test = true := by decide +kernel
def b102 : List Entry := [(129,8487194,26,0x11e14a9d7af3e58c061766cf9c19b1630185d1b3d38c2f1686160613966944b03091a4bc4646b4616061bcf9858184f98d0c2c0c272dbe616061d1f2c0c27169d3ea4c8d137b8d33030ba3071d9f36d8a322631b1e2c2e5db7d2240c2fa448185238d030bed24061aafaa90184ab9226161c1835f489030bd1a74c9fb77e2de7a706de7a70ab92274cbe4e2edf240c265f4c9030bed120617d1240c32be48184a9822f9c6818787da030e2fa60617244c2c3830c8d8af9c48185f3090308c7a70af6f9206132f9c4818568c7a6469d3e4c4d9ad2240c2278cd203099cd2440c3c6690184c91b367fac90309db3fd648184e8d12cc8bb32ecf937460dd4916061bd7ea38b030c5d2a2c0c255e14195525818469d3953e58184f93a922c0c37afc5a8b240c2f4c95a8e2c0c2b060d3a72a7cb0309f26273a92030bb266c5dc746365315cff6500c2f8f9d2ae8c147c7170c3c98b0e254ab5ebcfa630185d9b3e70a5c98c061746cf13b74df44a030be8940619af9a501846d6f940611255f44a030bd2a74c913f926501849c9acd280c366b44a030e55940612644e8de2b280c265d18aca240c3c5650184cba3024dd3b77e2de7a70ade7a706b91274cbe8e2edf440c265f44b030bed220617d1240c32be88184698134be581866dcf9806118a468932562be8960617d6440c2fa888184a2d1825e9c1bdbe88184cbeb220616a51e992a74f91bd7f2593030c5cac4c0c235e0c2996298184a9d3993e98184fdebf1724d1030bd32372593030b42854e9cc9f4c0c27c893b367fcd10309db3fe688184e9522e8c3b32ac4bb3eec99b1771d186c51f1cb8cc573fb8c030be3e746ba30d8a3e3830f16bd13e30184fdce34880c271b14644cb3a36e8c3a3c4a956513c562898184e59ad3240c22714f1192ad2898186f3ea260613e62c5130309cb6fa898186c7d30309c6a74fb132548dee2cac0c2e8c1c767cd9427738b220309c7461d1b24b862a1698b2e3c3854ebd5af7103ed61e207dac2f0ebb32ec9bb166cfbc3050e0c976edd3e207dac2e4ebe38e4c11327f2813270e58c09e13394099387281a4f0b930648931377fe206f09cff881ec3378a603708dff8ae0c224e19fe079bc3ff103784e7fc40f61ff8c470c9db376b80d270d70184e118344bf3af8e3b327eeffc6506139fe503d87fe328309c3aeccbb3e4dd18374ea8112f0d54c05e13246a8132f093a754089786a81a2f0b930648d50265e12626effc5506139fd503d87fe2a8309c3aeccba30ecfbb266c59e4c591124c3910a041a146851addbfb87c0c265d183ec89ba36a85ba3c5890e153a34eca0302c2f8e0c6448b1eaa0382c35aa8140b0be3850f553401612d2eddbaa07cec2f8f1f32273aa03b0ba3c6d913645895501c161ad540a0585f1c287aa9a00b096a8bc554071786df15405e17460cbe3e784e75407617478db226c8b12163a353b76f281f5b0be3c7cc91cab816c2e8f1bc93c5940b2786df19409e17460cbe3e788e55c0b617478d93542cb2224a870a049c305)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p102 : b102.all test = true := by decide +kernel
def b103 : List Entry := [(129,8945946,6,0x40854ab5eab16f3d3e35e0c3b562bd1a74cb022d0a9c6060a5c99b5c68d86ced8dc36132c089d1a52cffc5c3613bc5ce0d87fe2e1b09de36b86c250cbe3e71d1bb8cc552e94c1b095dae306c2506d978778bb1197c7de1438e8d8c7460f1aab16ad8d1644ac3a5c89584f1cb9732b913308c3dc6992384e1ab972ea4c2b0dd4e216b449e18f4e196060e8d237ae5ccae58cc230c1a9974aa9b87fd2e970bd3e746dc662d2e94cc23461eb58aca958581131c6992d85c1835a158ad7fa5c56137a5ca9585e1d30f8f8bd2ec431f1a3c70adeb916adeb2b44bd327ce8d18c0c1a6871b1e6045a15285a956b915a15ab678b2b270897a64eb022d0a8d38b862a16c0c145c78d262c38555b366ce35aa4e1b1a62a9384e7f8aa4e1767d91634ac50bb8b463d3834d893b8ab8ae62662b8b8f0e18f46bd3874cb030558146044910a142950511c539e0c7878e5ed9e511c3b3ea2385c9b3ee4e9e7070cded98511c27a73c18f0f1cbd2eaa542f08b7225c9b3ce0e196a74a9834987221444a262c889202009385),(129,10518810,10,0x408f1a146b97170c3d6b4cdc5b0d96d6289c2ac5893ba678ad84c9b644d8117c78e3030c8d30285890e0b4a956c544c6c3c6298d84e3030c0894c6e4c6c366e697263613966e4cc1b0bc3874609605189922e8dba307899abd72e6972c6611860d4cb9a5d29585d1a3036e3316974a6611a30f5ad0ac56a95e767c99b16638d1c5b0f1a5cb6119c6988cb8306b42b152d2e4cac3fe971584dbe3e4c5e976218f8d1e397ae5cbcfbad1986cdae984e112ec99be31b8cc2658113e76e5eb2c08ad12f4c9f3a346303069a1c6c78a16bd74450d84f5ce34886c271d1e3572d699c456136c899c6c7991a2cc0c3028c0892a55ae4d9bc595938550b13378b2b270aa1624c9da58d92a7849b022a858d38c0c1435734b22730b031a592c58469c605092e3c98b2e18393850c423d0a1429465438d52bd39e0c38c289a387a6144709b6144cac2c28997845b912e4eb93665e1c3d3309a386d5b7c7cf19ae6611c2e4c9b542c7139d79f5943309f787063a36a85ba3ca871a2c60a1144490100a88302),(129,12615962,20,0x408f76edd7d4c52e97d9530eb4bea61228890aa54c42ee51513c4fb0a278591a44289137244c2d18a45893d475cd447091764dd8b7668d9f1a66851a2a278b56144f0b234489b93664c6aa6222768d0a13ac9943b08e7879e0c442893834f0e983342d52b5ab0a2385c99144cdbc3cf06189d39e0c3d64ca1d875994170ac1a30722144a74e7830f6b54ca611d4273c18a873a3ce0c98444851aa13ac9943b08e442893c30f063c3c7489ca14275d9cf30a1985d1a3c65e1c19766d931c4e112f063c3c72eccfb0a61998512c2ec99b3f6a6b9126de0c7878e55328761747aa9942f08b7071d1b34647221448c3522946b53a542d0a16985315d958511c32aebb3e2c98d6a74a9b8aa238b2614470931b76ecafb0a61958511c2ec99b3e35a9d2a6a73c18f0f3c3a725cda4bc4345b912e4eb93664c11444930e4e1510a0c0a142b366cd64e2aca246c37171eb2bc47072d183558b1274ddaa572650d8499ea796298d849f1594361762cdd58af469d6854e1ab5722b42bc598869c34b862e3c38ca70a2833024c0c302280110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p103 : b103.all test = true := by decide +kernel
def b104 : List Entry := [(129,41976090,18,0x102347851aadcb8b861eb5c699ad84dbe3c70edcb8b861ee34c56c2f8f1c2a3853234159132d56e71a62ae13972e5ca983615c3861ee34c55c272e363dc698ab84e163b8ab8ae5c795306c2b870c3dc698ab84e1d646991626553850cc0a3030c08908f1a7509cc198aa252a3464e7830e186c50f32345aa50ad5284db18389c225f1f6a7528d7830c3e3470f112b7943b151511c445913a94c42c61ab0c2988c50d6a511c245d18347ac50e170d87621b6b8a943b09a786066d6287617831e187c68f1ca17b6798530ecc28761d9850cc230f9ebd63ec1d84fbc18f0f1ca9850ec37df3b11f746d91338c2871985e1c18e8f1a6a7528d30d4895296ad6733076136628547c728673308e130548b628799136468b0e44282a02088302),(129,75530522,21,0x47810952b156b95286c27b45952b0e972a5613da1588e163b4b14ca1b0936858a56b95286c27b45952b0e972a5613da2b88e16ad72a50d84f68b2a561d2e54ac27b45952b0e972a5613cf4fbd1af4c9c2c7696299436126d0b14175ae3030b8634385171e4c5870ab37385711c32c0c59b373fd9e570b62cfcf9ee34549c2f469c126ee718aa66118f46bd38658183ac0a12a572e42b9a5c6158460a4c38f1d85a158b8d152b0dbd336cac26de9f7a34e8b149871c60618992cc49b028c09112142852a176f4af30a613c9870d9cf0622149873c3c70c353ac4c934c58a114449010041a0428d72e46b90970a1838f1d6062cd9b3a676938449b3bc6988cb030719132cc0a302248850a142ec6b2a60ec2f063c3c39a16397633ec28761daa614c279f6142f0bb362c74e99f60ec239b1e2c7e34db2a389c351d885897831e1e1cd0b1c326110a284a850bb76b467c38f68fb0b617c78b1f392f3aa92f08b726d8937224c984428935284683528d489d40401251a9c305),(129,276857114,22,0x11e140a356146b5c699ad84ddbeb8d33c26df1f3c385323474cb030c89b0230a35ad33595c3673b56270893ba678ad84c9bb7d699d984dbe3eb861e4a3470a6469818644d8112ac0a102542850d58511c34b5511170eb4a88e11a6b5513170eb4a89e11a4dc9b7224ceac288e17264eb52a44c14a142de6c62376f3a582f0b9122dc9b3244c4eb56b39983b09b3039b1e28c8d2214c89924040105810aac5ab6b4bac2b0e9718561187b8d2c5b0e972c66119c69759878d2e3308c3c6a93127c69495878a710b7224d193a3581823a2b8a953d16550c2e8c3a3c6cd698aa9e12676971a34b61e34cd6c26edbe3ee8d9e626581834c49912b6a8f19349e1cab4cac2ec59b27562d3cb1693c24f8ae92b0bb16e44bb266de9f1a74c9a6061b1e6045a15282aab0232b48952b08a6469b1e644d8112ac0a124c388270a98106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p104 : b104.all test = true := by decide +kernel
def b105 : List Entry := [(129,2155905306,20,0x1023d0a1ab0a2386ece787b5b113b0bc3c39e0c1a72952b56b56144f0bc38785132d76b52d69513c24cf4bd69594c2e8f0ad6950bc22cb0d7070d3912e4d99758511c2f0e393274c352a4635eb56a6d8c1c4e1726449b7876c3b10d7830c1cb1b3cc2984c58a162870b85a952265e1ddac50ec294a8d7831e18387adcba342a50e270a51ad4eb838e8f182b9d4a2385a952224cd07462a5113b0b52a45d1e36c89d45e2a8ec56d47178568d19b54a1785f1c3c2683a319d5888ba3c6d913166874eb56a66d83b0d1ce660ec2d0e15339e131d848b2266cc0e6c7991a2c885120b4a850a57b67944f0ba367a73c18f0f1cbdb3cc2984f4e7831e1e38d4eb13254991309872214693854c591120c0a142a569b1e2d16ad9a366b753270d95a64e138b463a3cac589266e9718a89e127738ba9330ad123130e6c78b3d3864e8da566cdeb8b860e7478e9bc53c4ecd9926d0e342c54d3030c088a4e143302480110),(129,8489226,4,0x47851a146b962c71584e5cb9d3ac1585f1f3075f1c3d734b163b09c7478d252a90a1624946a41838505852a75cb36ecd9ff8d89c2248933b376b1c3708d8af4abd1a74cba36f8f9c7460f1a254af5d1245613c4ab52ab72a99584adce2e4cac271d1822e8d933d73889c2b0ba3071d1e24685262c90a261c906240a19002),(129,8495370,2,0x44891a24658e142c2a1828585e1c3d95428584d2c718161b5e3060584c3e3479a916a75a1c2b6ad66c1c6617870c6689c2e16a5489b644db1e646895ab55b0b1985e1c315938ad39306449b542d71e54691121458a0e18162448b7b6b943309eb57b87da3309f7875e1834f0f1c2a51316444910a4c386270a19004),(129,8503562,29,0x1023c6850ae5ce9d60ac2f3ac1587a6122b0e2c2656126e489f726faa582b08b7224c987468f6962c561fb4b16c26bfd2c2b0be3ef0c3a3478e0a24592144a5520c4a342c59b72e52798489c24a13a14e891a7264c1eb7a5959384dbd3f5b4b12270e96244e1b2a2c9c3a5911384513ff4b09c26cd12ff4b09c279e9f16f4c9c1256a5cfec95ec2f4f9e2b56c47156fec4d1c3fd988d9eb76e944d2f0d95225e1b22711c2e8c0a13fed62384f0b34ccd927a7c9bd3245e953835316485120c4814304891225aa182e16a54a447850e2d1a302c58916259f1850cc261a917a6568944493167870a1518353850c80202),(129,42041610,4,0x11e146851ae6962c7613972e3ac627c7ce987c70f5cd2c58ec271d1e3494aa428589251a9060e1416e4ca972e3cc623173f95e63098b8e8c1b34f4f9d2a34f4ebd5af7113ee613ee8dba3048d0a950a5705e2e362c9c3c6d617846897c7c5ba36e8c12354ae8922b092a5c278b8b93470f1a5c9e12a45f1f26e8dba24e8c1a1478e262c90a261c906240a19002),(129,75596042,2,0x1122448b16f5cf286613d7acbc3166cf15be4e1f78a9fc22c8897860dfbc627860c9f7875e1e388892214546a62c5130e181a2448d1aeddbbf62f9985f1e3f9638991226d48992b6a860b85a95b54305c2d4a893b76efd4bea617c78fd54e254285ad126569d4a546ddbbf7189e1e3ef0c197875a155834e161c506270c15004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p105 : b105.all test = true := by decide +kernel
def b106 : List Entry := [(129,276922634,18,0x408f1a146d2c58ec377fd2c7709d7c7cf6962c7617478d251a9060e1494aa428582ca9d2a6d949a5e11b66cf1b164e1e36b0bc23489d8bc6da1784aa91a65d18122dd1b3c6af44f245613d7a6d913e6e11b66cf113e4e1e2c89fc2348898af4abd1a65d183a7dd1b7478d0a483130e48513164814304891a246896ad51cd838cc294695cd838cc39d2c1d846b912e4e99319a889d85a9522c899b18d8f0e442991a28582a00888302),(129,2155970826,4,0x47851a146b9a58b1d84e5cb8eb18ba7582b0d2eb05e116e48b912e4d993075f1c3d734b163b09c7478d252a90a1624946a41838505b932a4af2a6e1b8f318a13a24e851a30f4c9d2a34f4ebd5acd9b3c44e13878b227308d2224eba37c398a2bd2af469d746ccba3048d0a950accab3678d8b270f1b585e11a4448b3ae8dcaef8d8bc22dd1b32e8c12354a27922b092b34acd9e2e4c9c3c5d62784689224ceba374bbe2e4f093746ccba30e891a1478e262c90a261c906240a19002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p106 : b106.all test = true := by decide +kernel
def b107 : List Entry := [(129,8489240,20,0x408f160c5836ad52b5cecc1384c13367af5951a4e1e2a689c2f0c0c39b54a1386ca8d270bc1870f1aa5c54d2987de2a6b09c7261c9b34c4999442930e1235a9d444931622543518346edd7d3245c2ecd9f397235c513c5b58a2784939366071ec96513c3932a278726144f098b8e4c1bc93c4ecd9a3cc89169d1b2b194f0bc313b2b132b08a36f8d322458f58762b144cec332c99d84b2224a8d0ae2c513c3c6d6298493e3ef8d3c30f8b1e1c7168c1bada48b8568d3a4c499bb76ed985f449c2275cd4470e6fac8e17c78b668e2246cfddb30be893844eafa88e1c9f591c25a33e1cf8b1e7669992367c98d397635db1f50ec3ad2fa985689194b57d44f0bb364f6d6a530a21449f1a3c7c75db9ad2fa9856891971c9837abea058757d42b08ace9511c2ec9b9126df1a6c49f0e3c7cb0dbb3757d9170bc31c6af8b85c987668dbc3c335849170893f1aca54370ac183a74ee35a56c2f0c22242865331c6e1583076b6526e17831f0e3c5a7469dad90958453e34d89163dc6b64385c981cb46091a70cea8e2d54c5ae4a23859122d3b5b113b08e7831e1e7860e13d54c56ad36247b8d541709ab9feb4a985e9f3cb460d2d69e1ee35c469e8d38e4c3936e44993a460ddb31ab1c4e2442893c1839e1e30d0b1cbb72d7cc2708cb8e4c1b8d4b151327093daa509c2885127c6874cb5f309c369848586d30a2708a7261d9336f8d362431f0e2c78fc6ad65471386da8e2708ce2ac4e0c1a44289716324e1ff8b09c26f8dac270927c7df1a7861e0c3c39a1638644a51ad4eb522553860a0a3c5ab76cceb2934ac229e1e3161b88759786061ca4dc54a98a950d330a61cd8f36245a55256215c5388d3c30f0f2c1c718931865089237af5ea3dbea2785d9b270aca54370ae182b6d6953092422489a7a64f8ea50ae50a1b0ae1c28d6ca62247af42bd4725132b093d6950ac2844917a64f8a34d89261cd8f169d79e9fb14286c3c58d1587fe2c2b09be35b0ac245b122cf4fbd32f0c1a14f0f5eb3ff162984df1ad8a612269e187a65e9f4c59e1e1cf061c3a36952b366159c58513c2f0e181424e9aa50acdeff8c53c271d9f3ae8c3a3c28d1bc53c549d9a36649debd7b67d54b0bd3a7ef62faa9617a74fed8aa9617a74c931c72f5ed9f554c3b3ea038767d427089cea512c2ec9ba146de8d7a64e9f1d66cba36638db1570b83066cd9ff8d89c2f4f9b12f46bc30f4c9d386b64b16d8a6961db1512c3b62aa585e1d386f6c711927678db1530f1b623865d18746dd0a347895e857a9be9e22771d183732e7cc2b0dc6140e1b4c289c225d18764cd8c7a35e993a7c51a4c39b1e6871b122d36ce74ca6e1624cd8d4225a9d62648950d1a1468566cd1b3d6ac1584c133676ed949c561e2964ac2f0c0c39ad2a1586ca4e2b0bc1870e99a3c52ca987ee296709c7461d1b32c899a422528d1439b1e24590914a553860a80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p107 : b107.all test = true := by decide +kernel
def b108 : List Entry := [(129,8495384,30,0x11e0418316552b56b9798270bb3e61899364c5dbb793e993872693270e4c264e130d4a1d309c431f1c3e4f3ad1270ff9564e1767c9ba306edf0fb44e17274fb930c49b93666a44b270f15345e17260ce75224e17264de55265e1766c98b34548894449316442930e052a14ada92c6c365091746149912e8d8b6c5891aa54ace372636132e8c597461089626589522e8d9335b5d10d84952b76ae6132b0987c70fdcbab60ac262eb2b2b09cacac424d93a55655532b095a532cac2844b12a47fba92b0bb3eac49b262ee3a30f8e1a6c51b122d7198aadd2aa6612af0ebc30f0a1c182a154dac955c372c9584b0ba3460e95d94c5b592a984a94956258b6b122f0ffb5896136f8f9317b5988a3e347170c2498b2e1439002021a0469d69858c0b098c96302c26a5185e2b4c1989830b170e8c185e12ae489930268c1a3a66a9985c9d7260c892b9998889b644c5b2344ad78c18161316ea30b0b08bff2302c26df1fc8cc44cd362452ae88982e1e34305c2f0c1922f8fbc3ba2c60586d4aff4cccc2c898b3649e187c69f1f7874abc287065cb8eb0b0b860e8c2c4e112d489582e48b91264e98b9460da726c499754445c369c9b3245a953b260b0a222e16a5488b609c56f261327093566c58983ab0a0b85a95234d8513170e58b09e12a4dc9b7275c911264c14d2c585c3a58e2d874b16570e9630b61f74b16c264898ff4b16c274addb5ff160b84d997875a157860a3e3e72e58b573cb1985f9f3664edcc2c6613162d41b94305c2d4a91accc4ac5893667cb983309829a5cb1985e143832dbe3f9278adf19262e16255d183245f1f26e8daa1669112145ab52b56985050b0b0a261616a44abc3860d93a94142c3760d4a12161a942c2c2ecd8b1265f1f6a75a912af8e1a2972c60e170dc83630713844c17224cb52274a98dac50ec252d7f638761fecc474dd5611385c292270b865d27162e116e4493726cc91d2c54ec3a58c1d87dd2c3b0992255e1d316bfdac3b09b7875e1828f8f9ca972c41b4e4d8932d489d82c138aa60c2708b13758491330d97d8309c2249b0922661664cd9f6a748c1615309c2c2a617845b936e4e89cd848cc2c49b912d4e913260aeca182e183b28613876654330d6a184e1daa50cc22cdecc2866130644b53ad4895296aed5cd2445c2cc991336736d2470b32647ff78d30992a6de1d7c7de187850e0c976df1f644c4ba375178add1e2a64bc3ff151784e95cea84bc245f1c7460cbe3ec8989746c59a256ad7f3301613662dd1ff4ce6c2573991170ffa673612bfe788e9136c89b62849f1c7c7df1a2d5a958a262e1d6c505c2449c1b2b509c225a912a52dff65736136f8f96542eb5a934a0d95a82e16254893336578849b542de1828f8b1c5c31112546850e051a1468572af563ac61eaca58c2844993a848a52a61b147c7170c74689161439002029c305)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p108 : b108.all test = true := by decide +kernel
def b109 : List Entry := [(129,42041624,17,0x408f162c1b52a95ab4f3188c5affd798c260e7ef627a70ebb3e7898b377af7afe2f6b7c9c2ec59b3e72dfafa24e13f93c99387dc932709cc9f4c9c27c9d4f225e1f6a44bc272a7d12f09fcaa4cbc24c5dce2e54cc3b5ca1984a0cf78ac9c3ffbc55845be3e71d18367ae4efde609c353cc17845ba3678c3d3ed4a2d18f4e1d34253162a98722243510a0d6eddacdf44bc28978b38512f0893c4a95ab4c2388c3e38a871e2c8890a3e2e95ab5735cd447094cdd6d1c2fcf9d1479847118591c5ae6b2384a7f9b68e17c7cf1c2d9a38891b8d3a722662baf8fad3a3463e3878b22762a91385c32f3a913b09b5a2468ca8a2388a3e2cf8e1ea91c42c7469cb238b5c9647094196df1f746cf16543950b444851aad5b5511170c6bbaa8885875b14470ae18298531187c68f8e1baa988e9e8d5b5b14470bc187871c296ad5ab9ae4a2384a6b93a8e17e7ce9b147b2611170dd7d84d1c3930885872ad84708a762cd9f1bae4c2384e98d32591c3ae4b2384a649a2161ff2442c26f24d12b0f19268e1c984d1c2605ddadb44ac3fe54a3855891637fd724709d3629f1f7c38f1cc96c5ae4b2384a5dd72751c275f1f7c39f1c3c68b46b56aa30a622963089d85e0c3860f333639916442991a244ee5c8d7183315d7c7cd182d72ed693530617845c2c184e11249f163f75f1f346170a1c78646ad5add951c5e1e34a8bc2f0c0caa12c9c2245e6da48e1664cdbe3e885127c68f0ed16c5a66b2385913256ede992c9e1644898b9b27fe34330bc302c67fa424e1126df1f7c39f1a3c58e353ad4a251a553860a0a3cd8b36f5ebd72552c185e117a5cc19845183e68b42952aea4c2f08b344ae3310a3d79e9fbcf4ff1a6234f0c167878e42b59a588dcbaa948bc22f8cd2330f19e238e8c1b344970a4c5971e1cd4a312630a9d952a14be33a52c2e8c3a3ccc99b2498b0e357af5ea5f34ac2f4e9f2c72ea4d2b0dc562187af5ea5f34ac34be6958697cc2b08c7a54ee75d2561764cde74c4561644c91f2d75269586ea4c2b08c3dc52695878a512b0f14a6561e2988ac2489f15d256136f4fbd2a76fd2f9a5613f65269585e0c7a54eba36e893a3c60e1ab9652a1b84a2e3c98b586e2b2934ac3c598ab3c28e891834f4fa62cf4a9d5c78e2e1838542a54a94cb2b0de767cddd49a561ba9c430f312a4d30e2c2a94b1525e2a6248bc22999b277aade7a7cee94e22ad8a1c6c7930e2c4a92f15eee97cbc27eea4d2f0dd4e2187b8a715fa5fc47eca4d2f0bc18f4a9d7449d1e307150e150a95e767f8a711c7460b3a3ca870ace9c449d93366858d42243200484281)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p109 : b109.all test = true := by decide +kernel
def b110 : List Entry := [(129,276922648,13,0x11e0418316f4ed1f54cc3ebea1984a0c3f6ad4aa4f3189d9f262cd98d2c54dc3b58a1b84a6972a661dae50cc25061a3d2adfbc623ec49b936e4c1a522ccceb5fbd88dffa58f616a50d3d3e7968c3a98b2224548a61c88509052aca4d2f08baaa1b8ac50d070ddb2950dc266c7d43709f6c79b122258a4aa9a0e1b364ac1b84c313244a8a95652697845d2b0d286c362669586cacd2b09bbac34ac278b13b2234ac24b8b0d2b0dbb1334ac24ec7cd2b09f746dd1e7448c1ab29341c3652697873b29370d94ba6e1767d895266c8d94b06e13165268386ca4d2f0b93645e9f7a54c8b1476c37142a54ab58a62b2550dc254a2a166971e262aae76246e1b36318a5d2c1a5e116e851a30ccdb1324c8e964a6e12bb58a1b84a123a98b0e950a5714985e1a5830bc26292f119ce930bc2ec99b34485dc614361bd73e61586eacc2b09bba230ac248f96e2e30ac371850d86ddcf985613e5ae4cc2b093746dd12306aea4c070dd49a661ba930bc3fdd499873ba9330bb267cd9d23752c1984c5d4980e1ba934cc375261785c9b3ac4ab12644c8b78c286c3c5c60d85d183574460d849697180e1d2e34cc3fe9719874b8c2b0be34f4c9f3ad8911d2ec455b142c78542952ecf19a46e1e336d2c3f719a584f9d664c8f19d2961764ccba306cd5960bc5552c1784d18ce948bc34a458385d9a664499ba4bc59d291785d9336645ae3c98b125c2870c950a555b14c452554e370dbb2b94ec26de9f3a56cba30e8d9e3498b12b3574ae5570d72aaa614c58a1536b4e8c1d6ecd6c26561b3656c278568c3ae891a304eb2b159e2cacac2b461d7449d18356578970c1c6c52932848a91625002021a0419d46351cacad3c2a45995a74b22244c551a356c531593289e16448b291650cad3a4c72d18267469da58b23874cac5b093d6c511c3ae5629849eb63ca61d6c511c2f4c9f5a24e94e32b11c2e8c719589e1746150b746c99a3c591121561d8ab67622761b56318a5d2c1c5e116e449930ccdb2344c96964c7612dad8a1d84a1e935ac5311499638dc36ecae63709b7c7cf16b4e4c393674cd95c28e1b2b853c24ecaf11b12a8d2224a858a1d664d9611c575d9f346ecdd767dd9a364c5988d5ab4be33491c2e8d3930cc99baa964bc3552c1784c529225e1664cdf15627460d0b3c885121d3af6992c66135a3eb1984f8abfc6932d85c9837a4cfad84f8ed1644cc3a64b19849e932c1615c2871e979d2897845f1a668e17260db234885322648b4697c6aa0587353133264b85311a7260dd54a85e1175971e444950b143b8d54470dbd5f511c27e95112f08b726cc6b9289e1e35c94c2e4c1be32c5ae4a2785c9b30689eb9a88e1644c916286569d5a246114a553860494085)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p110 : b110.all test = true := by decide +kernel
def b111 : List Entry := [(129,2155970840,13,0x11e0418316d58798c462d58f306e17830c1c3d7a756b3c56d1387de2a6b08b36f0c141872e6cf286e12973ca9986e7943309419a58a9b87ddac37094f74b95c2f0a0c3878d4eb0f3188c5ce5e609c353cc17845ba3661a943479e9c5a30ecab9c3588e7bc3cd61f78c470f3930c49b9366948b7274ca62c8891522987221424159b3668d5758501c2f0e14272b6c0386560b0708b6d8281c34cac038458a84e893a1469e9c2a60d9dbb56cceb363069585d1a3629e1e3052c3710eab65e1828b070c393a54279d346c2d8b12347af5c758346c2eb0b1b85d614370942ce891834f3a69586cba36e8c1a3c2aa58ea86e12898b0e954ba617845dce98561b9d306c373ab1986e75433094ba274cc248b1a79d30ac365d1b7460d1e1552f42db5754c248d144c5971e5c2870c9d2a159746c93c3068f58694361b75b669584dd949a561165acf161a361fb8b0dc259d12375b4b16370967851d1b7448c1ab375869585d1a36f0c3c2878556b12c562471b86c8923708a666c9fd61c6e1fac88dc228d12d6c50dc25216d6246e124f8d2e14f0a1e4c58759957b4b962b0e9744561245854a859d289785993242eb71a5cb612ce890a346de187851e1e583861c3b66942b2e8c0a3599b8acb6c246e17468c0c246e95285a4ab1b86e9563308cb2e8c3a367930e1468b5bb32e99582f08b7428c1acd2c571d187478d672b6961b8e8c1a4c39b1e2c6c93528f4e1d624ca91952e542ce9481c39d291b85c9d62548bb26e8f262c48d1b1d6e94ca070b1224eba4a070d749a5617275895226e9d29940e1274c450384952ab4a869586ca4d2b09c6c78a5d49a56119c52d15878ba92b09e7a71c983a5b3a622b092624d895235d250d878ae92b0ba3059d937479d12366ae2e3d61b88e54b2950dc2513165c79e957a70eae18385525e2950a94b13b2698b121cecd1bab56953152a140e1a542c1c2ecdb62469b1e2c51e9c3b8d328384ad26e2ba934bc23294491656125df149784d3930f4e1dce934ac2ecd393a6d89362548d26e2bc98b2a34b8f3d2af4e1d5c3070a166654a856ecd9b184cec2e8f18fac4cec2f8f1c5a30e93b3738b2b3b09c5a30eba30e8f1b4c5891a1d6ecdbb372b6132b0d95b09e11c52cad32b0d89e21c7168c7478c5974609133a6ab2b15289b48ac2493165c78759b9c5959586caf10e38b463a3c75d187448d1b14a45a122a4c89400808681064d944bc56d51a1476ed9cdb611c35225858550a3460e56d73591c25b5471145a30ee68e2246eccea9138bc23968cd5344bc28892a3428eda6112c2c262359bb930b2387ac984709e386276b92c8e179d511c2f0e143cb461d2ca870a7669992364c5dc8dad8a1b8475cb9ab0a1b875c943709a726cc362478b148d7275ec9650cc28891a1452e4a79830bc22ee7983308a97552617845ba1469c9b31abca19875c943309a6c48a1e2d72f6b52876135acca1d84b14b56ae6b9a88e128cc99b252eaa582f08b726cc5497ad4a0585d1237529885947c58d1eb969c9b4448c2a34b8f0a1c3274e8da58b1b87dd6c370944449f1a2c7857b61c6e1b54bdb13370937c58f7b6566e1368892a34a858a1d1a771a38b61b4e4d98f74c96c26bde355b0bc305111215c68b0586d71a668e1644cd92f78d2ec229f1a7861e143c5960e1872e3931aa98ae5ae35c94c269c9b6c48f393058a2d18f4e1d32468dd9d3a35bb216d1c26f2b21470934449f1a2c785588e2b2144ec35c28938550b5469112144c71c2346ac6b97144f16d6289e124e4d983c3b25130b0e55a89e11592788d655a89e136c89169ded95a787db2b2b0bb346c558762f6c50ec2f8b1ef6cad3c365788d8a1c70a13b9ef164384e3930e4d91522ccad18b4e894a553860494085)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p111 : b111.all test = true := by decide +kernel
def b112 : List Entry := [(2147483649,142639254,12,0x102fddbb765571632b2ae16060a31226645d91d62cab8453834c08996050c2d1214a8d9162456eaeacac248a1b106bba5c61584aa91a2c4997c59e147c6853e1cf0c1c3d7af5e996c594cd2d8581828c891a917a473934b6112e0cb0246981430b85062c3a45891579b6b27091245c416f696984e12ca870b1469e957851e9912f46bc3071f9e3a42850a162c5cbb769959370b50a5560e1a7af6b534a616a5473d1afcf1d3466fbc3cf0e9c28488a814a04a83080808),(2147483649,142639382,28,0x17e950a1d6690184898a1b66901848bc3052850a9d30901858992a44c50b1b28901858953245e18284c952ad6ae80a1b08aab02a98d84ab02262d5d014361155605531b0956044c070d6718194f09968558116060a13ab671819570992ac08b030c0a1220f8d3e2cf871ea3428739a2061246286b9a206124f0c14a142a72c220616468b123142c6aa220616458d127860a132346ad9b60245c226b40b262e12cc0918b36c048b844d68164c5c259812301c2daca0693c269a166049818284eb5aca0696c268b3024c0c30284483d32f4abd1afcf1d),(2147483649,142641174,16,0x489122c58b976e5cc985616045f1628e892e1c34f5a6144e1b96b4613858127a54a39223968d7e78e9a337ec56eae64ac2c0892b8ac419f167850cbe34b871eb1579b5a270b02446d271057a55e1434f0f3d32b469d382848cab76e5cbb4b4c6557096c55c44f1a59570ad121468c7068f192b5af5cbd474ca65b095c96c44f2a9a5b0ae141870c7064d167e78edfab76448d15289c229f0e1235e0c7c58a9ead239d16270897a35e0c2cf4abc3c75c1a7064e3028c09302261008),(2147483649,142647318,30,0x5dbb72e40918dcc99845485c287302242858a14b2a1985409b94306c219b1624f872814688a02020614817255ca9856115597067c5970a1c318127069814604484ab94aca544b0927c58a28183ae525e29cf2858d85b160d6554978470328a060b502540a70690101060c959122058add5c6158495c6143610c65e142030550a16284eeb6b12c22b6b121b0862265e0c28490101102455eb454ac25581170658121442854a13b6b121b086706489524a05202021e0c7850c3e34f8b3e1c71f9d),(2147483649,176193558,26,0x5fbb7604cb9231955330b022b42897428c48911ae94c1f087ba5306c21852d0a258182830854b94caa1b86752a1a3610ca05055024c50a6550dc2d4291aa950bc22d40a5025418185101010546be38f8b3e1c7a04891223985123615c3835b5923e10f693882d64e2077b8b4c2709c54385ad1a30509ad4ee5eca6583c332d8838e1972f653ac1e14c1c70c0c0f2c564f0932cc0a3838c09302260850a1423a89223616c5836b9a23e10faa3882e68e2077b8d544709c64589b52a509119d2ee5eaa6383c331d883962972f5539c1e14c1cb140c0eaa4e2f08b1ca063838a0528126101010fcf1d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p112 : b112.all test = true := by decide +kernel
def b113 : List Entry := [(2147483649,411074582,24,0x102fd5aca8d8a42e14b860e9ba4aa998464aae21a1c356d27546c34f18d54f0934e0c3860ba2b8a575a2a56114f87057c68b153d5aaac2e290b44ad183676932c6611932d88707d27585c34f28d64f0934e0c3860ba2d8a4f3a2c4e112f46867a64a967e78eb024c08b02842fcd9c68d8a83624d8a16ab64aa1b84a4a6e22a1c34eb27346c32e98cd2f08b4e0c3860b61b8a9756246e124f8b057c6870d3d3a69c2e2a0d48b52856b593287612931d88b07b27385c32ea8ce2f08b4e0c3860b61d8a8f362276122f4a867a6468e7e78ea814a04a81880808),(2147483649,142639506,18,0x102e5fab674c59570997c58a9e39728de646991626f4cbd2a71f9e3ac0c3028c0890bf3aeddbb2ab8a5554330b62c533955330e72a86616c58a312644cdd97497885ad12642951b41e187851f163832a58da6614c260a3e38f8d3e2c38f4ebd7ab5954c7617830a1c357ad4c7627830c1c6468b0e7e78ea20c881a21480802),(2147483649,142647570,18,0x40b97e8de646991626f4cbd2a74e5cab674c59570997c58a9c7e74f3030c0a30224275fbd7991a2d61d88e5ebcc8d16a0f0c3c287061d1d3aedda143cd94330986c58a54a1d66c198591a305b6cd4330b62c518932264ad07861e147c58e0ca963ad985309828f8e3e34f8b0e7e74f2214883220680802),(2147483649,142655762,18,0x40b97ead9d31655c265f162a78e5ca37991a64589bd32f4a9c7e78eb030c0a302242fd4b1b3cc2984c14a15285d9ae4499b18491c32b0a9b87ab18370f5cd8c61129438527d67625858933235e0c2254c58a1766b50a56c512470ed6286e1db5b14c2149ed9d8961624ca8d78308997860a1ca976858db3a94c2c49992255d1828f8e1aa15285deb3998c2c49992254c3628f8e323458f5ebd5a86b534a6122f4abc3050e1abd6a84cc2c8e172648bd2af0a1838c8d167e78ea214883220680802),(2147483649,142704914,26,0x17ef5e850ae5c859d618185913542c19418e8c121554d01d8550a050a167386061644c192b90ab9c3030aa160db1228b860a4c1d3020c587459b664f08963e1e33440c28c1038d12c7c28c19316f0a111848f8b8247030f10123e1041b8ada270d64e2140e1470123e105c123818638091f0820dc344818558a460818b121ecf1aa22e123c5a48b844d9e35445c2478b49170890e1675e9d0a2cdd16240c2243e8b0a0610a0dd124408316150acaa03b082850a2cdb0e240c2243d870a0610ba5870184b032565501d84106ada58b0184b3a24a810a1cf0a3c1861e997a55e8d3876eddbb72e4e852c0a1b8678141b0a50e1510304e89067428c14b90ab4b02a6619e0306c294385440c3027449d0a311b881433082dae50cc21a17902866104e893a1460a0c32f8b157c386bf3af8e1e),(2147483649,143163666,2,0x50a142eddbf769954370ce8e8818a7c39b062d49b885ca6e20fe5329b8463912d428d3c64aeac288e17265a953b7de1e7874e11305274ebb76ed4a143aa58330b9124591a305a346a183e10ed8b1432546d07861e147c58e0c7e74f5fbd7991a2d4513b1117a65e957a34e5ebcc8d16a0f0c3c28b069c1876a58d98512c260a3e38f8d3e2c7872206885220c49010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p113 : b113.all test = true := by decide +kernel
def b114 : List Entry := [(2147483649,144736530,18,0x40b97ef56bd661e75921e107a54d138550a1625e8d644c70634f4cdabd674271428698386560c5897a359131c2991a7a64b1d3972cf1a62ce132f8b1c7e74f3028c08b0304275fbd7991a2d7ab59528761286ac5933076130c8d167a65e8d397af32345a83c28f0c2c1a7061d1d3aedda91b650c1f0872962574c185e116d8a186468b191b41e147861f1a7c58e0ca963ad985309828f8e3e34f8b0e7e74f2214883220680802),(2147483649,146833682,18,0x102e5c7e78ed5ab674b49170890af46bd32fcf1dd1f715c3a2b8a575a2a5611415f0e7c68f3d3a54e3028c0c30224274ebb76ec7947c41e5d25e216b44851a64acaa0f0a3c302df1a3831f9d3d1ef9c2e2b26385c236e3528f4e15b66385c2b468c3b76eddb1d5333186c9983b0ad18a45b92224c151a65f9d7c71f1a3c1661f14cf9c3e198ec56cc70f8568d1876eddba94a8d32fcebe38f8d1e0a1c7220c885220680802),(2147483649,411074834,20,0x102850bf76952bb2e3230e88303a54c42dc891a4df0e7428d19bb4aecaa5850ac22985132f0a3062dc891a4df0e6c19f1a325a952bb1a56141b0866144c7c28c1871ac4c937c39d0a35763d2948c59344281cac620ef870d6c1a9312665f1a2cd42953dab0a2385c996a54e98237eedd8ca0f8a76ca183e118143d8a62a34366144f098279a8923863a83e20fad2ca9856890bb60c2984c132231f1a1c6469e9d7a8d4a2276122c89d4a62166873f3c76fc6da5507c33b650c1f08c4a34287a1d6cc2984c479a5507c21da8522f8d0e3d3af517a659136a44d0e7e78e959d7e1d531c5e116c89da998387c2619130e7591a1cd8f164429106440c902850a152a56786931b0f15b49e1542c73f3c778c544f0f18e22a6499ab57e8f19349e127166b45121e1562c487e35685c2172c5a4f093e0cc433ee276b0a60e39e8d32d0a9d34d8f16606181114181b02480110),(2147483649,142705040,29,0x5ebd7a142b9721675cc1e1644c1aa165063a304854cd2c761644950a050215cb90aae99caae12a842a122c89833031b142572e429b65729b846a10a844aa160cc36245170c14053020c68b0e8b36ac9850ae30b1b0ae1c1850b420de1822f0a0cab46142d944c6c2d8b06244d0837861e0c288488940080c9a36a248b84889b3268c69962e1268418b7851e0c30848a112042bd32f4abd1a71f9e),(2147483649,142713104,3,0x409d5ad4cd2c761345874ebb760c18d2ab54c270d6a184e1288c99a462c3ca9d9305c33b060b84c23268c38b7c68b090b4ab46954307c21da85286ad4aa5830bc22dc8930f8d16624c8992b59e147c58e0ca55aedabb8b0a27858913260a94462d18726f8e3e34f8b0e7e74f2224885220c0afd5bd7af4285473ae953099644d50b242a1595cea615c3150b4c1c5362418d0e2d65e187a64e14b37af5e8509d12150b39e5630b2264ab9e5630aa16e890a0c5871a316656315ebd34ac0f853062c38d18464d18b0ef4e3d3254ed5b34cacab84c957e74f2112842a12280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p114 : b114.all test = true := by decide +kernel
def b115 : List Entry := [(2147483649,411140368,3,0x102fce8d29f1a2c32b52b516761417085935b0a13844e2c289e16244c95304df1a28f8b0e9d1ad459d8305c2168e6c22661234b0617854893234c3e34586527c69f161c8c98b9d2ab49ad4309c2268e6a22661232a860f852852a34a3e2c686527c69f161c8c9a3161cf4ead64cb1d84b56d2658ec36a66963b09a2932d8ad4cd2c7613451193462c3961839f9e3a889221488302bf36ad92aa6e12b574955370d995954dc264a4aae2b32b2a9b84c94464d18b0e5460d3d362c97a64a8cab46cc69d8506c21a556c2856115930a27859123458c137a64a3d2a366c5b31a760c1b086a59b091984954c185e15428d0e30f4c951945e997a546a3262e6c9ab2ab50c2b08aa59a89198494ca183e14c18b0e28f4a991945e997a546a3268c5877e78ea122844a10a80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p115 : b115.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 ++ b107 ++ b108 ++ b109 ++ b110 ++ b111 ++ b112 ++ b113 ++ b114 ++ b115
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71) p72) p73) p74) p75) p76) p77) p78) p79) p80) p81) p82) p83) p84) p85) p86) p87) p88) p89) p90) p91) p92) p93) p94) p95) p96) p97) p98) p99) p100) p101) p102) p103) p104) p105) p106) p107) p108) p109) p110) p111) p112) p113) p114) p115)
end Cert26.I
namespace Cert26.I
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
end Cert26.I
open Cert26 Cert26.I
set_option maxRecDepth 30000 in
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo
theorem validate : ValidRows labels26 := by
  intro adj p hp S U
  obtain ⟨d,h,dis,i,code,yes⟩ := Cert26.I.get p.1 p.2 hp
  obtain ⟨hit,proof⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨d,h,dis,i,hit,?_⟩
  intro w v inj bound occurs link one lo hi ha hb
  have g : Cert26.I.Graph 25 w v := ⟨rfl,inj,bound,occurs,link⟩
  have fit : Fits v (p.1 ||| (p.1 <<< 32)) (U ||| (U <<< 32)) := ⟨lo,hi⟩
  change Supported v
  refine Classical.byContradiction fun no => ?_
  have zero := Cert26.I.sound v S g.bd one g.degree (g.reject no) 28 _ _ code
    (Cert26.up fit g.bd i (i+32) ha hb)
  exact Nat.zero_ne_one (zero.symm.trans (eq_of_beq proof))
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo Q6TwoAxis.Area Cert26.I
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 2 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top
  rw [eq] at hl
  have pick : ∃ ids ts refs, Pair26.certified D 2 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · refine ⟨_,_,_,Pair26.work9,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work129,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work2147483649,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
  obtain ⟨ids,ts,refs,cert,sub⟩ := pick
  simp only [extra,show (2 : ℤ) ≠ 1 by decide,show (2 : ℤ) ≠ 3 by decide,if_false,List.append_nil] at hl
  obtain ⟨H,hh,F,adj,fix,hit⟩ := Pair26.resolve _ _ _ _ _ cert l hl
  have occ : ∀ i, occupancy D H i = Pair26.mass x (E (F i)) := by
    intro i
    have t := Pair26.columnTypes 25 x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold Pair26.hole at ind
    rw [occupancy,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega
  let G := F.trans E
  have hG (i j) : near i j = true ↔ edge (G i) (G j) := by
    change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j];exact hE _ _
  obtain ⟨r,m,s,e⟩ := Solo.reject labels26 validate 25 x rfl hx D H (sub H hh) G hG occ
  let z := x
  let p := Equiv.refl (Fin 6)
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have occ (i) : m.testBit i = true ↔ ∃ j, t (z j) = i := by
    have u : m.testBit i = true ↔ present (physical x G r) i := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    rfl
  have hit (b) : m.testBit (t b) = true ↔ ∃ j, z j = b := by simp only [occ,ht.inj.eq_iff]
  obtain ⟨a,ha,f,h⟩ := toDonor m s (isolated z hx t ht m occ)
  have donor : ∃ a ∈ Cert26.I.donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b := by
    exact ⟨a,ha,f ∘ t,⟨fun _ => h.bd _,fun {i j} e => ht.inj (h.inj _ _ (ht.bd i) (ht.bd j) e),
      fun i j => (h.adj' _ _ (ht.bd i) (ht.bd j)).trans (ht.link i j)⟩,
      fun b => by simp only [Function.comp_apply,h.bit _ (ht.bd b),hit]⟩
  obtain ⟨u,m,mem,f,hf,hm,pins⟩ := pinMap z hx donor
  exact ⟨(u,m),mem,f,hf.bd,hf.inj,hf.link,hm,pins⟩
