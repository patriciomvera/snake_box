import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4)
    (eq : k = 1) (sideCount : (takeH f (side false)).length = 3) :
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
  · change a.length = 3 at sideCount
    subst k
    unfold perColor at t u
    have j : b.length=3 := by omega
    rw [sideCount,j] at ok
    simpa [menu] using ok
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
def ids1 : List Nat := [126, 366, 65898, 574, 66094, 828, 66108, 1086, 66606, 1338, 66618, 66858, 66872, 32830, 33070, 98350, 98602, 33084, 98364, 98604, 16777278, 16777518, 16843050, 16777532, 16843052, 134217790, 134218030, 134218042, 134283562, 134218044, 134283564, 134283576, 1073741886, 1073742126, 1073807658, 1073742140, 1073807660, 36894, 102414, 102426, 8392734, 8392974, 8458254, 8392986, 8458266, 8458506, 8458520, 8421406, 8421646, 8421658, 8487178, 8487192, 536903710, 536969230, 536903962, 536969242, 536903964, 536969244, 536969496, 1610612766, 1610613018, 1610678552, 142639126, 142639378, 142704912]
def ts1 : List Nat := [1526406872092317722975692603108198085293451812454990144, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1530804487567815157094562719724898700892415850808019456, 1526406872092677412414377926629525963251170272789184832, 1526455054547175827297004661643407801213852688776102432, 1530804487568174846533248043246226578850134311142214144, 1530804204697429735743119681005271956672743654916918016, 1530900663897394314649119918822676262572675626300905728, 1530611474877997318457871446864433092991140149632455424, 1530611569168245688721247567611417967050270368374217216, 1530900852477891055175872160316646010690936063784440064, 1529450852890514538049933899462179296013154572290267168, 1529113575706507807800749489715711284570348438042466368, 1530900663896854780491091933540684445636097935799656704, 1530804204696800279225420364842948170246736349332147200, 1530611569167706154563219582329426150113692677872968192, 1530611474877367861940172130702109306565132844047684608, 1530900852477531365737186836795318132733217603450245376, 1529450852889975003891905914180187479076576881789018144, 1529113575705968273642721504433719467633770747541217344, 1526455054547535516735689985164735679171571149110297120, 1526454771676790405945561622923781056994180492885000992, 1520462797829838882263569311340954327074492771557970720, 1520462892120087252526945432087939201133622990299732512, 1520414709665229148205633373552729485213222113978620224, 1526454771676160949427862306761457270568173187300230176, 1520462797829209425745869995178630540648485465973199904, 1520462892119547718368917446805947384197045299798483488, 1520414709664689614047605388270737668276644423477371200, 1526406164915454946000371697505811529849975171891659104, 1529450475729161367557744092952911921818915236988917792, 1529306164090567669690933542736072837163256615214286944, 1530803827536076565250929874496004582478504319615568640, 1529305786929214499198743736226805462969017279912937568, 1526406542076808116492561504015078904044214507193008480, 1526454394515437235453371816414513682799941157583651616, 1529113434271135252405685308595233973481653109929824352, 1530900286735861299437587450552744949399577060832502016, 1530803827535806798171915881855008674010215474364992512, 1530610909135967562719586737100532031699781146680517376, 1530610909135877640359915406220200062210351531596995584, 1529450475728981522838401431192247982840056006821863456, 1530900286736041144156930112313408888378436290999556352, 1529112868529105496667400598831332912190294106977886304, 1520414568229856592810569192432252174124526785865978208, 1526454394515167468374357823773517774331652312333075488, 1520462232087719204165613270696721296293704153522510880, 1520462232087809126525284601577053265783133768606032672, 1520414002487826837072284482668351112833167782914040160, 1526117447347659490564689152803820608521809249266319968, 1526117494492783675696377213177313045551374358637200192, 1520318203320140384167945075361832742283725033223752288, 1520318250465264569299633135735325179313290142594632512, 1508141007209809426552444237784599825011522576620477504, 1508141007209899348912115568664931794500952191703999296, 1519739495264937561705603723548907526977120623789220672, 1519739495264847639345932392668575557487691008705698880, 1508140960064775163780427508291439357471387082333119072, 1508140865774436871157380056664122513922827248507835488, 1519739448119813376573915663175415089947555514418340448, 1519739353829475083950868211548098246398995680593056864, 1526406164915140217741522039424649636636971519099322752, 1529306164089893251993398561133583065992534502087755904, 1529305786928899770939894078145643569756013627120601216, 1526406542076133698795026522412589132873492394066477440, 1529113434270460834708150326992744202310930996803293312, 1529112868528970613127893602510834957956149684352604288, 1520414568229182175113034210829762402953804672739447168, 1520414002487691953532777486347853158599023360288758144, 1526117494492154219178677897014989259125367053052429376, 1526117447346985072867154171201330837351087136139788928, 1520318250464635112781933819573001392887282837009861696, 1520318203319465966470410093759342971113002920097221248, 1508140960064640280240920511970941403237242659707837056, 1508140865774391909977544391223956529178112440966075264, 1519739353829430122771032546107932261654280873051296640, 1519739448119678493034408666854917135713411091793058432, 1526116787315291442203356991412602703681890412489098336, 1526116787315246481023521325972436718937175604947338112, 1520317543287772335806612913970614837443806196446530656, 1520317543287727374626777248530448852699091388904770432, 1530225638077779313395185172073487991433693803762094848, 1525731610547441485502002878012875506964362903395959392, 1528727738906289802738063214924766183012902092172105792, 1528727597470917247342999033804288871924206764059463776, 1525731657692565670633690938386367943993928012766839616, 1530225732367847838939218631059808926513964792336802304, 1530225449497102728149090268818854304336574136111506176, 1530225449497012805789418937938522334847144521027984384, 1530225638077509546316171179432492082965404958511518720, 1530225732368027683658561292820472865492824022503856640, 1528727738906109958018720553164102244034042862005051456, 1528727408890240662096904130549655184827087096408875104, 1508478284393816156801628647531067836454328710868278304, 1508478284393906079161299978411399805943758325951800096, 1525731657692295903554676945745372035525639167516263488, 1508430054793923789708299859502697652993792340259807584, 1508333595593869288442628290804961377604430753792298080, 1525731610547126757243153219931713613751359250603623040, 1528727597470602519084149375723126978711203111267127424, 1528727408890105778557397134229157230592942673783593088, 1508430054793788906168792863182199698759647917634525568, 1508333595593824327262792625364795392859715946250537856, 1525731327676381646453024857690758991573968594378326912, 1525731327676426607632860523130924976318683401920087136, 1508478472974312897328380889025037584572589148351812640, 1508478567264651189951428340652354428121148982177096224, 1508430384809793085630116282117144712200748105855983936, 1508333925609738584364444713419408436811386519388474432, 1508478472974582664407394881666033493040877993602388768, 1508333925610008351443458706060404345279675364639050560, 1508333878464884166311770645686911908250110255268170336, 1508430384809972930349458943877808651179607336023038272, 1508430243374600374954394762757331340090912007910396256, 1508478567264831034670771002413018367100008212344150560, 1508333878464569438052920987605750015037106602475833984, 1508430243374285646695545104676169446877908355118059904]
def refs1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 0, 7, 0, 8, 9, 10, 11, 12, 11, 11, 8, 9, 11, 13, 14, 14, 13, 13, 13, 14, 14, 14, 14, 8, 8, 8, 15, 15, 8, 15, 15, 15, 15, 8, 13, 13, 8, 8, 8, 8, 8, 13, 8, 5, 16, 17, 18, 19, 19, 5, 19, 17, 19, 20, 21, 21, 20, 20, 20, 21, 21, 21, 21, 5, 5, 5, 22, 22, 5, 22, 22, 22, 22, 5, 20, 20, 5, 5, 5, 5, 5, 20, 5, 5, 13, 20, 8, 5, 5, 8, 5, 20, 5, 20, 13, 20, 13, 20, 20, 13, 20, 20, 20, 5, 8, 5, 8, 5, 5, 8, 5, 5, 5, 5, 13, 20, 8, 5, 5, 8, 5, 20, 5, 1, 10, 1, 10, 10, 10, 1, 1, 1, 1, 23, 24, 14, 25, 23, 24, 25, 26, 25, 25, 23, 23, 23, 27, 27, 27, 27, 27, 23, 27, 23, 1, 1, 23, 23, 1, 23, 23, 23, 23, 2, 2, 16, 16, 16, 16, 2, 2, 2, 2, 7, 21, 28, 7, 29, 28, 30, 29, 29, 29, 7, 7, 7, 31, 31, 31, 31, 31, 7, 31, 7, 2, 2, 7, 7, 2, 7, 7, 7, 7, 7, 1, 2, 23, 7, 2, 23, 7, 7, 7, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 7, 1, 2, 23, 7, 2, 23, 7, 7, 7, 7, 23, 7, 23, 7, 7, 23, 7, 7, 7, 14, 32, 33, 34, 35, 36, 37, 38, 32, 32, 9, 9, 9, 39, 9, 39, 39, 39, 39, 39, 10, 9, 10, 9, 9, 9, 9, 10, 9, 9, 40, 35, 41, 42, 43, 43, 35, 41, 43, 43, 44, 45, 44, 45, 45, 45, 44, 44, 44, 44, 10, 35, 45, 9, 35, 35, 9, 45, 35, 35, 10, 45, 45, 10, 45, 45, 10, 45, 45, 45, 35, 35, 35, 46, 35, 46, 46, 46, 46, 46, 45, 35, 45, 35, 35, 35, 35, 45, 35, 35, 9, 35, 35, 9, 35, 35, 9, 35, 35, 35, 10, 35, 45, 9, 35, 35, 9, 45, 35, 35, 24, 24, 24, 47, 47, 47, 47, 24, 47, 47, 14, 24, 14, 24, 14, 24, 24, 24, 24, 24, 33, 33, 40, 40, 40, 40, 33, 33, 33, 33, 44, 38, 48, 38, 48, 49, 50, 49, 49, 49, 14, 38, 33, 24, 33, 38, 24, 38, 38, 38, 14, 33, 33, 14, 33, 33, 14, 33, 33, 33, 38, 38, 38, 51, 51, 51, 51, 38, 51, 51, 33, 38, 33, 38, 33, 38, 38, 38, 38, 38, 14, 38, 33, 24, 33, 38, 24, 38, 38, 38, 24, 38, 38, 24, 38, 38, 24, 38, 38, 38, 1, 14, 14, 52, 53, 52, 54, 55, 54, 54, 16, 40, 41, 41, 17, 41, 40, 17, 41, 41, 21, 44, 48, 44, 28, 48, 48, 28, 48, 48, 56, 57, 56, 58, 59, 59, 57, 56, 56, 56, 1, 1, 1, 13, 13, 13, 1, 1, 1, 1, 60, 61, 61, 62, 63, 63, 60, 61, 61, 61, 14, 14, 14, 10, 10, 10, 14, 14, 14, 14, 53, 52, 52, 52, 53, 52, 52, 53, 52, 52, 55, 54, 54, 54, 55, 54, 54, 55, 54, 54, 16, 40, 40, 40, 16, 40, 40, 16, 40, 40, 21, 44, 44, 44, 21, 44, 44, 21, 44, 44, 2, 2, 2, 20, 20, 20, 2, 2, 2, 2, 2, 1, 2, 13, 20, 20, 1, 2, 2, 2, 33, 33, 33, 45, 45, 45, 33, 33, 33, 33, 14, 33, 33, 10, 45, 45, 14, 33, 33, 33, 13, 10, 10, 10, 13, 10, 10, 13, 10, 10, 1, 14, 14, 14, 1, 14, 14, 1, 14, 14, 21, 44, 64, 41, 65, 66, 48, 67, 64, 64, 17, 17, 17, 17, 68, 68, 68, 68, 68, 68, 16, 16, 17, 17, 17, 17, 16, 17, 17, 17, 41, 41, 41, 41, 69, 69, 69, 69, 69, 69, 40, 40, 41, 41, 41, 41, 40, 41, 41, 41, 17, 41, 41, 41, 17, 41, 41, 17, 41, 41, 16, 40, 41, 41, 17, 41, 40, 17, 41, 41, 28, 28, 28, 70, 70, 70, 28, 70, 70, 70, 21, 21, 28, 21, 28, 28, 28, 28, 28, 28, 48, 48, 48, 71, 71, 71, 48, 71, 71, 71, 44, 44, 48, 44, 48, 48, 48, 48, 48, 48, 21, 44, 48, 44, 28, 48, 48, 28, 48, 48, 28, 48, 48, 48, 28, 48, 48, 28, 48, 48, 2, 21, 21, 72, 73, 73, 74, 75, 75, 75, 76, 77, 77, 78, 79, 78, 77, 76, 77, 77, 21, 21, 21, 16, 16, 16, 21, 21, 21, 21, 72, 73, 73, 72, 73, 73, 72, 73, 73, 73, 74, 75, 75, 74, 75, 75, 74, 75, 75, 75, 44, 44, 44, 40, 40, 40, 44, 44, 44, 44, 21, 44, 44, 40, 16, 40, 44, 21, 44, 44, 20, 16, 16, 20, 16, 16, 20, 16, 16, 16, 2, 21, 21, 2, 21, 21, 2, 21, 21, 21, 44, 33, 44, 80, 81, 81, 82, 83, 83, 83, 81, 80, 81, 80, 81, 81, 80, 81, 81, 81, 83, 82, 83, 82, 83, 83, 82, 83, 83, 83, 40, 45, 40, 45, 40, 40, 45, 40, 40, 40, 44, 33, 44, 33, 44, 44, 33, 44, 44, 44, 2, 33, 44, 10, 16, 40, 14, 21, 44, 44, 3, 12, 12, 12, 3, 12, 3, 3, 3, 3, 6, 26, 26, 6, 6, 6, 26, 6, 26, 6, 6, 55, 6, 53, 15, 53, 55, 27, 55, 55, 6, 6, 6, 3, 3, 3, 6, 6, 6, 6, 4, 18, 18, 4, 18, 18, 4, 4, 4, 4, 0, 30, 30, 0, 0, 0, 0, 30, 30, 0, 0, 0, 74, 22, 72, 72, 31, 74, 74, 74, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 6, 0, 3, 4, 4, 6, 0, 0, 0, 0, 6, 0, 3, 4, 4, 6, 0, 0, 0, 4, 3, 4, 3, 4, 4, 3, 4, 4, 4, 0, 6, 0, 6, 0, 0, 6, 0, 0, 0, 11, 34, 11, 11, 11, 34, 34, 34, 34, 34, 15, 39, 84, 85, 86, 87, 52, 88, 85, 85, 12, 11, 11, 11, 12, 11, 11, 12, 11, 11, 89, 90, 91, 84, 92, 91, 84, 92, 91, 91, 12, 11, 84, 84, 93, 84, 11, 93, 84, 84, 94, 93, 93, 93, 94, 93, 94, 94, 94, 94, 12, 12, 93, 93, 93, 93, 12, 93, 93, 93, 84, 95, 84, 84, 84, 95, 95, 95, 95, 95, 11, 11, 84, 84, 84, 84, 11, 84, 84, 84, 93, 84, 84, 84, 93, 84, 84, 93, 84, 84, 12, 11, 84, 84, 93, 84, 11, 93, 84, 84, 53, 54, 54, 53, 53, 54, 54, 53, 54, 54, 3, 37, 24, 15, 15, 37, 47, 3, 47, 47, 18, 92, 19, 89, 92, 92, 89, 19, 92, 92, 96, 50, 49, 97, 96, 49, 97, 96, 96, 96, 22, 94, 72, 94, 98, 98, 98, 72, 98, 98, 3, 8, 8, 3, 3, 8, 3, 3, 3, 3, 99, 51, 82, 100, 100, 82, 99, 100, 100, 100, 24, 37, 24, 37, 37, 37, 37, 24, 37, 37, 15, 12, 12, 15, 15, 12, 15, 15, 15, 15, 25, 47, 25, 47, 47, 47, 47, 25, 47, 47, 15, 53, 15, 53, 15, 53, 53, 53, 53, 53, 86, 89, 89, 86, 89, 89, 86, 86, 86, 86, 15, 53, 86, 88, 86, 88, 53, 88, 88, 88, 94, 88, 98, 88, 98, 59, 58, 59, 59, 59, 15, 15, 86, 86, 86, 86, 15, 86, 86, 86, 88, 62, 62, 88, 88, 62, 62, 88, 62, 62, 15, 53, 86, 88, 86, 88, 53, 88, 88, 88, 86, 88, 86, 88, 86, 88, 88, 88, 88, 88, 53, 53, 88, 88, 88, 88, 53, 88, 88, 88, 18, 89, 18, 89, 89, 89, 89, 18, 89, 89, 4, 5, 5, 4, 4, 5, 4, 4, 4, 4, 22, 94, 22, 94, 94, 94, 94, 22, 94, 94, 4, 8, 5, 3, 4, 5, 3, 4, 4, 4, 86, 93, 93, 86, 86, 93, 86, 86, 86, 86, 8, 12, 8, 12, 12, 12, 12, 8, 12, 12, 15, 12, 93, 86, 86, 93, 15, 86, 86, 86, 3, 15, 3, 15, 15, 15, 15, 3, 15, 15, 19, 19, 65, 19, 19, 65, 65, 65, 65, 65, 22, 92, 68, 94, 101, 102, 98, 73, 101, 101, 18, 19, 19, 18, 19, 19, 18, 19, 19, 19, 92, 92, 103, 92, 92, 103, 103, 103, 103, 103, 19, 92, 19, 92, 92, 92, 92, 19, 92, 92, 89, 92, 92, 89, 92, 92, 89, 92, 92, 92, 18, 92, 19, 89, 92, 92, 89, 19, 92, 92, 72, 75, 75, 72, 72, 75, 72, 75, 75, 75, 4, 28, 67, 22, 22, 67, 4, 70, 70, 70, 104, 83, 71, 105, 105, 83, 105, 104, 105, 105, 28, 28, 67, 67, 67, 67, 28, 67, 67, 67, 22, 18, 18, 22, 22, 18, 22, 22, 22, 22, 29, 29, 70, 70, 70, 70, 29, 70, 70, 70, 22, 22, 72, 22, 72, 72, 72, 72, 72, 72, 98, 79, 79, 98, 98, 79, 98, 79, 79, 79, 22, 94, 72, 94, 98, 98, 98, 72, 98, 98, 94, 94, 98, 94, 98, 98, 98, 98, 98, 98, 72, 98, 72, 98, 98, 98, 98, 72, 98, 98, 94, 89, 89, 94, 94, 89, 94, 94, 94, 94, 5, 5, 18, 18, 18, 18, 5, 18, 18, 18, 22, 89, 18, 94, 94, 89, 94, 22, 94, 94, 4, 4, 22, 22, 22, 22, 4, 22, 22, 22, 106, 107, 106, 107, 106, 106, 107, 106, 106, 106, 94, 107, 106, 86, 94, 106, 63, 78, 78, 78, 78, 63, 78, 63, 78, 78, 63, 78, 78, 78, 89, 93, 89, 93, 89, 89, 93, 89, 89, 89, 4, 12, 18, 86, 94, 89, 15, 22, 94, 94, 94, 86, 94, 86, 94, 94, 86, 94, 94, 94, 25, 37, 25, 37, 37, 37, 25, 25, 37, 37, 55, 52, 52, 52, 55, 52, 55, 55, 52, 52, 6, 34, 23, 39, 6, 39, 27, 27, 34, 39, 91, 42, 43, 90, 91, 91, 90, 91, 43, 91, 30, 108, 29, 109, 29, 108, 109, 108, 108, 108, 31, 110, 74, 111, 74, 111, 110, 111, 111, 111, 6, 23, 23, 6, 6, 6, 6, 6, 23, 6, 95, 46, 80, 95, 107, 107, 107, 107, 80, 107, 9, 34, 9, 34, 9, 34, 34, 34, 34, 34, 11, 39, 11, 39, 11, 39, 39, 39, 39, 39, 27, 26, 26, 27, 27, 27, 27, 27, 26, 27, 27, 47, 112, 54, 113, 114, 114, 115, 116, 114, 26, 25, 25, 25, 26, 25, 25, 26, 25, 25, 26, 25, 112, 25, 117, 112, 112, 117, 112, 112, 109, 97, 96, 112, 108, 96, 112, 108, 96, 96, 110, 117, 117, 110, 110, 110, 117, 110, 117, 110, 26, 26, 117, 26, 117, 117, 117, 117, 117, 117, 112, 99, 112, 99, 99, 99, 112, 112, 99, 99, 25, 25, 112, 25, 112, 112, 112, 112, 112, 112, 26, 25, 112, 25, 117, 112, 112, 117, 112, 112, 117, 112, 112, 112, 117, 112, 112, 117, 112, 112, 27, 55, 27, 55, 55, 55, 55, 27, 55, 55, 27, 55, 115, 55, 113, 113, 113, 115, 113, 113, 115, 109, 109, 115, 115, 115, 115, 109, 109, 115, 110, 113, 111, 57, 56, 56, 113, 111, 56, 56, 27, 27, 115, 27, 115, 115, 115, 115, 115, 115, 113, 60, 60, 60, 113, 60, 113, 113, 60, 60, 27, 55, 115, 55, 113, 113, 113, 115, 113, 113, 55, 55, 113, 55, 113, 113, 113, 113, 113, 113, 115, 113, 115, 113, 113, 113, 113, 115, 113, 113, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 30, 109, 30, 109, 30, 109, 109, 109, 109, 109, 31, 110, 31, 110, 31, 110, 110, 110, 110, 110, 0, 23, 7, 6, 0, 0, 6, 0, 7, 0, 115, 117, 117, 115, 115, 115, 115, 115, 117, 115, 23, 26, 23, 26, 23, 26, 26, 26, 26, 26, 6, 27, 6, 27, 6, 27, 27, 27, 27, 27, 27, 26, 117, 27, 115, 115, 115, 115, 117, 115, 29, 29, 67, 67, 67, 67, 29, 29, 67, 67, 74, 73, 73, 74, 73, 73, 74, 74, 73, 73, 0, 7, 65, 0, 68, 68, 31, 31, 65, 68, 103, 81, 69, 106, 103, 106, 106, 106, 81, 106, 17, 17, 65, 17, 65, 65, 65, 65, 65, 65, 19, 19, 68, 19, 68, 68, 68, 68, 68, 68, 31, 30, 30, 31, 31, 31, 31, 31, 30, 31, 31, 108, 70, 111, 75, 118, 110, 118, 119, 118, 30, 29, 29, 30, 29, 29, 30, 29, 29, 29, 108, 108, 104, 104, 104, 104, 108, 108, 104, 104, 29, 108, 29, 108, 29, 108, 108, 108, 108, 108, 30, 108, 29, 109, 29, 108, 109, 108, 108, 108, 109, 108, 108, 109, 108, 108, 109, 108, 108, 108, 31, 31, 74, 74, 74, 74, 31, 74, 74, 74, 111, 76, 76, 111, 76, 76, 111, 111, 76, 76, 31, 110, 74, 111, 74, 111, 110, 111, 111, 111, 74, 111, 74, 111, 74, 111, 111, 111, 111, 111, 110, 110, 111, 111, 111, 111, 110, 111, 111, 111, 110, 109, 109, 110, 110, 110, 110, 110, 109, 110, 7, 7, 30, 7, 30, 30, 30, 30, 30, 30, 0, 0, 31, 0, 31, 31, 31, 31, 31, 31, 31, 109, 30, 110, 31, 110, 110, 110, 109, 110, 105, 100, 105, 100, 105, 105, 100, 105, 105, 105, 77, 61, 77, 61, 77, 77, 61, 77, 77, 77, 110, 100, 105, 61, 77, 77, 115, 110, 105, 77, 0, 26, 30, 27, 31, 110, 115, 110, 109, 110, 109, 117, 109, 117, 109, 109, 117, 109, 109, 109, 110, 115, 110, 115, 110, 110, 115, 110, 110, 110, 54, 37, 37, 52, 52, 39, 54, 54, 47, 54, 37, 37, 37, 34, 34, 34, 37, 37, 37, 37, 42, 36, 42, 36, 42, 42, 36, 36, 36, 36, 50, 32, 50, 32, 32, 32, 32, 50, 50, 32, 37, 32, 32, 34, 36, 36, 37, 32, 32, 32, 37, 32, 32, 34, 36, 36, 37, 32, 32, 32, 32, 32, 82, 46, 80, 80, 51, 82, 82, 82, 32, 32, 32, 36, 36, 36, 32, 32, 32, 32, 34, 36, 36, 34, 36, 36, 34, 36, 36, 36, 37, 32, 32, 37, 32, 32, 37, 32, 32, 32, 52, 39, 39, 52, 52, 39, 52, 52, 52, 52, 90, 87, 90, 87, 90, 90, 87, 87, 87, 87, 52, 39, 87, 85, 85, 87, 52, 85, 85, 85, 58, 85, 85, 85, 58, 85, 85, 58, 85, 58, 52, 39, 87, 85, 85, 87, 52, 85, 85, 85, 85, 95, 107, 85, 63, 107, 62, 63, 63, 63, 39, 39, 87, 87, 87, 87, 39, 87, 87, 87, 85, 87, 87, 85, 85, 87, 85, 85, 85, 85, 52, 52, 85, 85, 85, 85, 52, 85, 85, 85, 90, 42, 42, 90, 90, 90, 90, 90, 42, 90, 35, 36, 35, 36, 35, 36, 36, 36, 36, 36, 84, 87, 84, 87, 84, 87, 87, 87, 87, 87, 11, 9, 9, 11, 11, 11, 11, 11, 9, 11, 95, 46, 46, 95, 95, 95, 95, 95, 46, 95, 9, 36, 35, 34, 35, 36, 34, 36, 36, 36, 11, 39, 84, 87, 84, 87, 39, 87, 87, 87, 39, 34, 34, 39, 39, 39, 39, 39, 34, 39, 43, 43, 66, 43, 66, 43, 66, 66, 66, 66, 91, 91, 102, 91, 102, 91, 102, 102, 102, 102, 91, 43, 43, 91, 91, 91, 91, 91, 43, 91, 91, 46, 69, 95, 103, 106, 107, 106, 81, 106, 43, 42, 43, 42, 43, 43, 42, 43, 43, 43, 91, 90, 91, 90, 91, 91, 90, 91, 91, 91, 91, 42, 43, 90, 91, 91, 90, 91, 43, 91, 75, 119, 70, 118, 75, 118, 118, 118, 119, 118, 48, 48, 64, 64, 64, 64, 48, 64, 64, 64, 83, 80, 83, 80, 83, 80, 80, 83, 83, 83, 48, 36, 64, 46, 64, 46, 36, 71, 71, 71, 42, 46, 42, 46, 42, 46, 46, 46, 46, 46, 49, 49, 71, 71, 71, 71, 49, 71, 71, 71, 98, 101, 101, 98, 101, 101, 98, 101, 101, 101, 78, 107, 78, 107, 78, 107, 107, 78, 78, 78, 90, 95, 90, 95, 90, 95, 95, 95, 95, 95, 98, 95, 101, 87, 101, 95, 87, 79, 79, 79, 59, 79, 79, 59, 79, 79, 59, 79, 79, 79, 95, 46, 80, 95, 107, 107, 107, 107, 80, 107, 35, 35, 42, 42, 42, 42, 35, 42, 42, 42, 84, 90, 90, 84, 90, 90, 84, 90, 90, 90, 11, 36, 42, 87, 90, 95, 39, 95, 46, 95, 46, 46, 80, 46, 80, 80, 80, 80, 80, 80, 95, 95, 107, 95, 107, 107, 107, 107, 107, 107, 107, 80, 80, 107, 107, 107, 107, 107, 80, 107, 90, 46, 42, 95, 90, 95, 95, 95, 46, 95, 36, 36, 46, 46, 46, 46, 36, 46, 46, 46, 87, 95, 95, 87, 95, 95, 87, 95, 95, 95, 54, 47, 47, 54, 54, 54, 54, 54, 47, 54, 54, 47, 116, 54, 114, 114, 114, 114, 116, 114, 97, 116, 97, 116, 116, 116, 116, 97, 97, 116, 57, 114, 114, 114, 57, 114, 114, 57, 114, 57, 54, 47, 116, 54, 114, 114, 114, 114, 116, 114, 114, 99, 100, 60, 61, 61, 114, 61, 100, 61, 47, 47, 116, 47, 116, 116, 116, 116, 116, 116, 54, 54, 114, 54, 114, 114, 114, 114, 114, 114, 114, 116, 116, 114, 114, 114, 114, 114, 116, 114, 38, 32, 38, 32, 32, 32, 32, 38, 32, 32, 97, 50, 50, 97, 97, 50, 97, 97, 97, 97, 112, 116, 112, 116, 116, 116, 116, 112, 116, 116, 25, 24, 24, 25, 25, 24, 25, 25, 25, 25, 99, 51, 51, 99, 99, 51, 99, 99, 99, 99, 24, 32, 38, 37, 32, 32, 37, 38, 32, 32, 47, 37, 37, 47, 47, 37, 47, 47, 47, 47, 25, 47, 112, 47, 116, 116, 116, 112, 116, 116, 49, 49, 64, 64, 64, 64, 49, 64, 49, 64, 73, 102, 68, 101, 101, 102, 101, 73, 101, 101, 41, 41, 66, 41, 66, 66, 66, 66, 66, 66, 81, 82, 81, 82, 81, 81, 82, 81, 82, 81, 38, 32, 66, 32, 69, 69, 51, 66, 51, 69, 43, 43, 69, 43, 69, 69, 69, 69, 69, 69, 50, 51, 50, 51, 51, 51, 51, 50, 51, 51, 96, 96, 119, 119, 119, 119, 96, 119, 96, 119, 96, 49, 49, 96, 96, 49, 96, 96, 96, 96, 96, 51, 71, 100, 105, 83, 99, 104, 105, 105, 49, 50, 49, 50, 49, 49, 50, 49, 49, 49, 96, 50, 49, 97, 96, 49, 97, 96, 96, 96, 96, 97, 96, 97, 96, 96, 97, 96, 96, 96, 111, 118, 118, 111, 118, 118, 111, 118, 118, 118, 77, 100, 77, 100, 77, 77, 100, 77, 100, 77, 97, 99, 97, 99, 99, 99, 99, 97, 99, 99, 56, 76, 76, 56, 76, 76, 56, 76, 76, 76, 111, 99, 118, 116, 76, 76, 116, 118, 99, 76, 99, 51, 82, 100, 100, 82, 99, 100, 100, 100, 38, 38, 50, 38, 50, 50, 50, 50, 50, 50, 25, 32, 50, 47, 99, 51, 116, 97, 99, 99, 112, 97, 97, 112, 97, 97, 112, 97, 97, 97, 51, 51, 82, 82, 82, 82, 51, 82, 82, 82, 100, 82, 82, 100, 100, 82, 100, 100, 100, 100, 99, 99, 100, 100, 100, 100, 99, 100, 100, 100, 32, 32, 51, 32, 51, 51, 51, 51, 51, 51, 97, 51, 50, 99, 99, 51, 99, 97, 99, 99, 116, 99, 99, 116, 99, 99, 116, 99, 99, 99, 88, 85, 85, 85, 88, 85, 85, 88, 85, 85, 113, 114, 114, 114, 113, 114, 114, 113, 114, 114, 57, 57, 57, 58, 58, 58, 57, 57, 57, 57, 55, 55, 55, 53, 53, 53, 55, 55, 55, 55, 60, 60, 60, 62, 62, 62, 60, 60, 60, 60, 54, 54, 54, 52, 52, 52, 54, 54, 54, 54, 53, 52, 85, 85, 88, 85, 52, 88, 85, 85, 55, 54, 114, 54, 113, 114, 114, 113, 114, 114, 67, 64, 64, 66, 65, 66, 64, 67, 64, 64, 59, 101, 101, 59, 101, 101, 59, 101, 101, 59, 92, 92, 102, 92, 102, 102, 102, 102, 102, 102, 106, 63, 106, 63, 106, 106, 63, 106, 106, 63, 91, 91, 103, 91, 103, 103, 103, 103, 103, 103, 88, 85, 103, 85, 102, 103, 62, 102, 103, 62, 58, 62, 62, 62, 58, 62, 62, 58, 62, 62, 56, 118, 118, 56, 118, 118, 56, 118, 118, 56, 108, 108, 119, 119, 119, 119, 108, 119, 119, 119, 105, 61, 105, 61, 105, 105, 61, 105, 105, 61, 96, 96, 104, 104, 104, 104, 96, 104, 104, 104, 57, 60, 60, 60, 57, 60, 60, 57, 60, 60, 113, 114, 104, 60, 119, 104, 114, 119, 104, 60, 56, 56, 56, 59, 59, 59, 56, 56, 56, 56, 56, 61, 77, 62, 79, 78, 60, 76, 77, 77, 56, 57, 56, 58, 59, 59, 57, 56, 56, 56, 59, 58, 59, 58, 59, 59, 58, 59, 59, 59, 56, 57, 56, 57, 56, 56, 57, 56, 56, 56, 60, 61, 61, 62, 63, 63, 60, 61, 61, 61, 55, 54, 60, 85, 58, 62, 114, 57, 60, 60, 88, 88, 58, 88, 58, 58, 58, 58, 58, 58, 113, 113, 57, 57, 57, 57, 113, 57, 57, 57, 61, 61, 61, 63, 63, 63, 61, 61, 61, 61, 62, 63, 63, 62, 63, 63, 62, 63, 63, 63, 60, 61, 61, 60, 61, 61, 60, 61, 61, 61, 85, 85, 62, 85, 62, 62, 62, 62, 62, 62, 114, 114, 60, 60, 60, 60, 114, 60, 60, 60, 57, 60, 60, 62, 58, 62, 60, 57, 60, 60, 67, 64, 64, 66, 65, 66, 64, 67, 64, 64, 73, 102, 68, 101, 101, 102, 101, 73, 101, 101, 19, 17, 17, 19, 19, 19, 19, 19, 17, 19, 103, 81, 69, 106, 103, 106, 106, 106, 81, 106, 41, 43, 41, 43, 43, 43, 43, 41, 43, 43, 92, 91, 91, 91, 92, 91, 91, 92, 91, 91, 19, 43, 66, 91, 102, 103, 103, 68, 69, 103, 75, 119, 70, 118, 75, 118, 118, 118, 119, 118, 29, 28, 28, 29, 29, 28, 29, 29, 29, 29, 104, 83, 71, 105, 105, 83, 105, 104, 105, 105, 48, 49, 48, 49, 48, 49, 49, 49, 49, 49, 29, 49, 64, 104, 70, 71, 96, 119, 104, 104, 108, 96, 96, 96, 108, 96, 96, 108, 96, 96, 74, 74, 74, 72, 72, 72, 74, 74, 74, 74, 76, 77, 77, 78, 79, 78, 77, 76, 77, 77, 74, 76, 75, 59, 101, 79, 56, 118, 76, 76, 98, 59, 98, 59, 98, 59, 59, 59, 59, 59, 111, 56, 111, 56, 56, 56, 56, 111, 56, 56, 77, 82, 83, 63, 78, 106, 61, 77, 105, 77, 2, 33, 44, 10, 16, 40, 14, 21, 44, 44, 4, 12, 18, 86, 94, 89, 15, 22, 94, 94, 0, 26, 30, 27, 31, 110, 115, 110, 109, 110, 82, 82, 82, 80, 80, 80, 82, 82, 82, 82, 63, 107, 107, 63, 63, 107, 63, 63, 63, 63, 61, 100, 100, 61, 61, 61, 61, 61, 100, 61, 11, 36, 42, 87, 90, 95, 39, 95, 46, 95, 25, 32, 50, 47, 99, 51, 116, 97, 99, 99, 55, 54, 60, 85, 58, 62, 114, 57, 60, 60, 75, 67, 67, 73, 73, 68, 75, 75, 70, 75, 67, 67, 67, 65, 65, 65, 67, 67, 67, 67, 64, 83, 64, 81, 69, 81, 83, 71, 83, 83, 64, 64, 64, 66, 66, 66, 64, 64, 64, 64, 65, 66, 66, 66, 65, 66, 66, 65, 66, 66, 67, 64, 64, 64, 67, 64, 64, 67, 64, 64, 73, 68, 68, 73, 73, 68, 73, 73, 73, 73, 101, 106, 103, 78, 101, 106, 78, 79, 78, 78, 68, 102, 68, 102, 102, 102, 102, 68, 102, 102, 101, 102, 102, 101, 101, 102, 101, 101, 101, 101, 73, 101, 73, 101, 101, 101, 101, 73, 101, 101, 103, 69, 69, 103, 103, 103, 103, 103, 69, 103, 17, 41, 66, 41, 65, 66, 66, 65, 66, 66, 19, 92, 68, 92, 102, 102, 102, 68, 102, 102, 68, 65, 65, 68, 68, 68, 68, 68, 65, 68, 69, 81, 69, 81, 69, 81, 81, 81, 81, 81, 103, 106, 103, 106, 103, 106, 106, 106, 106, 106, 106, 81, 81, 106, 106, 106, 106, 106, 81, 106, 91, 43, 69, 91, 103, 103, 103, 103, 69, 103, 66, 69, 66, 69, 69, 69, 69, 66, 69, 69, 102, 103, 103, 103, 102, 103, 103, 102, 103, 103, 75, 70, 70, 75, 75, 75, 75, 75, 70, 75, 118, 105, 104, 77, 76, 77, 77, 118, 105, 77, 70, 119, 70, 119, 70, 119, 119, 119, 119, 119, 75, 118, 75, 118, 75, 118, 118, 118, 118, 118, 118, 119, 119, 118, 118, 118, 118, 118, 119, 118, 104, 71, 71, 104, 104, 71, 104, 104, 104, 104, 28, 48, 64, 64, 67, 64, 48, 67, 64, 64, 70, 67, 67, 70, 70, 67, 70, 70, 70, 70, 29, 108, 70, 119, 70, 119, 108, 119, 119, 119, 71, 83, 71, 83, 83, 83, 83, 71, 83, 83, 105, 83, 83, 105, 105, 83, 105, 105, 105, 105, 104, 105, 104, 105, 105, 105, 105, 104, 105, 105, 64, 71, 64, 71, 64, 71, 71, 71, 71, 71, 96, 49, 71, 104, 104, 71, 96, 104, 104, 104, 119, 104, 104, 104, 119, 104, 104, 119, 104, 104, 76, 76, 76, 79, 79, 79, 76, 76, 76, 76, 75, 75, 75, 73, 73, 73, 75, 75, 75, 75, 72, 101, 73, 98, 101, 101, 98, 73, 101, 101, 74, 118, 75, 111, 75, 118, 111, 118, 118, 118, 77, 77, 77, 78, 78, 78, 77, 77, 77, 77, 79, 78, 78, 78, 79, 78, 78, 79, 78, 78, 76, 77, 77, 77, 76, 77, 77, 76, 77, 77, 101, 79, 101, 79, 101, 79, 79, 79, 79, 79, 118, 76, 118, 76, 76, 76, 76, 118, 76, 76, 56, 76, 76, 59, 79, 79, 56, 76, 76, 76, 83, 83, 83, 81, 81, 81, 83, 83, 83, 83, 78, 106, 106, 78, 78, 106, 78, 78, 78, 78, 77, 105, 105, 77, 77, 77, 77, 77, 105, 77, 19, 43, 66, 91, 102, 103, 103, 68, 69, 103, 29, 49, 64, 104, 70, 71, 96, 119, 104, 104, 74, 76, 75, 59, 101, 79, 56, 118, 76, 76, 106, 80, 81, 107, 106, 106, 107, 106, 81, 106, 105, 82, 83, 100, 105, 83, 100, 105, 105, 105, 77, 61, 77, 63, 78, 78, 61, 77, 77, 77, 77, 82, 83, 63, 78, 106, 61, 77, 105, 77]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work1 : certified 1 1 ids1 ts1 refs1 := by decide +kernel
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids1.map (fun h => (1,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(1,126,24,0x1029d3a355c9d334ab3a3c6a7cf9f2242b142645e546971e15754995a7558a123349d6570be3cf4eb8327070d17274c67570b93a665699573e1355cf8850990ac52b122f49f11c1edc3b73e58a9b2f56ad4acf0f1c9f3e7c890b4609917961c5c7865b526559b5a3048aca7593c2f8f3b36e0c9a1c2c6dab5fcf88f1b9cac594eb158571e1d6f2c674f099566c58aca7c4687b70edcf963a5e449b3224d9bde758b184f3c38ecfab1e7468c7468d8b155ab4f9f3e45d587169d196d51a566d70c143868b3cdcfd69c9c58cea938569d1b6f2c674f09a566c59e6e7c7b70e5f15954f0b72e584c8b521c893632e487224edec6e30ac27ad5c7274dae3c3860a7071c1a32549b028c093022425cb9335c9d332a73a3c6abd7af42833244685e6469b1e25758996a759922252c9ce370be3cf4eb83270b152746ca67370b93a669676553e1359cf88911a0cc933224ec9f11c2ebc3af3e3869b1f366cc9cf0f1caf5ebd0a0d4a11a179a1c6c78a5b626599b6a50892aa738bc2f8f3b36e0c9a2c4cadab5fcf88f1b9d2c554e91d85b1e2d6eaa672f099666c992aa7c468baf0ebcf8e3a3e74eaf5ebd0a0d8a12a175a1c6a74a5b646999b6c509112a4cb1e5e7e759b3fcf88e9b9d1c54ce89b85a9d2b6eaa672f09a666c9913cbcf975e1c7d271a5e15e3c74e9d4bd8abd33bc5e1766c996a67c45d79f3cbc38fa4e34bc2bc78e7071c1a32345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,366,27,0x408952a539f3e7dcbb4cea9b85489327accedb0b61ca99d6c26bff299f09e30b44bd327470d1776ee33aa861c67595c3fe33ab84f383460c8dfed9ccc2b469d1edc3b73e5f15954f0b72e4ec5cb98bca99867e2a983e10eb878e7225e8d7a7db173c74cb234c0c32264ac5cb993ab19867e4b183e10eb478d7429f0e7c7cf352e74d3132c0c3126c09112c56cd99f55f977a54fda4e21f3ada8e2708e787958a563c5ad1a24ed2b569b2b13e3f65e1d562458a7c38f16a9c64b2385f1e2d66ed6c9c589c259f1e3f75d9f173fde1c270be3c7e7569fc6750f843977c59d9f3cac50b5a3d60e1a26b71a64b612cd4bbd1a74a9aa956d3c3c7725b13e3c699972cc4a9360488daabc62aa184abc3a7aad4ab7ad4f9fc6748f8438b5c3c50e7a7db1e2e59c897a34ef18aa961e34c55c25b8cf1570977a74ad4645b1571332ef4e95264a955e33716c3778ce96f0daceea4ac2b070a16e448d7c7cf172ce4eb12ac49b024469d5a9c64b2185e1e2c778c55430bd3a54bd6a99e2e2b85e9d2a5d9167478955a99e4e2d85f1e2c5d895727581222ecfbb26ec59a3356b2cae2d1b595c2dcfb7265cb3c3c55e1d6049c1a6045c193070653a34aef1aaea613aecff0be2bb7f8d971f09ebdff1b2f84f2f1c3c6cdff8d57c23de8d7831c897878ebb161dd9f386ad5cb9c6b9498463b3e74d363cd0e16334acdcb9c6d8c98463b3e78cb53ad0e1a6858a97b366c5a7878e64ea64e1d72749c25dd9fc89c45abcfd72247c21cbbb3eb47dc98f871e6870b2d1835d8b356265b2184e11996299385a97685968c1aec59a6870a9d136ad4fc6eacac23dd9f3d6a7cfc53287c3b6250f85b162e1c6bb3eb87ae187873b162ad5a78ac57263d1a7570c1cec58a767cf3438d0b157668c9360618126044a10a142866c248e17469c9930cc992236285c7274899a1468deeb6612c2799976858a93254a95de75611c2759976854b13c18491c2cc9922342e73ab08e16a54eba3c45d1235365d2c1a5617468550b9d52c1b84f3a34487d1a14b091b85d1a2455d931635c897275c913262851a155e1d30ccb93254a8567878c332e4ebeb9a48e12ecc99222d0b342a7120c2880804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,65898,14,0x10214ab56adb05e27c70fcd9be52c1784eac383292f10d3262d5bb75df6122f0b09164e17a34e95607c41f66122f0977c589be387efcda8c2a91785c912bdb0917849be2c90a0c7c70fb93aa46993024f5abcc1d89d993f36c60e2f0d8c1c4e112e4c9db0ec434e18bd72f5861648ec261d997e5cb1d4851d935834fac38326dda4dc4a44991b36c3ac1c4e130e4c89b1d58c1d84c5271a5e15224c8d3b36c48e130be2cf0a1db12c55ec1f107665c9be2c34e5d9e90f89e7521f0bcea43e17664a93aeeb690f86948b1f0b91264ad8607c461d99265b67921f0b62c5c3a4287560d5870657487c41df977c59d933e78dd7af5ef5db9a4ec0984c2e1874f5ad27595c33ac7098560c3a6df1e38d0a152c4ed5bda7484c3b4f88a362c4d70c3d3a58af699ce96138d8a363c59993365d7875e3579f1e2ee5cbf2ea7ce2f09c5e2a9838bc2e4c893a2cfba3660a4d9b3eca8e2f0d951c4e17264d8bfac389c2f4c9f1276c3b10d3972e5cbd7db172d2ed60e270b9322578d5e2cf9d746cc149b778b1c3b0b83067eb0e270af167c4dfb273cec365539d845dbb7c58d1d85c1832c8b135e2c39793656713844f1654761175f8cec3b0977a55c91764dc89762ccba306e4db61c4e112f4caf16fcd9f3b7efd77a54e9bb27c45d7875e2d79f1a707dcb97eddb53ac61163e5d4c1c5e11726d271095e2c79f9755271786daa92f08f16e44995834eba3661214587065caf7ee57b3c6d8a784cb52254e8f27736d5d530f1b6aa6133b6b888b52a74b94977ee54daa74bc3b5549784ced6d45e1125560d3a5c5ae1e90a0c7461f1c7c7dd1b7c58f1a25366cf9e48f8adb726fcd970e7cecd9f72d449144e19f11448f843bf2e4c93e3479c987a70fb93674c89b9725dcb1834ac261d1a3772c60d2b0ba34604943d72e58c1c561bf2ec60e270897a64fba3668c149f7ec6ca1f0d26943e17224cba346edff6143e1376e5dbe2c1c4c3c6d60f84a372c4dd127260499746cd170f6de997e6df1a3e78ed86e2b6f9c69385f1e3f65669384ddfb1f38dc2f8f1fe2cacdc2e4c1b3226dcfb07c4d9c50f878b0e1f0ba306ac6ca1f0ba3478b877a54dbd32f4f9d3836fdab513ec1d8626123b0c4c1c26189848ec313ec1d85b172c5099d89f60ec313071785c897a34e99b227cec3644c1d85e993b7d911d8469c3048fdfb76efcdb5b44f2585b1624e4c09b2934bc2a448d9b6b6b224b0b62c49c9812f469c3a64997a56eba43e20fb449098764b1147e74b99aefaa90986c44c2426130f4cbd1a77689f4b0d8da2612c261e997a34e942b7c490f843ed1242619b64491b846bf3a50b9324f8b3e387cf4db0c1b88c586e23962ca5837098b2938dc365268985e143cf4abd3e70ed26e2b2938dc365268986beb6526e12eec9b922f4a947260f3d38ecf9d323558936a8d0bbd72ddab51309158626122b0b0b142618984cac2e48b42a50b3f2e4c9391260caf16fcdaf1a74fcdb2b289c2ac589bda58b09874b27130e96142615e2c397b75b65098558b36f4c956850b5b7a6578b7e6cf9db77acaca130b4285acaf10936bc5af3e34e5fb76efdcbd94eb09872c674f0b922d0a942ce8918e27c4e0c1c3a66fdbbd638d09878d6c6b094e31b22c2cc8927060e372cdca993abc687265ee5cb95a9e53ac9e12659d123050ed6fac9e2c24ac9d6130b42858e5c9b657393844fd3e22c71f9d2ebc3af1a7ee49b2b70dc3678b2b470917a5579f3a366d2fb8b2bc259d933bc59886bb3e64e3a31738b2b270f15e23271d1812e891b542cd2e3c3ee5cbd7addab713ec2d85b9726485b0b62ea2616c249f97365ad5e974c4c17845b912f4a9624e4d993f3eb4f587c41e7b70e5cb3a24e8d9f542cd183a90a2e3cb0e2c1ab878c141224cb972f307627a64fcba9838dc3530713844b9326ea3b10b3460edcbac2871b85850e370be2c54fd2c1c6e196e4da91624c98976e92f12912645cbb0db071384c393226c795307613149c69785489322cdcbbea38bc22df9b3e765d4a1c1617c59d12375298aa50e370d7a87c41da973a55f1616f8f9a3d5ebd79d6382c394e98586d653b0161306cf6554e16134c89132c56e5dda7502c3b4f889362c54f4ea62d6750ec2d8f166a54e975e1d79f5e2c78db56ad5f9a71b8ac60e370b9322469f7874d98252e5cfb2a38dc365471385c993a37ea8e270bb327c49ba8ec42cd5ab56af5f6c5cb4dad8389c2e4c895e3578b3ef0e9b304a5dbe2a68ec2e0c19faa389c2bc69f137ea9cf3b0d954e7611b76ef15387617060cb42c5578d0e5e4d751c4e113c5951d846d7e35a8ec25dd937245e957225e8d32f0c1d935d4713844bb32bc6bf3a7cddfaeec99baa7c45d7875e3579f16687dab55ebdfb3c6d8ab84cb3223cabc3a4cdbe3f6b6cdb4b0f1b6696133b67888bc3acc99b7c7cb927861f167c68f1c292e5cf9e48f8aeb72afce970e7e7dab53d23091f0be2c1df97764c93e3879c987668fb93a66eddb972460e270982962a48c284e128f8b3f2e61f1a3c54fdcb96aaeca622fb6322984ab62c4b8aa4530f18d52612aecf9a7244a1e7260cad3ab0e0d126ed5ab4c178aaa582f0997870c5ab76ea48c285e128c8b133f5306178548d32f0e181248f5ab57aa6123b0d7a9f60ec353071985e8d3a5581f107cea60ec25cb3b26ecc9fbf53071786a60e270897664fbc3ab069c304aeddaa934bc2a44991b3ea74c1f0d26163e17224cff5183e12e1ec554b05e13155258586be75525e12ef4ab922ec9927260cad1234edd9b6afed9d49616c58bbb2649c98126560d7874e58bb76bb03e20ef8b15764df971a61d997e75f1c3e78dd45e2baf9c59385f1e3f6d459384edfa9f38bc2f8f1fe2da8bc2e4c1d337ea7ce2f0be3c7d69d5264689bf7ef6551c1616448b4fe2a387c21de14786160d3874bddaf52a9140b0942ef8b3a3075f1c7448f3b26eccbb3e6cd0bb56ad5ebabc6bf3b7ae48c2866191854cc2e48952859f97764dc895e35c9d32bc59fbb7afddcf19d5c2e48b70e559132e58cd6abf68b2b84ab22659f975e2cfbc28f0eac1a70c1b252eddb5184e1fada89c272d2711d3f7edaa7270af0e7eda9a270b93074cad1a26f6552c161caa9c2c39546058578d0e5eed4e981615a34ebb324d9122d76fdde27c5c54d05878cf1ab0f19e22249b960e55d932ee0c199353ee2dab0967a55c18336d7513844bc287560d3926daea270897665f9d5e34f9bbf5dd933754f88baf0ebc6af3e2cd2e3c3c65ab732dc4976ed30a266e17247d6143709530f4e9912f8b142635f1c5c30f9eb57afc47851e0c7264e9cbd72edcbb23ec2d85b972a5068c616c53db616530e4c2ca6126f4a8d607c41ca3f2e74b4db1838dc2364d6ad8589c259e1412b068c88f0a3c1874e529b4b071b86ca4e3709ca5858dc34c8c1b84a2c38306b91259d937274c9f311264fbef36a0f8541f13cda83e17a64a93af4da912aeb6a0f86950d1f0b912677c9b1f0bd32549963bb3ca0f85b162e1e957507c41ec74c286e130ecc9526fcbbe2cfce9f1b36fd2dac6cdc3b5949b84cbc31b5959b844932e35e1d7c59f1f385170c3c6ed44b57a4af1a7ee393a666deb2b58dc365739b857872e5979f1af0e9c316ab631564e2b2b609c234e3932604945c30dae3c3d50b444951a1480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,574,25,0x102448b16992b13c3a7a7d6c9a5617a746d65621e6ed5aab8b2a9584ab02849e1d3d7a7d565534ac255e141af0e9e767d58f764cd8b394e7bb3f7af719565612c71d9f74787bb166f2c594f0bb364ef56a77b87191b0bd3a7cb866050e322ce8f3a36c89923562d569fa4cc97867bb3e6c5cc3e299c647c3a5b30f84eb72a5d9130e5981424b069cbf73ee1f6709c9f33260f843bd1af4e1d3f3e7de999347c395730f859123a5961c1a1dd9f36a859a5c7970f5c1875ab14aadaceb6cac33f398a1f087563c5b60cb873e3e78b967274e1ba752b56b995c6c219f1f787570e3c72e5cd7230ac395ae99875c8c2f0ad1e345b60cb873e3e78ef1a64d617c78e162f72af19d6e617479d9f2e71c9d762cd9a6255814624d8122230548956ad4aa54eae332a5e12ae4ed57275b950e5dd9f5c3d7062cec98b367870c9972e4ca9569e33266e126e4dd3726db930e5de9f5c3d7062cf4a8d3a78753a54eae98d0ae12ae4e972c6ead4cb1a13c259c9b3b8a78ab3c9985615c38f372c5eba152b0bb16e4e9b2a4c60a707181470698126044c10a142857cd4491c25ebce6c7abce9ca060a3ed8f0f987c55d79f1e383b60cd8b96b15ebda7d9487c36d78b1ef061ef73487c3ee75a5847bb166fd4b10d0e7ce57aefb2a25859512230b2a243e1654486c219f0e18e851ef78652c2703bb367cd5c6c79a1c2cd4eb52e56c57afdbeca985f6541f0dd5e347ba147bbd541f0f7adaa611ef469ded4c42c39f355ebbeca8961b4ca890f8595121b0867c3940c147bbe195309a0ef4e9f3969b1e6468b3336ccbb12a4ca122342851bd39e5121b086a7d2aa2585c9d37b32a25876cd44b09bd92c419a9d2e38f53b8d8f393a6db172c56d4e794486c21995134b0f8a269613bb32a25876d544b09dd94c418b8ec5e512c38a89a5876c544b0971c55b163d2ae55665fac544b0956c58f393a39d8b364ca12b572d28962c1e512c36f05122f08b3ed4b95c1e512c37705123708d3eccbb12a4db163c51c9d24e4d91707140c706940a3080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,66094,20,0x10224c993a71a36278d1c6c3b3c68d84ba868e361f4d1c6c257650d1b0b72a5cfcf542df1f341d41814d8b1e9cf0f1daf3a868d87d9cd1b0957a74fce3622f7abdfaf59a40d86eacd1b08a5e2c99b7860abc3a7979f4e5c3ceb55ebaf0e7f2ada4f0e55e236a859334d89342ad8ba83029b1e2c3c69c997143712e1e7af5cbd52871b8540a346178f3f5f6d5437097af7a868f843bf2e7d70a5c3cf1d1b32e5cbfb3ca1b84bd77d4346c2c2868d85d99364ef50d1f0879d4346c2dc3973f75c197c7cd185c2970f3d7abdfaf8a868f85a917a6499b5c283ae1e79e9f6a5ce8d2b6ad5abd5ebbe91c3e15e3c395db348ec2fc797aafaa91d871ad54b08f2acc8bb16ccb937065e1d3e6c918e2a688c3c54711878aea2308f3753459186bd47164619d7206c29c38f2eec9bb3e6c5f1534461afc54711878aea2308f2eec9bb3e6f8ab10b32e0c1ab57ad57ad4487c2fb890f85e9d2a1f6ceb4b097adf712c35a890d86b5121f0877a54eb322eccb32e4d50b367d70f24a0c2a342ad5f7876d6c962664cd977c7d70f24f0c3e34b851e3972d53af73ecaa3b0bf1e74f9bb9332a8e370d53b49e1cabaa7c26d79f1f9558858d7064e9334a0518af6ad28302abfd9622668fb42a71b124c1db176c78b0e0d6ad58951a47941b086b4d8916767c599367af4e9d7a9e4d622771f9d36d8b9f1ed89062d1941b148f28361af22838d86e9141b08f766c99fda4506c25c3c8f28361af2cb1b10b9e4506c23dd9b267e79141b0979141c6c3748a0d847ed2283612e1ca869d1a9d7a7778cab1f0bb1665a9d2254de4d263e1bbe6558f84ebb32ec59b261db177c7c7b624d83163c6ad5ab16a3243e2cd4487c25c3cf762dd9f26d8b12326d7063d2e7dc9f6d470f86daa41f0860eec9bf2eecc9d7c78f9ba8bc576da9d2f0bb3275d9f362cd5c5c7ad5e8cbc39fb6a75ac3c5b53584cdb5d4ee1e2daeac264dfd6d4d617e6cf96b6ac42d70634b8f1d1eb068eb53a75de2d91ac3c5b5c985d8b367f8b641b0ddfb8b64c27da152c65e1d583478634f0f2c1c714185028608912264e7878e4cb8c1b8aff4f306e1376df60d2b0b0a1a5616e54b93bd834bc22eb60d2b0bb166cfdd6855f1f2c65d1a3d7ab3a246bc798370dbbd834bc22df9b3fe3cc1b85e9f32e8d1e8facc71b85b1e2f30f8b598d1f0970ed0a963b72f5eb77f5ae79b0af0ed0a9732a85ba3668b2f3e7571e1e36b56bd6edbe91c5e15e3c599eb348ec2fc79bb2fb291d8719d94b08f32cc8b70eccd933ee8d127875a152ef0f342c7071814903241880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,828,24,0x102850a3469d7aeaa438386b5520708f762c39f7274ddbb6ca45838676520708f16dc39f614481c37bdcd20709f7878e1b6a74bd3654481c2d4eb8385dd1b354d8552070b93ad0e3a346db172c64ad1ab5eba898e0e1b544c1c23de8d0e7dc9b3ac2890386f4bee7501c23ea50b0708b7429b873ee8f1a666cbd5654481c2ccdb8345de1d39558513070bc38e4d9d6469b172c658512070b0aa40e17874e596144c1c2f0e1d746cd596a7599b2f7af6f3300e11d330383843b60c7db1e687191a6c5cb629a40e1c55481c2e4e9bc544c1c2e0e3a366afed8b20e13cdcfb53accd97bdbe2c0384fb63cd0e3234d8b9632549942542952a7ab0a2386dce7833ed664708e6e1db063ed8f1cd58511c2f0e1d6a54bf2c288e1bb72ebec1a661e6b60cc23fee6a6308e1a31d8b3ed4b95bb39e0cfb9a91c239d8b3ed0a9cd58511c2d4abc3875d0a7478d9a2d4aef3ab0a613b5aed6d67506c2dc3863eccd977879e1d386aef3ab0a613b6aedae6b60ac2ec58a3e6de1e7874e64c289e1bbf64fa784fbc3cf0e9cbaecfeb930a617870e9b3575b9fe75614c2f0e1d666cb966254994b7ce6c2584ddb9ce8f5b9d54e58d857870c7dd1e1f5178adaf3e3c70b7429d1b356eddda9ae0c2984a1dab83ec178707d82f0dd5e3478a7878a54b4fb0595879b582b08ffb9b18c239e8d783053c3c59e143a7059fa9775c185309daf5b07d41b0e0fa83e1babc68f0e18fba3cf0e9c28c8b1a665d895666c992a542953bb72ebea1a661d6750cc23fed665308e1a31b876c18fb63c5cb383850d5bb75ea67828961285eae0fa45e1c1f48bc35d7871e29b1e2952d3e916561ce748ac23fece64b08e6e1db0614d8f1c6c50b96167ea57cf0512c25ebd799f507c21db063ed8f362e58a3838689393ac4ab936c499922068d1a74a9dcb9774795330e932a6e15c3c70d18dc3b60cdcf9e7275c1c3659c1a2e64ad1ab52adab56f27932b0e53265e15c3c70b14dc3b60cdcf9e726ce967071c1a2e66b569edcfce3621f5a7d539636116b85373e7ab2e3c3c7370e18be992a9e16e5cb56cb1553c25ab569de4c6c2dc3866e7cf372c5eb658aa9e12d5ab4ef2a3616e1c3373e79b962ee4e9b7071c1a32549b028c09302280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,66108,30,0x1025489128c2f14e2c6c4f1858d86f30b1b09f0f7db177c7cb3a24186ddb5830bc3dda61784c9fb4cc476edfbac98583858912a5ccad3abcf8d1e2dd1b7870c0c353e7cfb650f8adbe6943e17a74c866e5c9d66943e17e75f97363439fb76edb29940e16244cbf3a4df973f59588d8fbf6e7cc78c2cac232fc87861e0c3a71b960e4cbcc913271a5943610cf8b0d7874c1cb0c1859584c5864b281c369948b2b09262558932265e1d7860e0c3f3e7cc91d1a50f8673c6943616c583173121e183a72fbc6143e17870ed879830ac262c5279234ac249d9332f0c3c3a71e30a1f0e93143e138d8a372ad893726d83162e30687b132860c2b08c99d30695846bc1870c3b32fcebb26fcb9f376ede29940e1c59281c3fe250384e97c53281c38bc50385b962e55891324e65d69856118bc6bf3abc3bf2e7d59b1e2e458bac998aeb12a45f163f3e7f76985e1167ed3310f3b4d94cc07093bb4ea32a1a66128f8b3f1e5cfb12ac49919f7e7d479430bc251930b070eb9185e122dc9960ef4a9716b47bd3e74699b37eff17320e1e2e657c2c4ab12644b8f32f0ebe3ef8b1c7449d1b18e8c1a152244a60bc56922f1309160e162449df6c5df1f2c48cddf3960bc276edec1a5e11afce9fbac1a58385c911ae4ebb3e64d8b977efd6f0bc451d123a5c5ba36f8fbe2c697067870c2e1e3244c60dc571437130a1a0e16244adf6c5df1f2c50cdbeb960dc26eddec1a5e116fcd9fb6c1a58385c9116e4dbd3e64e8d9b7efd67853a37112365c6bc3af8fbe2c717067468c2e1eb860a1c0654eb4a0c0c9d3ad2436248b1c6c39a458d84b877922c6c2ecf936c58906506061bb53ad3c916361486c4bc39f9d22c6c2f2458d8579f4e5c3936c589065030c4e786c53178d0f5e71b117af5eeff6bc3613aecc955e349a72e1ce5ab9ff2f3185c993b57457173a42ae122e0c957874e362861b126c5cb06b4f258ac3b324ec5799e487c21db06764ccb62e5aef16bc961afa5aaa585a142ad8b96764ccac1af0e9c24a0c0c7e7cd8f173a757b932ccf09a36122bc58d7064c3f3af8e3f367e71b117af5efccb6f4caf163784c81b0f109036122f4cb83070ee55903617461d12762cd95273178d7c7178b7e6cfa72e1e653b8d8a3a306ee5cc93c5ce50a7848b832e8d983ad8a136c486b62ef8fbe385830f9d3e796362766c59fbf3de2c71b08b372ea2c71b08b9f6613471b0911aeccbf3aec59b3f3ea78b1b08b9766a64b1b0997e745bf367cb879f7e7df74c2c7c346144b1f091764c6bb327459b0ed8bbe3e5835bb76b279986fdde31799c2dcb152e36eb12a478b4f330ad1a74999b3c54c9784cdb5185e15a34e8baf77fcab7b09d76649ddff8adec266b78f330ad1a74bd3cab851c395709f86b85b470f19570e133fe55c384e872a46e36296d67998568d3a5eed6e9e6615a34ebb324cb5db6a74cc2b469d7665d9316e891bb34fbe194f0937e5df16b9c42ca984a3f2ef8b1132fcebf367c7dd58367dde34b55c3c696b387fe34b709b2e547ac1a65f1f7875e147c58e283030d5cb132e3ca627a54a5c9d5e67941f0871ed833d2ad8b942cf4f8d327674f9f3cd1b13d3a3459fbef1438d86fcf78d1c6c234e8b376922871b0a458e3611691438d8522c71b08b264a6d868e3611afce9b3f3e7d8f1a3611a2e6d9b19346c2646bf3afcd9f2e1e7df9f7e7d1851347c245e957a6469d166c3b62ef8f960d6eddbb57f87994b0b62c5efb32e46affc5ace12f6c2f25878d2d87096665c8bc28f4abd1a74913322eb6cf2b0d6d9a5611bc5679586cacd2b08d33fd6f1587fd2b2b0967853faf1173aac59bb34eae2caa9e12a4df977c5ad710b296124fcbbe2c44cbf3afcd9f1e72e4cb93e9e4a266e126fcbbd2af8b1fb76f2ade530f19569e16c5cb1332fcf8f2834edb9f6f8cab4f0f1956ce1ff8cabc274b931e65f1f7c58e3a24a85ba3669418503055ab172d5c794488c2d8b1424e48bf3e74c9b977eddbbf6aa7922f0b62c48b937244c9d173ec6d8370ddbf3ec79b370b72cdc9872e55c9133636c1b85c993a366d951a5e11bcd4c1785c993a2cdcbb49178aa7d22f0d4c245e1eea48bc264e93242e6dc50dc5630a1b87db14370992a506bf3a6e5cd34bc435f9d16fcd977c58fd7b75ccf0f84daf161edd53bc5e11776ed93bc6e11a6799de630b93274ddbfeb99ec26d78b0e5edd7ad5d95534b0b122549135e34cbf3abc5bf36bc3bf2e7ebd7bf6edd53265e116c48993b771ae6570bb16c4899ff9998c2e4c9d36549dab8d8a733ccc617264e9b6c48bdbbbfdb5cd84eaf1a6d78b0ef8f965c187989b6a7d9516461166de183b76ef1632461b5c589118491b7060c95b5fdb61184dbc30757061f61b8ad5ab12348c249e9936f0c1daf6ffb2b9f09b5e2cbaf0eb830f1af8fbe2c72d58b5763a43e20efcb9faf9daf2584bbf3e767bb16ecf939f30f89b170ef8f9624b831936b06ae1ea0c2c38325cf9f6546918560c1a1dd127460ddbb7c54c9186e715284612875c18324ee7f5d44613ae8c1b5c1970c1f5178aed7a354289784897764dd123aeccba306ebddfedaa7c27578d2ebc3ae0cb860f16f8fbe38f8b1ab962e5b8ea0f883bf2e7ebeb5bca612efcf9b9ef46bd3e567cc3e26c5c3be3e58a193b3edd86e2b2b6cdc2f4c9d3635f1f7c58e2e0ca85ae1ea0c2818a8d0a1c80088)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,1086,24,0x409b66e5dbb66e52a5d6ec1b84996e8dc449d1a3c6da973f76cdc7e78db52e7c79528446cd99268d4d5d511c2508d7af7edbe347af7fd3ac613cecd1b265a83528d48975e1caaf3e2c70fa146cd1a179e6144b0b62c79d1a244cdbd3ed4b952952a5ca16db612470b3266dd1a24f4f9e6a5cb15d5d511c2a238aba889a3e15e3c3933faa988beaea88e1aea2268f8578f0e7f5513470f3aa88e137ae0a2384913d51c5abaa2385b9f26d89363c5cb352a5088d3b66dcd9366d5bbd3a744b1b0af0e19e9578519972c4c9115e3858f7a34fbc3c766d99d41e14e8dc448f586e21d7af4eae7346c2bc3867e5cb2f167e83c28da489b8599324fcf9eb2b6cdc2bc5af3e387911b428739a48e1664c9117851e1e3a6dc1a3936e5cb72edd2f286e1a594cdc34a899b8589522d89165e1c9bf2ebc70f3e6978a978d2f0af1cbcf8f1650f0da1426ccbd7a8cca267616c1978b26d8bbd2a58ff4f289616c59f9f3c387d1bdd52a2584f5e7a7db1e6c5cb137a5469424e489d9b72850a5448dc2d8b1424e489e1ae4e9b7069c1c32a06281222b56ad52953746cd5d9f3244f9d32c6c3ce338d84d8b123570c1dfe338d847b70e75b9fc5ec572439127570c1cdcfb83464995a5574c554f0f5a62ae13655e1d70649b8347031e2f569e58aa9e12775b9f2e56ad1c9d613c37bac9d6309e3793b8ace4eb49e19ef871e5a3c4dc9eec5ad1e31d1e36dc38d34dcf932f4f2c554f093a77ae5e9f26658e2f0e994e5e10c2d6891bfe994f8478e186bad1b630ba3479b876e7cdb7265ca9dab568da917b9d323b0f3a653e11edc38e12f061b7069b9f78789973ba2b8a9d9d1b549c35b6a9386ff5a36ae13cac78b1a25b9f36dc997b5226684e2e74389c2ac78b1cf46897831e9f36f0f1d7068a9cb571c9d374eae29e22b564799629e118e449d6e55b9f2e4eaf5a62ae12ae4e9b3ce0d383864b3028c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,66606,12,0x40b366cd892ea38ae548973a8998570e0ce89163cd4a352e55d93767c5de9d7ae6b2288e16a54a160cec59f9f4ba8978697912f0c4ba944bc218b3528d4b95764c5bf3e7960e5a3c69a93127d49eb2258f85244b1f0920eecd3f2e59d937a54fdebdc5d6a385d933459f9f1e1960e78785bc28b069c2274ddcb9766c6b4d893e345ae919330867e6d70e1e7e7cb9ef2868f86964d1f0a889a3e1de9347c2548b6245a990d1f0860eec9bf2eecd1b3f1a35d4b23e1baba47c26db175e7c396a64506c2d8b061f4978a978d2f0bb34ecf9b8cbc3dd4e20cbcf8f16b070d3c52a54b9127dd6bc661caeb4cc269b121eb87362e19e9f3c58ad7af5e5a85e2177978e7e78787766c99fbd7a5a85e216fcd8e7e3cff9abaa617e7cf6aa62225efdaea8661af33aa0f843ae0c387ce914306c322860f843868f32870f843cfa6450bc22d3070c3ad716b4a6134fcd8f3f5fcc9d530938de2860f843bf1ef871f6c49b063d6b5c9a5309a6c4ad71ab4a6134e4d916c19b1e2e5a9d7a77aff18da661af8db30f843ae0c3879a6c78916377f1b594f08fbd3fcc6daf08f762cf3b346c9bd3ed4bb52254a4fa4bc57a97b157fe978bc25de957245d932cecd1e362d60e7a7d68f1a766deb57ad448dc5690f843b42a538bab4b08624ec9bf2e59d8b367e23c2952e1b17172a3614e5c395bf578d2e5709536d8bbe3e59e140c787de7a7de1e3b36fdebf7783f1370e55d932e59d8b37c338b86b170d32961fb8699c25a96992f08bef8699c24c911766cfc478538bb1067c7cf0f9f7a27175ad61aae489bb673c6c29c3977a5431678507bd3ef0f1d34b072c1a70ca830a0488ad5ab548cf258ae58916bc9198568d12d48993ae8c3a3669b936e7c3dd9b76e754309617468c1912dc39f9f33c90f8667521f0c8b66487c224cba30e8d9a6e4c3bf3e7560d5c3c7158d227dd9eca458f85244b1f09116fcdb726f8d196e54fddbba5d6a585b932a65f9f1e2560d78743bc30b071c2478bdcb97a749aae48bd2a66da16330897e5d68d1e7e7c79eeb071786658e2f0b091c5e1ee638bc2689392266898e2f08916dc9bf36dca973f264db32c5e1b6798bc25dc9b5e7c599a26609c2e4c891f30f8a674e1f0b72adcf9792bc5db36212bcf8f0eb068e3a62c58b9227dd6ba661c6eb4cc255c911eb46b93625f1f3a64d5bb76e3b03e20f7578d7e7478b6e5c99fbb763b03e20efcb8d7e3cff9d3cc617e7cef4c62246efdcf30661b74bcc17845ad12347cda18309c343061784589974b0697845cfa26607c21d48b1236ae9730ae12afcb8f3f6fcc5e6309393e30617845bf1ef469f7245c893b574c58570957246af5a30ae12ad8b927225c9d36669dba776fe995c661d32ba7c2dc3ad123479572748992f7f2b964f08fbb3fccae9f08f6e1ceb72a5c9be3ee8dba2468c4f987c57667715bfe6747c26df1a6c49b9332dca9d2e1d60d7c7d70f1c7aadd9d76acee328e193a4e897845b834634b674708922dc9bf3665b871ef8f1f2f3a43c3162d271696b44e1566c59abf6b8d2d6b09a2ee4dbd3e65e18123de1e3b3afddbf7b43f13b1669b933665b872fa2b8b45b168b2a8e1f74595c26665951f087df4595c24c9116e5cf8f9f7646975aae1bad9cfc2dc3977c6849978607be3e7a74878634b71097a7c7bc3c74aac1ab071c2c90a240c80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,1338,20,0x40a142952ad5eb57513447c3da898f84cdd5e35f9d1e1df0e0c7dd1bbac2898586ed97d8513c3730a27847891af87063ed4eba36c4c957870f6ac288e1bb77bd69530b91234f99d54c4775694470bc3cf0eb8327199b6a54b9a274ad5bb6c2658586eaf1afce8f16f87360c7db173d7af4cc2c1614c1871fbbd72c0584eb0a22161eb7602c255f9d3ed831e665cd93a6d30a2385a952f934c2786eb4c288e16a54eb73e5c9ddd58511c276eddb8fb089987e7d84708ead844cc2bc70f762c60d3ed4eb52e56ebac288e16a54ebb3eccb933776df99309e16c5c99d7c7dd1b3c6aed2bb3a7574c1db170c3ec4710e783069abb63e89b86c5910b0cefa68e1b2b9d1c26d78b4c1c30f7d138dc2bc78e78306b72e4cfbc3cd0abc3a72953d5a511c2d8f352a5cd5dbafa899b8697d44f0d2a261616c18f2f1cbc38fa544cbc22c6b72e7d8952769e1e7069a1538e44b93ae4d992c608d6af5ec30a62afd30a0f84399e94c46cc32344cfd7bf7683cc2aa616468c196644d938d38c1f12aa183e1511307c3ea860f84ceea183e1264468c9972860f8462f1a3c3d8b3d60c29848f4c6237d30aa987ac1853091e98554c2e489b3261f1a1c7e879d30a617468c352274ad0af5ec4e8d36b5091f0af162578d0e3d99b32c8d137c38fd8b2e8d9aaf3a35b5e2c3c65e1c6bf363df1a7c38fb12664abc1845e1d7860e1ea34685e798512c2e8d1e8d7ae3ea1c661f5f50ec2367654330cea184e112bc5af1a3c61ad98512c2e8d1e1cdc39fcd8512c2e8d1bbd7bdb123b0bc18dc38e3ee0d3c3c70c353a64aeb9a88e16a548d0a365a9d2b7bad985309ebd7ac7d43b0d93a87611ef06370e38fbc3cf0e9cbd8bcc2985e1c3cdcfb53a54c98646999b6644997b74edda8ef8f883dbbd39e0c38bc70b1ee4e983244fdeaed0a9cb1473c1847091a37ba9985708e2ae48b93a64c51b19e0c2384c57ce6447c21dc987274c916854e1f36c8d363cc89b62e59106240a152a5678c5a4f099ad5ecd7b38d699385d8b121ceb43855d9f3cecc9bb366ccf9d7246c33f5b2b270ad183838dff5ac9c23dd8b12ecf9d37c62d2785d9b3365a9de31693c2ecd992a5cd13b54da4f155c9d693c2ecf9d7664d936c5da1534d8f34385981860443302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,66618,12,0x102c48b172e5dbeb478d50cc53fb50c2f08bbad50cc23cacf7d4307c2a1838587650c1f092dae50cc219b932e1e7bea183e16e5c395522d68f1af873e2c7ca1e9f3fbb4c2f08b3f7e9dad26661276bed1986d68e330a20c5d916644c91f9f7e7cc6163e10e5df165c185be3e79c911d6998ad6b15eacfcb9f645892e0cb8f0e1eb469db9767d69f5cc385843bb265dd127c597061ca45ad1e35d9f3ce4e9b3424cdbb76ecd0c184e1b34308978687d82f0b72e548ad1e344dabcc8b1260bc5e50c17844bf1e78e8b267eeddbb7ae5e99f60ec2983372e58a2f1e3a956f3a614c2509f4c18161eae60cc219f0e2dd318893f2efc79e2a34fdebd7a3b03e20efcba60c59f8f1c7fce9e630f9d36c61f3ac98c24fff3a630972de3188a74c6224fcf9e3a6eed9a18309c376cd0fb0ae1a1f614c343ed31859122c52e35285e87d8330d0c226616e4cbbe2ce893e1c788955a3c6893f7afdaeb06615a3478e9326ca25e2ed844bc24c8bd2a2d68f1b4306138568d127eb797306615c3835bf3260cc2f87137c7cb78a62a7930a27849b52e56df996226f8f9628e891e3b7ab56bd76ed69d850dc344ec29844b52250aa60e3570f1c19d937e74b9fa7779c984709dbac2caa3872611330c9a18449c225d8b1a50ff39308e13a548ddbd94cc05853061c76eb72afce9f2f76f653301614c1871d767c9967449d1e366a6dd9375f60c2f0f6f985e1351ae60c2f0be345ae331063d79b967e78baf0e55d9b172578b1c7c7dfbf7eef58b06e17244a97bfd3cc1b85b162e49d1a3c6e5d2f9a5e1a4d30bc37d26978471e177af4cc1c6e14c18b0ea6fcbd5c5854dc255f972479c91764dd9a762cd9fbb7efdcf30661746970e3c6efdcf30661b9e302c2e891ad2e9ccc2d8a370e5ae9f1270e1970e3d7b1adb630dec6b982c2983167448d0ec6eaccc2b871ebd8dd49984f2f1c2ef758d6c613cecd3324ec5937244d972b7af64fb4661ca768cc25fbc9a330936448b1a8d6d84cc0b0b2244df1a7e5cb53ba74ccc24d1127e5c31ebcecd3f3c6d7875e2d78e3e3c6ddbb8d0a99869c66e1e7e34185e1176d1399847b70e391066e58917a154ccc2dcb932a7efd3c687d3c24ee50fa8661a1f614c343ea1d8687da530a22418d0ea6d8937265bdc687f095285e7d0f983e1a0c1c2c2c2460f85d1a24dc9b72c5e9dd42666126889262c183dba98d0c2984a7b8d0c612a4df165c19f1a1c78fad1ea458d7245c9b1324c2f15f9f31858f843ae0c7ad5e60e30bc288316254e9d450bc451916245fb2f11335e3061785f1a3cf4a9f1d7aeb4c2f09eb5830bc3dda61784d3f3c7ed60c2f0deb6630bc25970634b8f2f3e3878b977efd4f292c2c2d89360c5b5a542f0942ef4a9e16b47bd3e35c91726dc893a64c48b165a2715ad164e1b5ac43c5d67851106645893c3cb469db3767fd5a24e1764c73e3d593887bb167efceada449c2ec9a22419d8b3f3ebddd33442c3a67723843352854bbe2cec9ba242df1f3cb072d1e348cfb6b309c3f5b5938471fac9c43e7df9f31c48f853060eec9971cac7bb3e2de1e5a34e9b357e7df9f7e7d2ce6487c249d930e5df165c19d9a1c7859b9f6b87da2709a7c7875ae1f68bc26ad467cc2c7c291858f85b932e1d1067c5893e34f871e173ed4f98e247c21dd93441893b34f8f0e762cd9fbb7efd67984e15c38f2b166efe975a6617852d9cf330a70e1970e3d8db59385c91562cd972b6adada2709ab6b309c2b871eb5c5ad1984d467c5aeb67330863cbc3af1c2ed55b6b549c255c917e5dd9324ecd3f3cac59b3e3e7cf9d55e143d57d7d41f0bc3c513160d6fde1f6b0be3c6af3b34fcf1b6e4db962e1e7fa3e2ada5ca8f85e143c889262c19b970e54fa916b072d1e36fbc3ce4dbd3f6ad6b1716b4661acf0a220c399162469e1e726de9f1eb469d3226b564448355ab76ece9f3be897874ce74709b1688906b2b44bf373a38830f6e1d60e1adc99fbf6ade99a25e116dc3a20cc89923ee4db834e4499225efe8ae2b3a50fab844e8b2a8e1d33551c24b4c96570b2244cdfba3eae1726cc913f7efdeca7582c2c891abb3ccd9f8719e6570b9222dc1a7224cac1a39b9337a4f883370e3db9f2e54b3c28f0f3c3a60e02b366cd892ea38ae578573a8998570e0ce89163cd4a352e55d93767c5de9d7a7dcd54447c2503bd2aec9bf2e5833b167e7d2f225e18575289784316764dd1216fcf9e583968f1a6a4cfad3a9449225e124ecd062cfcbbb26f4a9fbd7b4b5d470f1a5a8e1764da972a58d3f3e3de145839e1e16b069c2274ddcb9766c684d8916654306c2d8b067e6d70e1e7e7cba5d5291b8493b26fcbbb346cfc684d8916ba9506c2d8b061f4978a978d2f0bb34ecf9b8cbc3dd4e20cbcf8f16b070d287a7cfbf3cb1f1427922c7c3c5258f84d362c48b875c18f5e85d5291785d9324b831e7668d8b1d2ed52fb45e1353e930b1f087a8a1788a3e2cf8d0e3c2e7deb5563a891c3e10ed83147245d932459d9a1cfcf3b166e5dae2968bc269f9e16fcd977a54fdbb76b47998612e0d79916243aeb4f330ae1c7899ab6930bc36ada5a2f09a1d6d26178570e3c2edacf330debd0ae5b5baa61e31b6bc255b1728c89922cb831a1d6d67998570e3d7ada5e330ae1c79d9a764c5b9226ed56a795ad27849967e5ee716b4a6128f4abf2e48d3f3cfcd9f1f3e92f15ea5ec54a97922f092764cb3b3478d8b5839e9f5a3c69d9b7ad5abd1b8ad21f087bab892c219d937e5cb12762cd9f8d0afc6eb8b87c21cdb62e49f1f2d4ae8921b092bba5d88abe3e59e140c787de7a7de1e3b36fdebf7783f1370e55d932e59d8b37c358b867170d32961fb8699c25a96992f08bef8699c24c892766cfc67c5b8bb1067c7cf0f9f7b8d2d6b0d57244df1a5ad61ff8d2dc26cbbd2af0a161ef4fbc3c74d2c1cb069c32a0c281280108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,66858,30,0x1022448d1ab283e2bf5eff4f283e16468d933b766bea183e1e94307c26c499bdf507c3d5ea0f84dde3e21637c50c1f0bd1a75f1a3e5495df35507c276eddb77a9885be34dc9bf36646bf3a7eeddbf8a8385873c541f0926a45b9336646b53adcf952e1d70f1d18c1f15ff0c1c2c27543070b0ee60e1612be1838584ebe347c6dc60e1611e1e3dff261c2c2743ae1ef8f8e6c5db122cf0e14193224cb54acd9af7eb79b270ab163cad6692361acd247c21dd8b7e3cfb32e444cfe2eadec23dd8b767cc933766ed9b35efe57564e1562c7936a5c8892af8f9bbf3dd8b377f8dae6b097afff1b5d84bbb266c7be3e64d3c3035e1d2872a5d228661295aa4f9f4afd9e33b91c2467bb1664d9a6e4c38da4dc9be347de187874a977850e54ba450cc252b5d3e24e1cbbc287078c8932bed3a86e1db59d4c274bd7af71837130a266e1e9850dc26c4fac286e13261f1a26f4e9fda750dc2d4e972a36bcddac9cdc235e1d2ef8f9c4c1d70f28b860e893e7d4b9730a9984c3e34f4e951af8e1f6c5d307b8cc552e9d5330955a746d5d2e9d5c255e1d7c7ce362e9838f18d8a261c591120c0a1468d5afd7af7de48e1f0ba346c9953a90f89f48e1f0cd48e247c2a2470f85e953226c48e1f08d3bd2470f84d937c68fd76855f1f3890614b9512387130b72654ecdb0e347c237550e1f0b52a74a4db0e1c4c2f0a1db12387c2f8d0d3976a5bcde487c26edf18a43e17461a9132e8d9a6e4ca9d5835214587065bbd22c7c22df9b7c69b933e5ebd6af764d6e923e112f2690f878c531f0ba306bfc6b1f09b32d489d6870a94276edddb7736d5d530b52a51d183275f1c344ffceb4b0b3266cbaf16bc6ae18bcf8f0e3aadcbb7e36972a3e10e3d60e1a30ad7af7eab3226eadbb8f3a60f8568d5c38639306599b223c3b2344ee75a302617468c469f7fad1e1f0ba346de991b75a60f8568d1e1e3dfeb4987c26df1a58343ae1e386153b1a75bb658f89230b1f0a91a24c8bab56c303e2312cb1f10b7225c987a34c913bb8f88a93b9d0f88c3f3a6c65cab72a60f84aaf1a31f9d7e6c7877c69f0e3f56746af574447130f1a0e2617261e8d32ccd9164689871ef061d8da0f8aff5a2a3e1376fad071309b7a65e187a35e0c3a3c3be3455f0e7c7ce362ed8a162572a5c98f318ab52c5e613c2d48932ee893a3669e9f7a646d7a5d44c258493f36f8d3d32f469f9f64ef3186c9d85f0d93b09e16a449ba24e8d9a7a646bf3e5d3075c3c7182a76956a53efcfe2c693c3ad8d23848bc30f4cb72a34e87ba73c6c375938d846ff74e3613a9c38fb33dd8be2e9c6c29c38f3acc8bb32e8c1b26f8f97355ebe912a9617a74a9fda2792c336c8923708d7e75f8f3fb6712584d97bf744f25847cfb22486c23627d21f0c49a43e1892447c245e997a55e8d3a1eadd12a9612afce8f3f5718954b0956646ae912a9612af0e9837b44f2586abf3adca9f664599b2e4ecdbb35eff1a5d1611e55997224df1f3ae8ddfe2e89cc23e7d7e36ba2c25de951ef469d7c7dd1b32e8c1a253d307af4ac9e24b0927c68ba60e35f1f5c3c71cb932e4fa4c278a7b09a25e116449bf36f4cbe34f4a9fafa5d3b185e992afcf8f3034ed79f5f4ba74f0e974eae1ff4ba7c274dbe344c7957c7ce260ed8bb62498716485120c0c80104)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(1,66872,25,0x1020d3a55af5ce35691c2d4a9d3fc3588e5ebd2e77da2f08bb8b860f4c1c7393a7dc1c301addfd5744bc2d4a9dbb7786992f0b83070ad33ae5e15e1d78e1baae89785a953a3c5cb9bdd26978468b7e3df1c7e74f9e356eddfbfae489785a953a7aff19345e17260ee4896161d322c2c257fc8b0b09d6c51f1c7c39b063c3c59a9735134b0b08d176a76910b09a7e787cb9b3a26978468bb594ed2384d261cd8f0f0d2ed64d225e134fcf3d1a2df8f3adc3b72a7cb17af5abd79658f885c95e2d78d1e1de9d2a78fdbb77efe6ba25e16a54e9ebd9ceb97857871dc66c9787fe332f09d8dc66c9787fe332f09d5e343be1c71d183c3c59aadae6a2384a4b9b4a26978468b7e3cf5697373a4d2f08d16fc79e6a51b872b5b5cd4470947e79a953a7cbdbb71cb1f1079d9cc717847363c5cfdbaf36f5ca985e16c50f68a985e16850e0c7a74ae73a25e16e55f9d6c78baf0ebc72f1a7c78b6468b220c4afd5bb5df50d1f0af1e1c6d7ad591120dc32a278786541f0a20c49e187c68f07396b26544f0e4c289e130f8e1ec9f693c2f8f1a6448b143f7ebd79931c2c2c89260c5838f936ad5450bc451916247bb2f11ab5df0d1784d3f3c3c5bd1af4e1f7260edfbb76fdbe2964bc35a99d72f0a70e19e14302f8c9a670b8306878d387ab4b9b49a5858468b7e3cf4b9b4ce6978468bb5de53b584d3f3c3c3370e7ea56ad266bc19aceb97853871e2de8d0c79e9f39aa98ad6b934a6134f0f3d3e70a1db56efeb9161613b94e5858478b6e1db063d7eebe387b8d726b0b931ae588a1d6e1cd373e599922ec4a93b972e5dbb5efd798c1c2c21db065c387b624598936a5ca8d935d444d330be1cd8916a59a891b8497a6981616c19f0e6c48b157e3c6bb16fcbbb26ecd1f2830f5abf27de33470d6cdc595c2d0a164418a8d762cfdebdc6691d85f8f1c7f8d33730b628591062ecc9929b26ecde34b8cc2f0a52d2ec4d0a16444832e1c30abb262c7cfb2934bc22ec3710e9fc52697845ac1c338b2b370f1756f61e34babc259e14e2eadec3c6975784b3c288890619c5959b8560c1d5f8ce99f0975e1dd935e3858f1b4bae334b0927c59f97764cf9e937e7be1c7aff19d6d61e33c448bd7ff8cebc25df167448f0f1aec5bb26ecf9a38e4c393a6c8d3a746fdbb77eec6d1c655c380a5d6b2661181df0e7060e291a3c59a3d1ab5cf6c7cec271f5123b0b4ca87617d438cc3ebea1d84698353fd7ce2f08b5834e0c296e6aa9185e151230bc25063e38a468b7c68f573a44e1ae7549c35cea1387dae72709c286978b5e35f9e1e39b873f6edd6b9c5a61787fe2d3308f18e4c3d3879a941669e8d7a7cedb6469b9f2c883152e4ab56ad5efdfc6d513c23de8d7870e95aaa2789e1c3b8aaa2787dc554f09c7a74a9f287835ab57eae2c2a9e12af8e1f7274c1ec93c468b5fbf76ee33a61619d33c6c2b87066e1ce15b7772c6b4f095cacad3c27168c34a458d1e7ad719349e134e4c1dab767a899c1619df513c21ad30a261619d8513c218c3e34787573a89e11ea458dad6a76944f09a0dc32a2785e187c68f1c293ed64d265e134fcf0b7a35f8f3adc3b72a7ed5bab69c983ad8a0b6e1db063d7eab6287b8c9a4f0b93075b8734dcab73e58bd6ad5efe2f289e17870e95ab1d41f1077e3de8d7261e1c3b8aaa2787dc554f09c7a74a9f287af5ead7ad58fa8761b2750ec23de0c30f4e9c28dc3b72a38fdbbf3e7bce963e1e262c7c271c986e5438e3b7635dc6c9d5c3b6364f84a2e18707370e5667f6cef615e1c77fc5af61ff8b6cc239e147a54e7f6bc661787063930747a91a2e354bb62871b87075b30a61303148b1a51f1c1cfc7b70edcabf3a7cf1744199166468913b972e5dbb3efcfae6507c21d7066c58b8e522d68f2a368d3e95512c2d8b127e5cabb26ecd1f2830f5abd5a8fbc669612a5dd933f478d1c570b428559132c88312bb3efcf9b4bae334b0927c5860e764cb8be2b549c3ff159384bab163cacfe2cacdc2b060ee2cadec3c5958587ae2caf0922dc5d657843595e21cb460f522c6d3a3d70aa584abe2c49f97764cf9ea37efcf7c38f17e2bc43dd8b2aec9bb3e68e3930e4e9bb972e5dbeb478dbb4e342a183e10e883362c4a17d4330be2cb878e624da972b3e17cc1f0c2a183e16c58bdd0a86614c58307b56e3a83e20eccbb12a4c92e0cf8b3e343948b5a3c69f2830f5ab56efb32e4e3710be3e1ce1487c2cc997ae1247c2bc5af1afcb8f0ef871fb6c89be3e59106247aff0d62adc670b584ba20cc8b322648fdfbf1aed709e4e1d21682c3c699c384935282d8932b6eb85a0b0b2244d48b1a1ee9e11b0a70e18bbe2cf870f7c7cf1a38e4c393ae4d91120a9d3b76e948b0708b3f7ef34ca40e17060e1d699481c3719512070947070c54d54481c251e9c7a54e9fe19481c2e8c1e356efdbbf4ba583874a4b0709cc692c1c256e2d18f4e3d2a3478b3a6aacb9d49c5838470b7e3de8d7a70eb72a7db146c79b062c5c962ca60e185571513070dfc544c1c2f4e1f6c78b140d571513070dfc544c1c2f4e1f6c7991a6c18b142476ae2ca80e1e31641c2731654070dfc59501c2dcb1f7879c1a3860a4bc692c1c22edc29d33c1c29c386bd8b4c8385c1839c62c8385d183cc8b12358d25838458f976ef636520e11dfe348384f1a5a31e9c1f8d25838458d978d2583845bf1ef469f3a5f14f132aa60e1bf7ebe298e0e1c624c1c21838f7a35e9c3cf4f9d6554c1c37f1553070b628f4e1e7a7ceb23458946c67181c219b876e59b9f2e549d2a54e155b9c68d0384e3930774c55070e98b40e17260ee98b40e17060e156c51b1e0cecf972cec59aaf5f1552070bd3a54fdebd36948d0708d7e3dd8b38fce9feb3481c278bdfaf79e9c2a766be91a0e11b563a890e0e10ed8330a240e13051e9c7a55e8d3b56b552070957e747bb167eae2aa40e12ad8a55c55481c255c9d30d831ebda6690384e557e75b953ed8a360cd8f172d72f5caf7f8c6b0708f2ad8b942cecf9d747aff15b20e11f3ebf19d60e12ef4a8f7a34ebb3ee8f1c7461d8b344aad7ab5ed426c18f5ee311c1c3c635838479c6c789072859c983b4a15e9f8d7383847a60e39b1e0c599922eecd5fc6b541c23e7deff1ac1c279e9c72607bd1a769372ccc9177668abb3eec593375ebd7a7565963e21776dbed323e17060d2f1cd8f1c5e2d78d1ed83149658f8a988b1f086176ae71ab4a6128bc59a7e787b930f4e3d1a74955a59be90f873ad21f08f6c19b1e24ecd14762dc9d361cf96bb6e92f1533ae5e15e1c78b1b36ecdb7c34c9985c18354ce61785787171adf13b4ce17060d165e1d7065e2c70c7e78e0f971978e9c6c54a99da1b09a6c49b1e2cbc7065e1c7d25e25e3c58d3f52e426c19b127e7cf16b76f8d692f08b7a34d3d3e71c98d54c509b066c48b5be35c469e9f38e4c143b4a152bba66e3585b147060e363cecf9a0c5aee6962d33712c2d8a363c5b8cf11a399a58ae699b89616c50e363c59d9a3ee4c127274d976255893233e7cf9b4f17d31f0938575f48e1f0be3c709372cdcab7265e9e2fa63e1274a27d2330dbfa27d2c268e372a49b932e98b2e3c186534c7c55715131f094244e9d4c544c7c251316261ad53a9ab4a2584a372c48d3726fcf177261e9c7a54ecda490f8ab8921f086ceb48cc3c675a584e3f3c5eb9921f0a60cdcb96726093b3431d937274d871c7edddc6b553c38d739f85b872e549d3a76eed6d329617060e635ce9616e1cad56c51b952cfcf1a245eac66e5b1ae71b0b72c19b872f8d6aa785b972a4cfccb96e1716d6961e31b6bc24c93e2cb831a7e7cf0eb76f8c6daf09334f4f9c7262d3315ab6b68cc26971e1d6f8b711a7a7ce393030eddbbc635b7878af11ac6bc44ca9cab4f1ad54b0bb3448abf2eec99f7261c9d363d48b52350911280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(1,32830,16,0x122448b162cda4e2b36b46138581222a873c3c2d68d3b5938acd6e144e160508ac1cb4e8d7449d1e562cd9c3562d5bb5756c95858116051f16247de1dbad30ac2a46bc3a2d70e3d5958adaca270ac1ab8f0e727558b3672e5d5985615c38f5b5984e15a34ef16d64e1bfc56f9584ff17565613cb070de2dac9c2b469d3972ef775a6613e7ad3311dbfc5af9984ff175a6613d7b8d2d330967a55e147245e9f7878e9c523550e174ee5eacb830ecab710c2d0a1638e8f393aecf97764dd12724558b3668c8c1426b56ad38d8a42e18b850ea552abc3a71b9527529ba36dc9957070d070c78bd3ab962aa784adb6e7cb93a74746d8570ffa36c613adcfe8de2d276d5c3fe93b784ee93e20cdc38b6e7ce152f572c554f095ab7ad5e91ff3a658448e783051cff2758c2f0e1e6e7ceb72a5c99ba74e8dc91ff3a65844ba14dcf9d2a5dd1e379278aad9c9d4c9c36ba99386e7f93a9e13cb460d1625b9f3adca97b9239cab270bb1625d0a767ceba3c6c9b8386ad5c7274dd3ab8a788ad5ff2c53c2dcf9d6e54b93ab4ffd31570b73e5f4cb1570932ae4e9b3ce0e383464b3028c09302261008),(1,33070,24,0x102850a952b57ad3aa90d8554911f0faaa43e1321df0e483031f7876dbec2a9613ef0eb336c4c937468f66c248e1b76f3a522f08b7224fb53a6734b11bb79be92384fb53ae8db832e8f1a664cb953952e5db9758552470eefb0ae126c2a9238599336c0f8838d7c386360c7db173d7ae5eb66616c2b068e481861fb79b092384ddbb7337b583308c7a345be1c7d99b26c0f883b60c79a973a56ddbaba3ec2b84ada7d844ac2fb089586c7d84708e1629e8d7831e953a7d997279b092385993376e774c14261146df1f7c39e0c6c19e1d3c72a5b9d3920c0ce857c8e21c7ce5b7d8551c3a3eaa384e5c7d8591c29030c7a70eb72e7caba3cc89ba366ae54b6fb0aa584fb62ec49953d7eafba3eae12b9be92385b95664cb9fbed8bbe3e78e5c7479c1c34e44b93ae4d992c488cebd5ab5eb9ad4a1d85a953ae8d9f2ee8512343a75279848ac249d1a154984b15bb75d85534b0e0fb096123e309a585a913a5581f107b2cc8bf3a5c59fa3d3091d87a6310a2accbb3226c9dbb75d21f107a3b4ec2585b872b9e0c25848bf3a5c59fa3d3091d87a4b10a2ae4eb9226d85134b0e2c269612ac2690f843ecc28961db1612c254be0c28961625599723d3cc2585d9f665d991364cc92ad4a86b5287616a548be3ee8d932ee853a246871eaf5ee55bb39f6132b08a6c49f1a726cc917c38f4e99858ec333ec1d8583b139326c97d54c761354666113b09199f60ec2e4d99ca658ec2c891a143984f16ac268e12331e8d32fcdbe34d893e1c78e9f273a84e998287c2e8d0a22d891e987c4383ceb941b1299844ec2e4c913a39b1e2ed0a969d5ab5dbb46c4913b091b1f48ec2ccd937068c9fb0dc561d8ac48e370ba342848d7875a152e4873c3cd0b1c48312062812244a959e1e39529e58aa9e12772f53ca7306c3fe554f8570a1c6dc1934dcf9d6c79b936e1cb95b5569e2b2a9e127a4edab85b9f6e4db872e55e1d36f0f3834e0c9c2cc093022303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(1,98350,12,0x1025c99566cde9d535914470947a55d930c7ebd4ff26d1c259a942b1b2b9e1b0868d90f883e573a8e1cae9c6c3be570f843956c5031627fe6da3859932ee893f3e7889d5870d2c1c3655a896a3243e2cd4487c25c3e2ca8961c6d512c2763623e20eccb9566449b62c48a2e0c7961c583475db9738a54370e34b26e1a5e50dc3c6549b84b352e44a94744960e3c36f5ce2da94c395b535878b6a3b0b60c48b141d4ffe2d330ffc5b5611c5dd123d7a9d4e35a54c251e952ee891e58386b92275d9f764eedf9d7b89f1370e58317ad13fe2e1b0862ef8b3a24f0a1e2b3aa55e32b5ac2d89172cf4abc2819c917878ebb3eec9ac1cb069c3464dd9b5c5549784d19b366c5a7878e5b5225e1764eda912f0bb26b0e0e3562aa512f0bb26b071a587069d236ad57ce948bc25ebd29163e10ed83362e58f3b3eec992b56a97922f0bb2649d9f3cb0e2c1c35d9a326c5a830a05281222548912a756a76e9b92264bbe3f92c99786ef994e5e13adcab70e5df1f2659d12746de1c3c68c09175a356ad72450f85d1a245c39eb97a9ba377b29df5b0d3ca7591c244eb72adc3ba367cbe4b62bcdcf9726e891a3162458a771c9d23732b712d1a75f1f26e8d9912e891a60ac526e7982b0dcc1a5617a74fdd5b05613636ba182b0893326e60b2b0f57305613636ea182b089b982cac3d5cc1584ddd43056112645ba3460f55bb56ec8d2744ac2e0d18d2d9d1c224cb72645b877c78f9790f0c696944e1b49c5674b5127091566c59aab7adaca270e56b4b61d2d9d7c3a5b30f84392e34c6dc24c5b93668bbd3ee489978604bc3c764c8937b47cb2b0bb367dc1a32605db5944e1bf6beb2b85b973eacd8b13234bad2b0897c69e183d21e18d2dc425e1e3a5560d385854893224d6b96ccc1785c9b3a5971e5468c98162aedcbb72ed6c6d615c2f8d177c58fae1479c913260ac8b49c56b18ada982709a16e4c98ad728998270b93260b2e3c28e89583561c1c90a240c80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(1,98602,30,0x40850a346287c571828713098d0a1c4c272c5cab49650f85c89726c8e97143e12a74cdcc143e131a5c50f84e0c16d8b876c50b46487c55ac5c794487c2a2690f8755121f0917a35d9b3f88f898912a74cf4c243e1315df1f6855e1838509dc6121c4c262c4871309cb17355121f0b52a74cecc243e131b5890f84e14b76f1487130ed8a43e12865b9566445b336dcf932e1ee57e98284c35fad1813095175fad1813095364e6607130876c5df1f30f8e36285970c1ce8d121532e54b8f318a13a24e851a7a64c3d3e54e8d852a559b36ecd7d2d2c9c2f4695665c893127782f15de3470bc256bf1b5a5e12ef4a9d52344997c7dd1b16e8c1a254a956e2e9c6c366cf1adc8e12276e7194f0ddbac70dc2348f18dc9e1ff8d6ec245e8d3a65d1b6e7db950e5c9ba306ae8922b0ba344851c854ae9d32b0dd5ce5613774e99586be974e5612aecf9b164ee3a30f8e1a6c5d30714d8916855ebd7b92ac305e230f4cdb3a45e112f468b7e6cebe38f8d1f2a4e74b14ada748bc22d99b2771d187c70d174c1c92e1498b0e485120c0c122448d18c1f15a60c1c2c26323070b09ab16a9d26983e17225c9d2395c60f8499b3373060f84c657183e134286b62e1db122d1ab283e2b169e5121f0aaa243e1cd4487c245d8b7a74fe23e2624499b33e30a0f84c577c7d9137460d15256985070b098a941c2c26ac5acd4487c2cc99b33b30a0f84c6d5283e1344aeddc541c2c3b62a0f849196e4da911ad4eb73e54b87b55fcc980b0939981c2c21db177c7cc3e34d89165c2873c385064ab54ad3cc6288f0a3c1871d9930ecf93362e24c9966cddb35f2acd270bb164da97225449be0dc56f8c9a37093afc6d59b84bbb266d48b1265f1f78746bc3070a54a95b8ba71b0d9b3c677238489bb9a655c36eea9a2f08b23c6372b87fe33bb091762cd997875b9f6e4c3972af0c1cba450cc2f0e14186a24ab56ae9d8330bc3860d8bcae9ccc2f8e1a6c5d30718d8a16895ebd7b532c306e230eccd73a86e11235d8b7e75f1c36f8d1f2a4e95ab53bcc2985e1c30cc8bf3e6c9ed54ea617c70d174c1ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(1,33084,20,0x40a1428d1bcc289a587a6144b09b3cc2a9a586f3ec2a9613ef0f1b7874e59bcfb0a2784fba3cf0e1d746cd596a7599b2e549d1a75ebaa90e0e10eec5b9127dc9d376edb29160e1522459f614481c37bdcd20709f7878e39126da9d2e5585134b0d57874e30a26961c554d2c2f0e9c2b7b66144b09ebd7ad58fa8961783050e3ef0f3c3a72f3cc289617870f373ed4e952f798512070bc3879d9f7225997364e8debd2fba9f530b93a26a5310b742871f2779f5544b0beaa89e1277aa7d44b0ba1439b932ef4e9f2ae8f3838e8d9a33468debd33ec278667d8570c9ae6609c225e8d3aec59b3e38a93bd7a67d84b0ccfb09e12733ec2585c9d764cd9f1c66abc3ad0a9ca6e8db2266a74cc143e19cf061c746854c3e21c1db066c79b172c6095db376cdd9d3ac60d2b0ba34283586e21cf0f1f36f060d3072c6ac288e1d5d614c2c298abeac283e10eecd9a3e4cc57b166bbb266cd1f7879e1839635758530ded5f614c3ceac2984d8e3fe6ac2984f6ac288e1d72614c24f5c1853092f35614c278d18b142cd7fb5cd1c27cdb22648d3c3cf0c1c2daa98ac50cd4491c2cc99234f0f3c307286ac62d58511c3ae4c29849b60cd8f1a7870c362458b9db366ed2cf0612c24a949b8fb069986a7d83708e1835d0a762cb3a24e8f1a3f4b3c184b0ba3449a16386d8936a5cc353a56bd7af4df1f16b33e3e13ad8f12a19cc90f85d9a24e4c393a6e61f10ea741c9836d89060e7cb52d73512c24a852bb7697d43708d3ed8f3838e4d9a30d8916a1ae6a2585b1624e4c393674bb126c4a9942248818346cd1b166b655a64e1762dd9f3cd4b9d34d0e342c54d93b54ad5aacac55ae7165656138b86175c1870a762dc9d767cf1337729f19349e126e4d9da75b8c944f0f19629e12a1b8c944f0f19629e12a5c9d3a376e715bc661ff8aeac23860d7429d8b767da9d2a5dd93367a8f09e2e32653c3c6b92784e97766c9b42a70d51b575d9f7274de49e2e32693c2d8f17766cd136855a1c2c6581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(1,98364,8,0x419326c9a5e2b76adda61134bc2f4a9e7a70f92273a75489a5e1caa34bc24dd120c7aa2f10e7070d1d5030c5961134bc372edc61134bc2ec99e3e50ace9d622697874b0d2f095785031eb0dc438e5c7479c1c346274efd134bc36bfe4d2f0986649d9a279a2697859932efcf9e0d6546978471db166a7512f0bb3f73fa912f0bb3e79a942aec99d34b0e2830b070c3766c59b1b44dc2f4fdafec44dc2ecf9e66489bd2a74e1b5469418543940c14345c997738b0d2309c9572edcaf5f298d1f0876c18b352e50aba24ec9bb3e78d2c1cb0e0c7274ddce2c34ac3c1b88d586e21c72e5be3550dc269e9f726ca3d2af4e1d503050db5c54591878a9a2f0f15185e1e2aa4bc234f0ce0bc472a2f10e356b34912f0d7b59aa91785b143c59c9d2b9a58ad363c58bbb3e49d937668ddab56ebbeca45e17a74ae6ca45e17e74bdc6c51f1c6c5cb1faf7ebccf163e1d262c7c271b140ed831d2d5fb48b1f087b8d8a3e3858fb32ec4a93247af4db9c5949b84e0d7274f3b3eec99b543940c546850b976a69a5e21ae4eb838a061216e4db834a0518324654c9d3b89c91b0dbe2b246c26df1f0ef8b069dc0d8addfe2d1c6c276effc5a3613adca97274ffe2b1b097764dc917449c9d36f8f877c583193c70d59a3668d8b6cac9c272daea2709a2a7499bb562cae12709c3754289386cdb5424e13a4ebaa12709b3446d5cb2b70ec376d716569617c589157c7cf1c7274ddcb6a68ec36ee716d4a617c58a137c7cf3936778b2a3b0be3c70d5ab8e4ef16550e13869c9b226474a9d3acdbb766a42a2236128f8b3f2ef4a9d7c70f93235f2ae71b0939c6c45ee7f5bc3617e7cef1656361381ee3628f8e167448d863c6ae58b96ffb2bab09b7c7cf1a3b66cd95c26e136468d88e2b76570a384dbd3e4c8bd2a74e0e52646cc9d3ad5aa30a488d848d9b5e486c2ecf9d66449b62c48df154e361bbc5b50d84ebe3e1df163418f1cb562d5dfedb2ac275f1f3c70dd9b36d509784e91a35238aedb5428e13aecf9522ec99b343949952345a830a06281425001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(1,98604,29,0x1024c1936a65b5185e119517887705e23869c98b56add7b96a4897846362859f977a55e9c3f5ebcc5943e1987c4383b60cd8a16997355122f0b62c5075a6165615c3863d387d997625499e25338b4c2f08c543a75ee3470bc2592140d5ffe352f0977c59e143d5b8d2d2f0964819214787862a1cf4fbd2a70d393029c9b1644cd1a36ecdac264e130f4e372e7e74cd2dac9c2712140d6d671386dae7270a60e98b2428187564e2146c995b61449c372d85827098d2d849c271a976a50a91a346cdaeb04e1b584c9c2dcb9f995305938550a1c6b4b58270daaa64e1cad4c9c36d459385d0a24dcb177878d3d3ed0a1c316ad61327098b1a5aa9385a1439cdac1384c12b56b9b58270986a51b963ccc917766958a767cd932b6c289386e5b0b04e131a5b09384e352ed4a15222ee4cb946d7544f0eb6baa612f6ccea785b172d5e65131f0877e5df163e4ebd3b664c7c24c3b52ed0b3d3e54f0e4818a51b556ddab5ff16a585b1624285977850f55b5c693c35af716d8e611c18971a5ae612dc656a78677fc6d6e10ce85127c39f163c5efe56b49e19dadb61d847124819a162ef0f1434f4f937a54e3936e4c392266a5e9d7ae3ac184e17264c1a147ed74c270d5fed74cc2fcf977260cba8984e1726489e2d6938a8d9b58309c262d74c270bb3eac51b262ee5af2a661fed78cc25f4b55330ffa5a6612e59c9b7a7cf393066d84c270b93244ad4ab0ba89385c9923726758270b93262d9e6770be3e78bdb3620e5ad27151b36b18aa60b270aa1468c5b53a4e1767d58a364c5dcb5c5b51386dab10b34b853936f4f9e7260cda4e2ad6cd09384b352e2dc9922547569d46d85127091e34b4ac3c5b88d392265e1815a5b88a96787960e3890a240c304c1936ecb089a5e130f4e1fb9cb089b84c57cec44dc25de9f395f5511370dcd5844dc261f9e2cf4e1fd51c45ca1bb2c2269786a44d2f09a3165844d2f0e489a5e17448d18155ebcc89a3e12d5d3160c1d997767cd93b972dffcb06e13753069785d0a746cd1e6a5de9f30f4e352856a57447c41f57512f0eb3a25e16e1df9e3fae6ea385f9f365ebbeb225e1b0c1788c3e347acb0896561ed844bc268c0a766cfcc8963e199d447c2ecf9b0faba89785b9f666cb932d7ab57b752c997859123573c59586e5932f0b2246857fa64b616648d93d262c7c3fe930f84d872cd4b9e7a7caac1c9032428b0e0c1772bd7b9ae499b85b123c589dcff550dc2d8b1e2e52e54af5de5931f0da99e287c22894cb263e16448d130f6bfe35cb09a6c48b96481960e3c90a0c726de9f7a71c987a54c91a346e5cb7ff2c2b87f63117376ea6132f0ba25654c178473a142dd1b3478c5eaf59e1f14e7428d593263e1fec987c26c7120e9031e6859a9728f4f937a70adce61611c262beb6428e12ef4fd88e21c72beb0a88e1ae88f883a40c59e9c3faa388b94b9cc2c2384c57d2c851c25b5b21470977a7ebe96428e12dad90a384bbd3e38e57d61751c3ac2fa3872853470b624f871ee75851c26cfb4385b58511f087481ab7fac28e17e7cf6b9428e12c9033324ccd97284ee730b08e1e61609c36ee550b05e17428f1a164f96315c7478d1b6a5de9f30f4e3528548dca36ee4ecab4cac2e890aafc6b62984bbe2c392063c69e9f26e4da91651c987a71e957244cad1824684991224cb35f59d41b0eaa223e1d5f507c325d8b364c39fd67c526cffabaa617e7cd8b0e5da95237abf1aa80e1e35c444b9a7a7de95335ecd7b325d8b364c8bd327d3076c5da152cf0f0e0cf0c143926cd9b58301c2f0e183752cc4a97b8b5d3309ab5130bc36a26158453b34ec9bf2e7ed716d45e134b850e7878b0636f0c1cb5d50cc2f0e148952b3c3c72dd3b5f30bc2d8f127a70fd7b5d307c3a5a60f84e261c1ef3b3554e6178570a4c1c73f3cf4e1f3659a97624c335285488ba912a55e2d9c1c3c5a6038530e0e5cb067860e5aa180e17870a636980e17a70ad4d6d50cc252dd7a96f5b692f08b2cf0f1734f4fbc2871c9b624dc986254899193224499668d7d6d754c25eba60ed8b96b56d65138558b14ecd3f2e7c9d7bd9636a7871b671b0f18da3e10e48d136a5da167a7ca9bb4e4ddbe31b53c3c6b8db84b93522dc9b34f4fbd2a6509178787067860a1ca352ad4896cf89b870c58bbc3072d754330bc38509c4b4cc552e5ac62b6a60cc2b851a30b8f161d66f5ee34b4cc268b5ab6ba89c36d58859a5c2873c3c6de9f7860e06b4cc562cd3aea309c36d5885ba14e8f12c6d74cc2ecf93366bcb58330986a5c73c3850ada662b5c5b51984d44b6b30ac3c5b59984d2e3c51706143adf16e234f4fbd2af0a1c7261c9b522cca122304c48932f5c614c4c28683875614370913461e993f2ebedaa86e12efcf9ba5434bc22d70a3d5ee4ec286e130f4c9f4c1db176c78b59b37bc60d0709e614341c33b0683853072ce8f1a36d4bbd3e61e996a44a8eb35ebea89a3e1b37b8d4d1f09a364d30e0ed8f16d54346c3ad8a1b8473c3cd8b177a7c8bc30f4cbd2a70a06b36655ea9e30a0384a3d2a7fc6d8070bf3e78756c140e1154b058385830a070dea2f4abb26b831f5c7870a166ecdea2f4abb267e8d4db00e17a7cae55300e1263a960b0708b7449d0a7478d9a7870c548952f59af94eb0d878c961f08764489f1ae68e1664cb9b34f4fbc3c5960e0cf0c1caf5eba83e2d64507c21839f27aa988bd8b3abaa2386beaa223e10eec5be3c7f5c9d530bb3ec8913366bcd5853098d5d50cc319b873fabaa2386d6b9288e134fcd9fd72754c2dcf931cd89363cd83172cf0e148952dd7bdfdc60f84f261c1cdbd3ec49b52e5833d38d4a152352beb4a80e1d54c444bd7c69501c24f5a5407097aec49db624dc9b2e44b3d3e51e95a94a98abe34a80e127ad2a0384bd7624f5a71172259e9f28f4a8b7a70c8c89128dbb33185313ec289e19d4c4dc3977c78d64c289e16c49b172c38c3d387e64e7878e57bcecd3f3c7f5add530bf3e5eb9d43b0a60ed8f362e5acadb3b0d95d476134f0f3d3ef0c1c1d32b2b156a14361cabc4c8916767dd1e34f0c1cad4c55ceea986b9d42b0bb347d3076c5cb595b6561e32b2bc2e891a7861e9f38b8f0e146c9ccb75eba60e5b1ad43b0ff8d6a613d8d6d9d871aea3b09a6c78b136a5ef5eb8e8c1a6a5cb2e3c28dbd3e39e9c2a5032916848a932b46091a80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(1,16777278,22,0x40a74ebd593224f2b22561e6f591c239e9c1aac78a76685d7e56447c21df8f12fcf393274fddb972568a9856114f870c7c68f1f9322449bfe73a198570e3cac7bd3e3460a175f9d1b5b0f3a64b6135cb78b9d1b1f0ab1e2e573a643e1563c5be1ce851a3c1ee5ab184e15a3463f3c7c49dd1c595c32b46d52b08a7c39f1a3da38b2b85f1e3f25e8de74c425e9f3a718992a6c8dab557155343095b75666499856118f873e3874fb132c4a91147ad5e58ac4ec59f8f5ccb158558b1f32d8838ebd7b4c962b09c762cfdcd32716c27170c1c1854a952245ff32b4cc2b469d7c7062b1e2458e9fd65595847c89fd6469587278c2b0bc387468c562558f1772648eb2acac2ac5891a75f1c5c3170f1c2aaefa64ae12afcebe387cf1bc93c55726964f0ccc9d4ccc231f0e7c70f64d2c9e17c78f9d6265895232722715fe72589c33df0e3c772ad6270dd7c70f2d3a3c6897665d8b767cd9a274e8d591224cfbd94cb218570634b0e2e3c3968f1b3ef6932c8615c18e2e3c3af79d528613cf4e0d563dd9a163053912fcf9d3372ee98aa861327af5cd3240cc33e449542c52d12f4c8dd329d0c23c70c353ffd26430b60cf8d0eff49d0c23cf1d6e1f4715430cfd27550c23df0e6c19f1a3d3ffd274308f7a35e993adc39c6e7ca9bb76eddfbaf8e1e91235c9a330eba64d6139e6b91985e1c3c3150e14e449d1668cd9b776de4fb48e17c78d0d1626d5cc9f71ac270d4a9f3279a616561522468c1629f0e7c71f1a3c66d4efb5c9ac23a7ceca7686c2185fdae4d611c28d3f3c76d5cca771ac270d3f3cfce8f6e1cfddbb22ec8d3370ac3a6793984d75a665617468f0a5838e0c1ae4499e75cd1c2e4c9db93bed337308e7e3e7cece7706c2186fda66e611cdc3bf1e30e3f3cfce9f3776dddbf3df0e3d9cee2d87fd339f09ed27c4187b70e34d9c6265b9f6a74a91b56addbcb14d0c2c48996c1858a3d56f5ad3240ac33e449583462b12ecc8bd329d0c23c70a393ffca6430b60cf8e0eff29d0c23cf1d6644db70f7efe4d62ca7696c394f8830a3a3eecf99e653998460f7c39b063af8e1eab3ffca74308f762dd993acc89b6e1cd373edca932f4eadab532fae1ef8f8ef13c43051ec93c46af5abd26b4ca27089762df8f1c29d993f32479d649e1143abe53263e10ed830c7e7cf49c9d4c9c225d8b7665d9f346ce93a746edeb572eccc9a561ae898ac225b871aec5ae1e3050e7668fdebd22479ae536118a858a722471a7e7ce99377aedeca6693c33dd8b37ae53cd847b70e38e9a6e7c9b60cd8f176871a156044a55a772548beb878c7c7c774ae2147b45711cbd72f49b55309c225e8d7e3c70c7a64fca91e75a2b8460eafa4ca8f843b60c29f9f3da378a4e8daa4e112f468b7a65e9f3874d95ab46ddeb572dccc985e1b6898cc225b877a345ae1e3050e7a70fdebd23ad339b08a722471c7e7cd993b7addece6715c33de8d3ba673cd847b70e38d9c6e7cab60cd8f17646991360458142442850a54ebd7447c53a728182930e0d7578d7e74787762df1e7664fdfb975f691370ce9da446c2bc3865e2c7a814b070d502463b327eecbbb3abf94cc3e10e31b061a3df0e762dd0a7224cbe3e79a1c6a74a9bbb7674e50305360df238871c3f7e7553348e11d3940c543851fd73511c37eeeb9d28e11a3dd8b7224e3b3e6db0633aa38b56b15b96fc79f542c53912e4d993ad8f352a5cd5fbfe6aa2785e1c3c76cdd976b26934709a1ea052916344dac9f693c26ad4c6544cdc2354095031f0e14f8e3e3478cdac9a4d1c26b5513470bc38f8d1eb5934a2784d79aa89e13cf4e3d1ae44993a7ebdfe75447c2e4c9dbb7eedd955d26958452f16a448d7831f0e38ecd1e33275754470f3ad88e139ff3aa384f2f1cb460de75751c2bc68be75ad1c2ac5897264e8f0f76d49b1c44dc23540c502453e3c72d49e75511c2f4e0d7e3c55a50284bf3c75d8b7669d993e6eedd8fbbe99b8777d3370a81826e4e502960e186db1e0d66e5b7c68f281826f3b34fcf1b5e2d78e1fb8f8a74e50286261cd8f065e3c38d3ed0e3132d4e95bed8f5ad5ac5ae4d29867360ca061c543851a6c78eb73eccdb52a5c9912942ad7a95d11f14e9ca050c4c3835b5e2df9b1e1de8d7c78e547a70c9f3b7eddfb72efd5496461aa930bc231e8d1ef870b7429c897a70d1e3276cdbb6fb4aa385f1e34a050b137347dc5709cb92995522f08b502540a7c3863e38f8d1e336ee49a9a44bc22d40a7a3540918f4e3e3c69e993a7ebdfe73447c2e4c9dbfd66aa585d1a3dce6da38736d2470f39d48e135ff39a384f2f1cac52f1a2f3adb470ab1625c993a3c3dccdc551c2733552470ba347ae66e2a96139d66aa584f3b34ec5b91266e49e73491c2ecd0b7e3de8d197140c12f4e3f3ce4c9d3e6cadbb77ea5bd73a51c22dc8938d4a9d326add49d6d50b15f238871c35527593388e11d3940a583863d3a70cb72a7db066c7b347154cdcc57560d18e449c7274cdccdcc53940a583861c6a74ae68e2a99b892384e3b3465f9d6e54fb60cd8f1b2f56a5fb56df7112f0ce9dc446c2bc3865e347a818a870b502453d327eddbbf3abf54cc3e10e29b067c39e0c7a3478b7224cbe3e78e1db76e3eefaa5e1ddf54bc2a0509b53940c543851d6c78359b575f1c3ca0509bcf4e3f3c7578d5e387ee3e29d3940c14987363c1978f0e2cfb1325591a666d997264674e5030547af7ebde6870ab322c8d1b27265cdb7332a27875c26530917a549bd387540c546854daf332aa5873c264b0912aec9bb34a052c3831f9d3666d5cae670ec271f9d37f5531d84d2818a05095e3578b3e3e61f15fbf268ccda43e198e207c36d530f8462a1469a1c2b7a63881f0d95cc3e114d0aac187191a26e4899b6b987c22578d3abc59b5e7c7871cd83363cd8b942480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(1,16777518,28,0x102244a95abaa362acc09113ef0e9e9f3e7d99df706c349f1a3cc0911f67706c2fcf1bf46c465b931635e9d3f38d88797ad5afd7c6e546c24c7aa60e361f551c6c236e54c1b0af1a3df1a3e4ab302445e1d3d7a7df9ef2a80d85540d1b0d4aa036156284bb326b6cd51b092a549a58d879cea1b0897428d3132c09116e4c59b1af0e9e6e7d38f2e1cadab57a7cf716287c2dcb877a746dd5ac5617e5c7d37dc58ac3cac61585e8d3a466d2e1a5611afce975625d99764d58f167cd8aa74ebe4e2cae1e74c96c2c4c9d2b3fec961f087fb2716c2fce8f762dd993e44dd39d3b5893871f7ee9da1b0a70e3f29da1b0b70edca9f14467df9f3e751d73c91c245d99142db951a743e53b8361ff29c6c2753871ff6538d85b877e3cf9b2f934b2786fdfcad58cc2b469d1eecf9b9f94f887b70edcab73e5c99abd4ead9715309c3ee8e2b84689d31715c265e9d2a6d811644cfb62ec8d12ab7efe972a861d2e6d5c2c4cb12644d8f2af0ebe3ed8bbe34d891e2d5ab54bf3b8a8d85b876e4cfde9f7ea9d71b0e12d510886028400e3ceda89c2243bb32c899b1669e9f3ac08952e4a7cfb56aafda54ae12ac08b226d8b9237f5588d0b3e983965c2960d5c3d71e1c18653ab59e1e3a4e9d1a53e34ebe20c3eedf9ef871e8cbc7270c3c6d69ef46a71e19e1e3a1dd8b767cd19375af5f9dc5c6c2b86270e3c74e9e4306c37b29e41b09a1a3271b10f9b3b868d846ddc67906c26560d193b898d85f9b5e3570c1e39b873e1a24cda7346c338d887ec99a361bbb6268d84c9b6e7d38f0e366ed6266e1bbb6361b84c9b1ab87be3e3833c187ab5e98f46b70e7ef6b9349e19f64eb8d875cac370eb9584e1121c6e53ae3614e1c7bb16ecc9b35ace98d85f9b6e1de8d7e3cf8e783033c3c7499768558116049a162842850a95ab57715486c2e2a90f86daf16fcd8f0ef4ebe347efdbb2fb8aa585c552270af1a3c48b7c68fdbbf5edc568bb0080004468e3e6da89c225d0a161de8d1e69e9f3ac4cb3364eba60ef8f8e483031eb76edcd9eb070cf739d2c23db87f52c4345993f7eb673b89616e1d20c0c7eddfb753890986352ca45e1ceda92c2243ac1a336cea4b086742858f7c38cbe3e78d66962ad9b98920c0ce8f1a36d4eb3265cace9d3af5bb6fb8b1585e9d32ccb93eab70ac2fce9b59244ac3a2c91584abee2c561b5644ac2f4cbd2a749e73a4561664cbab12bc3ab362cfdfbfae76a385a953a5fe7dc5b0fd6ac8e17a54efd9b88e16e55f9d2e7dd1b644cd0a583478cb26704c2b060e9d7eae93b8ae12a7e757d2770fc2f4695af3b87958677112b0bd322d99b64689bd1af4a9f1475b174c1c7a418987069d3ba48a130dbe9c284c36ebcc50e2610ef46b12a64e8b27d158958b36287d5bf7f4cd54b0b3266d60d1e55e1d18f8fb62ef8d3e1cd831e2c488ce9d1a757a5d2450f8493f36f8d2f16bc69fbb6ecade2b09ba5435b112b0d2c9a561d6cacac224c9126e893a366978b1afcf97141c7bc3a7a6ddad5aed93b8ce1b27709c224caf16fcd925e1cbbe3c7c7d6a1468dfbdad93af875b26670db64c4e112bc587343d99b7a7cc93255b0b12470b326488977878ed6ad63871b86c9dc5f0af0e3ec70e370af1e7c917af76958962dac652c2cc8b3364c93e3464bbe3e7ab517a675b31117a7cbbc3c7468e6855206685920c2880804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(1,16843050,30,0x1021428d6edc6eb7287c21df1c6c509b62e7e35f9dd2450f87adca1f0937c7061fe92287c37edf54943e15624caf1a749af3e3c3b62ed8a0b2d6edc6eaf487c21df1c167e35fadd2450f87abd21f08b7c70a1fe92287c37edf58a43e16644cb72a745b73e5c393bed8bbe3e5970f5c30746e8ac53a3743e26c5c3a4283158f165ba4b146e87c41d997271fa1f1076c5df1f2cb87ae1838dba344855c9952dcaa513c9158490a373afcfa53db8726e890b2ee8d8aad2a778b1b0af0e2dd0a746c97f3bc3614e1cbad123cd3d32f4f951a7614a9d2abd7bf5f15532f0c5683b0280004468e3236aa993879d2d2709112f4c955e34e87273ae90d8769d71b0e98ce3612acc8934e1cb8b746df1f1e68952ad4a7cfbf3eca4d2f0c53b680280440068e3e75b11c2444bd32dca8d3a1c5ce794361ba73c6c365338d846ab122d3871e4dd1b7c7cb9aea248ac2e8d1214721529f74e99586eae72b09b1f3ee4caa89a5958794d12b08922f4cbd2a34ebe38ecd9fba74cac2acd8f164e7d3cae9d3c24dd1b1ef8fbe38693076c5c536245a14aafb4e917876ce74b09b2f5ee549a9a459387948b2709112f4cbd1a54ebe38ecd9fda748bc2ccd97262ebcbdaa9cbc22dd1b2ef8fbe38693075c3c92e1498b0e485120c0c122448d76ec6f37307c21df1a6c48ab62e7e35f9de2860f87cdcc1f0957c6851ff14307c37eef94983e15a24caf166caaf3e3c3b62ed890d2d76ec6f2f507c21df1a1a7e35fade2860f87cbd41f08d7c6891ff14307c37eef98a83e16a44cb7266c6b73e5c395bed8bbe3e5970f5c28746f0cc53a3783e26c5c3a2242968f1a5bc53146f07c41da972b1fc1f1076c5df1f2cb87ae1438ebc385065a954aecca923ca1984a0c3b3afcfa93db872af0a0d2ef0e8cad32778d1b0af0e35e0c7874a7f3bc3614e1cbab123ce3b32ecf93166e24c9d32bd7bf5f1553370d1622f0880005062e3235aa993879cab2709112ecc935e2cd872b3aea0d8769d71b0e58ce36126d48954e1cb8d7875f1f1e70a54ad527cfbf3eaa4d2f0d12f620880500062e3e73a91c2444bb32dc98b361c6ce798361ba73c6c355338d845ad12353871e55e1d7c7cb9cf2450cc2f0e14186a25a953e7d4a689a6178795513308922ecc951afcebe38ec99faf5f2ba7570ff95d3e13aac4bb32549bf3e3c59baf3f2ba73308f26f8fbe38693076c5c636285a25aa55e65796a2669387950d2709112ecc951afcebe38ec59f9f3f6aa7370ffb553e13acc8bb32345bf3e5c99b9f5f6aa75309716f8fbe38693075c3ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(1,16777532,23,0x40a1428d1b6ca58ada91624fdeeb6cd2c27af5e9edc3fa9621aec5bf1e38e3f3c7cddfd99481c2799512070faca40e139b3290384f370e7edcf8d3b2a2587d9d94b09c1d3b290d8433f3c3db875234fa91626f5ebf532903873aea4b0897429d8b1e38e3a3cecf9b3465a9d2b46eb2a62baa46893f7bcdb55309ebd7a5cf6e1d48d13da9885bf1e38d3f3c7cedfd99501c2799512070f6ca80e135b32a0384f370e7eecf8d3b2a2587b9d95309a1d3b2a0d8433f3c3db873ea46a91626f5ebf632a03875b6c530897831e8d1e38d3c3cf4f9d3866cdfdb1641c3b62ca586fed8b2a61db164fc2f871c523479a522c49e32d4eb73e5599b26d8b14254a852bf76edfbb3b3ae92b08ad73a66c23868f762ce193766755334ce11d3b59da6708fd66699c238519d73511c3f6b9a384e3b326db873ed831a6c7a95bb7ad2d1786aa5a2f0d2eb4a619cf061c543856b4e21a3c599e75cd1c2e4c9b9df6b3358473f1edc3bf367db0634d8f1d6a54a16b766deb9a25e17e3c5b52a74fd4cf0512c252a5f9d64ce338474ece7719c23f399c6708e18dc39fb76f5ce92f0d54b45e19d9db4998460ad73a66c239e8d1e2cd3d3e75b0638d8f362859895339a58af67536961ceac42c74b7e3dd8b3ee853a3c6aef3ae68e13b72ee99b86e1d339dcc2dc38f1a71a9d2b52ee6e226e17e3c69c7e75b953ed83363cd8a16bb76fd2ba46e16c58f674ae961b2970dc34b8da5867360ce851a58386363c5b5cf0a70941e733a710b1b373a52370bb3435f8f762cfb93ac4a99364a859a5aa98ab6ad62d5a506c3ad8d298473c182833c3c70d5ab7ae4d17875ca76b0b70e3c59a6c79b9f2c7599b6264a312acc913422488183468d3bf6eddfbba54cab8558a7c38e291a3c59a3d3eddc96e851ef74655c270d0d9f35f655330bee32ae138caa91985f1a7c70f0c1ca468bad3b2a8d8433f3c3db873f6edde996d4f198464faa62c7c38170c0c1edaa75f0af0eb832e183c73a1479e9c34a468b7a7cedb6469b9f2cc0a129f3e7dfa532a80f86a550370ae181a638d1f0f954c3e119b5951b8570c0c51f1c7428d66daa961746981424dcb1e1c1c6ddd2b549c2d0a1c9d2a75739e3614e1c33a2468f5cb9656f3787fb2bab09a6049a16287acadc570b4287072d1836ee95aa4e16850e56562bd5aa81585a142ce893a3c6ae595e238b8f0e5a3068a1f3e7dfa5d66aa58581424ecd372c78707523558f173e7def6cc4b061c7669b967e7870d6e1df8f762cfb93a6cc95ad5a8d5a93ed4d01b08fb13409c35268178570a7c685ae1e39e0c7a34e3936fcf9d333e71b10f9f3ea9d01b0ae14a4c8d16b878e6e1db9f2a18f51bf76edfb7958ca78568c7c38d29163c69c3d3e7cb7d94cac2fb4ca784d32a265617c71f1a3c2870db5db2a27866bc1870f779329e134a468bad3b298d8433f3c3db873f6b5c9a4f09af35513c2f0e1eb5ae4d2784d3f3c7ceddbd765595bc561153ec98d1f0e05c28307b2b9d7c2bc3ae0cb850f1cf061c3cecd0d762dd9f7274d99bd76ecf8d64eca7871b2b9f09b5c2968c1db6338d8430f6e1d48b1a64f3438dcfb53a54a51b59329a186dcfb674d0c23d48d1675b143d56eb43851c9d36dc3e4d329e1c994d0c2d8a1ebf94ed27847cfca74d0c23df0e6c19f1c6c50f1d6e1dd9b34dcf996e54b51ab52f5b9f3e638b1f0f564c3e115b595178570a0c1c74edad786c21bfb6cab08e56287bc18a468b3cf4f9c3a66f5bb73e3553b2ae1c6daa7c27570c562876d8ce3610c3db8752345993cdcf95646999b6051916244c4d6ad4aa2e3629f3efeaba23617a64ee752e3617428d8d169c7877c7df0e396eccf0923619e1246c33c268d86784c1b08c1a2c4bf1edc3be1cf8e1fbb9ceb8d867e99d436174285a71e1df0e38fcf9b6265a9d2a6aa5db33c248d8678491b0cf0963619e1286c22868b12fc7b70ef873e347ede53ae3619f3f5cac1b0bc18345a71e1df0e34fcf9d626599b38c4a930c7addbb77eebe387b5c9a2f0e55345e1bdae993584e2a1c287cfd72a4bc237fd72770ffae54e11a3db067c39f1c3ce449d1668cd9b776dc2fb48e17c78d0d1626d5cc9f71ac270d4f9d3d934b2b0a9123450b6c19f0e7c71f1a3c66d4ed72a9ac23a7ceca7686c2185fdae4d611c28d3f3c76d5cca771ac270d3f3cfce8f6e1cfddbb774cdc370e76386e1bda6793984d2c1c307cfd33a4dc22ffd336f0ffa674e1163db067c39f1a3c706b912679d73470b93276e4ed33b1cc23a7cece7706c2186fda66e611c31b877e3ce3f3cfce9f3776dddbf3df0e3d9cee2d87fd339f09ed27c4187b70e34d9c6265b9f6a74adbbb6efcf7c38f653b4b61ff5ca7c27b29f1061edc38b3a698996e7d99b625499660518122280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(1,16843052,22,0x40891234e307c57e7786143e114f8d1ff07c4746bc387a7363c5e75ebef0e9c30ac4f9850f86d30a1f09dacc287c26cd5592c9850f86b30a1f09bf8c287c26989332844916855e1d38bc6af167c55df14307c3e6e60f84a9ff0cc477c50c1f0dfbbe5260f84c9b5e2d6892ab4eaf3e35e1c3d7aedfbb7a7655d25616c4851a6e4cc9b5e2d6891ad0abc3a71b9f6c78b8f0f7efdfbde6b92985b12346eff9ae6a61664cd916a54e978ef8f8a67cc1f0df33e3e11a6fc98c1f0f97cc3e11a743ddbafb2a1b86950e370d2a1a56114ecd1bbe950dc22d48932369bf376b5c9a5309a7e6c89d6c49b936e55b872e7ef5fb7935889b6245eff96d46615a34ee554ed61caa99ac21f2aa76b0b70e4db122e6eef96d46613abc68b3576ebecaa661c5654cc38aa9198493b346f7c55330936244c9596fcddab6a68cc269f9b1276eb72afce975e1d78d5e2cfae143eedd9b567a916dc39742444daaeec9bf2e6d70a5e1c7fcfe29b3db87522c49797f5b535844ae14bc58f766cd193ed0aac1af0e9c8f7fc1f11d0ed8bbe3eb87bc387870c2912e5ea97a7ce9fbbe60f85d9b16283c9b55301c36ce60d85787624c88bb4cc425f9b1e69e996e5cad47a5469f3b3afcfbf3e7dfbd475ce9470916e4cd3d326c5ad12dca8d3a1cbcf9efb868d854897a7468baafb8a8f84acfaaf9858f87944c1f0bb266de99422488b7a55e8d3a1e7cf9dc346c2a44bd3a345b70e5cf8abd7efc9b4f301c2e48bd2a66da9d330e96d46612aec9ab14ecc8bb6b3ccc2ac5895a34e9bca7686c394ee0d87fca71b09d3794f889b6249c397355677151b095b67306c2b469daba38a9984ac97a66aa122f4a893abc5af1a1eada9dc686c269b127e6db9322dcabf3a9c3973e3ce54baa998aeb13244fcff2eb4cc23e7f9b983e10efc79f3b4f155333093bb4db54d330d2a9a66116f8d3f1e6cfb132844b126467cff29307c22d6890eb47bd3e74695ab7e9e372a9e12774ea8d869e972a661d2e6d5c2bc5a11235899361d893223cabc3af8f9c6c49b173d72a5f9f53e61786d549185e1b6a48cc225d9924ec99b7da30bc2ecd9a16f469f9f2eaa672f08b5a246b73e5ca9d9f3ed5aaff6952584abb26d8b9237f5588d0b3eb069c5c293075c3d71e1c32fdebf5e9d7bcd0e15221ef5f9994e78d867569940e1d72acac2445077665a155a246bc1874e3b164cd9a1f3a75eb53e47ca1f0bc3a1e9c8fa256176648b42af0ebb262cd9cca47dac33f290a1f087762cdc8fb49e1766c99a143264cab5f29dc1b09322d0abd3a34e4f218361ab5f29e41b09322d0abc3a7064cbd948d1986ebb32fce9bc8cc44cd559323ec998655721856114ecd1b624cca11245a157874e0c5e3578b0e3cfdfb932be4fa89e1b5928695872ad42b089766453b166df6944f0bb36689bd2a34ed7b56a7fd9585611a29d8b37f6588d136854e5acaa91ac26970a187ed6554ed6134b852e183d3071cd89363cd8b940c0674e9d7ae499306d591330f76ac6612645e9532acdaf0e2d630a270ab1625f975a34e9fbb56ae93b88e16e4c8b70e5cfc98326feba5a561d74b51c3deba5b8499a2eacdbd3e6488bb6b289c2ac5893ba38b2b8749dc3f0b70e5f4716570b72e7e4bd33a5b884bd3e74aac1a7050f193a74cb9064dbb6b26509875c8a13097644899a7a55c9b336ede4b26261ff29c4c25d912266abeb4ce2612ef4a995e1d59b16456897e7ce8db7a5650984ddb836dc64a130e879426198a1c4c21de8d3ba4e50985b872ec4a932265589566c5be34f8f9c143e74f9f3eff93163e199e287c2e8d1b5a24edd83e6b30f848ad1275b952e1c68b9f3ca1f1372e1c6c799f287c3e4c50f84e879f56da26965615224cb72645b951afceb70e5e3f53143e10efcb9b16f8d1f155ebe8a9e66182b44dd626488dd2d3ccc2b469d2656ed5d26547c2546db3183e15a34e87bb760ddd2764fc3a533b3845ffa673e13665b9322b44951b6ce7998568d3b76d99d330ad1a75b956e4c3b6245ead3df4553c24df9bbb4f455233092624ccd9f74655c2656895e1c6be34fcd912afcebf2e7c7dd9f76fe8ae2935f49951f087624c5b91244ddbff49cfc26db936c49b872ef8d191e5560d7c7de1d3830f47bf3efcfb26384c2b060d3a2cdd1b76da44e2f0aa14685dcce6711c271f9d377267dc4709c991384c32759912f08b722560d18f4e1db99cce2384e393a6cc916e4db953f3e7d931a261b7959309849ff64c26136d893e347560c1a2df1c7c7cf17af94cb2786be994cb612b92d88d1b27256271539964c9c24eb9962709b322578d5e2cfd7bf57499657095664591a364e4dbb6c8d13ae6589c26e67d6270db32c4e13b5ccb1384d9912bc6af167c95caf5ede954c26117fe930984dae14f8d132a75f1c5c31f1f3d72799c1309cb9264c1b6799dc2d4a91322ef5b54f3615c28d095834eac3832e693cce6138fceb72a7ee7f3cc2613af8e2e18f8f9e2e3e61f151991c57f59911f09dce6447c26cc916e4db956e7cbc9989c57ed9891f09dae6247c26eedb6e4dc9b3adca97322578d5e2d79f1e1c74e9d3275da69958b24d12b0b299a561ae14cac22578732449bf36bc5be347ebf93143e15e2d6890efcf9d6c4850d1ed8b9e8f5ee49b66749c346d993270937244c895e2df9b5e34ebe3c7c7dca3460dfb6799dc2b468f726c4996e7c9deca65d1c3ae58899ad6644ec2dc9bf1e7db122275b1e2f30f8aec999d247c22578b5e34eaf3e3ee516e4f59b1116e7ceb63c5c38e6855a1c4830a4e9f72655af3e7649a25616c4853e342de997e6c9917a5469d7c70fb62e7ae57ab5749dc470e93b88e17a65f9b2645e8d3a7f4731693b87e17a35e9f3a54e57afa653ab8664193a653bd874ca74f0bb36685b132456891a774ca74f0e53b8ae1ff4ca7c274dbe3470a93b8fcebe387db123d7277315e9da653b985b121469f9f3ba4f88a9c6c78b8f4c1d20c4c392140c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(1,134217790,24,0x1029d1a556448937bce8c2b09ebd32c617857065c3cfae3c385dee9e30ac2b871e7a7c68c14e449d7070b3834669569122b4e6123619cc2c6c338d8878b9461648d85530b1b0ad3a3538f161d70e0c304ba1479c1c7064d5db9734c55330e98b2ae19ea45ad1e2468c6c19c1a3c66f5cbda6532d874ca76b0ae141870c353ffd26630be343bfd27630ffa653e1343db063d227e36ce6611ef468c7224c9d6e7db87b376fe93b8ae15a307ceff49d5c23df0e6c19e0c3c344dabd227e96ce4e11ef46891cf060a7878eb73edc3b834e0c9c2c54bd5ad962aa784b15ab52b3c3c7327584f0dad324cac3239d324f0891cf060a7878e370edcfe4ee2b93e449542c50e5a3d68919fe4ea784f0d6e1db9f7070d16a92245eeb2c53c279b9f14e0d0c7224b383864ed6c674c6c2dc386ad5a77931b0b70e19b9f3ce0e383465b962a5c9b028c093022425c99536850a37bce944b09ebd32899d85b066c5cfb63c589dee9e512c2d8b1e7a7ca9424e489d7070738346654ea14274ea223619d44c6c338d88b93a4a2688d8544cd1b0b53a55397261db160c508ba2479c1c7064d5db972ca54370d94b26e1aec49b52e44a945c19c1a3c66f5cbd65531d86caa76b0b62418b14355ffb26630be345bfb27630ff6553e1345d7063d42bd94cea612ef4a947244c9d5e7d787b376fd93b86e16a50bd6fec9cdc25df165c19e143c548dabd42beb64e8e12ef4a912cf0a127878eaf3ebc3b834e0c9c1c347cd9d5526978470d9b3273c3c72a7582f0dab2a48bc3439b2a2f0912cf0a127878e2f0ebcfd4ee2b953aa1786a75a2f0d1644c9166a5da9129fd4e9784f155e1d79f7070d0e994285eeaaa4bc27979f24e0d1472447383864ecea672c6c2bc3869d3a778b1b0af0e1979f3ce0e38346578e1a3c5a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(1,134218030,23,0x102850a152a66962ad9b89238520c0ce0cba3c69a9d3856a5c6a74ae68e2bd9cc9238474ece7491c23f39924708e6e1cfb912e0d393a66fced339cfc2b068cd339e6c2387b70edcfb53a54e363cd831630cc992233a34e9d32ed0d9e48ac2e8d126a44a8dbb42ed0ff6d6cc248c9178606b42a7054cff5794c2d4a8d7870ebf3e3c39ead72f5eb9ad4a1d85d0a7e3da953a7cd182542952a177cd6a5309d6a548937429f1f3462ecddac50dc235f8f3ffedaa985f9f3b43ad984b0ba3461a916a74a923d36ed6bb36cae7270af1624c925e1df1e3e3e83c315b3b12470b326488bc3c76b5fb275d2c362f8ac9dc5f0d17064c33224cd2f0e3ec7ce370af1e7c950bb42c5d2470b32648c917861f1f3d41e18d6cc445e9f7878e8d6854e0e9d72850d66611c2e4c982275a156c487363cd0e1648312062812244a9527cf9fecef8d86cfb9ce36122f0c1e6e4c5fa362327de9d1b38d887de9f3ece2caa361334a934b1b0d4d16361e33b86c22849a626581222dc98b78606bc3a79b9f4e3c3d6b5c675358591334b852c1ab87b030c08925c787153952f373e56adae3271ac269818236a8e79348e123935889d1cf2691c24729da1b0b70edcf9315c64d1985e8d7a7cc9a7860edee34c9ac2e0c1a6e7ca9cb59553b584d2e14b87a60e39b1e6c48b0c0d46970d32a61e195d4c3738654330be1c30f9ee35694c3c6aba985f9f3c77867156e1ac5c34c8d87871a670ae1838506bb1366571b0867c386bc18f8f9e13c6ad2f85e9f7878e9c3466ce2ca89e133635c944f09ad71513c264ed9e31653c266d6b9349e134f0f1d384ecdca5738c59330f18d2ce11bc62c99867c6e31647c21d7061def18b384fa916b478d1230d1eb9731653330e2ce29ea45b70eb47891a31b9f3c4ccb53ad0e15b5728f1ae4d613276e6b9349e13a4cd363cd0e342a5981860498112880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(1,134218042,24,0x102850a54ab56af5e7289983e1197578d7e747877c38fa2141aed6bafb0a278585131b0af0e3c6a214f87063ec4cb53a55e1c3dab0a2386eddd6950dc3ad33a9847d2a6216dc3b91234f99d54c476ed6d5a511c2885063ee0cbc3af0f1c6a54b93356af52bd330b2785b973e4ef5c99f616c349b932eb878c3ee4e99441870a9d3a75e9376b7d6330b52e55c9d33599884aa167ef30a226617d858cc2d4b95a5f58cc35d339984b995a2550b5e1cfad3a3478c1554cd058550a1d3a75e9df68cc36ced1984ea60ed8b9fbd3bed19853076c5cfad3a3478c442930e0c6a930a268e1bb7696144f0b91235f0e3ee4e992777cd540b09d7c7dd0a7c38d5da51eecaad84cac22978b1a3e66131f0877c3899fbaf8f9aa53abdd9d3183858460d0e3dd0a7c39f1f34c49996a74ab62ed831ebb3a722141aefd64c8e13e9830e1b6a74d7226ca66370b912347220c29c1a32f063c3ad0abc3c70b14233a74a9cc198ba798330d0a9d3cc1987a615330b62e7cab93a45b142c67a798330af3eb4e8d787060b1e7af569af0ed87621b7ab4dae7389c22578b5e1cb9f7876f2f3e347bc1850e54614c5d3cc2986ef4fb0a61eb6614c25d78f1a7fce985309d33d3cc2986ef4fb0a61eb6614c25d78f1a7fce985309de98554c3d6cc2984bf5830a6123e74c2984e992a52b549b43acec4b0b326447d0cecc4cc9911af8fbc3a54bbc18f0a1c3d1ebd77d8595c333ec1d8667d83308c2933eb2b85a1439258271097a65e9c3a5578d5e2df1e3e3e836299ccc2386e353a5734716732e8e1fb3991c27dc897274ce99cc761d339e6c23db9f6a74a9c6c508b63c5d913987c55efded26587c2d0a1c3bd4cc0f85f1c6c50f155e3578b5e7c7d06c5339b1116c78bb2261cb0e9d5ab51a37b3a943b0d4fa8761cea9d4c23df50e2f0af1e2c6370e7da9d7070c95c2a511c2d4a91644cb941ce8f322c6910a4418902850a9567478d52aba62aa784adebd567e964e9e158306a60eb87b83274e0e6e7db1e6e54b93b972f4f7d6307c2dcb87bad58cc2fcb8f3f7aad16e4cbbd2a7d68f1ab870c3ae0cba3ce0e1a2cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(1,134283562,30,0x1021428d18a1f1755943e11f3ac5ce9e287c3d1850f85e8d3e74cf5a143e13833a287130f57143e118bc6ab12bcf8f16d8b876c50b468ed8b96487c55ac5ce9e487c3d2890f85e957a34f9d33d5890f84e1427d4c38985b147c7cb759a43e1e921c4c3d6c90f84a372acc8b73e4db162e1d70f5c307468dd158ba1f17450e261eae287c23178d562579f1e2db170ed8a168d1db172dd0f8ba4b17490e261eb6487c251b956645b9f26d8b170eb87ae1838c3a344854a950ae4eafc6d38d84bd7afc68e2b87fe342f0f1a5a4e1127578d26553970f5f89f117af5f4c554f0b1224caa72e1ccbe3e3ce3a30d8b12342e952b95a7f174e3611f3e7f16386e1b2934bc3ff1627878d6c470911275b95163538f0f3f89f10f9f3eca4d2f0a9122c6a71e1ccbe3e5ce3a304cd751245617468952aef8f9aaba62aa784ad7b9d3099584c3e38f8d1fb9a3099585d1a6264c685629f74e995847be3e2df1a38548936c5db124c1cb0a852a7be3e6a6d949a5e11b3ee74c245e130f8e3e347ee58c245e17469499316258abd93a45e12ef8f937c68e0d122d70f24b85260e98b0e485120c0c122448d18c1f153511307c377744c1f0caacc287c229f1a32bc59f6a74a91c93307c24c7cea6a2260f86feef983e13ed4e952392660f8498abb7693070b0d74983e114bc5995a24aad3abcf8f1ad8b876c48b468ed8b96973d43091f0be2c7efdefa83e17c58fad3a344963e2a8c2c7c37d458f846d43e234245cb50c247c376f5091f0dea0e161bd4487c249f1a32dc99f5a74689a942c7c22eedd654347c38a8385873c541f092522c4b72665a911ad4eb73e55b162e1d70f5c2873c385065a953223c2871833152c185e1bb8bcc19871615330b62e5b1331132ae48b93a24cd2c185e179830bc375e60c2f0b0a985e16c5d3072d23061784a153eb4ead1e26960c2f0a912646bc38305c4a532bed3b0a612f8b0a27858513370b53ad4b91c58513c2c48992ab878d26f0e145c313074c58718993a24cb3678694470d7e2b689c2bc5876a5ca916c584f13b4361afc64d27849a72e1db1632f0ebe3ef0c1c283c6d4a966cf0d184e19fc54d17845ad1e35f1f1246b713b43619fc54d17845a71e1cbbe3e65e1d2af0c1c50cc523ca1986ec8d28661f2450cc260c9ff2450cc274ac8f28661bb234a1987c91433098327fc9143309d91a50cc3e48a1984c792286613a546bc3852bbe3ed8bd4c554ccc33ee9d33308f7c7c8956c5c9a60ed8a3e385864f7c7d70fa8bc512657aa750bc25df1f1af8e145c304ae1e2d3074c5871a444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(1,134218044,20,0x40a1428d1ab5eba898e0e1bcbc73f3c3c3bd1a7dc893b76ed2ca80e1522469f614481c37af4dd54301c23073f1ef469f35b6aa0384f391274b933346f74c289613d5df5544b0bd3a7dd1e346585544f0e2aa89e132c289a586f5ead530a2785d0a0c38fba3c6b1513070b91264e93a375b9f279b0a2586f5ecea512c2e850e3ee8f1abcf30a2585d1a3cdcf9332d4e972b46f55bd46c7d44b0b2a240e1b27512c2bc3891fed8a25846933e5c7383466cd1bf35f5533708dacfaa98d86c7d54f08e0c3cfddbd7ef5954e761742ac9f1065e1cd0f1c35b9f2e4c4deb19481c336f7b656961522cf8f137bdb311f1a39c1a3255e0c7875e1e3946f4cc289e11cc8d13bd46f6f3309e13e4ef4cfb0ae17a74f991d46747af54cfab85e9d3e3e61f15532a3e1aa61c1c2e449d5e7c7871ce8519644cd15aaf0eb42a71b066c79b172c6095db37673c3d7675959a56114bc59f78787d86e2babcf8f1cf060d3072c73ab0a61315e858cd4491c336bc95e2c38f783099a24f469f7879e1839639d5853098a162bfdae68e13ec899a24f0f3c3070b6aa62a19a89238599324f0f3c3072873ab0a617870c362458b9daf5ebd0a535f50d1f08dbabc68f7c79c1c3461f1f1360d77399f1f0b60cbc71c5e347b63c4a86b9a8961ce6507c2d833d1a69b1e24e4c3d387439f2d4a852bb775ce95308d3ed8f383868c16d73512c2d8b12a0e4c6b9e22474bb12666cddbb4b3c184b0927cdc4fb069985f614370fcfb06e12c3865eb8fb0b1985f60c1b086c1f60cc24978b5e1c6165e387d27449f163c68f8da59e0c2586be783e9613e69e1e24d0b1c624da9730d4eb1325508922060d1b346b58ad5f27931b0d4d263e15c2970f1c1f24c91b0bd1afc7be1c7c31a3c4da973ad0e342c56e5cbb767cf655307c2dcb87176b2a9985f971e7eeda5c29f1a3eb878e2b3e7bec983e1a2dc9b72a5c39fb5c54d3384d2e14b830e522d68f1a30f51ad5eba63e25131c6c36970a7c687060efc7bd1a7cf5ac9a513c26bfd544f0bf3e78b93a75ab577931c6c33ea4cb1f0ae142d70c1dfe36a7847870cf46bd3e789b52e54edaab46d70ca6561e2c653c239e0c144cbbc3a7a8f09e2e32653c3c6b92784e972669a153946adab49958a3a63e20eac78baf327883be3e385360c7b24f11a3b6b8c9a4f09a6c78b936855a1c2c6581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(1,134283564,30,0x409d3a3498326bd689a561f6b34ac255e9d3f9d739584be55a6561cab9cac25d89527d5650985b14e8ac4609192395679585f1f7448d0dacac595679585f1f7448d09832664dff43c4c2f4fbd2a75a143866bd7d15344c3739d18130986264ed8a9a2617a74e3428549ff39a261ff59c4c2d4a9d6c50baf3e348ab122cb498326b78d2b0d959a56139fd6f1585e9c3a648af3f26b64d2b0ffc565613bc5959584e197461d125e7cd0dacac5338aca2709cb9c5959584e2d3abcf8d7461d12342664d93ff050986b3a24f8b1a7860cbc2874e2f3ebc6ab122c38f151ab56a8f2589b9fa39b2aa5878cde4b0b73e74cba30e851acd2c571a9d7461d0a3445b932b768e696222dc9be34fc79f9ffe99a585b931edcf95787560d7860e122e1e7cf8f56edccd844dc2f8d391260cb624dc9916e55f9d2e7c6c98326eddd1954cc3a30a9985f1a30c49b72e7caff69e6617e7ce99222eed5d2d54cc255f973ffda79985f9f3a26e41bb764af167caddaafcb9fafee8c2b85f1a5e2cfffa673e16e7cbb12654c9130b4ead12347ce9f3efc19912c7c2ea258f86998b1f09927a4c58f84a915a24e8d1650f8a658a1f0f53143e1242df1a3e2a7dd9ffcc58f845ad1275b951adcf979377fb663309d5e7c5ddb66307c2dcb9ffed98cc2fcf9d137749951f0b72e5569d5e7d78b5a2468f0f75f1f9f760c9e34655c3c699b384bb1262c8e96b2ae1e34b61c2444991ef8f95787560d7c69e183859214195ab54b971e612130ba3462e3cc242617468c2e143da917e7ce95cec484c306aff6242613ba5890984ad5fec484c2774b12130951a25f1f66449be3470b928f3e7aea1a5e182d4895fec34bc276ed8eaea616a54ea9322458d9b71837141b1850dc2d4a9132f8d18b9630a1b868b726d4895b1850dc3ed8c1b84ab922a45997c68c091afce9f2f26bff64e6e1b275d4c2d4a9d2ebcf8dbb5ba79385f9f3b76bdcad8549c2f8d392260abf2e7edacf270bf3e74cd7fecae7c25d79f1a26bff54ef612ebcfd7bbfd588e975e7cd2f1a2d70a1f5abd7bf0664c91f0ba9923e1c664c7c2645d93263e11a25a913a549a43e2992387c3d4c90f845137c68f929b33aa0f85a953b64c68f87fb261f09d1b36650d1f08d7e75b953e5eeccea83e1affcc98f849b52257599d530b52a5ceaf3ebc68f0f36ebe3ed0a897876bdde2c64dc33ec98d1f087ff8b2bc23d48b1264bbe3ed0abc3a35f1a7860e14b9726758130d93302611bfccc09847c17245c893274c576855b1728f8fbe3572e4cc6282e48b91264e98987c56a4ccc123e112bc6986c4978b5c287b62e51f1f7c683be385ab54ad3e7d4aa45e1179a5888b726f8d3f3a7eecfaa62c7c22ceb73e1cb95253df1f987c577f99d1f0b72a74bbe3ef8d072cb87ac1ab852428b0e0c1d7265ca8f3189e9f9d5a77981b0a70e5c7bd3ee893a1469e992a746989f3e7d8696361173ec34b1b0d86943617c69499142c4bd3a7c6d7afa4ea8d85e9d2a7ff9cf1b0ff64e3611bfcf88ebf3e5c7ce9f3cd2b15959a56112f4e9f9ef8f9a1b360d86963e1b1134bc365269784cdf61a5e13e5f4b0d2f0952361a58f87fb0d2f0977a55e9f3a367cdab0a248f85c9922f4abf2e74fdfbb46c851370916e4ca97bec34ac2f8d1faf475b21470912ef4abc30f4f9d5264689162ab57af074553270e98aa9e133a58aa784689ff4553c276ec9ae1549c22578b1b274b61270897a34eb13244a93ab374ad5270af1624abf3abc69f249cb8f0e72e4cb95e8b08e2c984d1c24c8bd32f8d3f1e7e7d7d329d3c24c7bd3e54e8d315df1f9f5f4ca74f0931ef8fbe3454e3624d8ba60e5ae54b93e4b04e2a982c9c22c4bd32f8d3f2e7ebcfb2a9cbc22cbbd3e34e95313df1faf3ecaa72f08b2ef8fbe3434e2e14b87a60e98b0e485120c0c122448d18c1f14e287c461650f85489177fcc8c1f09d7c7cd3624286ddf2d307c276ed3bac4c91c93307c24cabf3a7db12bb755307070b1226578b5a24aad3abcf8d1ed8b872d1941f156487c4a2690f85891277fca941f09d7c7cd122b77cd541f09dbb2eea93226a50b1f08b1afce9fbb754347070a91265b936a446b53adcf952e1ed47f26607c21db177c7cc3624f8d165c3d70a1cf0e14193224c9e68d8a7a91624fd7af66ca12227d1b1192a7e71b1171ef0e8d7862659a59346c266ca122a4c89af5f15531b0b1224d78b2a9cbaf3e3de1d1af0c076c58a1ca952baa362aec49913f3e7d99ea4589f46c46469f9c6c43cbbc3a55e183922860d85e1c2952a59c59546c266ca112c4c919f3e934b1b0a9122c6a71edcf977874abc3072450c1b0bc38503d4baa998aeb13244fcffeeb4cc23e7d393b9858f845b13284491c93307c24c3bf1e7ced3553c44eed961534cc3730a99847be3460fb132844b126467cfa4c2c7c22d6890eb47bd3e74695b57de1db8ac5574b952b0957875589163df1f14f0c3e3471b176c49b142c3224cbaa1b8aea93224fd7ff6d54c25ebcba37a898f849a93284889a942c7c22c3bf2e7cecb34bc42eed961550dc3b30a1b84bbe3460fa932848a91626bd7c544c7c24da910ed4bbd3e74a8db57de1dd92c5376b123708d7875991265df1f24f0c3e347170f6c58a2e14b860e0c80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(1,134283576,22,0x40850a34e287c53ba30a1f0f5a143e139d0f88c3628305ba347a7363c5e75eacc287c359850f8578dacac424e2f167ef5cacc287c2bc5da662127578d3f678b4c1f0ad1a76ce76983e15a34ea11246fd77a54ef0fb23e17a74fd7fb8cc7c27d895422489938e8c3226686755943e1e9e287c3d6850f84e3cc143e1eb4287c270c3628bc6ab12bcf8b7468f5ebd568ffc699e17060c9d38d8a372b7a771a668e1e33c465d181871b146e548b22669b9f6c78b8f0f7ef5f9f3e938d2f0a9122d60c1b9cc90f85b930f3de8d6e1cab62874e178ef8f8a67ce1f0ccf983e1197ccf8f846fd33e3e138743d5a373acd84b0987a70c9d6c51b959efa4695875cd22b09d1b9be917875cd22f09dd3348bc2705a112d8a372a45b936e1cb9fbd724dceab60ac260cdb5ac561b96d6c1584c1412bc5af0efcbaf1a74fcdb2b289c37eee36565612a5feb2b2b09f32848ab1626be962c961b16553c2c48936850ad73143e15e2c3ffa593e1ff4b26c21ffd2c9f0b70e55b142ff595958578b7a557877e5cf9db2b34ac35de953b65739584bd95e212bc5af0ebcf8d38b860f8f7fe99f1f09f0f73ee34cf09c6c52e7dc699e138d8a211244bdcfb8b2bc27170cb9f7165784e2e18848891ee8c3226a859a8f7ee743e230d8a2e1875f1c0ed8bbe3eb87ba347870a250af5abd4932b1497d84cac2f4e8d625589942248b72e4e93e9e29cf061d9d3286c2bc38f7d84cac3cb099584eb12ac4ca11245b97262cf98393a7cf7ccc4f9850f85f30b1f0daf983e1122ceb72e1cfdeb972abec286617d434cc28449922f9850d84d30b1b0a9122f77cc1f0872a60a5c6c50bd17d3301c24df30a1b0be61636116f9850f85f30b1f08b0e46730a1b0ce61636116dc3977a55e995a24e9f1b3e7fcf983e16e5c39fbf3df34b1b0a9122fe7cd1f0d6f943e1522c487fa77c6c2dc3973f7e7cfd2968bc2f0c3d32d8a372a2d6890e5de9f3a34e0cbd7ebe93ac3616850ac9ada3cac2e0c19af92c983872693070bc305327564f0eb93a9e128c4c9127a2ca8387471a5b0e030c49917a65a142a2edacf2b0ab1626eb56330bc2959e6158558b1232bd95a656126f4cbd2abc5ad12b460d0e7749cf1b0d5bba5338d84ca112446ffa4e3613ba4f88ab6289c397395ce50d866cef983611932d9cc1b08caf94e98d849bd32f4a9c3abc6ab122e4cdadf30ac23265b59856118f4e1d32bc6d3ad3c44d0915e344af161ee7da4e36138d8a372afceb7269c3973e3cd52ab8aa99584ad5933ec3056230f4e1fbab4cac23c6d8e584cac26344ca1b0a65943e1d2e4cac23de0c0ef0c3e3e705a112c4c9d6254893b9727cfb8c287c349858f845ad121c6dc6625a3478c3ae8c3e3ef8e1a6c51b173d4ad5f7d3c4c278b17d84f099fac7d3c270edcfac7d3c27397d84f0b13275895227ef4fbfa593b185e996c51b953a34e373e5cc139f727dcfac7d4c2f4ab62e50f9d9ff5988f9c1aa859a5c313075c3d71e1c2af5eb972e4e9539858d85787176998848f7428c32273ae3a302968f1a30e9f3556ad7bcc8d13933b489f2f08ace7446c32a788a1b08a64689af0e3c5bd1a7ebb126f4f99422489dbfa3f8b4571699beae1624c88f3f7ef6939e361e34541c339e0c7428c4ed2d895c22b4b710c13267676985e119c699c585d18142d08922f4c87644cd3d1a3de9f3a54e5fb95747f1153972e4a60bc5cbec178448b94fb0617845b912f4699aff68f9985e8d2ac899a30b850cab5e6c9fb47cbc22d70a18c4ca1124c8bd1af4a9c3a7ee6964ee61aff6964f84f9db27715c35ec9d54f0b1224de9f3a56be96622abcf8d38b862e143d3071cd8a363cd8b920c0674e9d7af5aaba2d88ad5ce7591c2dc9916e1db952ef0a3c3a60f9c93260deada64cc3956b1986b7d6330e55ce6612e51787307f2ada670b830732ad64f0ddcab699c2e0c1c6e7cbb12a4c8995a746db5984e15a344aa166860f153a74ab4c1989830b0b0dac181611265830b0b0ad1235e1c302eee56981613af8fdd8376bcc60e1610f9e460584bb126548995a25f1f5a746be386860f9d3e7983e26e5c39fbf3e678c1f0872f1e67cc1f087ab76e66c226613065b9322d8a372adc3973f06c75cb0661313e978c2f08b7a7cc915a24e8d9f7e7d5ce6447c2dc9916c51b950e5c6bc3af8f9c195ebc1ad3c4ac5892b5eee4b2a9e16850e6992c9e16a50eb13254893ae6287c3064ddbb32ca8f85a1438c4995fe6787c3ff130f84e393074c915e35589161eeffa4ef616e1caddab76b9cf2b0ffa533e117a573158578b0fa570958548b126488dff49d5c3fe99cf848b726dc39538d8a4ef3a7e183feb3bd848ad12b460da39ccf23848b7261ffd277b0b70e57fd273f0d1d33991c245b930f075d2c470917a656891af0c3c19fe988a9c6c50e979976ec19372ca998707573066130518931644f30a270ab1624c9519260d7cab4cac24fdacd2b0dd59856118c49952266e5ceab60ac260a2d182578b1b32e98c1f08c5e343bf3af8e3f2e7c7cf93260f1956ce1ff8cabc2778cab670ffc655e13ac4a9322646d7cab987c21ee3629fd788e97cabc44c48f542df1f7461f1c3428f47bf3e7cc716161542858d3b47399f470eb9cc8e13b9ccfa3875ce64709d3245b956e4cfcf9f54c5858550a1635b147c71f1a7c7cf17afa4cb2b86f6994cb61347745b11c2b26b996270895e2d78d3f5efd3ca6593c24da913ad0e15935ccb13844af16bc69f295f29930b0937c6970a7c7cf5a9e6682c26a4d95cf3615c306deb2b9e6c2b861c12a85aa342a8e73cc8e122dcaaf1afceb7267ff9e60b0ae14f8f9e2e3e61f151ce6447c245b956e4db9f2f26b9890b0d7362142578b5e7d78d1e1c74e9d2a741939a261787354c2f095ced30bc274c91bb574b55330953f69988e89aebc3af3eb448dafa2b8abe732a3e10e45e1d2af8f9c6c5060b1ed8b9e8f5e4d7a3342893848d733e4e17a74c9512bc6af16f8f1f1f46f5aa3a6732b85e9d3260e3628dcf95b59b18ae393a674ce6470e99e22a70c362845b1e2f30f8a4d73123e112bc6af16bcf8fa2dcae736222d8f170e39913646910a253a7ca9f3ad305e2a5830bc264c3628f8e0c1b3e7587d830bc2614995a75f1c183448b7c68fb62e7ad57a794ed23867653b4661e329dac27329da330fd94ed613860615227f29da4f093352ad499de60bc2bcf8dbbccef3184edd5e35f9d3e260d59d854bc255c9d2332d9d83308c5235c9d1266be8ae2af94eaa7849917874abe3e70c0baf9278abe994e9e12a45f1c26f8f9a6c50f5a9d3b58b29da330e994ed613861b141994f8899a6c78b8f4c1d10a4c391120c80082)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(1,1073741886,16,0x489122c58b366de56b44e126c09113b598513867cfae6247c21d706764cf8eac9c43dd123670d4facc289c23e7d6acc0a129f4d22891f0bec923e1b66247c275814344ab9891f09b99f247c2e4eb93645b956e4cf97987c53db9f2e583ae0cb878e3362c4f9ef958adb7265ead6f943e1a4d0b3024dc99728e489bf4ac45439f32727cfb171f64c2b0b02251d9b3366cd6e144e16051d93604889bf787cac2ecd99381cf9ab172c5da6fb4ca7849bb367e9d39f8d730f84397767cde2d329e1766c9b42c557066048d302250cac383969d5a3c6d8b13e7be662badca97a76be60f86a322cc0a372a5c9392277b331130e7cc9a9f3ec5a7d930ac2c08927a74cd9b36b4613858122277be1f330bd3a64d073e72c5ab16eabee32ae12af4e9fab567e36cc3e10e5de9f3b8b8cab85e9d2ac8b135c1981438c089232a8d0eb2b4ea9323559b563c58c14269d3a355c9d334a448ad2aef36984e13b7675491b0b70eb479f5a7468ebb6ba6138568d3aecf8b0c31c1c12e8538326b46d8570ffa36c613b23ad315708a7225c9d337647fce996112e851d7064d370edcfe8de2b33dc6d5370ca583860d563d58a133de8dff4c43ce8b6e1db9f7065c1a3858a9b2f56ad49122b4cb7cd651384ddb9d3246c2dc3ab1e7d59b163add6d944e1562cdbd3e3430a70684bc18e0c9cc9d613c3fe4eb184dc8cb14cac323ccb14f08c1629c89726ccdb91ff3a65844bc186dc1938dc3b73f93b8accf75a4cbc33150e142d68f5a304cf762ffcb10f3635b876e7dc197070d163a5ecc991664c8f3ac58c231e9c1a7453b342cdd6ad3db9f9c6c43e7cfc674c6c32319d51b0ad3a31d9a5628d8d16dcfc85c3170a1e39b870c5f15954f0b72e584dac53c56eb633a63616e1c30b6e7db962e2a4758aa561762c53912e4e9b7071c1a32549b028c09302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(1,1073742126,24,0x40a142a54ab5ebac88e2614c183bd1a7de0c3b9b092386ddb9d9d53a3847d48e21ce850b6e1cfb60c6b34711b2e70b56b79b092384dd4aee2a92385e9d3e9061c746cd06b76edd4fa25e1a9f551c332a6113308c7a70eaf1abc38fa9f44bc2bc78e742859f359b092385d1a365b3612470dbcd8491c36ece75248e1742848b38dcb1f6a74d66c248e17468d972b52ad4b76df6112f0bec224e112c2c8898676112f0cec22561153b0893844865e1d78e1e2de8d7830f9c3ac8d16ad52fcd7dc54dc236cbee2a4e1b1f715c23448f3f6efd7b715a2ec02000111a38f9b6a2708974285a61c1c7bd1a69e9f3a9061c0d6edeefb0ae18f3d30e0d337b583308c5e387bd1a77763107167ede8fb0ae17a74f9c6468b15665d99b2752ad4b76f3a524708b6c18f962ee0d1cb736dcd8cbc3beb2a9616e5cb240cbc70c3e3e94b15ba5f552c2dcb9f2c345dca92eaa4c2f0d54cc5e11d4978a95952f0e75525e12ebcf8f583868b74292062c31c1c3456ab32ec4a937225c9d726cc92233a64ebb4ba6122b092a159a9722e891a6858adb8d6df6132b0bec1a56172248b72e4da152cbc39feab60ac26e852a5134ac2d0a96bbdd269584fb12a4dc8922e893a366aedf8cbc3b42cd48972abcfab36a448b32c158bca582b08bb3e6ac2385a9522e8d9af2960ac341d127245e9f34e4dd1a1d52c1585d1a244de95724579f566c5995a24e8a1a3e956a5435614470ddbbdeb6298469f33ab0a2385c993accdb52a4499734c258addb60ec5d3091d8452f1e7c5d1e9848ec3d3188515665d991364eddb48ec5d3091d8452f1e7c5d1e9848ec3d25885157275c9136c289a58716134b095d98512c3b62c2584a97c18512c2c4ab32e46ae2c2a9612ae4eb32ecc89b26665ba3751d885cba98389c352871386ebea9c4e1aa7389c25d7873e56ca923b0d9526761daca8ec25c9af3e35c917274c89746eed7daa9cec25d7873abcfaf1ae8d8b1ee851a251ebddafe4ceb1868793309e1646893922649af16fcd9d5e34f8fa1accc2386eddb2638dc2bc79f1a675998470b932748b6245e61f15df26747c2bcf9d5e347d0991c575b9f7274cb72645b122e1da152c3aad6af5ebbe3e2c1f447c335c8932bc68f0eccd9f26488d1bb3aec65e1cf8fb11c54aebe89c6e15e3cf9a666d9922638691a5473c1247091bbb5891b8635b5e2c3db5e2c70f1b1ac7d23b0ed64e9611feed6258468e6e1cfb336cc89324e0d192ed0abc3ad0b1c48312062812244a952b52b37719d51b0b70eb070d6e7cd937068b957875c1939529e2b2a9e1273e9cf9f3b6c2b871aa757099ffcaa7c2772aa7570f99553e13ae0c9a5c2868b3639b9fba7306c2b870f6e1db932e56ad3c56553c24e9dd9db546c2dc3ac1c35b9f7068db7265cabc3ae0c9c2cc093022303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(1,1073807658,14,0x40850a3569f366923e27ce247c2e4d991274fd871a3e1b14387c37ec48e1f0a47143e1746899b7a7ca9db07c4706a43e2befa470f84ff491c3e1364d51a16527cd48e287c36e5a47123e11264d3726fcd9d3f61c389876b0e1f094b0e1c4c3b5870f84a1c1b6ef48e1f09fcd2387c26eddfc52387c2cc8b72a74cb73eccd935468597af5abdd935ba48f844a69143e1e314c7c2e8c1aff1ac7c26ccb52275a1c2a509dbb76eeffc62ee1ff8c6cc271d183adcab32264d13ff3ad2c2cc99b2ebcfaf1abc58f0f72e74c14261e98484c36fa60e130af1e7c98b3bd3188ddce98284c3d52c09845b922e449db8e4e9b32634b1c130e961c261d2c584c3fe960985f9f2e3cee9638261b7d6960984dbd3ef4c9d2ba58e0986df5a5826136f4fbd32774b31151a72ddcd2c704c271d1832c89aa16e8d9abb76c7ce370af1e7c6c79b31c48f86674e1f0ccf9c3e13eacdaa342c487af5e674a1f0b2344d78b0f5ede2ca6561c584cac26002800316897b10471b93046daca2708932c8d137e6d78b5e1cf8f8f64c70f843d75e1d79f1e34eb42ad8bb43850b46ad52edbeb3487c26ceb73f3db9f542dd1b34dc9952e1eeddd1f595c2dcb9f2b3e7d5996447c3bccb0f84991d26587c255b970e7efdb9edc3932f1e67d61f087b74b29178696122f098a5244bc244000283168b1178471b930e488932dc3b72adc9973f627d33243e10eec9bb3e67a63139326158936a8d0b3a5961c485160d5c3c612155abd7af36c7d53708d9f36e3ec244e1edf609c268c0916f4cbd38f469d9f63ea9b85e9d1aec59b3e54992853f6b273b08d9f3769ce2f0bf3674fed64e7611a2c94fb9527bd3e54ecfb2770dc2f4e9f383696d3c496124a8d0b145e157af5e54b9df549c36ced1386d9d8270987a70eceaa64e16244c89766cd2f1abc59f2a4c92e150a54b9c9c5b4e913876c67270b3224ccd93ae961dac9c9c372c9f11c5a74c935e7c689db39d2c2cc99b35b4eba586affb4ebe13bb633ab87fdb19f09dc67c464ab3224f39d74b0b3266d79f5e345925c28b8f4c1d316485120c0c122448d5a5cb9e48f89f3891f0b93a64fdf7d4387c27d69d58706893751c58f86a48e1f0d4a1c3e1bf52870f85e1c3a55d9f266ea1f11a164a5cb9ea1c48f85b957e7543891f0b72ae4e993f76f50e1f09f50e247c38a870f85a916e4ccb73e5569d58706893751c385876a8e1f092a8e1c2c3b5470f8491a165eb57af6e4d6d923e112aa860f878c551f0bc3073fc6d1f09d32cc89b6468a93256eeffadaa613adca93bb76effc62de1ff8c6ac269e186a45b933270affadaa616a54e9b2ebcfaf1abc58f0f6ad78c18161f18502c377c60e0b0af1e7ca8df18c4765f8c18161f29602c2347d54b016116e48b912e4e997870c1bcaa682c3954705872a960b0ff9541617e7cb8f37954d05872a8e0b0e552c161ff2a82c25c7bb3eecc9b27954d05872a8e0b0ddcada82c27578d1eecfbb326f2ab113166addba9f38bc2bc79f171e5cc7123e199b387c333e70f84fad3ab0e0d121ebd799b307c2d0e155e343d7bb8b2a9987161533098008800d18a76d005c6e4c11b6b309c224cb43855f9d5e357873e3e3d531c3e10f5d7875e7c78b36c89b62ec8d122d1ab52b777cd541f09d36dcfcf6e7d60d7874e372a4cb87b76f27d64f0b72e7c9cf9f4e65911f0ef32c3e12a4729961f0936e5c39fbf767b70e54bc799f587c21eed2ca86e1a5850dc262951137091000088d18ad07605c6e4c392224cb70edcab7265cfd89f4cca0f843bd2af4f99f18c4e4c985a24eac3834d965469112542d70f1450657ad5ebcba9f4cbc22e5cfb4fb0a1387d7d82709c30f4e8d12eccbb34ec59b3e54a139f2e7cb9ce349c35279142709458706527669d9332246bf3a6cfdaa56a7ddfea9d8c276a9d83b0ac18706986645d99767c99baa768bc33ea5f15d9d738dc2b061cfea9d7c274a8d7665d9f764cd9a165ebc4af5e64d9df4c9c35cee1386b9d8270987668dceaa64e16244c897a74e2f1abc59f2a509ae191264d9c9c5b4ea13876c67270b52254c89db59d4c2d4a9d396ed6554ed61344ffda75f0ed3aea61ff6c67c25599127fcf88e9b5e7c6daa5fed54f8579f266ea9f11a5e345945c30b8f4c1d316444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(1,1073742140,20,0x102850a3469d7e95481c2e4e9f36c28903866d291a0e11af061cd92c419a9d2f4f6512070b8385dd1b354fa612070ba346da1c6c5cb5bb72e9ed3a89616e1db162e3cfa91ae4eb838e851a522dc9b1264ad1ab5fc513070b9367ceb0a240e1974a8583845ba146b653106666cbd5d94481c2e0d177874e55f18501c2f0e1d6469b172d76dcdabb4ea2585b876c58b8f3ef0638347148d727548b726c4996144d2c3d30a2584de2c2896132c2a9a587a6154b09bc554d2c3d62aa584d997831e1d3966cf8c289e17870e89c55513c3e62a2784eb83865d0a746cd46b37f6c674b0ed8cea617070d0f32d4eb336dcf8e6e1f61b15f6a7599b6e7f69f10f1cdc3862f66df9bb09e13e76ef5bb0ae13f3ba9983b08ef18c430ef4c62146db06c58553c3e62c2784ef58b0ae17274db60c65a1c6469b172c549982562cd0b1673512470d792ec5bd1a7cb6b9e22ecc99b3449e0c3a72ef9ab0a613b76ed99d3ac60d2b0ba342831b3f76cd7af2ab60d2b08a7668b33244d7877e5cdaf167c7d86e2babcf8f1cf060d7874e18a542953bb7697d4370eb4cea615e1c7f7ad2a611634fb93ae0e17726cd182d5f5cd44b097af5e74e99f287c39cc50f84dccf963e1766c58c147ebcb992287c2fb250f87598a1f09d7460d0a9b9cc60f846393a6d78d5e2cf8f987c55d79f1e383b60cd8b9624c4999b366edda59e0c2584952973bc6163308c9d8346c33b060d846065e397871ee853b1659d123434fd2cf0612c2e8d126858e1b6a5d89330d4eb1325508922060d1a366c59c9d4c9c33f24c91f0875a3c6bb16ecf9b34d4b9d6871a162a4e8d3a54eedc9f3e668e1f0f15cc3e115c6d5358570a0c383ad1e306bb3ed4eb438ec59b345da162b6b8c9a4f09aaae4e9bb56aef15944e19f3eb70d2b0ac18383ffc565611e34e393aecf8a762cdf19349e1766cd17b56aebb3ee4eb43829d8b37c64d2785d9b345ad658b49e1356ab5532b08a762dd9f7275d9a3776e5f9edc3a9166d68f1835b9f6a74bb438d0b15266581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(1,1073807660,29,0x409336cd9f1830bc2f0e18b3e3061785e1c30288cf9f13c74c1f0bc385227faba3e16a54a17a9b2c7c353a58f86a2c7070b122549ff5160e1cea6cbc2cc9912e98b57fea2c1c3fe7517848974c59d9334b85060e3a8d8f18301c261e9c2b5e26aa223e1511307c2f0e16295dd44c1f0a26163e144c287c229844c1f0987850e261c58307b1e72c1984c3d38d4a1522ecd3b26fcb9f3632cd9b76e65aeb06611911e147830e1a62549c6996ce60d846065e397877e5cf982332257af8d5383858912a4d7870c3bfb5d330c4feeb4cc219e14395ebe36d40e16244a935e1d7061c3158a9913f9f1270e1877e66289fdd6998433c2873fb6a9f0af0eb830e18ac5177e7cd8f171224c972e7baa1a3e1d5d50dc25d4347070b522d4b954c583d7bd4347c21ebd861434ac261d9a26983967e5de953e28dd26960e1a5434bc2d4a91b34b068384c52ea86e16a548df4a86e17a54f9b176ebd7ff19c1c24da912bfcf88baf0e6d79f5e2c78eb35ecd7af6b5c9b2b0eb952561162a7ffc6b9611eec59a664930e0e4cd967a7ecffb6aa6136f4fb62c5c8bc30f4a9c281a5cb9f6182b1187a72cd451130ac251e957e5dd9322e8c3d3868fc4b1663283e20faa988bc7d66507c21fcd5d530bf3e5cb352a44d78c627468c1458717061c28dd9b3e52c1785e1c3167ca582f0bc38605119f1a2794983e17870a168d13fd691f0b52a51b932c5ecb060e0e17870c57af49858f86ea4c1f08a7a70b352856be54ac3e1ca9907c251d9a6648b312a4c8d9a58301c2f0e18d73a51c2d4ab32644b860f12ceb4baa616a548f8c62a5838bc2a851a3052c554b05e1315525838697512f0d4ae983966a50ae75525e12f552c1784c11764cd2e141961c1d46a6b4a88e12845e95764df977a70f9b16b478c1b3225989328cf9ea1c48f8542891f08a76693160efcb9f9f53aa1d853160eac53b34ecf8bb6b749c2fcfab163c9d7af3f1a8e1f0ab14ecd0bc6dac9c2ac58f0e4de9f6a5da162a3831b7860a1c9f3e7db7d3247c2dcb938969848f85e1c2946d3091f0bd3856a48a123e1298da48f84abb344d70a4c5833f2e6c39f1d67cb58330bc38627cea33ec3066230ecd077a70abf2eec9863f3eda8e1f0db5363e1b6a747c38db50f84a93feda9bc3fdb53b85b95265d3160c1e8d8b6a60cc261e9c2afcbbb267e8cfa87c55d3160d12da9d330ffc5b5617860e262c19a942e1cabb26ecf9a1cac51b176eddbb53c56584cc270bc38619162469f97267ffb6b270bf3e6ecf96b06617870c2b14acd8b1e32244993de9f3946dcbb76726144f0ba2460d0ac9f513c2d89362e59e9c3f5ebd8614c461d9a0e7f6d5d530bf3e5e7d8c98513c261d9a6c48fa60ed8b969f5f6d6c530974c583bd3e70d93b73ebe2a1c3e1c6b507c2289a62c1da9736f4fbd38547140ca45ad1eb460d42444cc8936644b55ffe3107093ff8d41c25dc9136b854bff8a81c2e489be2ac42d70a34f4f861c3de187a54a1ca956a44b53ffe290708bff8b41c23cdb625934c8387fe320709be32c44db1234f4f862c5de1839e2860385e1c293f1b4c0708f7a7f1331139f8d2603845e36980e11ef4fcfc69301c22f1b4c0708f7a7c98e7a70ad4f3550cc252dbd3f5edd489ae54b585b120c585977a7cd3c2871c98624dc9b625488ca95f5a54070eaa62225de9f973e5cf9941c1c2983071439c987244dc4995d3071cd8b865a307bd3e58a3d38f4ad4a54c57ebbb266f5a54070eb4e2225e62f1cb460f7a7cb147a71e9516367cca9e5aa1984a0c7a71e953f32dcc89c5b5358570a0c38d3d3e72d33144b56d4d1984d2e14517061d6f8b711a7a7ce0c1ee4c2916e4da122a468932064c19366db05e27a70fce9c9030ca8bc438d18b36edbec225e1d5844bc25de9526f4e1f9cc2269787260d2f093b1134bc2f4a9c4850356c9858bc259214481961c18e892a1c68c0a9d3e757af599922657fd51370b52a5d31648505070d51c69786c58c1c6e130a8d0ab1d44dc35d3076a5caa62c90a06b11c55ec44d1f087665c9bd2a7074fad32c58f8561f14cb223e1664c90a2daba88f85a952e1d21458712065838657447c55d3160c1df977a55d933e6eddbb35ebe4c2c9e16448b3528f4e15ff59d1c2d4afface8e16a5431730689d7af5e758e749d8c261d9a0cac5167a71a942a4e72b15fcf8831736bc3af3ebc72d183c5911b3e7cf247c56db937e6cba60c1c71fb76edd1b36b099384c3d3856d851270dcb61609c261e9c6a50a91344df973ffdb59385f9f376938860fbf6e7d185d449c245b950e4cbce99467be8923e1d61449c25d3160f3df4491f0b72e1c9917a55214381aa38b270dba2fa671385b972b0be71386144e270b52a5c8935468557af5ae3ec244e1edf609c268c1226f4e15a33c2893848d16e4da912a5d31648513070c3a7daf923e1a30a248f848b72a5c3d1a2faa99385b9726561751270db0be4e16a5ca915870724289030c3f3e7cc7123e14c183d1aa1449c245d93343a8f30a24e122ec9bf2eecd1f5628dce996eddb53a4e1d2da89c256daa127091266a8db0a24e122f4a9f4850e06b76eda9d270d7a9a4c9c2c89162b6d539384baf0e4cd2f3e3958ab5d309c31ad58c270967e5d7873f6ada9a2709a7860e5b53a4e15e7d61c1cac524289030c566c78bb76e8db970be8938758512709714688bd2a4de9c3f3e7cc7123e14c183d1b21449c245e95383a8f30a24e122f4abf2ef4e1f377eddba3667d4c1c5e154287370edcb187a71a942bae50a385992d72851c2cc9146a5489a265e8dbaf0be88f843dcd61611c2635471142e6aa5c85f611c260b6b0be8e12951b96d61511c2dcb142e4c8bd2af4e1f9d6183b118b0ec472a3b11ab1654c1d84c51aa144ec245e954851e9f3972ca983b0984852cab11c767cd061cac51b16b47ad18344c1932eddcaf5edf1acc3e134bc7074818b5b97c6b935859921468bb12a509bd38b463d3e3c6cd9d6aa2f11a1d3ea4f98c2c7c21cb3d2af4e1fb552b352e56dcc9225e17a54f96a91e61f107665cb312a4c92a34b0e0e1490a240c3265caebc3ffaceee15e1d2062ed4a941d6ed5aaf5dc587130a60c1da142cccb92144ebd7ef8d1cc2589ffc6ae612f5da16e35c45ca1a7a54e54b5d58cc3adae9984b96ada5ab1984b3126d4b95b56d4d1784d2e14bc38eb5c5d6958455b5345e1afdf175b849f1add6e12e28d3d2ab071c4851206195ed4cbad30ac23178e1533be2d3308c5e38d135e1de9c7e5de953e3efeb49a5e1a93e998b1f0872c9032c1c335a4d2f0a41850bdcaebc3ffad33e15e1d2065e38b945a307bd3ef4e3d2a345b930e4d919f467cb9efa648f85b970e2873d384de953f32e51b7c5ae9384d5aa264e1b664c9c2597877e5cf93a78da993849b52ef4f954818a0eb76f8b53270ffc5a4e12ef4a9334f4f9ca36a661385d3cc270bf3e5c9da7984e17a7cadab6a689c26970a1dc5a79385e9f7a5560e3890a240c307cfb77ee4fb26387c21d20628f4a972639e9c5a31e9f5a3c6df9f3e638b1f0db993387c332470f849372a4d51a156cce8f86df16cc3e134dc995485161c1945b956e4cb260c38397a36ad5599dbe99d852061c90614a9b6aa2584a372c5c90a7a73be1f4f0cfe2a68bc2a850e6e1cbbd38689bd2a7ed716d4d6134ac55ae2da9ac26958a4851206183d48d16e4c3936e48893280084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(1,36894,18,0x102850b162e5dbaca8691854891af873a147dd1b3d7af34a1c461542873d1a7e5a85e216e851e7225c9b3a68cd7af5ecd8b2fb4a238540a12f0f1a3afb8a258787dc5309ab4fb2a258540914f8d1e7a74c873eccd93cd4491c2cc9973962c5acdc491c2e4eb3266cc9cb15ebfd3223e10e7ce57b9c3ee2384e577d4447c21dc897a70ebb367ccb22669b066c79b172d62c59cdc491c2e8f33266cd1cb15ebfb2a43e10e7ce57b9c3ee2584e577d4487c21dd0a7c70f3b367cd312666e363cd0e166a15a9d6a5ca94232ecdbb766d54a9e6ec1784b15f0bc451e1c3c74fb32e4c88b932acb69226e1664c8deacf0a1c99b60ec3330b1d8666143b0947a55f973f336b1d87f99b3b0977a55e9f7850e4c7620e5af5e7a7ce506d244ec2cc9916c50b06f3a6d8c2fcfbc3878e8e1b468d9a17bce982f09e7870a3b3e759972a4f34912f0b3264459b976aedd9b43ca592f094a5f48bc2d4bb126442953f43c2f1147244ed25e21a785d0a355997277bce944b09ebd2a67d23b0b60c39d8b3ed8f362e5af62f289616c58f3b3eccbbb164ca947245c9d36e0e199766cdebc8978aa7d12f0b52e559132c7ea2f10e7479c1c3a445ba36e0c9a50294093022448b165d1b3562adab756dd5ff1b45c21548d165d91626f4f9e726cee98b8ae1d31712c38b988997d31712c3a62e2b874c5c670b3365c99ed1cc5a62e2b85b173c59e9d2a729dcaba62e3384af15b8be1bca870b7a7de953a71d1e2ec89ba36c8b1a32c0a3022284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(1,102414,28,0x102244a956ad7af6ce88b85e997c79e8d3e4ebdfbd938b2385c186448d39326c9c97d12c5c36a258b86eb511708a7668d8bb51c425e8dded445c2f46937a64fda6c49e187c6abdaff2b91c2e4c9b6c489a830f8d0a7c7cf261c1c89d9c5c53b98ad2814e0d18b594ee0b84d5a5029c1a30f4cad12f4f9d6c486b63c9c3972d5ab57af74e90d85f1a7a75f0e3e4ebdfbb8b8aa585c186244cba346c9ca7d22c6c372458d86eb521b0897664d8bb92c429f0edee486c2f87137c68fd96a45e187a66bd9ff1b52c2e8d1b6a449a830f4c897a7cea51a1c91e9c6c53b98aca812e0c98b38cee0d84cd95025c1930f8d2e14f8f9e6a447353a9c397bfa4efb984fe974e3617c39f1f3da5b38b85e8d7a7cedfdf47dcc27efdde34b9cc2e0c1936f8d5de34b9cc2654187c6853e3e7acde7069e1e30d48bd3ef4cd9b5c696b984d7fa5d6e13c6da917a7d40a5061e99127530e4a343cee62b765a915024db834e0c986e7db1e6a753872e58a860b66ed9b376ad7adf711c2f8f160b9d6e2385f9e2ea0529167eaddb4cc92814ecd1f0accb933644689b56aad5b5b32a25849362c5c2dae19512c2d8b1222a048a3d6ad70e28961bfc3ee2585d933ed8b9624a048abb57fe2937097e29348c3c5749b84557ff8a4dc25dd9316154891b5dd937e5df163e78ddfe1fc5c3ee2987ee1f730962e7ebdda5950dc2a448d2ef8b3e3e7abdde0dc5c52e1b87fe293709e0aa448d762cbbb26ecf9b3466bd6af5eb45b64505c215e8d244c3867a64fdebdc54a1d8550a1d175b54170857a34c9ab5678b5a530bd1aa050934fcdbd327cbdfaf5ed44b36940a12cc8856c18944abc6488f84886e32587c3c65235872bab9308a4c38305762d91235578cb14f0e368e2e17a35c896c189057245d9a321c99b8b66bc9762c9c9b4b205c3475b5117091764c53b342c39bb45c56bee2d1709a50283890af46bd327e25aa3ae4d2787fe35cb0b73e6c9d3ff8d72c2ecf9be32c44cc9a6c4ad71ae48e1e35c464d3624442b60c5cb3c3c76cd98966d5adb3491c2cc9923d7f87dc470bb267ebd7e2b247c35ca68f846bb161c9be3e78d28146c3350a444def787dcc27efd7afc62a8f878c591f0f18c8ce10dc636d7844a51a15d8b0ec4893371bde2e1b0867c3bde29370a91234f9ebfef0fb984fdfaeec99b7c7cf1a337afc4af5f2c531f0d9e31b47c2f468924d48930e19a853669e9f7879e993b12cd2e36c52c24a9ed8b296125c62e0d871a9c3b0aa143bfe36c709e762dd9f366b8c671b0b70e4ccb52219a856a74bb42c56cd9b49238b36d2470e6fa48e13ed8b96cdb491c39be92384fb52ed0b15664c9115029e1e36e0d2812f0eb83260a089122c59b36eddae224e17a35f1e3e2eddb5a24e17a34fdfbd938d23859122c5ed711270bd1a7ebd6664bfcae470b32418bbe2cf8f9e5438593d2dac9c3a5ae1386b3a24f8b1e6a5de9f16f46b50a5489dadcc55938aaff5b84e12eb42bd2af4f8d3ae8f2b166cd5ab56eddce245617c3948d7a74f8bb775691585f0e3f7eee2e329616244a97b9c48ac2f871faf55991ff1b52c2cc8852ef4abd3e7548d164f4bab2b0e9738561aae48bd2a75b177c7c5be1cd8316247ab73156562adfd6e1584bae0cf8b3e3e38f393aac59bbfc56fb984fdfb7c655b985d12265df167c7cf716d64e17a35e9f7a54edfef87dcc27eef1a5ce612af8f9eaae48d5adc696b984b7fc5d6e13c5dc917a7d2060af4a9d543948d175b989d1e727558b3668c8a1356ad5ad59247166ba48e191d6692384539127dc9b32cc9ba3448f5dd27711c2dc3be3c7eeb73e4e45fd1f711c2dc99fb76f49cb170d339a5e11a2db8726f8f9e14e4db834e44992c452062e16b56ab59247166ba48e191ce6923844ba147dd1b344ab33244dc9922902862f56ad7af32c88f8439fd32591c3a30b238591a244dc992290305b77b49983b0a60c38ddbb7562e489a5e1e74c91c224691d329d6c29030516dc3b2244e451ff9d32c2c8913ff9d11c2444ba146cd48b76f2c532f0d5d31b4bc2f468524e48931629c89726dc1a3346ddb8b6ce88b842bd1a2db873445b937e6de993e5cb3c3c76b56acaa58b4c554b0937468956af5e55521f0873fa30aa58589926e8d1222902867874f56ada38c2586fe8fb89616e4cfba36689240a1aed9ff494dc26f494d130e93ca6e10d6ffd253709b6e4c3894a146db6e4df9b7c68f9ebd5bdd27730b70e902863f6ede98aa261d319d5c21b4c674f0e98ce961249030516dc3b1224e47fd698e17244539126e95b8d74e90d8433e1dea58868b6e1c93726fcd9f3ce0d19bd5a4ded2d9c9c29838e12f46866a14d3d3ef0f3d3274bdfd1fc5a3ee3187ed1f7309a367eddd95854dc29428d36f8d3e3e7affba3ee613f7e475a5c5617c38539126df1f3ce0d19bf279d2d270897a34dbd3ef0f3d3276fddd2570dc29428d91a62e1587199c3b0a60c3853912e48b83464ddb95d697158453e1cd891b7c69b063d6e4f3a5a4e112f46b5226de996a15e1e3adc3b73edc9972c54c47ab59e1e3a1e2c69122ad648dc4cc9ba34488bc3c605555d1c4ba271b85f1e3f66b3324f0f18666c9c870e34ac35ae69585f1f3d5b871b85f1e34e4da91629c9832444c87862f48ad7389c2a85897a65e183429e9f7878e8e1b56edd951347c234fdd6e7c9c8916ad669223e1664c91ebfc3ee0f84fdde25347c235f1f3c685393626f527d2447c249b93726cfb834f0f183246448ad62d393666ce69223e1664c8deb66387c239e8d7a7ccba366890a12f0c3c3c743974819a164815a152880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(1,102426,30,0x40850a54a48bc569418135ebd7b1d309178540930f8e3b32fce950e7ffdb34b0bf3e5cd8b956add9f1848bc2f0e3f2e74fd2f245e1ee948bc27fca522f09da4bc435c1c3262d283026bd7b37548d13fe291786c7fa629617850e283024ebb32cc8950eecfb32e6c5931d2ae2c81b0d9bad2c6c2a469d526448baf7ebd7b366dd52963e16a145896a508e2ca6461e31b53c225e8d6244c872a749d4b967fe36c70996a45a853a57653159db1654c2d48996a74a942ef8fbe3839d1b7460d362c48359b166cd7af0bfd2e470ae1c19992265a97fd6896125263683e20fa5d8832a1cd428b7a34b1578508d9fd1c4cc9b52a44bbf3e74e1bb56edbeca6961aafb2a2584a312a46a57f14487c3b44a25843077a34a3d2af4e1dab8b2a2584a372acc8bf3a5e36f7143e10ef8e3e1cd83362e58f938d1aea4b1f0876c5cb5d4c45e10ca870b254a152bab78ac3a5d59584e3628ecfb62e4d70e0c5abd7afd5690f87aae24b0860e55f9d3fd675a584bf58d69616645d9f665c9dceab6d2c2fcf9de34ad2c272af5a635e12acc8bb3e4db146c5db062c4a342eaea52c2ec9b62e48b52ba9892c249d930ca873b3e2cd99b30a95c362e2e4c6c3c5cf0d85b9f2e1c9dfa7c657278499d6c5df1f2c1950e85c5d8950e0cf8b1c32e8daa16e891a50614091422448952ad5b79838bc359850e2f094b2cc8bf3a5cfb22c4d1062576edda5d3091d8510624ec9be2cfcb951a7fff39630bf3e74ddbbb76b574c1c37fa30761a5fe98b18599126889062ef8b3c285469b7c7de1d396adbe91c5e161238bc2f8e173f8a671786ef789c5e13e5f14ce2f0bcc1c5e1d3138bc2f0a1c6e7cb95274db17644cb3922a46b93a88312726cc8e176edca7c38fca7c38b13ad59850b0b0bc3850bd3b7769dcc225e12255f1c7e74f97cae4cbc373cc1786ee37265e1d32b8bc2d4a112a73fcae2f09def2b8bc27cb93bbe54c1784ebe3ef8e0e0d6df1fbbe64c1784ebe3ef8e132c2e9ddef2c53c27f14f15d958a6705872c674f0866e1c7291635b9f2f96388b1526e48b93ae0e19746dd1234604d6ad4a33ca626e7ed7f73ca616e7cdbc3071b950f6ec30a62bbe30a1b86ba18530891adc39930fcebe38dca9f9322b798530bc3860cd6da84e1ff1ad4c2671adb270e35e23255991febc4744bf3e6d50b1c4e348b795d593849dbbab654c3756a23848bf3adcabe387f2bab530b72adcf93322550b746c3ba30a871a285ec58b522eadb2b0e375656126e48be3ee4eab1624d99396f2b9e630e57309e16e5cf93eae798c376ef57306e1eaea18c2246957e5cff9d5cc613a6efdbcae798c24cbd3b9f613c24e9dcc22561b9844bc22dc896c508b72adc9973f4f1b984f09372469e57309e126d8b947224ed3eae798c2fcf97cb1b98c24dc917225c9d3666addab6f4cae2b0e995c5e116e4493726c8997c7cbbc3b7fad2e5b09bb7ff5a5d84db7265df1f7874abc2870c58b777cea66309d36f8fdbeab998c26d50bb7d5733184daa161df1f3261f1c1d6245b7c7f2bab4f0dcff2babc275b146e1cbbe3e4d50b12e8d997c71d185438d1644491061480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(1,8392734,17,0x102850b162cdbb3ae6d238540a127de1eb3ab4a238540a12c8b3c3c4da953b9a38b3712470b42cd4e957429d1e664cd9c3562d5bb5b66ca585409147de1db5b32a258540914c4abc3a4db163d9a58b3712470b42ad8f167225c9d664cd9c97552591845cbb779f7194b0bd3a72e6b9a88e16a55e8d3b9bee3385e9d38d83163ee8f2a1c3d50b152eddd7dc691c2f8f1cb9b66a2585b167c38f66fb8d617c78e350a54fb93aa468f522d40a1372ecbbaa4689ed4c42dd0a3e7af4d977950e15da98858f7a34ff9b6aa613daa9882b91276ff0fb8a613f7eed2ca8461522468f7c39d0a7c7cf5fbd534a118550a1c3de8d7225e9f7878e9c6459895272ee719b846138e8f393aecf8f762dd0a72259933668c94252ed669225e1b766d549ad42bd1a57c2f1147870f1d3f6ecda7e78e9f1e4c90b9726552cdbc44ad5da0f0a1cf396d8c2f0e1d3ccc9135e7c70d1f4ad52a175d9fd58511c2d4a9d7870a163c4f347166962cd8491c3a6692384e739a48e13b9e092384a162acc992166e5d99d43c2f1147448f545e21d7af4eaa72c6c2bc3862cbc69fffca8bc2fcf9ea9dc542a54ea25e1644cb3a3c49a942abcfaf1a3879d17425c9bb76f672a26e16a15d932c5578e3f7bff39ab08e7e7ce8d1f4af3b3f5238aebb3ed4e951c59d931651d127478db8386a5da9ae4ed25e21b76d5dce948bc2c49955e38f1f7071c9dce948bc36aeb12ae0e2f1c789af3ee4e8d1e485b936e0d1950294093022448b162cdb71a4c9c393a99385f1f3d91388b5b7a7c6b12a4efbee344e17a34fcfb75b2b931b0865a149be2cf4a8d7c7cf2a1cac78b3b5ab71627096747958b3670d5cb55b271a5b096b77548d16f8fbe2c78d3936c499c727589532c0a3024284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(1,8392974,18,0x40a142a54b976ecac2a2614a146be1c7db063d7af4cc2c2614c1873d1a7edb09222618ec0f883bf1ef46933fd72c0984db60c79a853a58ae6c248e1b76ecbee305e17dc609c2fb8c1586f7dc6308e1a2ad2b143ea3ec245e17d848ac22b67d84b0868cc2448d8432f0eac52f1a3df0e2af8b1e1352d3ec225e17d8449c22757d8470858ac2250b842af0eac4af1c3de8d1459e957878e9f164f3612470b3266ce54ad52fce7dc54ec23acbee2a4e1a9f715c22c48f3f7addfaa7491c394a24542000190a38edaa72708926983af1a3c58e7a7cea40a5431cb73a75bcea611c3f6752384e6754e8e14c1d2052a7c78699644ec29830e16c89967429d1e746cd54ab52fcd7dc58dc236d3ee2c561a5f716c22c50f3f76ddfa67491c358628982000150638eea672b08a26943af1c3c58d7c7cf240c5829cb7366dbce9612c3ee74a584e674ce9614a1d2062c7c78595548dc29428d16c4995b8e8f383869c897275c9b32608d1a356830a26961bde76a2784f9af36513c279c9b7870c1d324e3c58d76edfcd2c59b892385c1834cc99bb79a58999336f8d3c3078e19b79a389993379d292386ddedb5a54c279e9c7260d13726ccad127579f5e2c70d1f366ea8923e1726449d347c52a268f86fcaf9a3e13ee4da916644eb2a23e1d65507c2f4e393064e8dbb76ecd7dc247c3b2448f85f1a3cbc5b936e4c095e38f9c339a488f8757511f0ea9223e1754447c326d4491f0895e2de18386978e7e78fb3364f55121f0da7878e4bd54287c3c6a50f84e4cea83e1e35987c27179f1ce8f0abdb6b48f84f2f1cbcf8b34e4db912e4c193b7a57941f0ed2a23e195e487c3c6d28f84d3c3064e6daca3e13a7979f5e2d78e1a3c391bd72f5e8ef8f883dd9afaa71385d0a72444af16bc3995e347ba367c7183563cd984b098b1423672a43e10fb675258473a14c49ba3644cba3068f50bd7af51b3e30993844bd1a4dd1b7a64f8e35e6cc2585d1a3c61a913ad0e15b17a3c5bcbcf8d1f30f8af2f3e3c38e3146c678308e131722e73223e10fae74a3846b91276ee783e8e13ee4e98339a38ae393a65d18364591334d0e363cd0a9648192052812244a952ad1b5c66e0b85e8d7a7cd99644ce9c6c7991a2d52cd99ef4fd99c9185c33ea70e270ed6d44e13dc5b51384d2b14383bd3e6c5ce48c2e14e1c7897a34ef18b8ae17a74c9cb9674c5c57099b3a66e37859137a7cdbd3274e363cc8d162ac0c3022182b02880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(1,8458254,24,0x1024499366dd9611c4fb089787c6112f09e2645e953e76eb06e2ba94a853f7bff3a6309ebd7af9983b0a60c59e951cfcf1f3a6ecdb7a7ced9ab7513713b267ca4ac2a6e16850a91bb573611370bb26452064a1cfa52a90a05bd7a66163b0a60c59e95785073c3cf4f9d3672cdf9cfb0697852050cf4e1f747950e3ae8d9ab36ef5eaba64b2385d1222bc3967a55e145a14e2a1ce8f1a5e7ceab363c68b156eddbbafb18acdd95f60dc294295227978f1b6a87d82b0d0fb09e1a1f612c333ec1d853062c4872b1e2a55af1848bc249f161de50c1386af34308e122f4aad0a34578c6228fc79e3a4cf8bbb76ec795854dc290a06bcbc73f3c3e5631074a14a9f1b7af5ee6660ec2983161cfc79fffce58c2fcf9ee58c444e9bb76edd9b543ec278687d8270d0fb0561be87d8c238692563c54aa1f60ac2ac78a7c39f167850f11b543ec1385e8d563c53c3c7499f1776fd6db04e1562c78d952ad3ec24761764c93ee30761485030e563c5d0c144e1562c51fbb774958570a50a546caea860ac229f0e7e3df163ef0a1eabcdac138568d0b7b9d18270bd1a59e9f2bca38ab64c2c8e12ccc913bdce988b3d3e548bc28f0f1d36725cab76eed9bba3ee1385a142a44e45b58389c36cec138433d3856d271053a4d7877c78f8eb72978e3eb4e8d1f7673e7164e11cfb059385f1c3c7efcf7582c9c2f0e0e3d39f38b2708ef182c9c2f0e3e1c78f9dbf3aa7ce2f08e9cfb0697852050cf8e3e1c78fdfb7930997849ba251e560b1f0874818a3c387a73ec1c5e11d51f169c903147c38f3d38f4a9f5a14e8dbb7674efb84e14851787481433e3c7178e3f6ed758270cebcd2c993859122c90a063916da8e270db54e4e10c557871d6bac1385e1c3c4e745b67609c2f4e155e1c32f1cfcf1f9de5ac1385e1c3d6d5393857875e7c72428903053b7eed58d3caa8d8432f0ef8b15785168538bc71e5e7d69d1a3c5dbb79509938499fbf3a6d6a1f58dc2592141a902869d5b2a1f5b09648512050c74fab1ea870b7449d1e152a79c4e29e983863f779b6b2709dbb5ab24281be2711638fce9f1f5a658e27096ac90a262c1aedd95c549c2d0a155a14e2d3abcf8f1a3a75fad54cb1d84b5648513160c7472b1eecf8b7449d1e7428d9a13225c9b76ef5af5f48ac3a3ee1585a142c48e46b9834ac374ec15842be385ae2b1063c4d7877a74fdb5e7c70d1f366cf9de3059585e1c3c7ea4cc162e19982c7c21cb5f7a7de1e383a7a50ef4fbd3855c9148512060a76fd2f9a5e13f7fca582f0bc3879e9f3a366ddbb1b49ca170965e1cf9c8da4ec158677162b0e974e5613c70b250e56fae3cbcf8e48512060b6ed637265615c38f55c5d613c2f0e14c6d4cac38da9a586d9964f0965c787240c90a05257bcc584f09e7a70a93bcf4e2f1cfcf1f7244ede8d6eea4d2b0dd4ce5610bfdd49584e932cbc3dd4ce5615e1d2050c7979f5e3868f172679a5629e943853f7babab2b09ebd56aa42817d2b11538fcf1f1f56554d2b095aa90a252a16f5e99c58ac2d0a165c18e2e3cbcf8f1c366dfab4caa9b84ad548512950a786ab1eecf8b7245c9d372e4dfb97b27d62b0a40c58a2f1c7ef56b794cb27849965c196851cf4f9d1a3ef5ea7de4f9787bc9f5b0cd4814a2f1a3dc9d23de58899f2ca870b7449c1c7479d1b342a55a956afcdbb8bec1784a857c70fddb7774c554f0b4285499c5e7c7921c7948d176ede3426561267efcd9d5687d53b09548507240c166d5c687d5c255214481829e3eac7a91a2c55fb936acafaa6e12a35205ab7b17d5270af16bc68e4819a162a9028f287e9d5f32c53c25314f11526e893a1479c1c34e48b93ae4d8932125dbb36aa44b2d48857a34af85e228f0e1e3a7edd9b4fcf1d3e3c5cb932aed96d1c56bfcdb4709ecdbc448a913912f447850e065a17f6f11e3b76cddb511e145c18f33245489c897a23c287032d0b117065a14f1d26bc3af3e3868f9b367cfa8e2c7c3793160d53ac1785e1c3c1c74e8953071785e1c296aa48e2f0bb264830e7e78f853b12259a5134bc33a960d2f0bc387aaa4d2f08e2a44a06b34a26978625339a5e10c943b528548859d552717847794b05e17870f4eaa938bc239f9e3e746ddbb3674e2e29c6c53b830b85a142c553870c14e2f1cfcf1fbd7a244b6a9c5c29c3860af0a1c1dff8eb185e1c3cfcf9dbd7625d8975338d852870c542bc2873ca5e630bc3874f2f3ebc70d1e2cdcbb33a7549fe55497846be3e5bc2f1140c7aa2f10eb37a75eaa72c6c2bc3960cbc69fffca8bc2fcf9e2353b8acc55e1da85225579f5e3470f3a2e5c9bb3af5cbb94e68d8729e41b0855e1ca942c1978e3f7a25e89ff995584a160cb428e7e7ce8d1f79d9fbb7b2a8e2f0ff954ee15e347bb2658ebb3e385ba24e8f1b7070d4bb5366d49fe554978473d3e57c2f1140a7692f10db5766dda672c5c2bc3950abc71fffca4bc2fcf9d254bd8ad465e1db06245979f5e3868f3c2e5cabd36edcbd8ce70b8719e4170865e1cb142a1578d3f7625d89ff98d384a150ab830d7e7cf0e1f75d9fbd771a4d2f0ff8d2f615e387bb2654f3b3e345b922e4e9b7071c1a32a05281280208)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(1,8392986,30,0x102850a1e30a238695da5763f92b09e17e6c7cac620ed428d26f871f6c18b15f18511c376978c289e126f8b1f746ca9aa54bc6144f0b12a4cb4bf2aa4bc22dd0a34e44b93667c6316ac288e16a54d393275e1c30508ce951aed4f36794c253f7b11b3b6add0a96d8932a45e1432f0e98bb36ee74bc961764ca855624cd07861e143a6ce2f1abcf87a142ddba99d2c1785c895e34ab93af8e1f33d66c2385c9936c899130d8a16163e854a942db6c248e1664cddb624dc9b32f8f912af0e9c3162c5aa1b66da5873aa94b08b722599322f8fbc3a6cc9cf36614c2f0e182942854ce6611c2c89952342dbe3ec89b93644cbe3861b142c3a850db3511c365e1d393a35bdb3511c39caa0f85a855e34abf3af8e1fcea794c3c6d9d584e7fb675613abc6af3e2c38fdb3a94c2f8e0e3245913746ca3a30c8b1a4429106240a142a53e7cfa56932b1302262e757305617664c3f3a6c98d0ef8e1f6c5295c9a0561b773099585f1c3f8dc99584c98b4c0c119f3eea4d2b0ff7525613a3558976643bb3e6c9b6282cb4f9f4ae4ca1b0930ef8e3e2c7e7d2eee4c6c24df1c3f4ace372636133538b931b09c625581462648930f727cfb366de573a9e1625499113c5d49785489321c69d7c71b147c7cb0b746dd18354ae2b15aa5727898112661b14566c596b86c54ae4ca1b0930f6ee7fc5c5613af8e362865f1f2d678ba9670ffc5d4e17e7cef1762397538869956245ba36e8c1a1eb870a0d62e54b79e2f2584de2f62b53e362f263e10e2d7065c3c54f762ffc710f3639e8d26f4f953a66cd9b32ab6ca2708a950a7ffb3a4e1ff6d09c2543d55a15e951a1872b142c4d9feb6c9c2ac5891efcf9d376addbe1c652c2f4e9f178b8ca7878c532b0d5e314c5c215e8d16f4f9de34c53c25498ae33712c3ff19a585e9f7a54ed59ef46bb172b8c6b2b08a762c7bb3e774c5c570bd3a5499b327215b8dd6650f873bab2b08f0e6e355955287c256cdb7d9287c259438b86d287170897a35e953af8e1f33d6650f84d85b6bcfab363c38bb172df59b6561fface9c22dc895c3cdbe3e74cbe383991314d83168566e54b7c6d89787fe36c708f7a345bd3e54ecae06c5c6c58d878dae1b08f0ef8f8b7c38e19746d9130ce85322c6981860518112480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(1,8458266,27,0x102142952ad5ecd238bc2ec99fbcfb071785848e2f0bb2674fe8e1c5e19fa52717846fda1c5e13e77470e2f0cf7a35e9f3a54e362898396bce0e3b3e6540931b66da5873a522f0a912676cd22f0d950604bf3aecc9fd92c45334b111d922c8c3d6c91784c58b33ffd9d4b0eda629612a1d48d3a7141813b2459187ad922f098d9e512c365e1d38a0c0928cc8bb32ecf936c58f5eb57aec5ff49d5c3ff3a4f848b42857fb67170854c1ceb83270c2f1aac4965e7d71e1e385ca9d7acdeff8cc8c2c899c3aac4bb3259d9f1e2ecd9cd2448c2cc9913b7e7de9fc4a70f856850e7069dcdf48ec347348e270bd1a54ee692276122ec99fbdc56e1386b9dc1b0af0e378b6b270ad1a74e5ce2b709c27178d7e74f8fbf7a7e7524761764c39c5234ebb3eac78b1379d9fe3348ec3c66e2587fe334b09d1fc67888bb26ecf9c762ccdce34cdcc271b14b9c699b984e362845307644cb0e7479d183448359b3624b68e2b53e12e0c3bfadb4708f3ccc9137a7de951b7a75ace2491c2cc9920cf469f9f9d2da38617f7528e10ccc9137a546bf3e7950e563c59c930a7deb9ae6a2384a3d2aec9967a70fdebdff175784e167e7c7865439d1e74486aa166889da56a9429eecfff756561767c7ae1c18b1e277af719b6961cdc652c2f4e9f383a346eb3487c21d70f1db671258431e9d9d6915847e6da47617d948ec39ac91d8735123b0947a55e9c7a34e9fceb6d2c39d6ca585f9d3e3c75cce2712c271b140dd6691587acdb4b0be3eb87be3839b146c18f16cd2c5738cdc4b09cb9a66e2584e3628d831e2ce4e91bb778c696709c1b3e7deffac69c279e9c1c36f5eff8c6bc27077fd635e13c3cebb3f371a593708dbbc635b384e635d2ce11a3e7de7a73fc711e1ef469d767cab3224c94d9ea873b3e76f4fa5d674a58493b261cf3b3ea870d563c5c2a579d9f9fc5d5b987fe2eaf09d1eecf9c2c1950e7479d93744950b34654185024508912254abcc1d8ad222418fddffce58c276edda59dec258493b277b1883be2c546bf3a7cf5abd9b091d85d933f9ccc1d8591398ec41cb12b488906bb77460e0b0f5a30761254a5615370cec2a9e1e749d8c2442934c1d1120cf8b3c28546bc3af8f9e383958f172a79c4e29e983863f779b6b2709dbb59c48587eae7270a60e1be2711638fce9f1f5963890b0969f59850e270fcf9c4e138c2871385e1c3a51d933e983a62c1aedd94e242c35cf2938432f0eb429538b4eaf3e3c68e9d7f9a8e0b0f3530761acf0a1c4c5831d1cac7bb3e2dd1e7448d3932604c99126947347c41e74fe9834ac2f8e1f3d3df58e370be3c7e658d1f0ac71a3e1ea6347c278a252a1c705adb58ac35b0b1587dad62b09c3fd5d59584f57336b615e7d71e1c3cb5dab56b658ac9e12cf0f140a71d9f9f8a671b87ac533709e1d8d699586b5732c9e12cb8f0e1eecf9526e488d7274c199d3e7cf94d287c359448f86c7b5943e138e4c194a542877e7469f3d62ba1827098b5627cf9a5347c35cce0f86b9941f0944a542871ae4ebe3ef8b1c3ce4c191d62860a27098b5fdd59585f9f3ce4c19ad6aba265b0982cb8f0e1e2674893d3cc1b86959cd844dc244b3b267fce9e630bf3e7639a3e20f66b68c2c6e12cf0a110af0e9c1b367f549a3e10e35c9d767cc983cac7aa1cac48bad3a43a315ad8b2ad6270dee32ad6c271d9f32532af113746048f2ce8f2a1ca859a44491061480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(1,8458506,30,0x1021428d18a1f14f4a342dbb773ab982b09832fcebe387fabab2b09b1e1e34f94a1c4c235f2871309650e2612891c4c355c917a54c8994a1c4c234ebe387fa2871309b9f76c3ac143e13149650f86d48a1f0da9943e126e48b93024cbf3675f1c3e94aa51a16ddba4a1c4c3752950bfdd49584eaf1aac49926bcfab363c38b6c50b46487c56edcb7d2287c291448f85e8d3af8e09327eddfa522c7c38a690f85c91137ca90f8469d33366de9123e1eef487c2644be3876f1f10d3e2ec59ffa487c275f1f39d6290f84cf43e230cc89b2752ecfb7d6690f84ddba522c7c3c5a90f84499ffa487c26c9bc302cebe3e71295485128d0a1eddfb76e7cc58e2619931c4c2e488999d2c7c36cce8f844a52a143d2696261a594cbc3808a50e15e9552246f54b05e17224c1332745d8b93ffea92b08deb3a52c2ec9d5eb3a52c2ec9a50e15e951a2dc917224e99e98c576eb0a9a2614a14a8d7274c9836f8fbe38d8a165c3c73a344854a852aa5cb365e74b270cf94b247c21cfed75a4e11fb4af1785e9f5a3c691133f8dae7b08f7a35e9f3274ad9b36ecf1b225e1e36b91c23f8db4270bd1a5489312f8f9de3670bc33de8d3bc6d73987fe36bb09d1ef8f9938e8c0b746c91a9f3e7d2892286c24aa3ea9a3617a74abe38e893a3668f8d174a248a1f092a55655531f095b36532891f0dc9923e1ba54c7c2345893bc5c98f84cba30449ba36e891a0f74e50d8695d3a636126e8dba246a95d124561254ae4f159b76558916fcf9da9c5d88e312a65d18224dd1b7448d071e2a14ab752d6cc245e13055f1c3f576cd54b095cd2c444dcda5234bc236d6cc245e19ae4ea91a64c099f5719554b0956645d991aecf9b262ea5f973f6aa52f08d1675d1b7c7cabe386970f4c1c92e143a14f9f3e95ab984cac261d9b26f8e3e347c68bb8ac54ae9d32b093566c5dcba73cac36558917ff174f84c9d7461d1b7c7df1c343d30714d89261c5921448143048912346b54ad2870e1617870c13372e5ec7123e1d94387c294a8d126f6a8e1f08b252ea3870b0ba246ea50e1f0be382cd52b6a278b55131f091c544c7c2d48957c70fcfbbabca0f84edda54347c3c56a0f844bc3065e1d3894a8dbaeccdd766528d2afcebe387cd93542d112546855bbb76edaff8db1c2d48927860c9c2badaa0b85a953a6eef96d4a613af8e1a5e7d78d5e2d70a1e1c75ab5e30a0586ece7e3df0e3e57c6311df18502c3e62c0584ab922e44b93a65e1c306e34f9f75f50a1f0a86943e1ad4287c225d933667550a1f09d7c70fa52a36d5bf1f607c3e3188e9ff1e607c3e3ec0f84feac283e16a54e997870c4f9afce9fbb7d268f84fffad23e17e7cea52af2868f878a4d1f0bc3073fd691f09d764d295767cc8d5624d8bb772850b86ddaf2e60ac260c957c71f9d5e34fff7565617e7cddbb795d4a784999562578d5e7d59b163c3db9f3eeeb3283e13a94a8d0e6df1f542d70f7c7070a8d3a7aa162adddcada82c27578d54285ddba94a8dffcc82c275d0a363e74f542c5649e2d72513c2d4a91baeccff9623aec5ba146c7937c7c3be38f871a6c48b140b6ad4aa4f3189d9fa912ecef303614a1c6852aecfbc3af0a1c76649c49f3ea4ec1a5e1c19cec2384889764ca8d7e75d997c70fff74ec61feea67c265589fe7c475f9f1e983856c50b0ba53ea79b30a6128fcebe38ecc9fbbe54f3184ec4aa7605c354ec0b86760d2f0cec2a9e1e6a9d8c2444951a15e147874e3b32ecf8b4c1d70f2698b0e306ea44a93e7a50e3673c6170dd39e361aa99c6c22d6891a9c38f9f39e30b853871ef469d7c7ca853976edd9753ea17845cb8abc3ad0a2578b1e35d9b327fcd9a530ecf3aa617e7cdf9c6ca6133e2988c1d9bb5cf29862dd97b5ca13844995e2df9b0e7c7cba5434bc22e7cbd94349c2ecc9b3fb54a1b84589dae794c374ea0d857873e3c6d9da4614c2636c64530996a442d9f36794c2fcf9be36c54c265a91a7962a27849b522e8d986a14e95b376cddb33f8daa3708bff8daec23c48d6a148957c7cdbc3b7f8dae6b08f9fff1b5d847bb166df1f7874cbc3070a44a93df1fcae9cfc395d54f845ff95d3e13794f889be3e3d3072a15f1c6c50b4b9e983be3e6e7d4a94c5b54a1786ebb326fcdaa5309d2a51f1c1a983be3e2d70f4c5871a444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(1,8458520,27,0x1024c18326cddcd844dc2ecd3b267eedccd844dc2ec99e7668fd68cc1c6978550a1ce8d1ed2734bc288506d1c58dc33df0e3cfb8b1b85f1e3fa4e6978510a0c58e35289439531ae6da3873a912f0aa146b5cd12f0ce441950e14fcf3b347f547114cd1c44ad7faa25e13d7ab6b92c8e12c8831e543855aff544bc27af3cea88e17870f2a1c28a3b34cc93b3e4da953b76746bb67fd27630987c69a143858f5dd27706c3a5d38d84f693e22cd4a1c44483250ebc72b145579f5a7478d0a445cf9f3c91f14c48e2e1baf9c48f85f1e3856d9891f09d989c4582a60c1c71f9576d5dadc389c35b071384c1c441893f3c7edadb270bf3e7475dbb768e75a24e122ec99538fcf1ffedac9c2fcf9d355938850fbf3eedd9ed9a48f852850ef8b157c68e0e3d062a26923e10f29f38d270d8e58349c261f1c3c3b344d270bb266a3ca6923e10e8830a2a4653e712161b4fb071384c12b488906b175b60e270a6712161e98389c2489c2c1c4e1233b6c13867613270cf0b04e1224d1120cf8b250e54c3e3878751ce1449c245d93355be513867d65123e10e7ab7ce270d8eab609c261f1c7c58f0e9ce8f2a1c6911244185053f062f28923e10f627f32923e10e69e9c7a7cac5e51247c21f96314ea98389c239d0a7478d3d38f4f9530456853b06ec55e1cfdd955b689386d7f5b64e13ccc9135e1c74ebce2ca9385a142c88906aea389c35d53938432f0e3bfe2b270ba30f871e347254eae7449c2ec9a224bc3867e78d2f1c7ca91835a251386b6ca270d6ad6289c259f9e3e56b6d1270d699b589c258aae3cbcf8ead956b1384b3a3ca871a444910622296855a7478dbb36edda39c2893848bb2670a853f3e7cc7123e14c1838e9d51c485873a8e270bb264ad22241873f3c7cedfbb760ce9f2bc68f8531644483868f29c68f843d4da26e1b5cd4c1b84c134c1d1120cf8b0e233ecd4c2a7617850c695427616a508dad2a9d8c2f0a18444833e2c392870a54e1ea36a95d7c70b529d639cd8470987c7033e1c58a9ecd1c53afa913b08e4418a9222ec99f836b3471587a70ab3264b96314ea9844ec239e1e7a7de9538608ad0a746ce9d3e7d1bbce752384ed52a23e14a14aba3045d934c583a2243433b3e7a8d48e2cea44ec375f1c3dce752384e95ceac4488bb26ecf8e34ac7ab142c4c183266ddb576d71a66e616a518932470f2b14ecd15767c78bb56a54bff36d1c2bcf8f1d778ce94709c767c5a20c79993256a7cf44d287c2ec9873ffdd59585f9f1f767f131a3e10ef8b1ca4ec9be2c7d70f1d767f149a3e10e71d9f563d50e168831e444855d767f8cd1370f19b88e1ff8cd1c2787f19e224ec9bb3e71d8b35738d337309c6a51287b9c699b984e3528885250e88312624ca8d72602b93a460ddbb45d933f45d933472d5a953e7cc7123e10ef8e3e2c7ffb6b270bf3e3c74ebb3ea98e1f0877c58e0e563dd9f168831e253e7cfae6247c21d1061c7ed7f6d64e17e7cf22243d58b1575d9f9fc5b593847bb3e71d8b34568dfbb3e7d5e26507c251f164c1838e3879d9a767c9cfb93ee52db3512c249f1628ec98e3d3fde1f730be3c39d9338ecd1f4a1caad1ea458d72602b93ae4889320a4cb9f3e534a1f0a50a1cfd9b2c1b89b60d2b0bec1a5613fd3069584f1c3046ca122167b66943e14a143d8bcc1c69585834a070f2c1a5612298386a2b2671587a60e2b0929d84cac33c4c158490626943a12214b3d2a61e9c7e78f9d1d66cc29f7a7ca6943e10e59e9c7a54fcf95d347c3c4a68f84e262d2b668f858934c58a87a5f6689b84b3b26f4e3d2a7c70674790852275d187448d0ab366edd955b069585d1a14bc73f3c70fcadb06e184e851a6d848dc2e8d12624eee72b66e1624ce2f3e1ca9842148cafeb6cac22a5428567fce76f0b32645d1824bc3861d6617f7565615c383117461d12146a57f5b65611509d127428d1e5a15f9f3a3c6c2852ad3091c5e1bcc2471785d934c1cf9661238bc3a3071785b144c1cb1c31b6691786cffb245e13aecfb3224db163d7aedeb517fd27630b42857fb67630854c1cc1c3abc6965e7d71e1e3acba31666debdc699b985b14385bfcea9f0af0e387e749a5e1ce9486c37bfe33a709c2cbc70f1a842ba3cecf9d74608bb26689069b36cbac62a2ec99f9f3e9759b096124ec98e7e78fa50e568cfbd3d858e1f0a60c1cb0e767c9cf4a1de9f2af0a3c3c70c212214ed9b2c1b8aed2c226e1764cfd32b06e12a70c11b284885bd7af4794e347c21f4a4d070d97860a52da26e1b5cd2c1b84c136d244dc2cc9922298386b34696163b0e94cec610c4d2877850c212214b3d2a7074f94d287c2942878563fea94b0be2c73fea96309824b830e3d62f5ea37d2c23848bb277b1883967a547187a71f9e3e746df9f3af5eb3c6749b85085764c8ba3070b3a241869d767dd1e5438d2b1e285ca85665429f3d23891f0bb2698b073ffdb59385f9f1f3e574e1f0f129c3e13898b5e7a713162a1e8bb26f4a9f5a3c6861ce8f1d746091a9b3e7cface247c359448f8693b26e891a4c583077e7871f3b3e7d72943e10e7eacaa9a5612b46ac2ad44cac35b699586b5132b0bd387d3075c78b069f2b650f843d8ad850ac261e9c7e78f92284eb95b2b0bd3e54e8eb30a7d1764de953f3eb95d1f0f15ca3e13898b5e7a713162a1e8bb26f4a9f1c19d1e3ae8c3a24686d6562855a451386b6ca270d5ad5289c255f9d3e5892e0cb8f0eb3fdb59385f9f3ae8c3a246aad6ae2b32b0a9585d1a3052b971072ab4e8d1e2a6c2852a2d1752387c3b3a90f84f262cecf930f3e548e1f0ed2a43e13c98b07bcf4e58cd848ec261e9c4c1cb3b26fcf1f2a3a7cfa92387c2ec9a62c1dd1e1cecf9a2418eab1ea46ab142d08542444ca852e542b97ae362858ef19b8ce1ff8cc1c3ff19db842bd2af469d3819d9f747870f74625cab9c6788e393aecfba3c387b93045d93246a7cf34ac53d2870af4e9f1b7af5ea59d69158493b2658e3f3a7ffbab2b0bf3e787df9f79e9c1a7695ecdf48ac2f4e9ccd238ac39c491584316cdf48ac2e4e9124ec99f851ba48a1f0879f3e998a1f0877c706be3e5a6f549a5611ae4eb9226092e0c7a15e8cbc39fbd36eb8b2a5616850aa12216ba4d2b0d74ce5610abc38dff8acac2e4c3d1a74e4dae748ac2ec9a122bc3855e35f9d3e5892e0cb8f0f1d4a15cbd3d3075c3c73b3ee489dbf756e158570e1f3eeacf2b0ae1c3de8d7244ebb3e703167479d18764dd12342a95e9bfe74a584eff9d29611e7a6cd9f3e99921f0a60c39c984a543853b0a5674ce9614c1c7363c1958a1e5a6a10ae4e9124ec9bb3f4a94b1674a46e1bdfe74a584f3d38e4c3d2a7652f1cac50f2d9d388892764dd9f1aecd0bab3654a850b3c6b570bb264971e0c39d9f355ab8b1ad52b0f18d6ae134e4c14c6bc44c50f2a842a91ae4ea122a45893280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(1,8421406,18,0x102850b166de75225e15028589356ade74a45e1502458a976ee66fb8ce17a74e2818a873a3c7c5675525e154285dbb99bee3585f1e38a06291ae4e9f502948b1268cd8cd1c562ce6e248e17479a1650304b53a70aba146b3512470e6962b59b89238540c14d8f163976ef19d28e11ae8f1c767dd0a762cd4dce994dc235a852ae4eb91264dd8b362cead288e17879a953aa061c645940a126ad58b5b32a2585e1d6c58f2818714091572ef7b3ea613e7a6cb50bc42d40a192f5a54370a8182a95310b1baa9882b91276ff7c3ea613f3b8d941b0867c39e0c7429f1f3d378d54170857a35e0c7225e9f7878e9c6458d312a6599b26508ca9726c60e370f56306e13d636c1d86e30a24761b2660ec2d8316287fab1b630bf3e78ed96d244dc2cc991fec6cec2f4fbc3c74e0da136ca4e370f56526e13c35c9d28e0e392264d8eb53b648b1b0b62c1add9b753ec1786a6122f0be2c75f1c3e449cda1e5549784a39227692f10d7070c8e3d4734912f091b34685ef3a60bc279e1c2854ebb3ecc893ce948bc2ec999362e5ce747aa2f10e16e8db8326940c502940930224489162cba366ac5bc6b4cac24eb2b156e144e1727560d5c7871bb573261585e1d5c38f291aacd8b3972b5ee2e7c6c27d70e0c71d1e6459d1b644cd19605181118284b03080410),(1,8421646,20,0x1029d9a34acc4896d661386da8c270ab142d68d1819a853ad0e1a6858a89b54ad448975661586ea4c2b0ab122d70e1815b063cd0e342a5855cb93227fc6b4e10af4a8d7224f1dbb72ef18d2ce1ff8c6bc2246ba14d0b1e2b7af71954d61ff8cabc22873912d0a96ffce0cc3ff9c53846ba14e449e3a32adde2964dc37960e7878644ae7185c35b8d0d878dab1b09ee2caeac23b8af10a0e1968c12342d69913fe35170851cf46bc18e44867878eb42cd0a9c767dd8b3464dd9b5c658a784d629e22a66cd9b595699384d564e2151168c5a146da5629d9a767c59d136b1ad32b0bb1629d9a326c9b030c093022426c58d36850612c4c247138766122709e2753071385d0a34e4c9824d489d68707342c544ce8d3a850611c4c226958756112b09d274b069585c8932e8d1822d891e6871a152c2a850b1735b29370b52ae449d32488dcab63089b86ed94a86e17c58f992364ac1b86a94e370ba146b6b25370926858a9ea346ca53370b9364eca4d2f0b9362ccd8c226e172648d92b06e17a64a9da342c9584b0b42c48ad8c226e1d6c611c276c958370b53a548d9530761b2b609c2a858a3556c95537095724548b7274c893142ad07860e92ad41e183d9d892386c37159c2c44dc262c70e370ed6246e17c68f7b63e6e13ea45b930644eb6248e1d6c44dc3ad889d85e1e1269e187a64eb3364c9116859a1538386a419366cc9cf0f1ca146839306494c8923e172648cc3e22c3a650958247c2e4c986a447343854e899d3a851952287c2e8d13254a83a306a548a1f0ba34488d0a12b050f85d1a3045b126870b1e1564d28f8474a3e22a3520c0e903240a80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(1,8421658,17,0x40a142952bb76ecafb09e19534ac05847572b06e1ad8c42453b166e795f630b63c1a5631073ed428d2bab0a2385a953b6aeddb1f611c2f060d3e6de1e7875a15396ad5da58513c235e1c14e44b60c79c9d726d895324cb14313a54eb0c1988c2f13912e4d993162a66c22661644cb79830661294b06178548932606d07851e18383059eb562c5aa19d891d85e0c28f8b1e7274e19664cddab75308978582f154a9850bc2504b22c4c59ecd8c4cc99bb56df1f3d9a38b36113b0f59b08e13dce6c2384e95664cd9cb52e6d549c5e1a5830bc2f0e0c0b4978868b7224f3936e4e99303910a4418950a176edd95f698c32bec2985f163d2bec2385d937478dca3e2958507c298b060e7da851a575614470b52a7675951c1619b654713844d954e7614c1ecab10b4c586861cf063c3af0f1c9736aa4c2f08ca4bc4345b912e4eb838e4d99305274ea11b350c1f0bc399a888f85a950a1ca3a3030f5bb72f3a9f3b0be3ce4e893e66a2f16751c5e1a0e8c1ea9444bc39d4717876cea2f09e9a52c7c21da856a74a94122c7322d5a766762a9444ec39d4a1d866d751c4e112b06b50a71a9d2b9d58858c1ce8c146459d1e3688332264a8509d79f3316afa86616a54ed67d650cc32beb1985a852a5bc7d8330b932b44caf983e10eb429d1a7de1c18e8f3a366150e542ca220c8890a340a142b972e5c662b165d1b35fdd49985e9f32b44ad0a3570e1878edaa56b4bab2b0ffa5c5617c7c59b2c7ab71a38b618bc68b0f843eba2c2e10bc68d2d87fe345b09b7a7c69de34696c3c699ad84db12654b52e2e4c6c24dd1b7c58f52e34696c3c699ad84dbe3c598936254c9a9b3b98ab262c1c2d8e621b6a4d95b84e112a85f1638d61726cc9ab5c58e35878b2b7309b7a7d50b34f4abd3234eae18b8f0e38c0c30282832004c0910)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(1,8487178,30,0x1021428d18a1f15c60a1c4c26342871309cb172e30a1f0dd2943e11a74cdcc143e131a5c50f84e0c1732effa143e13af8fddff4287c275f1f1694a9c4a3520c0a1db142d1921f14d9b52548713095d94487c3b4a90f84a94b121c4c2f0a1c3a26c9521f08d2752eff6243e13af8fddfec487c275f1f2671295485128d0a1ee5bb76ee754b05e17224e99262ee7fd623a6df1f30f8e36285970c1ce8d121532a5c9e5786c2f4fff2bc3e17a7c39d2a3614ae369c6c2e8c1a25174ba71b095bac9c6c234542952b8d8b1f0ba362dd18344a6cdab72248f85c9923a5d28f84abc3024edd64a3e11a2839c854ae9d32b0dd5ce561364e95d3a6561fee9cac2ecf9b262ee3a30f8e1a14d89260e5a14ada748bc3b673a584ded3a45e1ff69d2c2ecf9b262ee3a30f8e1a24b85260e98b0e485120c481430489122468d6983070b098c8c1c2c26ac5ab9e307c2a1838b86b30a1f0bb1654fdd6983e13a6ccdcc183e13195c60f84d0a6c4aedda54307c2656897c68fad3a94ab624343968ca1838b86edda5f507c34a83858695121f092764cdd2a6216656897c68fad3a36eddc54307c265a917c68fb53a946950f6ad7fe3016136f8f987c69b122cb850e7870a0c0b2ad52b4f318a23c28f061c7664c3b3e4cd8b8932644e369c6c3778d9a530ffc6ca6136652950e146bc3af8fbc3070a54a9138ba71b0dde2e68cc3ff171984d994a343852af0ebe3ef0c1cdae50cc2f0e14186a244956ad5d3b06617870c1b1795d39985f1c341530718d8a16891295ab5b4ec2985e1c306c9ed54ea617c70d054c1ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(1,8487192,27,0x4093060c9b54b3ad6470e75b68e1ceb44ac2f871f3c5910615778cda470ffc668e13dc675a38451c767cd4ab5fe6da386a66a6228f8e3e2c7cf0ebbc6788e3b3e69106442895abb6bfe2b2b0f16566e158307220c78e0a7669992767c9d6d339d6c259a94b571a94e27c471d9f34885064a1ee71a673e138d4a220c943a214498932ae4e8d0ae4c1133062c5247c52ab4491f0e55923e12698b22246930e0c1ca91a346ed9609c52ab7d8270be3c38e187668fdcb6b609c2634b6b2709c6a52d2710c3a549d70a24e1b55c2c1384c655c24e134cc91322160e75a24e1b5cd6c1384c655a24e1bb956a93872ac90b0decaba89c238314ff2ac9c278e15e72ac9c2772ad1270ddcab549c2d0a1c2bce559384e96767cd33244c8ddbb3bfb2b2709eb2b9c9c29438e385674aae77c9c371d187c70f1aa35c2893848a52a1c356f9c4e1b1656c1384c3e347ab7ce270be3c7071f5a3169d0a360d1baecf93b52ad675b64e1ceb489c2f8b1fff1ac9c2ecf933c3910625778ada270ffc564e13dc675938491c767dd933456e4ab2b70ec3ff165785f1f3c3a8fbc595e12aec99a38b460d72742b930e4899a55b6b1586756b18561ad6c569e18287061ffeb6cac35b651386e5d59856118e48b93065f9d7c70f9ead6c569b616270b93260a7f5ccde17c7cf573620e38b41ad3289c36bfad32b0bb3e79c983216b2714e8d59448f843e55944e12c7a2c6cab289c25969d2b58f883ad0a306b932460d64e2b2b4c9c2b460db5738b2b4f09c5c31c9d767cf3930642d64e2b15b188c595e23916c56c6230b0e2d3a56b1f1075a1460d726488e275a756b62cab58cc3c655ad84e3a30506655e22659d1e5438d22248830a13060c9bb65847152cdf611c2f8f163861d9a3f735cd847098d73b11c2735471145a30ed6ce7591c259a94ce744bc2885064a1da9d2b9a38b39d12f0a50ed4e95442895ab576ed8c1a5e17830e15ff960bc274f18bd7636994eb616a50b250e56b6b92c8e12dfeb88a2d18d4a9d3ca87220c29d9f76699922636d5aa576ef1a66b616850e15ff3a51c3fe74cf852872a34b220ca871e7275d9f14e4c3b356b344b170ddff8ccbc270aff9d25e11a8831e7275d9f7261d9a442893b2664885a3068dab576eff6309e15a30e0dff9613c274f18bd7635954e7615a307250e3675b51c4e11dfdb8863528b469d3cc8b220c48a85767dd9a276b9cd847098bbce752384ebb3e6ad739b08e1319d489386ece9d7b3caa470960cb428cff3a91c278e0de73a91c2773a91270ddb2ac4b061c1bce752384e8e767cd15cd1c562d4ed33491c3a6788b3c28f0e8ccea491c2f8b0e3c739cd8470989ce8f675621ce8c1a2a88312b576eddb5ff363185e0c3c70a8db5ff388f1d767cc3b34cc913236a0d1bb6a7719da66119ff19d5847220c78e150aa46b93aecf927261d9a764dc9132ac509160a542852acc9b3fe6da586a66a6228f4e3d2a7ce8d4215993237b8cd94b0ffc669613a71d9fbdc6788e3b3e45d933366e3629f71a6785b1438ecf99b9c699cf84e3628842a60e459132ce8f0e0ce8c123526cd9ad8281c2e8d183b4acc2a5fe75b7873ad6470e75a88e128f4e3d2a7dd1e2c18eba306ab6d22b0ba344a15234ac57566958465ebcf4e1fbab6cac2fcf9e3a5acacd2b0ae183acdeff2acac25bfb2b370ae1839d1e767ceba30683312acc91323668c68565739585d1a24b460eb35cec1585d1a30b46064a1c99d4a550910a36952857ae2e183b8ad92b0ffc565613bf716578570c1c703167479d9f7460d675a4561746895eff1acac27b1ad32b0e35940e1bb8d749584685ff1acac2749635a6561c6b48ac37b1ad52b0b42870b758d65613dfe359584e922a39d9f76689d2bb373ae93708d4215d1e38c4ab93aecfb9306b3ad22b0ba3449893226454a850a559a3fe75b7873ace270db5984e118f4e3d1a7cadeff8ac9c3c5959d8560c1a71916767c99db9656e1d86ae78d6ae12a30e393aa46bb3eec9994245d1e1c19085746091aa35b6a93866d6a984e1ad5c565e18287061ffeb6c9c35b651386e5b5984e118e893a3069f9e7a70f9dad5c565b6152b0ba3460a7f5cade17a7ced72e20e34ac2ad3289c367fad3270bb3e75d18341ab2b14d8b59448f843e35944e12a762e35944e12b58f883ae0c3073a344a156562b2b4cac2b860eb3738b2b4f09c5a31d1e767ceba3068356562b15b188c595e2391ac56c6230b0e2e3c5ab1f1075c1860e746890d27566d6ae2c6b54cc3c635ab84e3930506635e22655c9d5234ca1228428a130a14ab39b091784c674a45e1339ce917853076c78b66962ce748bc2983b63c588d9b37af58c1c5e17830e16ffa60bc278ebb3e61d99664498eb2e8c3b33666ff9985e1ff3a8bc23867f9d25e11a842ba3c75d9f7461d9922ec99a241acd9a5d66c258495efd8c479d9f2676cde9b7bfd2c630960bfd94b18468ea2ec9bd2af469f7851e0c7878e9c7468c52b37a1529bc677198467fc674e11a5831c5439d1e3aecfba306b34b158b3374cd2470e99e22af0a3c3c333a52470bd2a34e9ceb3612c260b3a344aedabd4b9d185b0967850e18a50a6dd49a5611bfdd8863628b87062c78ebb3ec4abb34cc91342148d2bdd674a584f4dbb9e34a584a85ff3a52c274b52962ce948ac37aca712c18707759d29613dfe74a584e961aecfcd42173a710d7275d9f7260892764dd9a322a142a32a6e6daa961cdf552c27d71e197af3d387f6cdb4b0bf3e78ee73aa9616c513076c78b0eb37af71a66ae16850e16ff3a92c3fe754f853072c39d1e767ceba3068acabb7a2e98ceae16c50aa60e5aaed8aa9612bfed88a2e18d8b1e3aecf8e76689920ca46a10a848a932ac5091680101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(1,536903710,25,0x1024489162d5abab64ac2c0892b56b26158548d6051811242d70e3d5958ad56e144e1583581424e48ae3c3958b3672e5eada30ac2c091629c56c95878ada2b0b02444e56bab30ac2f0e14caeacac25aeaca1b0e57565612c19d123d72b57334ce12cc093022538b6b270ac1a717065c7875cbd95ad19858122c52b7975a6612995d69984b5c6620ce891eb4cc4178b59330f16b466160488f175a6613dc5ac99878b5a330b024478bad3309e0a7148d54385d3bd597061dfe559587fcab9b0ae0c38b3a3cecf97764dd12724558b366860a135a954adfe2f2787fc711b6e7cb95267ad48917af53ae658ac2ec5b72a5dd933eb830e1829c89374eae29e22bfe58a785b9f6e54b939123ab8c2b0ae1c30539126cf1670718146049c1a6044c10a142858b56add2ca45e116a048a3d9a892386bd7ce5487c21da85762cfb9125734b1173672d58af69f6544b0a81228f9c3cc4ab32eccd93af5ebcafa43e10ed42d77d4487c21da857c39d0a7c70f1f2b9a892385a952f5df5314b98a46a81826a7d42f08b7c39d0a3c7ebf7c3ea613e71895665c9d7767f3512470b52a5d993366ac5aaf9be92384fb3266da15397ebccfa23e10f725be5e216a05281231a1c2a7ebcecea98ec239d0a7225a1c2aecf9b644cd360cd8f362e58a12232ed5a9936aa522f0d54b25e1aa92c5c3552917858932a45b142c147525e21a48f0ba142f79d289613d3a65123b0de99f48ec27cab62ed830e6c78b4abdd3ca2585b163cecfb32e39d8b2650939226dc1c503140a70694093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(1,536969230,6,0x40891264ea0c2e1995ebe33be3619df4c6c38ce68d8652916a05097668dbc3078fe236232d48931a5671b117995ebde9cfb8a0d85418146af3b346ed5cfa8361152ab50a1b08a762dd9936f8d3c3078f934a546a72e1ce5cbd52870b86a50e370a8123540a3462e5e993a870d852871aa051a30d4b95b56ad5e7d448ec2fa470d85f6d23b0be91c5e116946872bb6691d84b9f5025c19bd25f48e3708d762d4097064fb32e4cd9231c54e1d85c18356ad56e36961adf712c39d6e2584b9f502550bbd659915025d993eccb933649418546851c993a830b86bd7b56b67d44b0923163c614370a81261d99762cd937c68f879d4c49c3971b32bd7c67506c2d48937c68fa50e35a972b6abbe3f6abed3a4361ff6c52c2cc8a51a1cabe3e6c9ed3e24e1cb927861f1a38b851e1d3275a9dc185c34ebf193ee613e6c3cce3270dc2a048d266941814d0a9caf94e70b86d28302aa9ce170aa14689dcb595539d84d281461a1c2a9838e6c49b1e6c5cb140b6a55ab572458d85b16246c59ebd729de934f27da470911aec5bb327cde4d62bcecf9b26d8bb62450b5993c5458d86cf15225e122ec996767c5ac1a6f81b15e7da646c2ecd9f0f12d71a670d7e34b5cc257fe2d73097764dd9f762cd85e1ac55da15767db17764dd8b36d89142cb06993953cb941b094a75226574e361caeb4cc2946870a55f1f37522657349e19395d38d852871aec5bb326df1f0a549b62ed8936285acc9baa2c6c22d60d37138bad1b0855834cbc28f8b1c3c6ad5c9726f574c1dd936c5cb3b3e6560d375178af574c1dd936c5cb3b3eb06bb326c59434b8f2c383941850294091822448913265eace891abab34ac373069585499566c5ba347aae93b86e14c1db1e2fa4aa9b8749e5370974c1ca961a72e56ad3b8ba58677dc4b0e73b8961367ef4efb89613eccd9374689174c1ce2e3c98b0e3090a0a12902a41880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(1,536903962,24,0x40a142952ad5fc7d44f09f746fc6144f0b132e8d957870f5eadacefa985b870c7e779b6aa610de6b52984778a6218e851ed54c416b6ad288e1442833832f0f1c666da952e4cd52b5e30a2785e1c3dcb0a2386d72c2c8e1441853c3c71c99376adeefb09e13e7af73bbec613f1d81f1076c18f72c62126da8568718992b69b1e666da952e4e75531c1611d3af78fac6617d444cc2d4ab7265cfaa16e8d8c543854ebde3ed1985f511330bec226617264abb266cfa60ed8b8c4c3910a0d4ebfdcbe8e13e6e7593227611cd83177832fe4fa68e13f3aca913b08e7429d9f373ac9913b08e6c19b9f666cbbc184dc196854e4ea7926605849ba36f8fb62e31f0e7429b067870f1a2c508cead7ab5eb59d891d85993367cbbc1870a0e8d2a778f30661787060b0f52b54a19d891d859932254bbc1873c6143b0f8a62f18c5e30a2587cc5853093f36614c25fcc1853091325463c385071eb56e9dba92a97d82f0b9122cabe38d8a1922f871f3d3abd78efaca9d8667d83b0b43853399f3b0917d654ec333ec1d85a1c299ccf9d8488c0a54fcc3e298ec533070f86658e1f0bc28706050e3a8739b08e172648b62878dceb541b1499844ec2e4c913639b1e2ec89969d5ab5bb753ea1d85c1c327ea2f154762a9438bc2f0e0c122dd1b644cb941ce8f322c6910a4418902850a9567478d52aba62aa784adabd7aaffa4e2e10a983b832707373e6db1e6e54b93a77df4f11fbd6d50b1cdcfb72a5c9ba36e0cb838e8f1a2cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(1,536969242,6,0x10214a956922f15a506049eb57ac48e2f09c5031409315ebd7b1d309178540930ecc950ef8e1ffd2c4fcf975c30f1b172ad5ab36df6122f0be387d997233522c6170d2f245e1a5f48bc27c3ed4a45e12e1692f10d7070c985c32d283024f5eaf5ffc522f0d8ff1b12c27141812eccb322543ae1879d9f665cd8b263a75eb32af3b3e2cdcae292c6c22cca8127141819738b1c3b09cb92ea50e2f08b5025c19746ca383862e5e7d4c55dd9337b3ed29876cd44b0b3266cb9fbd2df2f10b92ec5bb32ec99b9d4486c2dc3b50adc9973e5560d5024a2c38a0c0c1d2acd2c963613333848b1b0d9af5e52c71b0f16963610a1cab32e449be3e7148d5031499122ee57af5f6c544f0d9b7b54a1784589238b2a2785891321ca93d94c5676c59530996a45a852a5df1f28f8e2e1839d1b7460f1a956ae6963876138a06181d3ae57aba5ae0b8560d0a1f8d1c6b0cae3470bc22cdf1a6232a049538a0c0caf72e283032bfda623e70aa60e3991334d8a363cd8b962572f5abda44fb984fe8e622ad8bb62848b1cb132ea4d2b0d26e2b8f2868d85b16281458d334ae8921b092a5a5ce2787fd2e730be3e6c9b62ed8a362458e1eb37265d4b26e11ae891ee19c5c398b87191b0f0e34ce16c48b14e2e646c2f8b1e2270cdc93656e1b846ba254b8731576855d9f6c5ca16764dd123271d1e36a859ab96ad595c4e6136a859238b8f2a343941850314091422448912ad2e3c3a55eacf0a1cf2e30bc2e8dbc387a9d7767cde56ce661ca760cc2a4c8d8b474ca74709152646e53b45e1e74ca7c26db9f7064a9c6c52d9f12d1a15b1e2e983e49e2e724cbc2e4c91ca768bc2d8f174c1dd9b26585d6ad17c9d7530cefb4a61f275d4c2ec99b3e36f4efb4a61e67614c2e4c9b6a45b933e55e1c296cf8968d0a983975c793161c68c2224304a21480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(1,536903964,24,0x102850a3469d7aeaa4383852850eec59f7224ddbb6ca45838548916dc39f614481c37af676240e1783073b16dc39f39b6690384f39126da852e64ad5a37bc6144b09eaf5af57b1f512c27d28d78307060ef0f1c4224c85b2c2a9a585085137b17d34b09f6144d2c2f0e1e337ba6144b09ebd7ab58fb0961783030e3ef0f1cbdff58a584f3b3eec5b91264d95a37b66144b09ebd7ad58fa8961783050e3ef0f1c337adffb629613279b9f6e1da852accd9727469d1bd7aa7d44b08e6a14f952ee0e19b346fd67d54c6c353eaa7847063f7addeb2a38bc2f06370e3859c6e7cba10a544de9756f7753ea613e5d08513529885cbbd8d4fa984fa91a84289c6a50bc22ca8e7070c937429d1b7478d51a746f5e99f612c239c893e64db43856ad1bf69f6532b0ccfb29e11c28fdeaf7ac98e1f0bc18ec58e0e71d9f36844990b7a3d9bdbccfb184f9b42242ccc620f1ef6333ec613e946a1121719981f0873239a1c2a4e9ba36c899a6c19b1e6c5cb142552a55a19b092386dfd9be8e13ed8f1acd8491c2e8d1b664c9172c7185315ebcfa98b97d85309bd5f614c3ceac2984d973e3a94b50bc42dd0a26e8dba2478d5ebcfb18b97d85309ba4dc9b6245cf8ea51d81f1076c189b62ed891ea7cb0a2384de4c289e1e72614c26c9eac288e1d72614c24db062f830a23859136c5c953c98513c24dd1b6c5db123c68b4d9d3ac50d1b0d8c1a561bef9b88fba3669b126c5cb0a0d61b8870d7831e1e3852dd3b76df2f13a3c7dd0a1648d52e73612c24a95093ccac1b846f35305e116e853438e8f142ce891a3742ddbb79d491785b963ee850b35ce6c2585d1a3649a942ec4995a75ead7af84cf8f84fb60c1ca16254aa678289612952ddba5f48bc22db066e1cf9c6c79b142c4aa52cf0512c24a2eb4a86e11bacca0f843b60cd8f362458a383868bb126e4db12a65089421488183068d1ab52d653a62e16e1db9f3c59c1c2e4dc9b7068cd1ad5ab4e362fe74c6c3fcf88db73e38f066e1cbe992a9e16e5cb13a75b2c554f096adfe2f2785b9f7070f372c5c9b936e0d192ac0a3024242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(1,536969244,30,0x1020c19326d4cb56d22f13e2c7cb1713c9162e138b1c5c298316a9f2c5c27c3b32ec4a932439c1c5030c715325e17060d5aff348bc249d93767dc987668dccb5c3291787864b170b12a4c957afff1a3985a940e575cd1170b52a5dd93767cdaa3471418543940c142ccce9cd185c35ebd69df346c2ccdb1324899f6a50ace3622f39a30b8749cd1b0956c51b126c5cb57af2e4bb326df34b1b0bb362c99faf69f611370f2c226e1374dc9b3261f1a7c70fcac9334bc3fe469785d9f362ee649a26e1746dc1930f8e1a26d893628593974a543869362cd8da26e1fec44dc35ffcac370964a1cab3244ec6d1370b3265ebbe2cfcbd77c592876a5cabb267cd9c54685dcd54345c3abca1b875511370beca86e1766c99f0faa988beaca86e1d5444dc3ae4a1b8499bd7250dc269b126c5db062cd4a94e2c34ac3c5949b845f16326e1746d50b3470ca8302a4cbb962869185a9528e4c1b33654697845c9b9ad8a1b85a9528b832a3465418542c55ab12348c24adffcd86e136e0c9893c58c9b878b2b3709b32a85ae0ca0c0a7c69f167c7ce0eb126cff5225e1764dd9f362cd4ab5fd2f1785d9f362e5d7ae94395e35cd1c2d4a977449d93767cdf15525e11668ca830b0e2814b070c1a442ce992ae2836282f2868d85444d1b0bea1a361766c99f6a5c8d9ae7506c26da976a44295a2a2389444d1b0c2a223610a4c8caa1a3614a14a876c58a29326948b1b2ad5aa39a488d848fef24361767d99126d8b1236a4ca91a2ebffc4e3612ef8fd7af67fe2b1b0bb166edf151636117ff3c0d84d912a4edf15163611707fe781b0914e15d12365df1f0ef8b70362b75f16531b0b122562b72a9c29727ff158d84dbe3e1df16523548b3268e06b962d41b56d6a2585b162415c915234da91666bdbff8a94c267f5311b2f5ebdba99513c2c4899feba94c26c987b7ff152984cff5d4a61365cabe3ef8b54a62b3528897862d4a163e10e4da976a148d7764ffab1173655f1f7c59499523459a296ad57fd2c45e0ff6d89610acc8b32e4cdbe3ef8b12b5fd95b785f1f36a4ca91635f1a3839418503140a12224489173061585d1a7870c48b9830ac2e8d3c386032e1c3054c9132455add68aa5849157851f165c19d1a307050e9523cb58330a932605c58d1eeb55330b6285cb15bad307c21ee331061522add6aa6612af0a55bad54cc255e140c29e183922af96aa6612be5aa1987cb58330f98da6613254a3c38617065c2870c912a44ab6f8fba366961c303865bb2e8c1ab1cd6c1584c3a346c52916a4c8d42450851280401)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(1,536969496,26,0x102b56ad7a75eb365f694470b52a444f0d6233478cda470917665d93367de1818722c16a44ad53a82e16a542a60e38a170d5ab469de2860585e1c181ffa940b0be3f05a916a14abe3838a17ad4ebd3af5e0d68923e1762c4bb321da852a44f9b83068a898c2e1af93ea2784f87336726144f0bc386319d31b0e58da9e14a343992a242d7c9f513c27e0d7c9f4c6c27f24c91f0d49963e1161c4b132d4295235ebc9ff2ac9c225d99762c395767cd93294eddb83397893870bc54d1785c98122ccd4db5511c2520c59d1246c33a258d845f13b4361726148b32344b70ed42b52855f1c3e468c1a306b9d71b0a70e14abb1624cfe8e283ff39a3844b50a57fe337b0ffc6238ec5b912648ba30fcf9b8394e98d853870b160c5b7954897845ffc64d61726148b32344879d7185c29c385ff29c6c2dc3b50a548c56e5729c6170b72a15b873f07fcab270bb1625d996645d9f364cbd7b7fe554f849c1febaa7c227f9f105365df1faffd539787fab11b2ef8f8b4c1d70c7c707063d4e9d7af32c385853060e564d6fa24e112ec5c9adf449c225d8b2aecc9faf5f29870b0a60c1dd187c70abe1cf8f9e226e9dbc9f691c27ee64d288e16a54a70d623866de4fb48e13f2f2a9a2f08b7224c98b76f2a8b0b08b32f87360cf8f9e233aa98e0b08e83fe794f848de9dfe994f85b1418702a60e98706a3272ad12708976648b72aec59f9dfe46058463e38f87360cf8f9e365f24f15fc9fc47e764998161195ede55265e116c4cb628553070cf8e3e1cf8f9e23272271655a64e1e72ac9c247fcab2709e1a25d99767dd8b371729c50b0e53e20c15b876e54b932d5abd3af1ab4e7d4307c231f1c2959a940a1ca917c38fba367a75b9753e71386b54fa876182d4295cea7cec244a56a9f50ec305a852b9d4f9d84894186449fa8bc551d8ab54a1c5e1b6a38bc2b069c283048b1d1a741839da60f8488992617885da66212160c1cd1307c3c6660f84c91132ecd2c985e1322d6890a36ddbff8a8bc22ccbe3e70607b75178adffc545e132245be3e39d183d3a8c1acd4a052b99d8ab54a227616a54a0cceac42c88e7478d97644d1066458956ad1ab5ba3aa888f8755310522dcabe387ffc9e530ffc64a6138dcab73e4dd18281cbba367a9d3b76e2cefa22e10adc3b72af8f1f3244bc19379d9f9d260f1956b61e33cabc25dd9f0a3461c7260c919d472ad127091e32accc3c5788e392265d181825d1e373afe4fe23f7a2db3982e183ae538b848ad12342b72adc39c6e7cb8cb79278abe53263e10ec4a918bc6538b842b72ad8a370e5df1c7460cbe3e7a4bb33957884ba3c6c996542d50e4419112140a142bd3a55e7c6c53be58d84bbb367c5cabcf9789f2c71b0a10a25f48b1b0b7265dd9b3e2c38c395abd7af2be90f84fa50a1cadfaafa898d85f5317cfa89e1381c2d9c5f553c284289c5fc464ad796f97885a112c4c874215895227ebdeb3c635ab85085762c4ba3071d992acc8bb3e6c994b76eaa522f099b6a4c891746aecfa896128fae90d853870a6677d21b0b70e565d4fa45e116844a10a44fd9a39ce90d87fce54b0b73e1d0852a27fe334b0bb3e65d185d2446c32654913708da9244bc22c3dcd33712c271a942bc66ba585d9f762d89532e8c211284291377aacb9cbc42d0894e1c2ceba8361e36694c366ded5285e11624c62d32a617060c879d7506c29c3852966cdbaa72c6c2dc3a10a2c498e31c4e0c192a72acefa8361292e72f10b42242b70edca9f664599b265c74ab34b258d84cd94245499122ee57afb62a27858912a4f653159db1654c265a916a14a977c7ca2e18f8e0e7461d1b3d2a75f7cbc54d091127ef57afa4aa8f852850e54e3b3e6c60baf72e57a7f68fab85085227dd1b3032bfda623e70aa60e39b14644db176c78b06250a9564c6c55acdcca636132e8c14b93c4303d7b9f4c6c27d89522e8dae1c7ab5e9df506c2dcace3620adc39fbd3bea0d85b876e54fcd9d4185c2d4aa70e16cad44f0e36569e12a848a10a26c371593e24a1c2d95a66e142450851234e2e18a858e2932e9cd1b08de2e9c6c271d18b86c43271b105fee4c6c36508962648ba31fdc98d86ca112c4c9174606372a9c2b73e1d70e3d7acba317b8b2b730ae1871d1812a85bb32cc88e767dd1e365c9d3a75ebbe8943e1762cf87af5be50d85d8b3f26f38b2a3e16850e3b3e2e53715d29a3e11834395aeecfb12a65d184225085226efbe9e2c9f593c393ed2785f6144f0fd93e9e13860a2112c4ca10ac4a913f956995872aca1b0e55943e10e842b12a45d1876672ad32b0a12225d8b767cd93a76edbe8963616e1cf8b8b4ce68d846dbbce34c9785c18382db9f0e66db73ec4c95422508523728e99b88e123ff1a3985d9f33ff1a3985b9f2a71d18375729ca1b0e539636116844b132dcfb33646f6994e36138dcfa12215b876e549b6285efd3fb27d3c24cfdce2cadcc271d18a7571ad54f09526848a10a24ddcd2c9dcc271b14b9a593b984e3628848a11214bae18a85a60e3a9dc7461b14b93c431f1caad8a210ac4a9126e8dbe3ed8bae1c78b068d5a356b76f87d44b099e1f512c271b953f7adf0ce2e31ad9c2258913271b9f2650397542c75eb365091137b889f1b09f3272e71644e6138b862a163835fa766af0fb2a6129c3f88e312a65089421489fb9474cdc47091e1cc51b8d1c2b0d2e325e152245b73e1fee347308e1866df1a6232dcf9538d8a360c5d9132ce8c3a3ce8d921480101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(1,1610612766,24,0x1029d3a34a448ab27ce8c2b0f532c5615c1872d1e37ce8c170ffe754e11aac7bb3e2c28c70705391259c1a334a448ad2bce4c270f32aa4e15a146ae1e3bce4c1b0ffe735611cac7bb3e2c30c70704ba14e0c9a9f3e7c890ac50991ff9d698551a15ff9ce985499123070d16dc3ffa36c6191ff3a65844ba146a47fd698e114e44b83465b871edcfcf9f3f4b1c6f0ac183868b6e1ffd310f6e7dc1a7064e162a6cbd5ab52b499c9185c22654e50c2e1153b830b8560c1c3671714ee0c2e15a316891a3d3870ce0d3832727ff94e2e11edcfcf9f92658b86de58a62e1322a47fd642e115ff390b844bb326c70bff29c5c23db9f1b90b8accf6932c5c33150e14b460b5a3c4cf762ffcb10f36dcf8d7071c1934dc3960a5eb62b2a9e12d5a7ff8ce3611edcfcf9f8a658d86de58a6361342647fd6236115ff388d844bb346c68bff19c6c23db9f1c19b876e58be29e2b56eb623626532c6c33148d12b862e1e383370e2db9f14dcb179123ceb12b08c762c539126dc1c7068c9526c0a3024c0890972e4caa1426d1f3a512c3d4c91d85b062cd4b95f3a505c3ff9d6384ab32eecf930a51c1c24e488e7068ccaa142752f39511c3cca89b85a852ad8b96f39506c3ff9ce584b332eecf930c51c1c22e8938326abd7af42833244687fe75661646897fe7366162648942c549af0ffd8db18687fcd956122e891aa1ff56538493922e0d195e1cbaf3f6378abd7d2c71bc2d0a162a4d787fecc45d79f7069c19383869b1f366cc9d46744617091a53a430b8494ee0c2e16850b159c5c53b830b85a946a44a974e1c33834e0c9caffd538b84baf3f5ebd49962e1b755258b84c92a1ff550b8497fcd42e122ecc9b2c4ffaa7170975e7cad42e2b352258b85a4cb170d46458935284da97235dd93feac45cdaf3e55c1c7064d2f0e3828f9d49c6978474eaffd338d84baf3f5ebd2996361b755258d84d11a1ff548d8497fcd236122ecd1b2a4ffa671b0975e7cb065e1d78e1f4978ad5b9d48d8994cb1b0d462548b628d8b960cbc3935e7c92f1c3e850f3aa52c251d9324e489b7071c1a32345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(1,1610613018,20,0x102850a54a9d7975e4af1a1c7f28e212ec59f742bce58470b438e85157264ddb8f6e2af1a2c7b70e7f9d734709bd51c417cd54470b838e4d996c19a952e68b56af4a74caebcf8d1fe298864eaed289a385d9b3e9c28f7831c19389872214683868f1ebbeb262e1d56445c2e4c9b3f5e73eb262e1d6b585c26d6895e2c52d18bc71f1a3c2ccb0e1619cb2860f85e1c19accb0f8428a9cb2860585e1c1932c995858593470d332c9e15624caf3e2eb9962b0ab166f29964f0ba366850f987c5accb0f842ccb268e1b794cb2784d19e66591c2e4c9b5e3578b5e7c78e0f5ed64fb49e1353dd8b376a53b166f27da4f0bb366879f4c3910a4c1c316a5ab0a23866eb4a86e11ae4499f14c4322eb6288e11b6da5110b0aa142db9f0fb6aa238433c18e0c9c351e2dbff5c91c26adffae54e135ad258587fd69370ffadd4e118a8d0a5e385b9126468f6e7db876c18b52d54c5aa888b8674ca227611c9c7b73e1f6d54470867831c19386b51714f9e7162858550a1c2ffd671708f1adcfb70ed83160accd97ad4abc796fb4993844d4fb49e1163cfcad263e1932b4993844d52b49e1163e56931f0db5e7d78b1e3530e0f26bbb3f2ffe65370ffcdd2e118bcfa61c3c38de49c55dd9fe65c41c689762cda2146835af18593c28830a9bccac1b846f2c62126fc6310cf32613c3e7393184df99309e1f39c98c26c61a6870b350ac4cb52e54998233a34e955ebd0954307c2d4291f0cc46283ed183e1ce5307c26da8522f0c1c5e34f95644cd28662b1e54a1984d786623056bdaa0cc89b64689af3ef0c1c5e345f9b28661a1b6aa1985a9522f0c1c9547395447091644cd2f172a86d2a86617870c1a6e4da915e2ca8d4e14b8c0e3ec5ab1433512470d79a5487c2d42872b9a892385a952ecc991326ce78c28761f14c5e318bc6144b0f98b0a6127e6cc2984bf9830a612264a8c9b36c389170d951c2e11764c71386caa63b08b0e242d87621b5ebc7aefa670b87ab0e1709b5e2cfb52214a93dac48ec3b5879d876b143b0b72acc89f27d6d61d84ded654761165edf564c76136bcfaf161ebffb587612ebcfaf16bc38d1ef061c312edd7976ea5d4270d4d324e1daa509c2e0e350a60aed9d44e122644af1a5d7873e3e8675288e1af54d28f85a850e573a94470b52a5c8ba306d913a8bc551d8abd4fe23fb5471784bd1a9138bc2454991a304d7ff6a97c2bcf975e1c7d0aeecfe75622eecc917460db2262cd0eb74ed5bb7852f9784fb91264c11175e3d0a35e3caf3a998c239d8b1e7da1c3261a910a5674aaf3bff26330b438315895e34aaf3e2c7cc3e298ec52e63891f0ad1a26a98e1f08b1816bccde2b1d4cdb184c34386578d2abcfaf163c70736c89b62ec8d164429106240a142a54ace2d329e13366be35a64e12aecf89762dd99376716994f099b3fed59385d9f12ec5bb326f16931b0ed894361762cde2362333db9f542d70f1cdc3952e4cd53b56716994f0993556c4fbab4cac23dd9fc53285c29838e762ccd9cab4c9c225d8b7664d0536d0e136c5da152cc0c3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(1,1610678552,1,0x478f2e7cfaf3e5d8f9a5617668d9f2694aae183868aa75ebcfa7a3eaa585d9a367db142c94695257df2f13e9e289f4cbc24851f9f5d2951aecfbb326c98b42450890a1a1429b36aaa3e2955287c37df1f11f566c5df7c7c47dd1b3450a8c42444d5347c556534a1f0d329a3e1177df1f11f746cd141884491947c45469215366d5a74e55521f0caa983e1955487c298b0e955307c354aa8f8473b3ea4c8b7461d0a346c9632aa3e1274e9caaa43e16c58d92c65547c24ca151884889ab565cb94d287c329a50f86c94d1f08e7461d12346c55329a3e11652acb9729a50f8570e362a994d1f08b28310892329b8a5cb94d287c2b871b154ca68f8458c955c56e57f11f950b69551f0924c587572aa3e1146d49928a45a12224a8d0d36acb933e7cb85d3e50f8493b346cfae0c38c8aa7469d7767cd99257df2f13e9e2b2fb299784c92147ecf8c627870c3b34ecfbb326c98b2831295424528d4224287972e3cf9f6e7d8f9a3616e58f93526570c1c3434fa75767d44b0946e55b9624dc99fa36db9f26a4cdb5265b932a343a12284289150a14d9b676a592f0991884885b3b52697850852349788c8dd8bc451b16241a6cdb34b2617861469f4bec9784f9624a8d2e0c3a146a5948bc2a8d0ea5930bc34ccc97847373edc996249c3252a1e964c2f0c2ea964bc24951a5c18742ea964bc2e8d124e192950e60c8c42442d9b31e934b1b0d2696361b2934bc239b146c48b06a6534bc21cc598f49a58d8570e0d4ca697843981884291a4dc4c9a58386942ba934bc21950e359d2697849312ac4991194b38a342ea964bc24951a1d4cec97843184a5528742442991a2a6d98f3e2cf85b3e58d849372c7caae1438353a36db9f2a4aaf8a627870a372cdcfb72a4c39818a4ca122a46a10a245c2a50a94f9f3ee58e6238b860d3e3a7bb3ea872b122eacfff394dc28448d6e7c8b72a987270a1dd186c50d0a2c1a1468dd6690f868f59b29614224ca52a17a4b1181c1c54a95b66917868ed9aa9614214aa9322470bdb3892c22b64b1140d0b6cd21b0d5ce5552c2553850ee8c6d9a43619b3654fdb3512c2dca9f1d476ce54b095526458c13b672a5846a70a1dd182819d0a350a347b3d66ca584ca11214755a3d66ca5850893215b950f1a3cf9fd6690b85b953e2e8f59d29613294a8d422428eab47feb34b0b73e946a112642b72a1cc3a34d8a0a6c18b4dccdc59a58a16d9a46e10ce851a85d6691b85d1a6c505360c5860d4225085224a1429f3e93b34dcb1f1d4accfffaa58c235b9f3059d9a7665589175694fff6954c235b9f762cd146e59b954e1438a0ccc933224cd97a74e3d7af6ebe8faa3615e38f8b6265b142c5434bb76ebf0fb25615e38fba3069895322abdb6264aaf3ebc68b0e844a10a449428556ad9c6e653c264a211216ce372a9e142144e29e23256e4f10c5c38506ab56ce2ca89e1851abe2fb29e13e3853234d8316851b16532b0b2345b16544f0e33329e12cbcfaf16385270c94687c59513c30bac594f08a6469b062d0bac594f0ba34293864a3439832510890b66cc7c554c6c32b15531b0b22c6b15531b0e98aa9e12cbcfa91a2d70c5c28706c65553c21cc598f8aa98d85b160d8caaa7843982884289c55c4caa98386542db1553c219916358d6aa7845291aa4589298b38a342eb1653c22991a2d8ceca7843184a3528742242992a4aad98f16bd78573e98d8452f1c7db122c3434b936d79f1a2a6f8662787062f1cbcfaf1a2c39828c4ca112c4aa10a449c2950a557af5ee68e6238d8a153e5abbb3ec8b33224e6d7feb955c2848955e7d31612bc6a70a1dd185c30d121c1a1468dd5650f864f55b25614244ca51a17a2b1182c1c952bab286c3756995864dd59a56142146b13244b13bab88ac24ae2b10c0d0aeaca1b0cdae534ac2353850ee8c5d594361bab281c356eacc2b0dd5ca5611a508dd5ca5612a9c28774606067448d428d1ecf55b256132848852d364f55b25614244c855e343c68f5ebf55942e15e34f9393d6359584ca51a550910a5a6c9ffaacac2bcfa52a848990abc68730e8d2e18497061d56b5715656285756a958433a246a1755aa561746970c24b830e2855091421448a850abca76689caaeecfb22668b57af5ffd31570b62858ab3224d79f1d36557fee94cc25579f764cd0c5e3978d4e143920cac52b122cdc28d0a35bb76ee70e6238e8c193e6ab6d22b0ba35fe7888ff5e212fcf9bb6dcfb336c8d33224e6dbfe99d9c284899566d79f0abc6aa34ac48b6c5170c2c4870a852a56d3963618bb4ea8d850912aa4689fc6c4ecf9b35b0d88a0b2574e50d866d339a3611aacdab122ee1b10c150ae9ca1b0cda67346c23559b56245b62974e50d86e9c6070d9ba7306c375338d846982375338d84cab36ac48b6c5060a6c48b42da7486c35719d51b095666d99127b4e90d8769c6070d99d8486c36f69c91b0af1a7cd45db19c6c25548d16604ed8ce36132ccdb3224ca362cb86125c2874e3628567f9f13f3e6ee9ca1b0dd4ce3611665b14ba7c430536245a159fe7c4fcf9b97fcf89f9f37b5338d84599da7c451b165c3092e14390914224286850addb8cdcb2f1c7cd7f9d60e1ff3c447faf1097e7cdc6ab6ffdb153099666d79f2839b966e55991273635bfeea4cc26559b5e7db932c3178e5e3558916485270c9c2872e3d002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(1,142639126,18,0x102850b162e5cbbb52ca9846a81231d0ab99b2a2585893502463a1455b163d72f6b534a611ca050cfd4c537cdb55308c7a34fba147b553105b99b4a238591350286363c59c896a54e9a3366ed8b1c691c375f1f3ce3489d85f1e1ca051a1a266d94b26e11b36ebe2e294f873e3478fddd5f705c329f0e7c68f1f0ea45a8141548d12666d8e75691c2a051a72644d89dad889b854091553489d8550a1c69e991ba8b8b5511170ffaa82e17a7dc89333ac98e1708e6c18b07b16348918754716b6288e164589aa162b5b310e34b44bd32342bc3c766d9a6564dc266c952370cae346e1dac94dc27acaa53708e5028d2932246b50ad0b353a56cdabb35a852bc3ed3384f9a502960e7878ca812b06bc3a30e14233ae5eb97a6ccf9c2e10b64cf9d846cc7620e7ceb60c58a0e992baa582f0d25e29cf2458d85b160c0cc8b1b366ffd3ac61a1abaa0b85a9528e48990b53ad944b0947c58f9db962891b85b1629ff563187feaca7099eac612c2f8b3d327ce8d1c7a6ceb32aca4d2f08b785089eb361b8ac44e370d8e1c6e16a50ad8fe23fd5891b85f167850f0522386cea126ca8e2f08b22f0a50e6c44ec2f4a91785068e7878eb8327275cb9265d9528761b2a98ec25aca943b0b62c1818da8bc551d8aa50e2f0b62c1818b3ae0c941ce8f38386940c502940930224489162c5c7478d19b1668e96d64e12ac89d6b4c246c21950e16c8b3a3cb469d35574c5957095ab69850b86f7fa5a2e12c39e9f78782bd2ab469dad7b8b9f1b09fbdc5cf8d84f875c3833226c8b3a3c68c9c605181118284b03080410),(1,142639378,20,0x40a142952ad7aa6944f08e44291030d76edda5f513c31918744181d2a6216e448d7c38f99d58511c2e4c9d7428f133576edda5f50dc34bec298697da530d2fa8661543851a194bec2985f1a3c7eed2fe2a5f614c2f8d1e3e2dc891a675614470b93274b5da54aebec6295f613c32918b7c3910a06d831e3f2b1883932d7657d8370cafb0a6195f616c32bec198530e0c5864afb0a617c58f1fbb2bf8a57d8530be2c78f8734369529b7273a14f87360c7a1d329a1e1074ca6978550a1734a68f853060e306b91268b312665a856a74adda56af5db2658ec28830d1c28b383466956bd76ca9a3b0a214347067064d342c55e0ca559f694470a21419c193576c7d6470ce4428358fe21c36d4e99f58ec23910614e0d192d4ab4ea9f68ec23910a0ce0c9a6858abc187de1e7874e18233a34ed94307c2f0e0c9db2860f85e1c181439ebd534a1d861cca1c3e10ec89d47621660d5abcf9d88fbc3a625d951c4e11351d8859ab0ec434e5e8732870f843b2275287178459ab5433a9a3b091644ea68e2f08b34f0c1c1963ad9853098b1426ffb587617c7c491336287fb587617c7c8991af0ebc18f0c1ca1b67529848b227b54a17845ba30f8e1a3c3a75a8754c717845b22730f8a63b14cc1c3e17870605644c3981cd8f32345910a4419103240a142854a95eb8b860edae4c6c2b871eb366b693270ab1625e1e3bc62ca7878c5a4f0bc3c74cb42a7099ab572e5ceb4661b9f68cc27ef5cfb46613eb428d5c3861d6854d363cd0e16606181114181b02480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(1,142704912,1,0x42850a1c3bd7af3e3628b3be30b842bd2af469d3fc0d88cba3070d5c9143617468f13177af5eb36509113c3e38d86ca122844857a55e8d3a7ef70fe27a74f997460e1ab92286c2e8d1e0f7a1c3bcf958a4d6f944e112f4cbd1a74fe85622a4c3deab550910ba3e59586aa122842897a65e8d3a7ef68fe27a74f9516721c3b9478d3347091e34a4bc2a4499e34947c29429538e8c0b0ec899a6c51b1e2d7a1c3bcfa58a8d8fa48e122f4cbd2a74fd89621a2c3de9b350890b63e9a5866a112842917a65e953a7ef58fe27a74f8d26721c3b9278b2b27089e31b13c2c4899e2c947c29428d38e8c130ea859a870ee45d2c9c5c2174c6c4f0b122574b292f0a91234e36284d51a16983965c3171e1c485069b362c9ab2ab50c2b08aa59a89198494ca183e14c18b0e7870a23266518b0f26cc69d8306c21a966c24661255306178550a3439e1c308c9a30e2ef7e6623cf4fdebd0a12e141bfcf133092345a12e14b831e7a7c762662bd7b2c53330b22468b7f8e23cf4f8e462d18726f4e192a30ed5ab46cc69d8506c21a556c2856115930a27859123459e1c308c5a30e4ef7ea623cf4fdebd0a136241bfae95308a343a13624d831e7a7cb52a62bd7aaa542f0aa146877f4e23cf4f96464d18716f4e192876ccacaa6e13366f7ec623cf4fdebd0a13a242bf9e5630862c3a13a24e851e7a7cd187a71e993b66565537099b32b18af5e9a5607c2983161dfcb88f3d3e68c3d38f4c9d464d18b0e546a122844a10a0d002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,sideCount,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 1 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top eq (by unfold takeH; rw [show side false = [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] from by decide +kernel]; exact sideCount)
  rw [eq] at hl
  have pick : ∃ ids ts refs, Pair26.certified D 1 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · refine ⟨_,_,_,Pair26.work1,fun h hh => ?_⟩
      unfold labels26
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  obtain ⟨ids,ts,refs,cert,sub⟩ := pick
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
