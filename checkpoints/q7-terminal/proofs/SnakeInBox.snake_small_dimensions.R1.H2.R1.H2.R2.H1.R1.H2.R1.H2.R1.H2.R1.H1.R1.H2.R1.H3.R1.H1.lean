import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
    (eq : k = 3) (sideCount : (takeH f (side false)).length = 4) :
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
  · change a.length = 4 at sideCount
    subst k
    unfold perColor at t u
    have j : b.length=4 := by omega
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
open Area
def labels26 : List (Nat × Nat) :=
  ids22.map (fun h => (22,h)) ++ ids8201.map (fun h => (8201,h)) ++ ids268435465.map (fun h => (268435465,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(22,10729,26,0x10a24ca4d0b342070a508346cdcad92c81384b1c7478d93b9c5c81984f7086238644d4590301c2b20613844b83259d1e7070c10a942952a8c4a932ce8f383260e54b34abfdc2c8613fc66b2184b967478db83071895624d8992084491485062a1c2a8d4b1667616547611ce8f1b395f3c295f0976254ccec0ec585479d86ce15307617870e9fc2aa4ec2647ba3639d1e3090614645908922c89b22088512),(22,68073,28,0x1120d1a33215aaae4eb32e6ed3c3ce4d9864689525469112143948d324c4cd935d893332755f13d3ec49b93064b9d854a959ace8f332e6ecbc3ae8d985438d31324c54eaf2991a272acba37c6d88cba3068b9ebec38dc35f6d6c5f0975e7c78e442890d42248b42cd0a948326a4294c8d12a5c2d8a6cf7a7cef172c7e11e5df1e7060d222428b3126c4a99230a551a3c2b8a74f7c7cf716aa7e11e5de9d7060cb22c55913344a7d1a749b962e56ad46e58bd6d16553c259b972a4cfd5bad54fc256d3f1557e5de953e747a2242909112b072c1a90a0c),(22,526825,28,0x1128d2af364bd327675e6e21d3a53e347978e1ef4e8d3fb6b82f84bcdc0dc53b0b0e3708e787878d7874c221449a1642248b42ad08148326a312ac4819230a5546459910344a84fab45e993aaa18ab5caa05617c68f372c5de9d2a7eeb503f08fa2aa051385c1a7874ab83260822242909112b072c1a90a0c),(22,2099689,28,0x44a5068cca36ad393662d4d050304060a0c0206c6ccb8f767dc9d36f0c1e646898e5234c89b126ccec2ca8ec239e1e3a34d5a956b6cf04b09b1c7a7718547611d5f65f1177c7dd1b7c38f1a624ccce9b85871b846bc3a39e1e308449144289342cd0814832694aa8c8b1a442893126c4819230a551644d910344a859b50289c3c5a81384d3c3c76d717205613dc2188d19a4b2051384b3c3ce0d383260822242909112b072c1a90a0c),(22,33556969,28,0x11214aa8c8b322068941a542952a8c4a932ce8f18354a970b62e1c590c3c6ab2184e977c78b312ae0c1a624c811a1c205138784311aa4b2051384b3c3ce0d182084889444852c1cb068ca34ad4aaef8fe0ba48e1664cb8e3d5f3c1747097644cd4e9b65271b846bc3a39e1e3088512685908922d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(22,268437993,22,0x10a25083468acaa68616e5ca93a56aae98aa8612ae4e9b26a46f086234668d15954d0c2dcb95274aaacaa68612b55c9d6e54bb9364d48d7068c981242952a8c4a935438d49a54ebd5e2f590c2e8c2d1e74fba3c6ecdbfb5bd6c2b47be3c7cef19ac8617461d1e365d89534c49ac1c358992084491194a652a366ceb8309e13076eced5d58fc23cebb3ee8f1bb33b575a3f0e0eb07e1303db1e6e7ceb3365d89942248b42a4c6aa1c69a104830a0a9546249a8c4a99583465ac18c569c9b3261b1e4830a21124591364407323488512),(22,2147486185,22,0x10a241a5518952726a2c383589962558932046851b3456553430b72e54d93b54ae55d31550c254e393a4cddca9c5ab2186eb50330aa1c78a9de10c470d291a668d15954d0c2dcb95274ad3c9a05615c38f13726dc1c7068c982084889194a63438a871a4831a10282a551895161c196b06315a726ccb438906186c78a21124591364407323488512),(22,33620457,26,0x10a2549552756bddf0e3585e9d766cf971f3ebed72e7e12e3df1f7875d1b3c5560d175af4a9d520fbde65e123ef76ab850911255e1d583478b746cf977478c2c1c70641a33254bb8e8c1bb8b4e8fa6e8ddb7c7dd1b2e787291635a1c2a2664c9749c697845de5e7c7d77c7f35d4470b52a5cf0e1b5f5cd7470976854e21124520c28c8b32264a24c994a756bddf0e3585e9d766cf971f3ebed72e7e12e3df1f7875d1b3cd0a931b3af4ca55a0fbdea6e123ef75a78509112d0a9726f0e8d746cf8f7478c342c70a498352953b8e8c1bb8d4e9796e8ddb7c7dd1b1e78b3126548ac3836a54a78acaa7849de6e7cbcf7c7eb3cc270ad1a3cf162b3edacf2708f5834e21222521418a872a168890a),(22,2147549673,28,0x1120d1a33214a64689525469112143948b5234c93130a949a4a8d0b626498aaf26cd97874c33362d89927b6b9af859932e8851242248b42cd0a9483264d4852991a254951a4448516624d895322c8c29546532344d499164a7d1b365e1d30acd9352645dd6d67e1562c7a2242909112b072c1a90a0c),(22,2621929,14,0x10a241a32a64b9ae4e9b71a64ec3c5ad1d84ef15b87617274d8f7c79c1838c8b1a523548b32264cb932a5dfc1738dc25d79f7479c9d6458d9a323c6cd93326dfc1738bc25d79f7879c9b6858e9c323ef38d2f0af1e345c997265b9366478d9b266b93a647de71a5e15e3c68b308449183625291665a1c646981812c8b302240a54a8c8b1058712145834612a54a25ab57b75b11fbd71f9d3e5cc2c386d71e18d0a1620a8d2224a858a),(22,34079209,28,0x44852aa322cc881a2526941a56a6da566c7bc3a626bc3b75f1f787479e2cc4a9120a8d0ba16a94f7c7ee4310f2c7b84311aa5571595430957874b3c3ce0d182084889444852c1cb068ca34ad6d8248e13d3b8c113b08ee36c11c278d4e9b62271b846bc3a39e1e3088512685908922d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(22,268960233,25,0x41a90a949a52e73a3ce4e9bbf7db173df7bd9b85f1e3f7f8d6e3f0b9307b56973f0b930d8f177a7ced6b1e6e1ad73cdc25dd1e767dc9d363cb2a1c3550b342a55a95370b293708d727471b172e4f18286e1727469be3050bc2ecd8b6458d4dc0dc52f0a4d2f08b726c78d7274c22144920c28c4ab1204614a9546a4b9ae4e9bbf7f66573f0ba305cf7def67617c78fdfe36b4fc2e4c1e6a5de9f3b5aa79d86b5cf3b0977479d9f7274d8f4830a322c547322068944994a9342c4151a1c5285aad030ac36971e1d5a18879be10c46a955d31550c255c9d2ce4db83460824283111214a46a91684889),(22,2148008425,20,0x4c99064de71a5e1542978f17729425428d5c61448dc2d8b3a347910a2462e5885b6b8298591624a851a3ce4c1d625589032468d1685482122a4c891c368d2b1664cec2c44ec239e1e1a74d5a95370b123708d787471e9bef181b846cce35c0ec239e1e7a34e9a328856dae0be12f3676161c6e11c88560be22ef0f0d7874c12685908922d0ab4207120c),(22,100663785,19,0x418542254a9c658a184b15e10c472a54cb1610c258ad5c554d0c359e1e6e58b95787560e5834e1818428d26858acc9956bd6e2f4d0c3ddec2784c3f3678f9dbb736bd3370bf3678feaeae761d5e757c27b5bd33b0bf36fcf1f3a5ee2e3cb4e8f6859a151ca458d68708241850551a93255cb92f679b3b09b3cf4fb52eb479d60ec5b60c1d84f5cdb0798c2bcf9e5a747981ca458d687120c28c8b15644110a2426a42a53265cb92f575b3709b5c3df1f3d71b1e2e7583716b8306e13b735c1d630af3e7571e1e6150b1c35a1c2c2abcbecbc53178e5e3478b666cfb32ec8b22144920c28c4ab12084491),(22,2181038569,10,0x14a952b56a241adb40ac2ac5895c3861b3d120d45954d0c2dcb95dd64d0c355e1d6e54bac1ab073c3c7048c30d0a16624499089329342cd081c2952a54b906e40c270f172a8615a746dc8621e24f41dd6550c34dd1b6e4cb897478c312254b109f5beb963f096b8fc4787ac1a7121418a872a1669112),(22,26857,25,0x1069549185f491870a4f2308fb4f2891185b163ce4eb838e4db834604241851895442893126c4811852a8b226c881a25126516855a103852853a1b40ac346fa15430df42e861be8550c2e4e962e54d1bbe84d0c37d081585d9a364ef4311f40fc54e9bf2e6e84d03f0bb364cf8fa542681585c9b26e0d182090a0c44485291084889),(22,534761,8,0x44a9520c2a8c8b1250284b1225482c38b070c83468b42a41499130a6526840e2a1ca8d0a9c7118ad6151c461343c759db0a48c2676d70230b52a776231176c58f30213b03b15cc2c388c2735c0e230b52a7478edb0488c2e8d6d8622ed8b1e6040c2214490892290614),(22,4204777,25,0x10614aa2c89b220689449945a156840e14a162d5d4205613cb071cb975081984f53e28710c2e4ebb3e6f8ca843093e2ea10c278e2a1c6a954c684d0c255c9b26e0e383460824283111214a4409a5524614a4461c29508c3c6149184e1ac29488c2e0d181090614625510a24c49b12084491),(22,33564905,16,0x42952a251685581128b060e10c8d322cc8992893262a1c21a1c6854a41ad42c81384b5d4204e15c38f28115a859027096ba8409c2b871e5020c09a552957fb8590c2e0c1fe17590c3f70b2184fb8305df1e5420b1c625550e34c49a11245214188890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(22,67119337,28,0x11254193498936240c91a1420513878a102b099a10289c2e0c982084889444852c1cb040ca34a459c12448c36599b27a9188b9de30a48c26675951c4611cf0f3c3ae0c981088512685908922d0ab42090614),(22,2147494121,8,0x1068d185128b42a5140c14c891320a4c89854a952624c816546950e15125546440d2c1cb0e0c9d6b0a8e2309a1d676c2923099db3c08c2cc99bd88c45db163cc084ebcec581e7118478e95b60f1185e1c1ce8d6d8622ed8b1e6040c24185110a2484491),(22,34081001,28,0x1128d291824891878c112309ac12448c2e0d181088512685908922d0ab420524caa1420513878a102709aa10289c2e0d18208890a583909112b06ac1090a0c),(22,268962025,25,0x106a42a53150e5420d0a912ad60a244616c58f0ee30508c2c8b1a9536ca4d2308d72747383460422144920c28c4ab1204664295519166440d12a14ad508185615c38f16e2840cc2a871aa5571a15430957274b383460822242921418a46a91084889),(22,2148010217,28,0x1128d291675c112309d9b852691846ccd70388c2f0f0e7a34e9993822691846bc3ae0c98108856dae0be12e49a1642248b42ad0814932a859b68409c276ae342a8612b52da16430bc3c59e953a668d0aa04e12af0eb832608222575b41f8478a583909112b06ac1090a0c),(22,35653865,28,0x44a5068ca956a6bc3b7ad7bbe07617875997367c798b53766cf2308f7874dbe3f6999b2ef0c1e1ca46886468989916a560922461b4ccd93d88c45df1f1c7b8c11230b2266a55ec0ec535e1d5e3479f1cf0f383460421124510a24d0b3420524caa1420513878a102709aa10289c2e0d18208890a583909112b06ac1090a0c),(22,69208297,28,0x112941a33148d5220c899126cceb2a388c239e1e3a378c12230b126664cea8e348c239e1e78746b83260421124510a24d0b3420524caa1420513878a102b099a10289c2e0c98208890a583909112b06ac1090a0c),(22,2149583081,8,0x10a952833148d50304b1224c82a34a870a89066516840e291aa4c899c7118ad6151c461343c759db0488c3ded81184d3126676cf0230b3266f6231176c58f30213b03b15ac2a388c26b3c0e230b3266c78e9583ca1185e1c1ce8d6d8622ed8b1e6040c211244a4aa8c881a583961c58352141888512),(22,100665577,28,0x44a34a44de35c08c2778c292308d9b852691846bc3a604221449a1642248b42ad0814932a8508144e1208890a583909112b06ac1090a0c),(22,301992169,26,0x4299064d0a5518952662957a7f70b2185d18367e9ba367b85d6430fdc2c8613f7e85d63f08ffbba16c27dd1b31c5cba185f1f7460f172cc4ab12640691a142061386af142a8612ab4ead1e36b50b62a742c9a1849ba365cb3a3c60821222521418a872a102a8d491338c2a2308ee30a48c23676151c4611ce8f181090614645908922c89b22088512),(22,2181040361,28,0x44a34a45a9582489186d33364f5c17230971c7b8c11230b2266a54da4e348c235e1d1cf0f3834604221449a1642248b42ad0814932a8508144e1e28409c26903f10fa10289c2e0d18208890a583909112b06ac1090a0c),(22,2415921385,25,0x106954915ed363cc8d16cf05c8c25e6e149a4611ae4eb834e4d981090614625510a24c49b12046642952a8b226c881a1c4a855a1540cc256da103309db4b8f2a343ada103f08fabed0aa184ab93a60822242921418a46a91084889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(22,369098985,16,0x106144e28409c3c508158560e1bc508198550e52345d0c204e1a1840ac2b070da1840cc2a87291a2cc2810328cc995ef7d3370defa6761e2f4d0c37d0c2784c1e3b7d699b86fad33b0bf3c74d9fbfababa784ed6dae6e1add6d7c274df77a66e1ef5bd3c277dbeb370bf3a6cf97aab4edf5c7969d5e7cbd7adb5d0c3436c2f84c2e3cb4e975e7cd8f1ca458d98a87291aa45a83021a1626d0aa41850551892a557a77bea9d878bd5430df430ae1307afb553b0bf3c74d9fbf6bab9784ee6daeae1b5d6d7c274df77aa5e1eefb4bc277dcef570bf3a6cf97a77d71eb5d5d0c343ac2f84c2e3c7579f2eacd8f1ca468b94b072916a0c08645863428559134428909854a249935e9d5e2f590c37d0c2d84c3f3c74d9fbfabab9784ee6dae6e1cdd6d7c274df779a5e1ef5bcbc277dcef370bf3a6cf97a77ee797430d0f30be1307969d5e7cbab363d50e1a2e4ac1aa85a830206342858554645981424c4ab12684491),(22,2248147177,28,0x1128d291265718584611c366eb83a4613bc614918468b9bee0691846bc3a604221449a1642248b42ad0814932a8508144e1ef8a10c2acdab1e2eafb42a8612af0e98208890a583909112b06ac1090a0c),(22,26985,22,0x428942954625499183468aa9a04e16e5ca93a56ad3c818561ab8aa81584a9c7275d9f3c6c9f0b20661a9c2a819869e29a066126e4d9d2a7b84311c34668d1553409c2dcb952749340c2b0b9364dc1c7068c98134aa7dc2c8617c79c183869895624c890194a951b1675c1d6309d746cc31328449168549b4389061a6840a0aa352c5bcf06d8c26cc313256c34398318ad393665a1c6c78c362ed0a9442248b226c88323488512),(22,76137,14,0x428906bedae6761db5cd1c3b6b9d384cedae23bb6788d9e2f6ad36c227613769c9b3261a1c6c7991a6c5cb5caf676cdb4b0ba346cf9e6871a9d6265a976858adaaf676d5d530bc3874f9e646999b6265997645989526468d1b95e9dc7260d9fb9b3cc2587dd984b09f726dd1a305cf53726da973ad0e196858adeb563071386d393665a1530728d5b4e4db930f0e1d3362d5c7274d99d984c9c3d6cc1384ded8b09e1726cc986870adad98c5b3cc2987bd985309fdb1798c2dcf957274cbc386199b2e7991a64589a12224a54a9068dab4e4d98a771c987274db62e78c89b16db63166db0b617c78fe6c622e6cc3132844912ac89b2345961c4850612a54a241a36ad393662d557274c557274db62e78c89b175d6316aeb0b617c78feac622e74c3132844916855a1c296ad5e616c4ecc9fa8dca97366161c5c7921418589aa348890a),(22,534889,28,0x44a34aceb8248e19d65489d8473c3c68ee14b8961db0a52c27b8c29730f1b614e13c6abbd3fb6b85384b9d333b03b161622761c2ca4ec26478e7879e1d3088512685908922d0ab4205214aa8c8b322068941a94a852b2e8d9a78758993058ad4b36b8c964309a7878ed9bb5676d62b0b70efc7973e6de1e7069e1d30c4c966254811a146cdaad92c81384b1a7878e95b5c5c81584f70862346692c8144e12cf0f3834e0c982084889444852c1c90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(22,4204905,16,0x4289068d1b366c5a7878e648184e1d32409c271d1e5438d1d36549d2b572ae98aa8612a71c9d364ee717206613ca87708623868cd1a2aa681386db73e5d8550270f2c204e13ba2a81385e1d386f24d0270ba3668a93a5531553430b93a55c9b26e0e383464c09a552cd9e1d6d0c35f8bd01f0877e3df973ee8f1d36e0c1c5438d3132c4ab126844911932941a36ae393a6ed5dabddf3a785b875c3cb9f3ce4eb93660cb42a2589126a8d0e687120c282a541a34625ab8e4e9bb56e9fb7ceae16e1d70f2e7cf393ae4d9858706342854c89895161c625508918c0a11644c7323488512),(22,33565033,26,0x42a352e4cdb0aa9c238f718528e16854e24193b0aa93b08e747920c746cc14645908922c89b2204a24ca4d0b342070a41a152952a8c4a932ce8f1c314aa714ac8617c79c183859895624c811a1c206138784311ca8b2061384b3a3ce0e182084889485062a1c8890a),(22,67119465,12,0x152a41a972e42b9030ac2b870a3c76151c98409c24ee2a8185615c38f393a645186448b096244a9085528d4b366766dac7e11e6de9f6a5de1e3b673c1b6309b7879e1d30c4ca112548b2265aa41a3ef0aa185e9d7060c896244ab226c8b102542950a5518952645e1e2c620f08144e113c2188cd2b3c2c81585e1e3a844b13259895624c8d6aba2ca9584ad1bb6736d62b09b4224fb1264565502b0b12254bb832f0e967878c10444852c1c71214),(22,2147494249,26,0x10a8d4b3627595367611ce8f1c375f3c295f0976254ccec0ec566a7583b0bc38770aa93b0991e39d1e746cc24185191642248b226c881289329342cd081c290695462549d2a9f70b2185f1e7060e313259895624c811a1668d1b2ea061386b64b204e12c71d1e3a5499bb9c5c81984f708623866a2c8184e12ce8f3838e0c982084889485062a1c8890a),(22,592233,13,0x41890a74a9d32cba37c6d49b85e1d32e8c1c3cc8b1a1e71b8afed79c6e13fb1b88bb62c7abd7d6f38dc27da1c6c78b5e71a3e10fb6a71b85b162ed4a9daf5da162abcfedacebe16c59a952ebc38f1c4a6529d5af6b3ae6e15e1cfde7a7ce971f678a59370ba3665d187874f1a6859a15394ae5ab5ab6c2384db93260edd7c7ebeb79a3e10ed8bbe3e7570f3cd0e342a5951a1c8890a2952a5cb32acdcdb0561368890ab2e8d9a307a7debed8f89b5870b0b224e851a36783bd3ed4bad1e74b2c1cc4c95587121418468c49972cd2b3b36c2584da2144acba3668c1eaf7afb63e2a9b387c2a851a36783bd3ed4bad1e75a161cd0e14b366e36c62615c4fcb9f3d71d1e346cc2c38b4ea42830aa93284889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(22,2165097,26,0x429912f4e995a959b284889ee7c465d9b26bc3977a7468f3ed0b14395af5cb94f7c964f093746cc1d3f3f4b963f08f9eb0f883fda5cb611e7d60d397ae53b8c2c899867616470b70e350897264c117e3df9b3adc99f9fa5cb1f847fda4eb616e1db933eb069c2e592141966ca12226654b93f8ba95b0c1ba99d7c3c5d48f843b12644ba91236d74f330ad1a3cebe3e59214194bbe314f0b1224df167c7ce197461d1b3ca870a9d7ab5e9d2675cf27089ee75cfc2664d142444f7c38d617060c877e7560d7e6c79f2e90a1c1912f4cbea50ec234fd7daa5cec25eb9c3e20ff6d51d84b9f397a62f1a7ebed52e7612ff5539d857875e34f9c1e52a2428b0e0c1d46ca11246a4ce36a94c23920c295e24fdae5cfc23d60d787560e19c6d88a177c7ce197461d1b3cc8b322688512),(22,33622377,14,0x44855ebdcb532bded9c3e15e3c38d3676657607c4bc7871a61a1c2ac8d13bd7b6a973b0b42a7191335b2f8a8eb9ae8e1221e641b9b3189d1a3025a911ad4eb438560dad98c4f0e1812ccdb322c8d133c5e64d9b46d3c30c8d1342444b42a74e57bd5da1538c8d13daf9cec25ef3b1071b336bce370da7e6ceed7b07613035f1c7c68f4caf368f7b4e4e1666c9a12225f9d2ebc3b42a7178d1e7ed5e60ec53178d1e7db1730d0e3234d8f16254a95cb56a657bdd6c7c21d70f1a6db177c7cf1d995ef6163b0be3c7d81f107bcdcfb63c5ef2f3eb8f0f1a61a1c6854b13444951a1452a54856985b11854685425c28f5cb53ed363e2644cd875c3df1f3c76dda7c78fb6c626d8595c2db0b1d85f8f3af8f1f36c8998646910a253e15e646971e24b850f6e1db936e7cb962ab06a428b0e0c),(22,268503401,27,0x41a346159a5a2caa785b976850b1da4c2caa785b976850b18b37b8c964f0b72e5950e7479d9f3ae8c1a1566d4aaef36a8f87679b1f094fde6c7c23c38e7e7cf1d9512b74c2a4e15834f0cbcc1d89854e270bf3abc68f3fb3cdb187ad98570bf3a7cf241850718645910a646999724549c2a576d52e31553c2dcb963c55d9f262a55a9b12ef1b3cae1ff8d9ec25da162a51f9f1f56ffbc2a9617c59d933fc66dab859937e7cb95485170f1878722144a8d3854a271a2cae174786342858517bf7b8cea3b0d53ae7e1e33a8ec3c676d5846071e399162ee8f221448abb26ecf9a7261c9d5234c899312152a566d57d5d6c7c21df9f3c76eb06e261634ac2fcf2f1c3cfeaeb6c61e75616c2fcf1f3a60b332ec4a939d678d5d530f1abab61ff8d5dc25cb352afcf9d74607ba3ca871a155ebb42c56558d9c6e15e3c71faf65d186a74ab22c6b5cd4470b62cd4a974429993245214aad7a73f1e7cbba3cc8b322668952a556d30b6230eb6b1585f9f3c74b332ec4a93ad66ffdc2c8e17a55d933fc66dad859937e7cbad1e75d182ce8f1a444852c1c90a0c1b4abd5af69b1e2c50fcab4f36ba585b167e7cf0e2e88512af0aed2e33a4dc34ceb9f878ce9370f19dd4e1181c7aa1ce8f161a2b8cf1122eecf9a7261c9d62558933284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(22,2147551593,21,0x41894a942dd6553c2dcb8a2c4e554a34ee3930e4e9bb569c9b30d8f1732c89965870722144a152a7469dc72767ce7e21edc39c7260d992e5ab56a93db879cfc4dc38f3878be4b2a9e16e5cb135438551a9c2b8a77bc6cae13dc5aa9f847977a7560e7060e322c65913442891ab372cbcdb0ae136b071eb965d1b3cb071a30b0e2932b4e8d19326518562f5ef30761d9e615c2b4e8fd98c45cf1864689525469112144d4991ad0b0e4831a1c28264c4b365b6315c7478d1b30d0e353a52a4294c8d12a54ee3a30e8f1bb365d1b30d4e97348890a2cb0e2c1c90a0c624c6a112c4c91),(22,2623849,28,0x112941a3326df726de9f3b6ad3936638a9c3b0f16d47613ae0c1a1f36d4eda47e1d9b487c21f66d74b097363df1f7875e187c68f0e5234c89b126cceb2a44ec239e1e3a34d5a9536ca523708d787471e9dc6151d8474ce36c29c235f0e3c68ccec0ec5370b0e3708d787478e7878c21124510a24d0b3420520c9a90a8527068c0a94c8d221448b3120648c295519166440d12a166d40a270f16a04e134f0f1de3140ac3c2188d19a4b2051384b3c3ce0d383260822242909112b072c1a90a0c),(22,34081129,29,0x44a9520d4c6d409c2c8916a98da813859122c3d68d12c48902b2a1546459910246ad50e10c5538c96430966254890348890a786160e787960d383264c85075c29470b52ac0811b8c1d8b0a983b09a6040c21235ebbd2a7f6bce1f087d5d5cec2d4abf3e5d0916c58f2d1e24952a4d0b10546911214386d2a33b5c113b08e44288926841a167879a153890614),(22,268962153,25,0x41a90a952993afb62ef8f9ea5a64dc3c52b1b878d693709737ef149b84ff17526e13c3fbe35a70b93677bc29370b936e8f393a606aa1c68b0ab52a6e16526e11ae4e8e37df1829866e14a86e11ae4e9b6458d2215370371614b06e1ef0a4dc2687b93635c9d4428c124830a312ac481189321519b6ad6cf369617e7cd9ea9a64ec3c54a9d878daa3b09737ef151d84ff1b54ce1746df1f3c6b06123b0ed8309613dde151d85d1e34e4d981f6b8a9a3b0f7c6d5613c69c9b7a7da977260eb42c56d4dbb55f973e3dc9d6854db234c0c10254a9342c4151a444850e290a851a92ad5f7c7db173c39c9b6468b393a54c54956ad718aa8617274d9eb57fdef15709f5c3cf3936e4e981cc8d156458812a16a955d31550c255c9d2c6f84311aa5574c55430957274b3936e0d18208890a48506291a84889),(22,2148010345,12,0x54a906a5cb90aeb50330ae1c28f2d1a7615ddd6550c37185502b0ba347960e2e36d750270ad1a771595430aa8185615c38f3834a46b93a645186448b096244a908326a312ac4819230a5546459910344a859b5d409c36a0513878b502709a787ad4310f2a76d717205613dc2188d19a2aa051385c1a2af0eb83260822242909112b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(22,6293865,12,0x1520dc8572eb50330ae1c7ad4310f147615db5d409c27695a4d030ac2b871e726c9b834e4e9914628cab571c9d376add30c0a040603050206c61814080c060a040d8c3975c3cf9e7275c9b303991a4428cb2264acdcbb6655cf3056114e8d1b3e7968f5838c2932b4e8d1326152b371d1e3766dd30a0c020605030406c61418040c0a06080d8c3975a3cfba3c75d1b3068558646981824c49ac1c358994224890832694a9bc38d33878b993f0be3e787cee2d68fc23de9f7878edfe33717c25dd9f7479c9d36e0c1a442893126c4819230a551644d910344a859d2d409c2778d102b0f08623467440a270b834f0eb83260822242909112b072c1a71214),(22,35653993,10,0x14a941a56ad44c6e40ac2b870c3c6e262c2c861b9840ac2b871ed31590c2f0f1c1861a142c2589126426449949a166840e141b42854a54aff6b623f7de1d6e7cbba364cb3a3c70c11b9520d3c6e4d0c24dd1b1258f7086239520d3c564d0c24dd1b1259d1e7070c52a77385b11c7460ddcbd727756330f74ceb611adc3bf1e74fba36638d16430b83070bd3b9c5cea184ebe3e5dd1b7461f1c3c84496624c890485062a1c69112),(22,69208425,13,0x106242a54ac4cb8c1b8970f3d83071b8709dd630af0ebcf8ff3060dc2b879e3a38c3438c4c96262a64eb3b6149b84cbc3a79a163985471b86bd764589af3f8553af859935e7cbaf0e3c74c9cf0f1cc2a38dc35ebb22c4d79fc27c45d7871e38c22144a152685989314c09102952a42b365b5902b0dcda05613c74dd9b74e76162b0b70efcf173eb479dbaeb6c1584eb6c2c561b9b60ac27b96d82b09d3e6cc3132299122cc499058712145838611a3461449966e5979d6d0c2fcf9b5a3cf1db976f613370dec266e17e5cd9f5c3cf5ebd84cec37b099d85f9b2e7fc79d630f77b09e17e6cf9e5a3ce981cd0e342c52cad3b5326102b0965a7561c3090a2c1c30532244c8293284889),(22,270535017,26,0x10a8d4b39e0a2384dcd99c615298471de30a54c2378cf05309b329064ec2a50ec239d1e746d20c305191642248b226c881289320d2a566cce9dd58fc3bbab0f843b32e3dd9f3ae8f1bb339d6164f0ceeb07e16e1cbfdde0c613e3ceba3ce8d986264b13b349a16624ceb132c0c1023468d9bcecfba3c6ecce5a3ceba3ce8d98685899052650911234a41a14a4d9a57feed85b09f7478b2d1e746ba36c4c93314a4d9e34590c2e8f1bb36e9fda4eb616e1cbad1e7ceba3ce8d981ac4c96624c811a146cd6d32590c259d1e364f843119a35b2593430967479d1b26e0c982084889485062a1c8890a),(22,2149583209,28,0x44a5068d1996ad4df769cfc3eefb0f843b32e3dc9d367ad3936f0f1864687291a64989b1673c1b470b2266cd5acf06d2c26fbe306b0f7c6d8613d3b3c2a3b08e7478d9a624cccec0ec5370b0e3708d787478e7878c21124510a24d0b3420520c9a552532345910a24c49b120648c295459136440d12a166d7502709db5c5c81584f70862346692c8144e12cf0f3834f0eb83260822242909112b072c1a90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(22,100665705,9,0x44a952a5ce2d409c2b469d84c2caa1869cedb08616e1cdb73edc99714619122c5484f9f5551f13d3a568b726dca970e7eadaa9e4e1f6d549c27e754f270daa9e4e16e7c3972b438b71107861e1e3a3d60e5834e0c99328dcb95e86d7bc3e1241da166a5cf3d3e768d2c2a60ec28851268589982b46157af78f88f87bb736bd3370bf3678fdedb579dc27bbd6f4f0bf367ce9714d0b32244da152176e5ca5b60f31849342c61a103c5579f5a7478e1b45a156840e241851091),(22,301992297,21,0x418942152a5c698a184b13e10c46a952d31610c2589d6d16550c34dd1b6e4cb96747950e3460510a351916272ab57af7aa48f843ae1e7cf5eb59b671385f8f367ede6f364e137eeca9385f9d7e6cfae1e78bb22cc89ac1a3991a2088512194694ab56abecf363e10feeca9d85f9d7e3cf9bb4ccd973d7b06133b0b0762c18389c2bc68f367f6c1e630ed8309e1eb6c18c26cf9edb060ec3b3188f17303991a44289342c4da104830a09a512a4ab56a7b63e20eb879b7c7db173d6b06d85b09bb6db188dbe3e7ad66c6236d8f1730b068e6468b0caf37dc293708d6a74fa418d0b352e5110a24c49b12084491),(22,2181040489,12,0x54a906a5cb5d409c2b469d85496553430b72e4ee2c8184e15a34eaa1ce8f1a14619122c258912a420c295519166440d12a14a954a4c49957874b3a3c68c52a5f70b2185f1e7060d166255893208890a230a551644d910344a8708144e1e10c46a92c8144e12cf0f383460822242909112b072c1a71214),(22,2415921513,16,0x44830a8d9a366d750270ad1a74a9b276a955e31550c255c9d523499be10c468cd1a3496553430b72e5acba9a04e15a34eba3668a93a557155343095727548d26e4db83464c0aa34655ae1b550c2e4e9bb54fdd9e570973ce4eb9366073234a46996458ab226885121326a42a566cf0eb68613a6ecd3fb5756c25dd1e3ae8d9834299122cc49ac1c35899625508922320d199461525468532244c7291a644d2624d81222d0b342a90614),(22,100729193,12,0x54a972e4f79d307c33f8a9d1f08b5c28707b5e74cc2b870f9f3f8a5e1f08b5a243ac1cb478d9fc6e60f843be1cfc7bd1a7e9cf6e1e0c2562848bfe7c4dc38f36d893726d48b73e5cf1db8c2b8aedfb9e615c2b070f1b36e6153308ff5854dc3edcc2b8478d7c38fa112c49913d7afdaeb0b61583478e9ec0f883f96bac611f3d81f107583968f1a7985b14eb5858cc23fe6163b0fd6b0b611e3910a644c94f607c41df0e7e3cf3d1a7cecf9eb070d9d8c43db876e4db9f2e60b159f3e7f03e2a8dcb372a5c38b3f76fded2770fc2dc3962f2a17173cae1e36b9ec25f8d2e570b62e5890be2ec428f15ab5389f1370e58bfbc38ae1e27c4dc3972b53de2e570957e5df163c7e4c1bdc5aead878d6d77097e34b56c2d4b952d53ee2d5b0967e5de953e445f16e212f0f1d1f3e6cf9d3df1f107a688921233db87265d59b142c49fbb7ef693b07e16e1cb172b56a55fa7611c2dc9916e1cb17ada30b2b84b56f67612c2dc9926e59b872e54f8f7879e1d30b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(22,2181103977,14,0x10a241932e54bce76cec2bc3ed9b67612ee8f322cc899b343c6cd993759dd3b0af0fb6ae9d84bbc3cd0b342a74e0fa4e34bc2bc78d164655199725dc7460dad1e769dc7461a9d2ee8d9e1ad0e322c5591335328da9b69e183aac79bab69e18666cbbc3a7991a64589b42a7148d16848892952d5a9572a36a960e1cdd6cbc246d75b570a12226f75b1f0876c5cab2267560d5c3c59b3d2aa41b573375b6309d36c178b36d82f09b5c3cf11b572d75b6309d374fa6d85709b6c5d70f3c848892ac89ac1a2cc32345961c4850612a54ad44b52e6309e26c5d0911a2570f30d0e145c30f419312d5cd5d6cdc2b879d3cdb0b1b85d6d85b09de9b60dc2b879e30d0e1458306b12accb91b55b6c1d86b6d85b0a42833eadb6309c311265cadd6d3c2d8bb42a77aadb630981ad0e145c30f44b55b188c34385170c5c787a12224d9626a85aa348890a),(22,6816105,14,0x10a241a32a64ff8ec47fee1a3b0fdc5676137df0d1d85d9b3e3df1e7060e1a523548b3226c58fb044ec2f8f1c3562d4ab536ca523708d7274d8b3c72e4cb92eaa542f08b726ce8d3df7181d85f1e3868cc99289c6978578f1a2e5e05e29ae4eaf1a3c5b93664c2112460ca98d0e291a2d91a12c0890295254192c4c91b176d7582f0daeb6c61376bac17879b5d6309b3f6bb8979f1e74c29328488958345b2344161c4850612a50625a5c7ad36c204e17264dae3cb0e185c3d60d1932c5badb60dc35badb184ed6db06e1e6b6d8c274fd6de25e7c79b30a4c8d687120c28264b1328449120a85aa348890a),(22,36176233,14,0x10a241952ee4ffb8389c27f8b1b3b0fdc587613e34e3a306e670d1c4e1e2b389c26eff781c4e13ef0eba3660e5ebf656d9d84dad3a7179f1a3e64bb8b4e8f1ae8dba30f8e1e6458d4c9b6b8a9d3b0fdc547613e69e183b35e1d3d5d79f9d7c4bcf975e1c7b42c7148d176a54c523459e687181864699162026c5adb0491c2d0b1e3982889d876c144709ee3044ec2f8f1c6458d60c62c1844ec2f0f1c97522717845ba36e8f322c68c2112c08112952a322c4161c4850612a54a25ab57b76d85b0dc7e74b9f5c3cd98587171e18d0a1620a85aa348890a),(22,69730665,28,0x112941a32a6cb726cedfadb48ec26fef523b09fe36652c3b56da584df1b2e9612ef0c3e3e7b8b523b0b930f4fbc3c7478e523548b32264c9c1244dc33aa4913b08e7878e8d17278c12370bd3a366cd99c615258470f3bc614a58468b333b03b14db1238dc235e1d1e39e1e308449144289342cd081483264d4853673c3ce4d9dbf7e77173f0f000330305634443630e5dc9837f7bd9785d9b3fc5cc97878ba73f0f1bdc3e10e6db177861f1f3ddf169785c9b7261e9f7878e8f25426dff7bb96c27d59b78787b93a6111214585b120648caa30a7597861e1d3d6559bbd59f973ef0f1d1ec8b1220a4c8ba166d40a270d9566c5da8621e77843119ada64b2184b3c3cf0eb83260822242909112b072c1a90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(22,2150105449,14,0x10a241a32a64b9ae4e9bef868ec3f7159d84d8f7c79c1838c8b1a523548b32264cb932a5dce30b0dc271c9d3668c8f1b364cc9b6b8c2a2f09a726ce9c323ef38d2f0af1e345c997265b9366478d9b266b93a647de71a5e15e3c68b3084491836ac4a522ccb4387991a60604b22cc08902952a322c4161c485160d184a952896ad5c75b616c276e393a64c2c386d71e18d0a1620a8d2224a858a),(22,101187945,20,0x13265c837183713020608dca34b0612370926858addaac1c68587bd98370bf36298122ed0b1f6854818424548b127af5f84d895fd5d6cec26d50b145da152d5f579d5f097af4757511f0916841b120ed8b96af4b67921f0926841a910ed4bb42c54f42b8c1d89810304ae52a383089d84896acc1c68387bd583b0bf36258112ed0b10308892a162abcb97478bd01f0f77b03e1308891042445097e6ef1f10b0efcbbe2c79e953e76fd7aed0b153b76e6d3bcbe16858f15d67757c2d4a9d2ebc3d7aed0b159dbc45d78736bc5af3e3c70da34b8c12470e0c248e13049a1622d0ab4207120c),(22,302514537,20,0x42952ad5a60ec4c0818375ebec91c5e1f7648ec2fce9bc1848ec261a102a7f678e1f0ed79c3e13e1f678e2f0ecf3676137dec71785f9b3e5db163d5ebb42a5b69d73b0ed3e23cd8b175e1d79f5e3478b1d3a74a99c6d4bd8579f522468b1ee8c1ebf7efbaba87616a54eba306cbcb9747ee0e270fdc587611ae8c15424449becec4ecd8b3f7e5d1bed4e954244497935b6713844f16367611ae8c1baf54eb9d84baf0ebc68b9347e9ce270af0e5509112bc6af167c7d7bf7ebf1b3a3e15e3578b0ed489d1ee8d9597b54717845ed3e29346a000f05112d302531b53a5509112bc6af161c7ba365df1f7460f0e6459910344a952685884c9d3e5d29fdf080f843b42a848ba30404ba36f8b1f3d0695fadb591c26efd6da26e136eae89f87575a470e0eb08e1315bada384d873a5fe9d6470fdace8e12ebc39fbfadcea384eba36d8bbe3e79a152d7ab713e25e1cb9fafadcf2f84bd75e1df973ee8d9e68598956060811bf7f6bab7b0b62c5cf51abdd73af857872ed0b10a4d0b342054fad3a848d0e2bc441d185a750917478d891e3550b5438d22242920c),(22,2181562729,28,0x11214aa8c8b322068949a50695a9b6959b1ef0e989af0eda566de181e78b312a4482a342e85aa572051386d2b362ee4310f2c7b84311aa5571595430957874b3c3ce0d182084889444852c1cb068ca34ad6d8248e13d3b8c113b08ee36c11c278d4e9b62271b846bc3a39e1e3088512685908922d0ab42090614),(22,2416443753,25,0x41a94a152932fbe19370f1ab4b61ef8d6ec27bbe356b0b63c5ce8ffbde0dc2e8f393a6fdef0370b93ae4d9854386aa1668516b52a6fb8526e11ae4e8b375f8c141f087d705d4c25d916348854d97852697845b9368850d7274c124830a312ac4811893214aa32fdef8670f16b4761ef8dadc279a973a3fef783b0ba3ce4e9bf7bc0ec2e8f393ae4d986458ab22068952a4d0b1054691121438a4a852aa322cc881a243a85ae2b6d0c26f84311aabee2aa184ab93ae4db83460822242921418a46a91684889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(22,369099113,19,0x418542851a4d0b154830a18e10c55f84d01f0879f3f8b274308e1bc4f887f09a04e14d0347c3c569a18478dd5d4d0c2778adb4309b6e7c3976859a154830a4440c289c33d84091f0875c3c74f610287c21d68f583868caf5fb6131f09fad84c7c26c3cf9f64ec2f86c9d84f0d95cec61367c70dae7613c35cf88d8fbac2668f86b6132b0af1c3c6eaeb09e13b5b6c0f86b6d8270d6db05615e3969d1a3cdb73e1cbb42cd0aa41850c109fda78a7b70e5cfab1ea87291aacd8b15428ce953148d17b3d89b9f2e7abcb9ff7161d8469bfb8a8ec22fee273b08fef8d93c33f8dac3b08d7e3dd8b3678f9c3e2e36387c27b84c91f0d6d923e136bcfaf1abc58f0fc6d39d878da77b0b73e79b872e38aa418c8b14a35276d83cc613d5fec183b0ed8309e1db060ec2fc7bb166cf1f607c583048f8578d5e2c787db09d8c2dc3971c906146458a98644110a2426a42a5364cc54385eaee26e7cb9daf2e7fbc586e11c6fde293708bf789cdc23fbe354f0cfe35b0dc239f8f762cd9d3e68f8b8d4d1f09de13287c35b650f84daf3ebc72f163c3f1ace6e1e359ddc2dcf9d6e1cb8d2c2abf18283e10eccbb22c4920c28c4ad4854a6eb83ac613b5fdc18370eb8309e1d7060dc2fc7bb166ce9f607c583050f8578e5e2c787d709d8c2dc3971a5920c15831889146254c312084491),(22,2248147305,28,0x44a34a6fbc606e11b3b8d703b08e7878ea21537dc183708d7874c12685908922d0ab420520c9853673c3c76a54fbd595c3ee739f85b872fef172b85e186c5cf7dc5ab617861a977878e96624cad46459895624d818203c94dad3d61f16aeac3e16a54b872cf0f1dadf7772d8559b2d438bb1107861e1d3c3d112142c8ca853aacf547c5b3ca8f85b162e1cabc3a7aafbddaae1566cad0e2dc441e187878e8f242e870862ab5b4595430967878abc3a60822242909112b072c1a90a0c),(22,551017,28,0x44a34a457c2c207c21f5c2c23097c2c448c2e0c981088512685908922d0ab420520c9a8c4ab120648c295519166440d12a1528d5a1640ac3950b2184d3c3c74c96a55a8550270e342a86132f0e9e3542caa1874a27430b70e5cb15a342a81385e1d2ae0c98208890a42444ac1090a0c),(22,33581161,26,0x4289329342cd081c2906854a5518952670c54a5f70b2185f1e2ce0c1c625589320468508184e1e28409c272840c270b83860821222521418a840aa3524615524611090614645908922c89b22088512),(22,2147510377,17,0x498565b2316753646134cc99b896ece0eb04613a4f06d82309bb3858d9184db42af0e9cb3854e9184eb226e8db83868a302062a54625482c3890a0c254a931264151a4448508a55245ac296c8c26f0aa92309a4830448b5852f1184f3838e0d084831c9d726cc14625510a24c49b12065089),(22,2631785,26,0x42a9068c898e0e185220c89913274edb03c8c2f8f8f3c730a91230e1552461323b0511230b838e0c9810844914830a322cc881299064d0a8e0e186240c91a152b56ba85d0c2f8f97b90c43cf1cca8409c396342184c96a10309c2e0e383260821222521418a872a108890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(22,4728937,28,0x1128c2a53150e5420d0a9182489186ceb8224613a6b0a52230f185246134670491230b834e0c98108851242248b42ad081495064d4625589032468508144e1ca8409c26ad5d4205613dc6542184d19a10289c2e0d383260821222511214b072c1090a0c),(22,34089065,28,0x44a34a4614a246111230a51230884429e1d3049a1642248b42ad08149506852a57de1dfbba16c27dd1e746cd163152d5ab9b40ac26cf7192c8617c78d5aa1b58ac26de1e7068c166254811a152ad0b204e17878e96c68409c256840a270b83460821222511214b072c1090a0c),(22,67643497,28,0x4495064d4625589032468508144e1e2840ac266840a270b83260821222511214b072c10328d291824891870a5223099c12448c2e0c981088512685908922d0ab42090614),(22,268970089,26,0x42a9068c89547def03b0b93bf7781d84fb93655d1e1c6148832264599d6547118473a3c6f8c29230999d6547118473a3ce0c9810844914830a322cc881299064d4625589032468508184e1e2840cc266840c270b83260821222521418a872a108890a),(22,2148018281,28,0x44a34a459c1d448c277dc29230eb8524613a670491230b834f0eb832604221449a1642248b42ad081495064d4625589032468508144e1b343681384d9ab575081584f76862ad950b2184b3a3c6cd19a10289c2e0d383260821222511214b072c1090a0c),(22,37759081,26,0x42a312a4a5839608383244cc2aa48c23b8c292309c99855491847383860424185108922c89b2204a641a15295462549ba3c70c54af4ead7e2f407c21df8f3a6cff13ae861e17407c372e81f84787ef8690c3f719a184d9f2f4f8b97430977c7dd1b3ce0c1c625589320468508184e1e28409c272840c270b83860821222521418a872a108890a),(22,71313513,25,0x4189328b42ad081c292aa42a3729dc9de5d0c37bc80f843ae1e78bbd3ee4d9da6e4ddcbfddf42b84fae1e79c9b2ee4e982ac899220b0e0ea152e53c684d0c24dc9b7a7ce95e2840ac2b071ca942b8a9d0aa686126e4d977274ab83860822242921418a4409a5524614a44611090614625510a24c49b12084491),(22,2151688297,25,0x41852a8b226c881a25126516855a103852858b543c81584f2c1c72e50f206613df71421878ba84309e38a871aa5dd09a185c9b26e0e383460824283111214a4409a5524614a4461c29508c3c6149184e1ac29488c2e0d181090614625510a24c49b12084491),(22,100673641,12,0x54a906a5cb909030a270ae1ca040a3c768610270a810619122c258912a42541a14aa312a4cc52e1640ac3c5c81584f557876fd0dac56137ed0b1584fbc3a5de1e3059895624c811a142051384856a16289c259e1e302511214b072c1071214),(22,2181048425,26,0x10a641a152952a8c4a932ce8f1c315297dc2c8617c78b383071895624c811a1420613878a102709ca10309c2e0e182084889485062a1ca840aa35245cdb0a48c27b8c292309c995527118473a3ce0e181090614645908922c89b22088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(22,335554665,16,0x4289064b13246840c2b0d6fa8590c25971e5c3c750818561adf50b2184b2e3cb878e30848898366959e1d6d0c2758952c6d89362648aa1ca0c2812206528346677c26861ab7e75d03f0f033000305446343630e3f8d9e4309e767cbb93a6eab93b7f6a1e4f09ef7ba13c27dc9d2ee4d981ca441968544b1224da164830a0a89520d195ef0aa1869df9d740fc390b400244541a5258c38fe36790c279e9f2ee4d9da6e4ddfda8795c27bdee85709f726cbb93a6072910644b12254651685581128c8b322688512),(22,2214602857,28,0x4495064d2624d89032468508144e1e2840ac266840a270b83260821222511214b072c10328d291675c1d2309de30a48c26675951c4611cf0f3c3ae0c981088512685908922d0ab42090614),(22,101189737,12,0x54a906a42cb1a10c2a040a6448b096244a90932a8508144e1208890a583909112b06ac1071214),(22,302516329,26,0x10aa41a322577830761746dd1e1c6267151c461e36a88c27bbc2a3b0ba36e8f181ca46882a2644ce30a88c23b8c292308d4224448bfded81184bf78623ee8f084225d1b304520c28c8b32204a6498342977430b61746dd1e2c62a7192c861e32b90c27bbca85b0ba36e8f182cc4a9022368508184e1ab8d0aa184aad3ab478d4244850bfddd421847f74623ee8f104245d1b302521418a872a108890a),(22,2181564521,28,0x1128d291824891878c112309ac12448c2e0d181088512685908922d0ab420524caa1420513878a102709aa10289c2e0d18208890a583909112b06ac1090a0c),(22,2416445545,25,0x106a42a53150e5420d0a912ad3ca244616c58f0ee30508c2c8b1a9536ca4d2308d72747383460422144920c28c4ab1204664295519166440d12a14ad3c8185615c38f16e2840cc2a871aa5571a15430957274b383460822242921418a46a91084889),(22,102762601,28,0x112941a32264ac1838dc2f0efb8307615a7579f1ef0f0e1a6264de2a388c2f0c1de2a388c37f6c2a3b097f70a8ec27de1d303f8daa230bc30787291a2098991338c2a2308ee30a48c23676151c4611cf0f18108449144289342cd0814932a8508144e1208890a583909112b06ac1090a0c),(22,2183137385,12,0x152a42b971d431415a2469d5c38f41a58d0c21849f742c861746d50e7478d095020c529372e7773a8613ae8d9eb9dd0ead84eba36e8f1854386a112a841a624c88a6448b10932a8508144e1e28409c2691122143da10270904449e1e7874c0a583909112b06ac1071214),(22,337643625,25,0x10695489224ca58386b936627cfe37207c27f8cc81f0970fc4e7918783c81f0f1b903e13fc6640f84df199e4616e7cb871f36fe173c7e13df7bde187def0bb09e3e3dc9d726cc2c1cb0688185a44ce30a88c23b8c292308d48304489b852691846884831c9d726cc14442893126c4811992a150a35191626e4e98af5f8bd01f09fe2d407c23c3f13ae861e17407c3c5e80f84ff19a03e137c5aba18579f1e1cbd3bfb50f2f84f7def7461f7bda8c278fb93a5dc9b30c8b32264090ea142061586b6942c8612cb8f2e1e3911221429e34268612641112726dc9d302921418a46a91084889),(22,2216691817,28,0x112941a33148d5220c899126cceb2a388c239e1e3a378c12230b126664fb81a46178746b83260421124510a24d0b3420524caa1420513878a102b099a10289c2e0c98208890a583909112b06ac1090a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(22,369100905,16,0x106144e28409c3c508158560e1b4308138686102b0ac1c34c2810328cc9956b57ed3c4fcd9f3c77840e370f13ae8615e1c7fdef08613fc6c81b8570f3dc6aea1878d6f4309f5a3ced0c1c6e1a27617c2bc38ffbda18c27f6a18370ae1e7b5a1d630eb7d0c613eb479d305c70d98a87291aa0c084831a1626d0a94154624aad5ebaa3e20eb879f3d59e755270d37e6cf9e3bc2a813878b502709da18549c36d0c1384e982eb068ee15c5c5aaa184edef78550c27f67954309e9f3db873fc5b8879d2eb07291aa0c0818c8b3428559134428909854a249ab5ebac3e20eb479f79d58ac34df9b3e78ef0b20561e2e40ac27b8d502b09da1858ac3750c1584f6b4305613a60bac1c36af0eac8613b378b903f0dd3a07e16e1cf8fe35750c274baa1cb06a830206342858554645981424c4ab12684491),(22,2248149097,28,0x44a34a44dd70748c2778c292308d9b852691846bc3a604221449a1642248b42ad0814932a8508144e1208890a583909112b06ac1090a0c),(22,2449475689,10,0x52a50695ab511e6d02b0ae1ca040c3c6e250c26861a1b610c26c6281061a142c258912642649834297d430b612ce8f18a5f70b2187be2e430ba367a9ba37f7742d85d1b2ee8f182cc4ab1264088da15b8a1643096e2ea10c279091215beee85b0ba3659d1e302521418a872a1069112),(22,2516582505,16,0x4185138a10270f142056158386f1420661543948d174308138686102b0ac1c368610330aa1ca468b30a040ca3326574c7c55b698f84d87e275d0c344ec2f84c717a03e1be8607c260397aebc3d73ae9e15e1cbd5ae7c4bc3975a74d8f1ca458d98a87291aa45a83021a1626d0aa41850551892a557bd52c7c37b6a8f84d87e275d0c344ec2f84c717a03e1be8607c260397a7ddb3af857872eacd8f1ca468b94b072916a0c08645863428559134428909854a249935ef58b1f0dedac3e1361f89d7430d13b0be131c5e80f86fa181f0980e5e9f774ebe15e1cbab363d50e1a2e4ac1aa85a830206342858554645981424c4ab12684491),(8201,4854,11,0x4d8142850b1635a91230aa1468e535d4491c2d8b3d3e5dc9b32d4a94244695bb6f4c9fa3ca5888b9326eddb7a64fd1e51c5cb692385e9f2a45c993658951e6a44bc33f9ab10e767cd917064d281460448a74d81222acd8aa6c0930226100820769dda76e05ba0d4a38306958a10c48192254baf3eacdad3a3d193),(8201,6774,28,0x1361c09169c2b130284ae2b11ecae70ac395c79585f1f3cc891abf7d99b2ebcfae3c38555ad962b2b84b698ceae12e558146049c196044c10a1419922376ed9a0cc91bb4cc9333645b972ae0d2f1ca051f7064c2020209d7a7769c0a15da162821c986240d9922551934e5d79f0e3e7cfaf46df3ab68e13645e992ef4a8e464c3bd3eb479d),(8201,529014,15,0x176edda142fd7bf025507448d56f36561746852f1c20da3161da163cd4b91298b8cab85a1462448407021c103070c9586bc3af167d69d),(8201,5094,21,0x136edda142db834e4db126608e2e32ae170618912101a046840a1c330e5ef73e561b8ac55a86f95c56120e8c3e3851d1234785566649f9e36bc74bdee7cac3bdd88f0a95b958853b34fcf1b5e38b372e4d78b3e3e7db9f7aa3b11ab1536c1d84c58a74da9722e89107460d1e1cac53d386de99464c5ad1ef4f9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(8201,70374,18,0x439b4e9dbb752e54e75444c210c16d51c451e9c7e78d1fd57491c37db1e2cf4f996a54b91af7bfd974b09e2f5de957e5cfcfbf79c5d23b0b6ba47617264c3d2ad8a1c2f5e9b692276172648956c5cf0e9d4ef4913b0917a5473f3cfcb9f2d3e43a3151d8843a3c39d9f34ac51b3b4eddfdae5d2c2d8b1e5a7578e5628d175e7d59b1e2e5cbbf56cef8b2ae13254fad3accb8a1eccda316cc893),(8201,7014,28,0x4dbb76850b6e0d3936c4998238b8cab85c1862448406811a102864ac3ab5e03408d0816295b77165709680d023420d0b142b5ed50c6e715c2c0c10b4f0c14664495c56214f8d3f3655f163d5685ee329dcc2c0c1a20cc9372c519916e55f9e2ebc7135e1cf8f9f5e8dbe756d1c26c8bd325de95464c3ad1ef4f9d),(8201,529254,15,0x176edda142fdbbf4277974b0b62c4978e56291872e2cf3834e4d91318b8cab85c1862448406811a102870c9586bc3af167d69d),(8201,72294,31,0x4d8f0eccfa9e6aa1d84a372c39f9e30cc8937e6cbd1a762c53afcac88f879d511f0942c49f9e34239471183751b96d51c451f9b2e451930ef4e3d32f4a9d8756ed7ab77bc9f5b0be3c70a16664999b3246cddad8b8b2b84b566649a162871f9e37de2cab85d9b3366edab571589408147ab6f93eb612cf8f1a3861992666d8992256ef78cece1666ccb322dca9726bc72d3abc38f),(8201,594534,11,0x4f8f3e6daeea38bc26913b1117a66d40b543091d84904611c445e9c7a64c2a34a840a7e79f9b7a54e9f2e3afddbf771ba7670dd813b8c9185c1811a5d3898423528708953c64bad3abcfab36ac52f1c3d187),(8201,536871670,11,0x14e9c0a7417512470b62cd4a949b6edb8326979f5e387a818a05182e2181024466c0914d8126044c109f3ac2020b0e283079d9a3eb070818ac52b1e6d193),(8201,536873590,14,0x4d875ebdfa1962b2b8483324cc89b9962850b4ccd9129419916c509184041f1a5c2843e3878b15a12244cb6e0cb83470c0a402083324cc8b3365c9af3ebc38f8122c5cb14f2c5a670bb364d81132c09145c78d0aa71e7d46e59b953e5d18726c093022c0a1820b0e2d1eb040c),(8201,537395830,7,0x1367cb813e5d8b0ecc9abcfac50f85b972cc0a3a3460d9f587171e20296081c3264ca14285ebd3afba3628d169573c9158454b746dd0a34d8b1e2444a4a706940a307179f4e5d01010bc72d183d18b),(8201,536873830,4,0x142850874db612470ba34e4c9b9b52a372a5961c189c7970e6199324466ccbd5e1d06649991265d7873f42bd7461c9d0db5c448b917860f342ad0b1c875ebb42a5a83324cc8975e7c9af0e387a41851010),(8201,537396070,11,0x1367c08f3ea546e54b5aaa468ec2a851ab4b853e34d8b1e60498116060a2c387cb90581070c993a650a142bbcba42612f5f4552130956c5cb3a3448898affed3af84bb42c5159b5e7ce1e562901008bc72d183d187),(8201,537461350,14,0x4d86bc5af0e3e02c10b020c),(8201,37110,31,0x4dbb76cc3b2cc893562cdc0b30f4c5527093562cdb028c08905020c1c2b021cbab56d77962ce134c0c146648bef8beae16e5ca8a6245d9b264148b5220c8993268d8a9e6aa2384a187a71e95228c9a0202c42d12f4c9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(8201,39030,16,0x122458b3769d3bb0db873e5cdb12655812226ac5a70ac4c0a12b8ac47ad5571538ac255811605095dc5c54ac2d0a312255f1f3c38e53a6e8d92ef2c59c2ecdb2244e9b936c09312644d1914b4e89a756b658acae12c564d95a744d5a99633ad87ccb19f09e2ce0e1dbadcfb838dcb3d3a55c1a32ccd97461d81426c09302261008),(8201,561270,31,0x1360439522eb838e0c983576ad56050899df1547c36377c91f0ef5923e1367181862648efa2a3e16850b15bb76ad660488dae32c5cc2698126044a5c5627c69f0e3ce0c1c32dcab72c5c507b36581130a4cab362c858a166c50bb0e86e9223e124d0b076a5ca945028d1b22714995061010522c40993268d4511c563cd54470982daa388b94461de9c22f4aa0202c42d12f4c9d),(8201,39270,31,0x4d810eae2faa4e1ad8aca9384b33246f157119c64549c38c8fab85d9b3250ad560518952356ef78cf261666cc946e559912e4e9d360488dda94d8126044a372c65b952e8c987210ead0a167bc5f57099666da162450ad0a176eb43855c99305199b66488d066499912e4e9d3a776ea248e2616850e157264d922346ed3a9b6a92384a372c49c9b3245b952e8c9874040209a902cb030c089029528d8f35611c260894404023d38f4abd32b449d),(8201,561510,7,0x4b97266d0a98c8d95878cb19309a6048a2008f4e107261e957245e9f3a64d8abb76eeef923e1dd5247c3bc848f85a04286f75491f0b42859b973e70acbbf76ddfbb438bb11038e8c3a24dcb5d7c7071e3454bbe5627ce287c23ae7ca1f0f6f9c3e11c6ae7ca1f0ddddf287c255f1c7c59f1a1c7aed4a880804b54b67d22b0926040c77c3ee617060d5c5627c69f0e3c50e372cdca973e2a855bb76af18c8e617e79a164010a1c3e5ee718b8ae1397719151f0b72e7da1c288021520e4c39226ccad3a2518b),(8201,626790,11,0x4d9366cd8b5fb689185e9f7850f1caf3ae89184bbb3e6ac5cfea448c2ecf9e34f4e35285489bb76aa3d2be48c1784a3c3878fdea9b60ec35246143b0947a55f973e3bff1b630bf3e7af579db5cec25de95785073d3ef0f1c377acf75225e122f4abb367fcbaa2f0ba367aa3b17951c5e1746cf0e7070d18b2acda83029004115ef54d675d4c250f5eef29d7c37243a14e04186c5093b366aa7f3ae2610923fa675f0887261d9a36d8a1e2c5de9f7a71e95327645dbb76cc07d5444c3a4e88984bbeaa22616e5cb3428108953e7159b30b4ea932ac5291025187),(8201,536875254,11,0x14e9c09b6edd54b24617060c9a5e7d58a1ea448860409119aac7ab126d193),(8201,536877174,7,0x4d814e9c8a7627de7e79b966e54fd871238ac3a3871584b6ce245616c58f1c1c65d1a36c0a0a6060b92a7229d8b15b2716270967478e1a7264db028298182ec091121428589d3ec3e387dd1b3d51d8ac3e3878728146892932454184040409a75e9d3815e872daa8e17264c5e6871b1e285843020488955e38daf3e9cbad123d193),(8201,537399414,11,0x1367c0913ed7753e76135698127c68f1f566d499304072b14a4409916acd54b2461326ad5bb5752f2586ea5e4b0b838d8a362e589193d66bd53ae8e12f7bcbaa4709e7070a917064d185e7d59b404178e10ac52b123d187),(8201,536875494,27,0x43a12e7cb9ef9c51386b587c7181828f8b1e1c29d9a7664f89932f1b8f2b0d6cb158ac25971e1c29d9a767ccad123d997401083324cc8939aac4ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(8201,536940774,9,0x10e5cf9762860a27098502053b34cc8bb32ccb9f364edc8b74e9d39d53e89d8473a3c488973e60d2932acda326ac529102d68f),(8201,536877414,7,0x4da74e053e51247c2e4c9b08c0812233edd3bf6e9ed5247616041b16254dd121468f1132d9d89b38a2708aa9b389c3fb65138451ea9b389c34f96ce270917449d1e146a9d0a953871b3b09c6c7991a2d538c5c5709c6e58ab0288021072609392264d8ea746a2008c0a102552a20084296daa48e124c081422dcb372a7cb89a75e9d3af02836aa22617264c342810b3020488955e3968936bcfa72e3d193),(8201,537399654,11,0x4dbf5ebdbb3672baa470b020e8918226aea59570c0ba9544c2d0a0462408992c54f5bb366a9d7470c0aa7444c2d4a042ac0818226ad5aa675d2c369b1e2cc081825dd54cf84d192ebcfab36bc72b143e7c79f6ad6d52476124f8b1ea8ec4f8f1a566cf971cac52b1e25187),(8201,536942694,17,0x439b029f28923e17264dea892261d51c452db689226136dcfb72cd4a15914edda48ac5b5e9158471e6e58fdfd5f491c2dcab72c7dd1e344853936e4c192e129d7af4db4911f0f35223e13448b1f3752df3ab68e136dcf96d51c450bd3a6da488f879a911f09a246edd26d2c44b9a9b4709a36dcfb72cd4a172aa052008a0c2932204d3af5e9c990e4c19bd7b8a9c2309c7461d0a35fdcda585d1a3c802085e389162a6d79f5a253971e1e3c99102bdaaf22e2b12e1c28b1eafde588b1a3ec4a843066cdaaf954fb587bcaeab0af1c78fe5534b61f32baac279c1ccaac438b1a5028c57b56940a315fbcb116347d8953280208664999b5a247b32e8c393),(8201,537464934,24,0x1024cd90ac50f170e5cf96db051385c997468d8e141e7c79f6bba9f3b09af18384c3e3188a3e38f8d1e1c5cfab36a4cab148c38b5a3c4849b2ed5bf2ea5ec2e0e193d7aa7995d5617448b797552612879c1c7064d2f3eacdaf1c8c38b50290041ea0488),(8201,37558,31,0x40872ece2fb26e1c5934ac3962c9b84d33245f167115c6864dc260cdd6255899222accaae834ac229d9a6048c3b32cc89b274e9b02446453604981130eccab146d19316421cbb3428332444ca8302a83324cc89b274e9d3bb75c651370eaca26e128e0c1c335285b7065c1a3071b966a50a9724468ddb14b94913709230ecd1522eccab146d1931680808b1028d5a8dcb1726c0a302240c58a3535b5447094226101010f4e3d32f4a9d),(8201,39478,28,0x438122ce2e326e1ab77bc593709f666cb9471954dc2d0a153375895626488aaba62a9b84ab028c093832c089821428332446edd8f66833246ed3324ccd910cdcb9f2ae0d2814e0c9840404138122cd3aae32a9b84ab02848cd3ada4ce1b84b270c5d814604888aa6c09302260850a142edd7d944dc2a2489b85c491370b63cecd1636a2489b85b162e7ccd7a6da489b85f712370fa91a3e1b92346c219f0e3c65c491370ba3cecc9a367da166a5ca9424468dda56db4913709b24e0d2814548b83261010108c987af0e8d9b6e0d1820ccdb3224cbd7a36f5b5b4709b225d1930ef4fbd32f4a9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(8201,561718,17,0x40a142c58712348c2e3291b86f56e246e1562cf9b14a2489b86fd76d2348c35b691b84523161cdfa91a461f6e48dc229f0e3ed4b953cf4e9c3372d512470b52a754491370df7dc48dc27da972b6a892385a953a725d491646116e8dba1478d479d32450f86fef33e3e13ee8d9a462c54c762992387c2a8d0a1c1db066c5db1e2c48a5d97cda897845f28e23676eddb56b9491370923742546486c41918716f87127c59e143c7ce736b08e17a71a943a565dabbda269786d7691a5e12454f9e70705b936e4e99bb2eda912f08be51c46cedd976d4897845d07448db52875c1c2ae0c9a5028c089162d58adc34ac2ac59c7274db12a66b56ad70d893875c3833a365cf5cc9cc5a656b984e9cb9632bad5b0eb95d6e12f95d8833e1cf4fb936c4a993af8e1e2c69812605052010c0c10),(8201,627238,18,0x15ab5e48ec57af2471a061ba91c69585748e370a30e2ccb42a11c48e370a830a85887a74f9c143aeddbbc3891b85c18327ce6b6a8961d6d5d2c2f4f9cd6d48ec23b5b52470913b771712370d9746cc1cc5948dc38b291b85d1b3065a916a74a9a2e520448f7efdada43e19d33670f8473a146af4ca1c3e11cf4e3d2ae4c19367777cd1f0ef6a83e17a70eeef9a3e17a75a1c2a7d18b0ed8b941172e5ac242619d3307098473a146af5b31c2611cf4fb93664c1dd1c344c3a5ab09874b52130dbd2d5c4c28c38b35fe968984dbd3e5f4b51130917a64ee8e1a2617a74a9cbb1e74c9143e1b66287c28c59a156cc70f847073ad0e362ed0a944020216bd7af4048d183c291c68d8550a16fb891b8647d2370944e5c3887dc48dc33b891b84ba428983841cf4e9f3902a54ace2469185c187a74b953922440d864692230c8a24461e24488c270da72e8c587914486c322891d847383860a43bdc5c90d84e2a1c1d50b5060508ad0ee5b3ae961b675d2c2f4f953b3b891b86d9d74b0bd2a74e48746158a362d3872e90a201010d55ab72a736b08e14020218bf5f9b5b470a3161cdbd3e72e3930f4e192276cd9c5548dc2e8d1b318ab88cdcd1c54dc2708dcbd7dd1b34f4c987a7de9c3a55b176c50b06bb76ec68d2922b10a462d0080e1255c91a361401045c9621419f0e3e70cd4a9610087861e997a7ce04f2d512c2f0e143b1a2408d6eda891c6e165448dc2ca891b854182229f1c3e65448d1f0b691a3e17c7de1839b6291b85a912e6c7231620a07912a3c648e344c3b2471b84a0e2e8c38b3162c62962712344c2d0a113867aa123709814804048090d8923460f0d491a36116b850eb72d234a1b0ae1c28ccaa8daa91b85f1f39b4891b84a0eeab48dc228da3169cb87112254aaec2a91b85f1c3fb4e91b84b8e461c598b92c4b870a40212140819e4b158b5e612c26073d32f4fbd3874ac897524591845a00821d1b7461d0a35123ca98a1c4c22a6487130be343918b0e804046c5db146c18b1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(8201,135862,11,0x1369d3b751e9cd57c452fb63c59e95336ea546440b6aa626041b1628f4e3f3c69e997a54f97253e048a74ad733626c18f16adce551d84b3a3ce0e1a6050bb024e4c98214af57cea5d2c25cf55324761bed8bb63c18b12404287351c461747892021cd588c3b326840ea75ed4ee6f48ec2c080e30fcf1624ecd3d2afcbbb327d58a36769ddb76efd391778a992309c404043a3048f1a5e3958a325569d2ebcfab363d193),(8201,137782,25,0x4dbb76fdfaf593860f4203810634571107c39f1a2c6ebd7464c3b42c50f43bf6a877c64ce120699926e58f5fa4e083324dcb1e7068c33364d3872e54e43b56a3f77323610c49f973ddb388d47edf646c3ddcc8d84f76fb2361eee646c278b06b4cc93f3c5e03810e081a30ecd935e397873e3e7cfaf52a5cb0f8d1ea6e4db024610082098316d665d4c3acd88b270c50bbd2af4e2326383ad1ef4f9d),(8201,660022,15,0x5dbb76fdf876a471532461106958a5e385a70e5cf43bf434719570908141b6554b0ba34484270cd08342c5178e3c9cb87562cdc07021c103064a9c86bc5af0e7d69d),(8201,201382,29,0x13e7dfb74e9d4ba45e124f8b175428d1ebf7ad673247616c189162f5e9d799548ec2d83156c51f1c245a97f9ae961256bce5b630b93261b147c71b122c5cf48bf0393b17352e7614c583047448bba3ce4c98e6a388c3539a94230947c59d127c70f2009cd588c3b3220d2b146d1931c2e5d3b752e539d7d47178473a1448c16a7aaea2585b162450d3f3c5d19317621bb26ec59abd7b96314bbea60ec22d40a1038b4b7429d8b3461f977e78dbd32f4abd387d68f),(8201,725542,31,0x10e6c79f1ea544c58248ba83616c59204285de997a5473d3818eaf1e2e6cb9f2ec585468450db05617469408306de997a5473d3828eaf1e8c587),(8201,266934,31,0x1361cb816d92b16343256130c4899b3de2c958589133658117065d1e3068859a142ebee325617dc699c26ae6542b0be2cf8d1e385199762548995061010102aad6bcecd06dd5c575a1c2858ab322eccb32efcf1b5e389af163e5c3a356c2010c0c14665c833224cdd1b102a6b8288e1282394711b31610086060811464c5bd38f4cbd2ab479d),(8201,268854,31,0x1361c7aea8d8acde7669f9e3742062aa83617070418c46c440c94b302edac0f0a1e5029c1a3820c3132ccdb12044addab56ec07dc646c2ccdb83020e363c5189022668698aa361214205ddf1546c2644186871a106c78a598176d3e3ca05383470418626599b62408952c1aac6bdded38d84d3f3c19b9628dcab322ccd9726bc72f0e3ec5840208478746a372cc0a201041991265e8c0a7535471142fca388d8860408a3261cc3d38f4cbd2ab479d),(8201,791094,31,0x1368d8ab523cf876aa68e2f09a0000a088a0c06c48c6a8d0a7e6c58e0cfcf370e58bb028610082152c6b8288e13052c2010c0c3028408bd38f4cbd2a761af16bc38f),(8201,332454,21,0x1361d9bb79d9add5c575a1c2859f9e5e399973e6e5e2ce2818d0c9586ef78d0ce13ee0e1a08a0418158ab8aec0e31655c2e0c086810e14665dd9f3666dcbb7677a1f2b0ba3ca041834bc70a3eccdb132ccb91274e9dbb77eec8a9a648c221c183878d2f1cac519225d79f566d193163e7cfb74e044a97aa68e230e03069b1e2c18448e5b60ec3d72db184f735307617478d184020235285efd7b1cb6c2384c3e3459a943cd4b917a7158a36f4c8e464c5bd3eb479d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(8201,856614,6,0x439f367c7b3536d5753094a8982362858c54a898216d51c4508bd38f4cbf36f4abf3c5cf9d1d7efdd3ae3616c58b9e566d79f5a7558a5e3878b9f2e04d9f5af2a34f4e3d2a513974c5971e3e744260828723169c787),(8201,1053366,17,0x408736bd3b0ecd728e2306de993faa38a86aba48e15d12c8c2a851a24f4e3d3ee4db93064bd3b0f4e5ff39c479e9c30e4c9b7a7da972a769dbb7534c9186ed4e324613879c1832b4e9a5e7c92b36bc72b143c5d096ccda8146118b6648988910e9ab362ec4bb2b4e8f666cd31328c59360485303080410),(8201,1055286,15,0x438156eddef1650c375c1c30ccd996e599923e5ecddb376b62e2cae12cfcf3834c091c367cc62ae2337716715d7070c333665b9f2e56eb132c4a912142ad08f66ff78b2ae13ee0d19666d40a0c60ab32e4a847b575c1c7064d3336a050630ccbb32445010104ebd3bb4e05da15efb8daa9617468f162471c9810c481b3244aa3269cbaf3e1d69d),(8201,1577526,15,0x176eddbf0efab362d3872f6ed2b142e1ca71b54ac22978e4e5c3ab166ebdface89270ce8523166c3c69dc5c6c2193872ef8b3e1c68f407021c103070a9986bc5af0e7d69d),(8201,1053606,18,0x439b029d1a2f4c952f4ec57767cd728e2306f547117bf5e7cc9222617c687360c58f352ef4f95a7aaf8afb63c59a952ef4fb93664884a74e7dadaa5d2c2d8b1ea8ec522e70d8433a3cc8b1a1cfcfa008ac51b2ec08b03040edfa76eddde2a719c27158a7460d192e7979f566d78e5a7478b97565d9655c50316552b0ba3410c62ae22064515665d9915a747a316ccd93),(8201,1118886,21,0x136eddbf7e1d3b722a719230885629c1834445dbc59c4e0c1a462d891265cf43c55c4ccbb1224d58b3670cc3b37b7571165e39f9e7668de2ae2336e5d9a1f54ac2a043a3c6178e1469899666c8b72e4d78b3e3e7cfb77afdea722a3b1087461b062459a912e6ac48a7ff951184bba2420d79cb6c617468c1e7a7158a36f4c8e464c5ad1ef4f9d),(8201,1055526,17,0x439b029d3af5e6447130a60c58ff2da48e1bee8f1a7a7cab9326c96a8e29facc8898473936f4f994e19a952e129d3e756d1c2e4cbf3e6d8184e190046a54bb02440ed7bb4e9d7bf61c6d54b09c7261d1a3c5891b6240c955e7d3975a747878f1efc0a176edab9854ac22bb7dc570be3c68e15b56ae2b11e1575c1c6254d193012eb12ac4c905e38fb336cc9065a747b32e8c393),(8201,1577766,31,0x1361c7a3663cfb5deb94984d302439f9e40103187e6c86a8e2b13da44e2f0aa1439f9e34fcdb03040897172e7cbad32c70f84b5eace891a4c5830a7e7873f2e6d18b0ef4e3d2af4c9d86bc5af0eb4e8f),(8201,1120806,21,0x4d8776cd9bb5b1716570967e78e187669992367f157119bb76cc77dc546c36ae54a1b08a7c68f3ee2cae17c78b2f1c18c1c664999b3ec4c91bb7eee2ce2b5432a958453810e0d183879b96664999b32cc8b73e5c9d3bb4e9d7bef36aa585c6d54b0b93071d1a3cbc7270c5891b32451935e7d3970e3e7cfb77ac78de2307afd37448f53bcdcb3a3c49a912e68da326f4c8e0ef4fad1ef4e1d),(8201,1643046,7,0x1365cb9f3eb4cb1c3e12d7ab3a24693160cf4e58b0a841a7a7394711822f4a8e7e79e997e5cf9b1476fddbf7715715d952387152308835756e2b8451c72608995e38f1536bcfa72e9c32d3a3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(8201,8393398,19,0x1365cfa32ec4fe6860ac2f4e0e7e7981230ecd0a402083d2acc8bb327cd9d814283324465d0664999136a05181122c32562c6b64ac26d891336ad33246d71e1d672c594f0b12266cb322ecc9bb39338989133659917664d966448d0aab66ecaae854ac229c1a386f1571192ac0a3024c0898402082d3a3d18b),(8201,8395318,28,0x136edda14285eb7b66da584d9e877a071b3296110e8d9e5e393860e69a1624c4994238b8cab85a1462448407021c103054cc3b56acc07020cb322c0812316603810e0818edf719c2e0c19356a855d31715c25581420cc8bb32619927668dc6b5b5d38d8495c3621419f167c69f9b3c4d78e5e1cf8f9f3edd1e756d1c245e95a3ceada3848bd2af8f1a36f4ca326383bd3eb479d),(8201,8917558,31,0x4db1610082146a6a8e22846a64fb0b61e72616c26e5daf32a18c2285bf367b25b14e9f3d187162a1e552c76154285a60e3833e3c698122c8043022c0a1030f4abd38f4c9d86bc3af16b4e8f),(8201,8393638,28,0x4d8702255bac4c91b366ee2e2a3617e7978e3e6cc62ae232c48950d678c594f0dd767cd996061a1660498116854a10a1419922376ecbbd4b6b922b0923d5bb7d92b0b32249f1e3429d9b32d0b2f1c9031f6854a2020109dba776050b6e0d1868502312054899566d1935e7c58f9f3edd1a1aa388a728e231139d6a470ab141900460518182044dbd3239e95464c5bd3eb479d),(8201,8458918,17,0x439b6ea58e75611c26100808f4e1f91cea891844728e230ac51bd51c4529dbbf22a44b230887428f3d38e4c1a24f4fb93666dcf91cd489184472c62e6a611c26aa6d8470f35623420c3d38d4a0e5628dbd3ef4c953b6eed3b77e47153246110e8c1e5e3958a3448aad3a6579f566c78b972eddbbb672a1f2b0ba3ca04185e38a9a3f76edab55ae2b1067c59e145020c1e7dc699c2e0c3e3c68e2f1c7d89532b4e8a1eccda316cc913),(8201,8395558,20,0x40a7363cf9f66c3b34f4e1b7a65e953e3831db37634f2323610cd0b1c8d232a8d843342cd0e1532b4e8f606118726c093022423c3bb1aeaf3e39a16391aeaf3ed0e0e6858aad3a4c7cda3aa38a84fd66447c239e9f726c93d38e4c192345e996a44a9dbb75a1c2abcfaf1cb4e8f464c3a40c80804),(8201,8917798,31,0x136a544010851b1667c3c94387c3ae52298434b996387c29830a2c1c73b16fcf1b6048d303080210d51c4c081128f4abd38f4c9d86bc3af16b4e8f),(8201,8460838,21,0x4d8766ed9bb6a86152b0a8102978e7e78e1876699923e6f1571408d1aeaf3ed0e161d8cf22b843088d7579f68707342c804240c10a19bb66ec08da4ea8d8433ee2cae17c78b342812d2814e0d08386178e6648fb336c4c912776ed389a62a89842466859a04286e2466858a68e2a261ada2a9098491ed26544c2590086850211386578e4e191935e7c38f9f3eddeb1e72db184c1ebd33670f853062d63fa9b230aa1421d183c69e9c36f4c8e464c3bd3eb479d),(8201,8983078,31,0x1361c79f5206b548a615428414a898b242810706172e7cbb1436c1585d1a316151a506040a1cfcf1b462c3bd3952c73ab08e130804047a7354711422f4cbd2a761af16bc38f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(8201,536875702,27,0x10e8559162c57767da163866b3a3d61a1c2cecc9a14c0c14ada658ab84b5868718186858a62ae2b0d0e3b34c0c342c50c95665d00820cc933224e048a6c0930226084fa53a7243620d39b062cfcb9e24ecd1fa552469186a48e370f55246e13c62648e370d491c6e16c7831625479a91370917665d9f343901010ac52326ac78b),(8201,536877622,27,0x43a74e057af41b491370d87dc48dc291a40f85234a1f08ad92346c219f0e3c70c946d244dc2e4c982abc79faefa489b85d995e3cfba3ce8c1aa13ad99b4b0db54c4617428d2f3e3e638d1f0af1e39b1e6c18a72da48e17469c99305843020488cf99b38dc35aa98e370ba1448d7f3366e1a54eb302845d1820e891a3d31d8a66ce370d3d6638dc245d12342bf99b370be3479b952c3a75f31c6e11cfcf372c7d3864e3cb878f423d7acfcf2f1c7ec658dace133572c6d570956050c57cb1b55c255d9f34590080c4199266447a30eccb93),(8201,537399862,15,0x10ed4ab56a3243620d1db066c5cb124040c083d7ef4eb67686c2d89062c5ebc7caeb46c2d89062d1ad9d71b086a0d8a48ffccadc2e0e184021b1420d89360c58b9e34bcfab36bc72b142eb56af5a55af24561152dd1b7428d302048a943d3af5fb6b996c2e891b342a54b95fdb31185d18106cd5d6cc561caeb66c2e893a366851e2cbcfa72e9c32f1c8c587),(8201,536941222,23,0x10e9d3b76df48d2f0debdf48dc23853291a5e19539234b1b086117a46978471865234ac31921b106401045091a5615020c40be648dc2115085c1870a3c6578f3f7ef2f1c3df48d2f0ce7d2346c21950e14bc79f911aa4881b0864011234b230af1e3843a30e851e351274e56287cc71a2615e3c7046c19b146c78b12233ef5a99238dc2d83122d4bf5d237092fe638dc2d83362458f48e6a38dc2eccba24e8f18a8ec4b9c68d872a8e370b6245837f51a4617460f3b3280208343a75abd238dc24873f3cecd1f562958f362e5cbb769f9e3f6f2c6d67099ad95d68d8432f1cfcf1fb79636b384cb72adcf9634cc93322287a316ccd93),(8201,537465382,15,0x10e55ab51aeb5e1b0e575a3616c48b063c61004111e7468dfe568985b1408d89163c5efd7af95d6ab84ab628d89163d6ceb8d872b676b0b63cd89162e18d2f3ebc72b36ac50b8d5ab4abad78ac395d69585d123428f14402024b9d2a57f95a461746043a2468f1bbf6ede575ace132e8c3a2468f5b5b6561cadad6c2e8f3a2468d8a2cbcfaf1c9cba70c8c587),(8201,1073746614,16,0x1221cbb376adacb1699c2699922e7f1671156244cad3a3ec55b0f4e1dc5954ac2f4e9533667ad1eecf9d7664d332ecc933226c9d3a6c0911566d193563c58aa72e5d9ab8d0cab84a995a7478aab5b2c56570962accb9b605118b26c09302261008),(8201,1073748534,18,0x1021cda345e992b42a5be51c46dc1a38635512470eb3223e16c18b6a8e22e52879aa88e17a70a3930669d06a5396f13a3460dbd32f4fb52e5489da75e9d7bb42eb43851c98325569d365979f229cbaf1c9c30f0f423c7dae506c3b5ca8d8569d2b5d79f1cd8b061eccb94461d9912622458b155c6552b0957a74c9ca6e8db2266853030c0a302280410),(8201,1074270774,31,0x4db1610082152a55876bcca86308a9f1ea68e2f0aa141871a7e6c5b70e5d8122cc08a010428f3aa88e122c081430f4e3d32f4a9d86bc5af0eb4e8f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(8201,1073812134,17,0x439b6e9d3b752a6b3222616c18216d51c451e9c3448b9f916b949123092e6a448c26900411ca388c2b146e9cfa7aae9238665d13b0b60c5890e2ef4fb936669cfafccc89d84b5781cd489d8443528982160cac50e7264dbd3ed4b953b4edddb74eef0e34ce17060e1234ac52f1c5569d325d79f566c78b972efd6cae7d6c25aeddab748f8d852042870cef73e361deec458a865e38fad3accb8a1eccda316cc913),(8201,1074336294,7,0x4dbb76edfc55c519a166810a44d1c544c2123342cd0214726089b3854caf3ebc7272e9c30f972e7cfab62c2a3423ce68630a81060a58b0a8d08e51c4608bf2ef4e3d32f4a9f1c6c52d1e7518b),(8201,537002678,14,0x1361c89102656d3270ac25971e7068e3028c0910302a5db5468550a15ab2e0c7b99b15ad72a94c3be552b84ab8386971e0c59997b54bcd66530f9bccae12ae0e332eb83163ce0d195028c146648da0202179f26bc58f812e5c39f5b7c9f2b0965c79d9a3eccbb3244cd8a916151a154e9d6acb831ee66c56b5caa5f0e9954ae12aecf9a5c783166052d52f35997c3e6932b84abb3ec0a2e0c58f38346558a365d812308c98b587082d1eb040c),(8201,537004598,8,0x1361d0a132d528ed8bae0c58f73534a61e72a9ac25bce6a530be2c7979fe6ac46dc19343ad3c3ce0d1c28a05188f5efb63c5abaa36298faa90d87b7d51b09ad95486c2f8d3c3078e142b3ad28302991a6c78b2f1c7d99b0cccb92273a6509d5e83624591934e5d79f3c50e2830293865e3838fa1627ceb13aa6541b0b62c78d060eb47ac1ca051928b0e283031010),(8201,537526838,14,0x4d810e3c89f1eb5aa9f68bc2ecd9a2cc09173ec0a2e3c6170a0c2e5cf977ab3a246b799f1f0b72e59706367d71e148c587587082c10321af16bc38f),(8201,537592358,12,0x4f9e8c58780b042c083968f),(8201,537133750,14,0x1361c8812265be6b6cac2e0cb0226dc1a38b8f18202a5db5468550a17af517065a152c73ff3a9b0ae0cf0e1ebd479dea570957064b3838e8f1a28ccba8146199136808085e7c9af163e04b872e7d8e6860ac2eccb02261d9a3eb8f1b262a4585468553a77af517665b952c7fff3a9b0ae0cfcf9ebd479d2a570957064b3b3ee8f1a2ec0a2b146d811308c98b587082d1eb040c),(8201,537135670,14,0x1361c0913245e99c58ac2b8316706971e14c0a1c6044c108f5efd0a15ef60706540a34d0e152861991365971e0d42d5ba1ff953384a383864f50a37bcdaa5309e6e58a947071c1934a053336619912e808085e7c9af0e3e0438f3e3dea9f686c2b851a6e5971e0cccd9f6644b939162e53a762f6068553062cecf99365d811286971e154eb54a7ff932b84db73e54f53a37bcea66f09e7068c9b6e7db952c9c330285d811308c987587082d1eb040c),(8201,537657910,14,0x1360438f227c7bcfb458d85d9b3568000282222301e1231bb326ea7da2f0bb3669b952cc08973ec0a2e3c6170a0c2e5cf975ac587664d30305267d61f0b72e59706367d71e148c587587082c10321af16bc38f),(8201,537723430,12,0x4f9e8c58780b042c083968f),(8201,537920182,8,0x1361cba0cc933226e85066488a830289d3a76e75b99538c9184e197460f1a5e7c911566d1935e3958a163e7d89d427d8eea64bc264fba368c9923c6961c506140a16b072d1e31010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(8201,537922102,23,0x10e6c09f3a9d3604493f36dcb1e3f22c56bd4d811746cf9234b8f0aacc095360458123c6161ca77991a6c7896b36222dcaac38dcf961c4272814b07084e186271e1e84d992245a98e0e1a5c785185e7c70f9f3e3daef27c6c26971e0cdcb0e3eb478c666d00820cc933228c393),(8201,538444342,14,0x1360438f227c7b5e6550d87ef32ab09634c0930225cfae3c6170a0c2e5cf977ab3a246a67d61f0b72e59706367d71e148c587587082c10321af16bc38f),(8201,537920422,4,0x1361d0974685b98fb8c9587a6522b0be2c78e2f1c7dd1a306685bc5954ac265d1a305599714ccd929742ddbb53293e2c70f2f1c7ccdf99cbee1585c1938bc71f7478d18665c53336cc911273a64eb74f6a921b0b62c48d2326acdaf3e78e06562978e163e7ce9d6283a246a7f8c62a74b06122b092228c999566cfba3460f2c38285ad1eb07240c31010),(8201,537985702,14,0x1361c0915ab33245e64ce6299c284c3f4ce0984d1838597065c78504892e65ae2a708c26ad3324e0d1838ccbae3c6d70a0c802085e7c9af163e02c08b040c),(8201,537922342,23,0x439b0234f6e7cb56bd7a9d16e55d997428db022c0c1a3e4afdea7ae532d85b9522c891a36dcf96b5e6d52585b16254e9eb562f39a9bc2c4c95226e9b022e8d927c7df1634b85536049811307961c1c427cea53922b10a9ce851a24dcb1e3e8082c1c11386189c787a136644b59553b58570a34b8f2f3e1870f9f3e3daca47c6c26971e6e5830e3eb478c666d00420cc933228c393),(8201,538444582,14,0x4d810e3cfb569812307d71e9f1ea91f2f0bb365cfae3c6970a0c2e5cf977ab3a246a67d61f0b72e597065c7851f368c587587082c08321af16bc38f),(8201,537987622,4,0x12264899363c3ad338b0984b3324cc8932ebcfae3cbc3ae0c3c718382a74eb11e9ba368c9ba241cd785627468c1e14b47ac1c9032c3831008),(8201,538509862,12,0x4f9e8c58780b022c103968f),(8201,1610613430,8,0x50a10e8535d4491c2d8b352a5e6d8b0ecc9a587160e18ac7ab146ca0b664c9119b0e5d06649991364e65b7065193566dc1a38bc70b1ea05281861010),(8201,1610615350,18,0x438f1e0486060850af5f67d51b09f2ad8b144040433361968c1eccbb3224e6c0a7229d8b1d38c9584e19b0b0e0e7468d8a60613862ec0a302242758a162854a243616c58a192269418587032c1ca0520202064c9d32850af5da162a9cbaf3e508a83070520202178e4e1968c1e8c987),(8201,1611137590,14,0x1360438f1e44fb553ed1784d54f39c98c25b9c58570957669d99367d814604981130b85062e2e5cb9f62c3b326ab3024c0a183e6e5cfde67c7c2dcb9f3659706148c587587082c10321af16bc38f),(8201,1611203110,14,0x4d86bc5af0e3e02c10b020c),(8201,38070,28,0x136eddb30ecb3224d58b3702cd742a4e1562cdb028c08905020c1f2b021d5ab6b2c5a6709a666cbb42cc0914d31715c2d0a1562449b8304148b5220c8993268dbaffeaba384b9b7a7de95228c9a0202c42d12f4c9d),(8201,39990,28,0x4d8166ed8a7a38d9387471a270be3c7cd9a60498932ac0a11aba62e2b84ad3ab6b2c5a6709a666d1872ed0b136049a15294dc9b604989362558142266ae942a4e12ac0a3022e0c98214285da162cdd7dc491c2e8f342cd4b9f36699932454a11404149950604099346dd7ff56d1c25cdd9b6e0d18666c9914041e9f7a5443d32b449d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(8201,562230,16,0x4991266daa9e6589784b1e7a7d8127069c9b70718147a54eb02264c0b8766ed8b3a56e1384d9c6050a91ab76addad69f9b7c68f30249c3342c7cb9c29734c5c5709cb172eef962ae16e5cf9e6858d3024d0e142b72addac9c35a6049f1a3cdcb1f726cb9c60518952266ae342a4e1c55c575b9f2ee0e192ac0a3024c08980f66cb0226159b52645ad3a25008),(8201,40230,20,0x40a7666d7d71a59c2ccd977a7de9c7a54e99b376ac6c67906c219a162e7235cb86c57719151b0b72e7c71e0cd0b343854cad3a25818461c9b024c0890871e83324cc89727368d36a5cad7d66447c25b547150a54491c2d8b127a71c98325da9522768d3a146853726cc1924d0b172b76ed0afaae92385f712470edaa48e13c7dc9be35491c268bb42c48e3930669248923e1a6e4d9968709342cd4b9522b4e89464c3a40c80804),(8201,562470,25,0x4d87028507244c5dbb5a8507d2447c249f1a726c8bc307ab5e48ec439f71a4b0bb36e0c1a254286daa48e12249f1a7e6de183c5cf9cbb5ab58dd8487c26377d21f0ba36e8c1a2479b973ed0e15bad0e342a592062812255c55c4c48954e5c35dab76b467c38f30247d3866858b9cb976b6f8c8ae10cc09372e7cf342cd0e15604581828802100ea4589970e854af6bccb16f09ee32c5ac3e7196384f1a2dae2ba987fd72c7096ffcd71c278bb0245100420e48b9301cdd7a97bcd695f09e2952a200842f6b4ae7611cd83363c50b17461c5bd3ef4e3d2ab449d),(8201,627750,31,0x4d810eaddad76adcfa23e1726c8997861f0e3cd0b1c295ab5ddf1547c363bddf1f09a726dc982264f3438526547130b42858addbb5aadce2226172608be1cfcd9eb5c3ee3584d5ac6e652c3adc923848be1c49f1a3d7ab99c3b08e7669f9e377a899f3b08e7069e1e726cc143865b966e54bd5ad72b8ab6f72a961244530e3c552144c593970c1ecddb37687d5470e9422261d289d1c218bd0faa8e16e5cb34285489c30a4cab368c38b090ecddb376b715470ef5a23e1deb911c218a56e2a8e16850b372e5489c36a0c29321d004522c4099326cc7ab5ecf9230a617669b1e7870c162819f9737523eb2288e10daa388b947a708bd2a8c3a0082c43d32b449d),(8201,536876214,11,0x14e9d38136ddba0cae89185a9528e0c1a32bcf8f522441760409119aac7ab126d193),(8201,536878134,19,0x11e3d7ad7bbb9f1b0b3366895c3623cbc71fa142050b57fbc9f6b09f7064d3336d8f1810508c893571571156050cb022610082141b14664591024596890c3e859b5962d3384d19ad5a7dc3621f3ea3e38dcabe347d70f1c783302862d5a9f6ffcb1670ad12647b73e78c4f9125c1930b448f6e7cd16402199b20cc933225d187),(8201,537400374,11,0x4d811e7c79f63b7da3b0be3c6a87ce1b0f94303617c71f1a3d950f9d85b1e2cc093028c08981c19499566cf9720a4409bf7af5eb3db8d3384cc97021c193174ee0d85b140c70d162f1a3d0b56fccae7b0b8388041931224b832610083441b126c50b96b86c55ee57150cae546c241b122255b146c5cb063cbc72f3eacdab123d187),(8201,536876454,27,0x43a1265d5af6bfcb16709e76698182c53157156c64546c219a162855d9f1e667cfb561f1c3d577c55270956050c0e7669d993eb4789665d00420cc933224e6ab1eac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(8201,536941734,27,0x10e4c99756be58b2461f32c54c2e0e187668b144013157162caa461bde6388f383861d9a2880215767c799113e7d8e68609c262d587c70f28302073b34ecc9f5a3c4b32ecc933224e6ab1eac48b),(8201,536878374,23,0x439b0225360498112842850a1ca248985c9930488d29c91d8875beb66d2c26e9ea9626a548bf367cf4ebf7a67123b09c7460ddf3247613e3a86daa48e16a548ba3078d12a1aa38a8393065a1522d891628808044e184a71e1e84f8d367d4d64246c38c8c8d84cb03051b951c243372c7ecdac69699c26aa38398d2cab84ab028e0d1832b448f666d00420cc933228c393),(8201,537400614,7,0x12e5cf9f5ab56a341c9832c0812d4ec445b95285e67ce1f0b72e5ab40acc091028982272e98b06ad62b302443ce8e1f0982952058f31914c3be322b84ab022c091960608144c1033e38f8d3e2cfcb9e1c7cd899726b46ad5ae79b4b0ba34490102810f5ebd420340853271a5b0b22441c18386a8757369612513fcae6f0b0245100421ff573784c50ff8caec241d127460d1e2c64daf3e9cbaf1c9c32d123d18b),(8201,536943654,17,0x439b4ebd7a7cbe88f86a388e238d8a260819b4911f0ba34f8e3628f87360c789728e23058f9b89aa24898500809aa388a270c5e9d3e5b491c37f97d2470f3bbe8e12c7dd1e344a9f2da48e17468918375ab5b6d2c46db9fb6dcfba3668f126a513866e58b95814e9dab7aa48898754b1146e54f9e9d3fbd52470b72a7cf4cd24761992384c3b4c91d84a3e38f8f9e1c6a7363d31d89b1e1cd8a16249c317726dc9808a4419134ebd3af13499513084bcd0e363c50a925e396892cbcf9b4e5d3861e1e3c7af5ae1b156485021e5e38fdab502a6571e3617c7ce6572a3612a224d7ef2b98c2f8e1f6254ca01011b145c38f18c9ac57fbc9f6b09f3195d8970e3c68b3324b44b336187a30eccb93),(8201,537465894,9,0x10e5cf9f5ab5648ec5aa891d8759923b0847461d99344b53b1116e54a1799f387c2dcb96ad02b48fa476124a0c293220a26089cba62c1ab568161f1c526541810513040d62c291065f1ce92c46093e34f8b3f2e7871f361e3c09f1e7d6b0fb091d84c76fa4761344ac54c68615c3cd0c23848b09622455f1c30f8d1e526559b3e5d2144c587040ca44230e2d68f),(8201,168118,31,0x1360439729d9a375ab56b86c4b87066060a1eab75a1c29bab89a142a5aeddb5df193384d383070cb72adcb33365ec55d1c54ac25581438c0c332ec8d12144ecd36048c29328c9ab362c8598741992266d4994041418522c4099326a53af4ef54a247611cecd2b146db1e2c4b5531537e6db126c78b17288c9a0202c43d32f4abd38b449d),(8201,170038,25,0x136048874e9d8aba38a9584ab02871d1a364a953ace8f1b3572b5ce2456199c48ac239d1a3c718142575b956e7cb270c5c3c7afdbec8d85d9b3f93299586d5c5625c38f3b3e6fbc994f0bb36699122c1ad77934ce1bbdf193384e1ebadca96bbdf193384e372adcb1f34ccdb3245d187262aeddb94fb7d54f0b0248c393726dc1a3c7eec36e1db933e5cab028e0e1820a44099102ddea95fff35cb097461cb3024789b834e4db02840c54af5d18727aa98a879ad2a6130d89363c58b94404043d2af4fbd38b449d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(8201,692278,21,0x4d810e458b362b715270b42870d9ab1a38a9585a14397347195709cb97777d9570b72e7cf343852fdcd2b715c2d0a1c2ee8f3b3e6cd19155b7d3257096604aedd7070cb73edcb176050c079176d3024acdb834718145264c2b148c38b210ec4ba162eeefb8ae16e5df1e3e70a1b34a05075265418404148b10264c9b152847bd7aa54e2f0ba3638d363c1af5ea8ec4d830e34d8f17245abdebde5471787ce6a3b09b1c6a3b60c78b352e51e9f5028c3d388c3a0202c43d32b449d),(8201,170278,6,0x1021cdb35ed58aef4a9c3d5f2595430ff92a8613cf4e342854d16b0f4e3b347d9973752a64c2a9e1c9b615c26f25954f0f992a9e13dce4b2b85d1e3669e9f6e5ca96a96abbd3eccb9b7879c1a2cf4a9c6050c54aef4feb4cf2612ec0c147a71e953352a3d385599764598142476eddada64a9384b5d6e7cbb42870adaef8c99c26abdabbc64e2185a143878b332eecfbb346ea5abbde4fa785b173e78b3028e0e3834e4d983352a57715c4a8d89f0e3c7d8183855997645981424b4e89274e9d4a95dc57138aa46e1715486c2f87097468f1f3951e9c3a56e55715c456f261cf4f9d38d8f323458db030c0a124e5d1930e428508752a577d5c4faa91b85f5521b0be1c25d1a3c7ce547a70e95bf55f57115bc9873d3874fb63cc8d16666d9972752a4daefb8aa58554b13a3478f893951e9c3a553974c591930e609242880804),(8201,692518,31,0x1361d5bb765c0acd0b240c12b3024d0b10156ab7dc2b08a7669c98372ab5c9143e1257158830a7c39f1a7861f163c70c94ad5ab2a962a972a90d85f0e3880210dee7d5c2e8dbe1c689063dbab88b40adbaa90f849240c12e5dad6b79152b08adf2915c2683302464f3438c0c20084203408d08162856edda9110042102b5ed6648ec23b8d5c4b0b83068950db5652c2fcdbe3449e183c123567c798121c802102864e372a9c3372c5c3d9bb75f57147acaa58981024f8d067c58f568cf871eb53b0aa58581025dd53ab84d066e58bc06041a047878a1c2aac5230e61499566c5899352a2008423d78161818ca47dac2ecdb0306882408d89363c58359d58c5e77ab184d3020fcf187e6cb947a551877a705ad12f4c9d),(8201,757798,28,0x136043912a5cae66389c239d1e36e0c9a315ab5648ac53245098473a3448b9ed26284c333870985f1e1c5aeddad5922b1127c39f1a7860f5648ac532471584771ab89617060d12d6e64ac2fcdbe1cf8d3c3078b9f32d0ab42c50555ad2ae5710a4c38f154e5d31648503079176ebeae2d1f615c2f8d1ed15c45ad68c2a96125a3ee2b85f1e34dcb176850a9f566d49930ac5230e2c2439776eb8ae2ddc6d5c2f8d1edd5c45ad6edaa96125bbee2b85f1e34d0b146e5ca9f36a4ca830a0507401148b10264c9af5226b94ebe16c49b1e0c5aceabe2ff55c8c2ac5360cd8f1636f0c142ef4abd3e8c3a0082c43d32b449d),(8201,299190,28,0x4dbb76cd986cc991562cdc0b30f4c5527093562cdb028c08905020c1f2b02443ab56ee2fb8ce1db164ac2f8d1e6858fb3365ca62e2a8616850ab1224c538304148b5220c8993268dbafae6ba384b9b7a7de95228c9a0202c42d12f4c9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(8201,301110,28,0x136eddb3661c0d1c549c2c0a10a161f7111f0bee348e1502833e3c69a1628808080ecc99b23029e98aa4e126c0a302241408310db876e4cb9f2b02453a70eaddbd3387158473b34fcf1f6858a62e2a8616850aa70c1cb9bab56ef78b2561ef8c59c268fb336d0b17298b8aa185a142a4eaddb5c3ee3584d38b941e1c01ee2b1067c59f0e7c68f1f726cbb12ac0a312644538304148832264d1af42deb9b68e136635471142ef4fd9ae8c3bd3ef0a18666d9972645e95404042d12f4c9d),(8201,823350,25,0x4d91024c8bd52affe758e12e58f383429c9b16c0a10314284bf2950bc2a050b726ca18404044b91435a54470944040439302dc9b22f4fbd38f4a9d8702455bb56ebee32561db164ac27bbe316709ac6b70ac2fcf3b346cfa70cd0b173852e62e2a8613962e5dc5f655c2dcb9f746cf1a6870a15b956ed64e1b0270cf873e3479b963ee4d9738c0a312a44555605315715d6e7cbb838c0a156044c100eb4ea916a4409),(8201,301350,17,0x408736edda175f551270f2aa24e136dcb9f30d0a1c2b429ddbbabee2386d6b72256114f873e3478fb42c71a952ee4da40c51c983226854a932c889853062cf0f1c315f59911f096481b5471172942a2c88e2614c18b3d3861a976a50ad0a6e4dd8d69691c3e6b4a384f1a7a7dc9b4819e9c2e51c987a54cad12743c7a156edd9afb8a9385f615270be34f8b1e127ce15a952bbd3e70b54bf6fcbaa630ba149871a3cf4f967a70aad12766b912e4e99666cc242819997461c984890e9d5b9766bee2a4e171b549c2f8d3e2c7849f3856a54aef4f9c2d52e58feea9bc2e85261c68f3d3e59e9c2ab449d9ae44b93a64da72e1ead4a95de9f38598993ac4ab32e8c39360603302880210),(8201,823590,25,0x1361c0a141c913176ed6a12df44a1f08a7c69c9b22f0c1ea1abee2385c9b232ef4cf9c5611c29c917069c9b31425edaa25611445f1a7e6de183c5cfb42c72ed6a163bddf1f09a726c8f9bbe3e1726cc1e6e5cfb438d0b154818a04895715713122553970d76add8dc62e1d85f1e1cfb8d3385d9b7c78d1f68593862e72e5ddf1547c3b6322b843372e7da163cd0e15604581828802100ea4589970e854975ef5e996387c29830e35d62d9585d1a3c5b5c5b2b0ffc6b8e135ff9ae384f17145100420e48b9301cdd7a97b6d695f09e2952a200842f6b4ae7611cd83363c50b17461c5bd3ef4e3d2ab449d),(8201,888870,28,0x136043bb777d15270b72e7f4989130a60c59a142b22b4ce2c2612d5aedce142617c39f1a3f8b8a8987470a130f1a3826134e4d916e7ca97d26704c258f5dad8dc50f86e44a1f0917c39f1a3d6af4ce1c5611c6f87dc6b0bb366b1b992b0eb72256122fcdbe1cf8d1e2e7da166854a564e5ee2b171738561349871e4c592140c2a5dbab8d0f9585e1e2989588ab92333e715853067c7871f70685393660c879176ed9d1f551c3a3ee238653e1cf8d1e2fa3eaa385b972c45a142a7d59b30ac5230ea4c8b090e5ddbb677715470eefb88e194f873e3478a68e2a8e16850b116e5ca9f36a05074011418526548b10264c9b312a55b3fcedaf85e9f36e0d363c5cb281419e14315e26b3ae8e10daa388a177a7c8bd2a8c3a0082c43d32b449d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(8201,1085622,11,0x53a7026d3d51c5ad2ba385e9f7260cb52a5cea9122181024466c8a35ec52d70491c248c3b347f547117a75ec79ce08e130f4e1624f4fb52e548d07245c9832808085628eab126d193),(8201,1087542,25,0x1361d7a122479ae25617068518402083324ccdb3225c9d7a3229b02461008214e06b4a48e1aa9448c379d1e543851a72604302049386726c897464c3bd3ef4e3d2a76043ab76ee2e328617060e372c7d99b6648be2ae2bae32aa185c1838dcfb336dcb33245cab1224e9c8a761c2b1757385613d4e670e2b0a70c5fa99c2b0ae0c7871c7468d8a6060953726d81262548a3261d69d20a4409),(8201,1609782,21,0x4dbb76cd987bbee2b85b970e4558b3762c202021f1a3d02ce2daa4e1706958b37661b70eac59b2ec08905020c1c3f03157143bb8b98a462e2a561e31715c26851e7060e270cdcb373e1cbb1224148b5220c899326c5ebd51d8bca8e1b0f951c5e1caa58ec2e891bf2a9cec25cb061ca051ab7ff8db184dd9f2a44bc245d1b34a051e30f4e230ef4fa0202c42d12f4c9d),(8201,1085862,18,0x43a74e05bb77754711db33707d2470b72ce8f0930d4e953e6a6eb4ae8e17a7da953aa4499085d81023368d8c18491c2608d960618112166c6b5388e17a54e3a3cecfb02045d183542d53da95d2c2d8b173cecf907261c917668cab1475589362e5d9ab7f7c5f5709fc55c440ab32e659915a744a316ccd93),(8201,1151142,21,0x4dbb76cd9810e9db7dc691c2fb8923849372cac53e3c68b8bddf549c2ccba3164c2115020c43df1715c3be2a938540830cc8b32e4d58b3670fc3c55c52eddfbb8b8cab84e3a3078d0a6e7d99b2ec4893522d48832264c9b74ebd3bde3692384f5ea91388c2e8c0e7478d122c46cdebdff951d8471affcc478c35225d0047a7158a36f4fa3262c42d12f4c9d),(8201,1087782,23,0x10e8599b8d2ca187cd71a70987a71e9f7a54e99b3763633c83610cdcb1f8d3c8a8d843372cdcf9532b4e89666d00420cc933224e04da34e9debcc8d16ffcd69c279e9f36f4e303048cd3ff56d1c2fcfb9326d81860488d3b2c0c127a65a912a76edd8d76b3ee32761e1c48ec2ecd1b604493830f8f1c1c65b963f769d3bbc62e2b84e30306c9312265b9f6e58aad3a2484da3aa38b5a51130992345e996a44a9da3aa248986eeae2226138e4c19234aeddb6daa90985c9137c3890985c183470cb73e49b962ab4e8940402270c8c987),(8201,1610022,25,0x4d970e84baf8b650f8715901f0b2246b1ba42b0a61c18b6b8b6561ff8d71c26bff35c709e4e18b8a4010839301dc91375ef79ad2be13d43cd695f098d71a57c243fd695f09b2daaf8b5a57470eb952be160490042059c98726c897461c5bd3ef4e3d2a761c0ab7635de3170ec2e0c3e3c707372c7d3862f8ab8a35de31715c2e0c1c1cdcfb72c9c3172b76eda604b87313e3c68fb936718186254890a12e85b48ac5324509853062d324509853061c7dd1a2429c9b312e858b6fb891586e7122b0be1c78f9cb97fbe1f7309f38e8f1a2429c9b72608a020103ad3aa4589)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(8201,1153062,28,0x136edda766ce2c2a4e17669408306c9d3874db552470bee2a8e17478d120e6df7313ee2a4e15020c597d8549c2a04187c68f33364c8c36e1db932e54fc09169c2b15a712c491c509853062ccc992724471bbfdf0fb984fdf874dd1272453860e5dd93767cd9a1522e70a130dc5620d75c54a130db655284c2c4893fdc284c26cb957c7df165c187717385617c39f1f746cd0a3d4eaddb56bbc682b08a6e58f33248c39f2f8ab8afdac6854ac2291876649b963cdcf972a4dc91726dc1a301148832264d9b35f547117664c89bb745b47111ae8c3b32e4cdb834f0f184011e957a7c42d12f4c9d),(8201,1675302,25,0x1361c0912dc9b3161c2b15ce142613c72c4ce14261383afddb9c284c2f871c3d7387dc1309ceee284c2f871e3f738adc1309c7479d9f366b1a07130ddbb8d050985c1a38dcb1f2f8d0a8984ab922e4d98152af3e562eee7cac26aeadf2b09b3f7158aff773e5613ee8dba3068f0a4c393974c583040ea45a910264c8bd22f2a1c28d57ffcd57c25d1873ce4d98172e1cbbdff98b784f5e5439d1e34e488a0ee4c1bafae34af875a57470912e8c38b401043d38f4abd3eb449d),(8201,16814262,27,0x43a126adddf1549c27f15715d6870a3b3e64ab32eb4e89402083324cc8939b228d2e6a448c26b9491230f3522461344a8546d2448c3cd489184d167a7da9724f4e3528548d17a55c9132808085628ea326ac48b),(8201,16816182,28,0x136edda74e1d381cb8aa3879c12470b42c5140a10c08120e6c8c7b3434c5c57090a0cc93420d0b1436fb98ab3324d0b14624293e34cc93120f873e2c7999b2219187270db876e4cb9f2b029d5d31715c2558142556addc5f719c36b1a192b08a461cf77962ce1347d99b6049a162e534c5c570b428549d3726d812624c8905220c899346bdbe756d1c26f5471142ef4fd0ae8c3bd3eccd946649997264501010b44bd32f4a9d),(8201,17338422,31,0x136043952e55df9c389c2f8f1c7664d1b1d56ab028477c68570d6604981423be942b85a142c56eddab5b1ba82b0be1c79812295981260508b72c70cb72a9c317141ecdaef27dac375f1c3c69812562918722a4cab362c8439776ed0a1bb6aa585f7154b0ba3c68914ddc551c349f71a470be3c6b7c124709228477d1c570b42859b972a8081c36a4ca8141d48b10264c9a353cd544709422f4aa0208c38b10f4cad12f4e1d),(8201,16814502,11,0x136053a7129d4a8f4e156c58bab1418db0284a9c4a7539d57470bf3e59a952eac5067264db028c091121468bd2a66a50a95edeb9ae8e1365de9f2c48e53afe73aa385e9c3e6f5471172942a53e5b491c37b9a913b08e7478d2b14f4f9b2cd4b927a71a942b4e9eb4ae8e17a7cbbd2a49c9b324501008769dda76edd38152a7124709c6e59a9408c081234ac51f2e548ad3aa4cab3625193),(8201,16879782,27,0x10e4c99b5eaf9962a617a70a200859d9f3b35e9d2a64455bb5ab6322a3614810a06df2c55c258fc0c55c575a1c2811d9f5220c955a744b32ecc933224e44da7469d488d83167a71a942ef4f952552beaba24612ef4f9ce75448c2529d789ca240d86a44e2308e6c79e9c0c59a9424d4bbd3e548d3fe95c8c2f4a977245d9f327500410ac52326ac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(8201,16816422,23,0x43a1666e34b2861d71a59c251e9c7a7de953a66cddab1a79191b0866e58a1f8d8cec8d843372cdcf9532b4e89666d00420cc933224e044a6c0930225084da341a942b53599113096d51c4535a51130f9ad28e17a70a196a5489da346850badcfb43849a162864addbb4ea6b8248e128dcb123ee4d99a1512449130d6b753890985d0a7c38d1e726ccb73e709372cd4a1522b4e8940402270c8c987),(8201,17338662,25,0x4d870284ba1526447130dd6e7cba60c5adbeaa45616e5cfcc9142614c18b5cbfef6fb984f9c7478d152429c9b2376ed6ab49f4911f0927c69c9b227ab5e99c48ec23bb7dc4b0bb366895297d6c915845127c69f9b3c5cf9cbb5ab79ba43e12479b973ed0e15bad0e342a592062812255c55c4c48954e5c355bb5bcc59530c67c38e3f36798126e58fa70c5eed6f37c55c279b973ec09342cd0e156044a2008403a916265c3974205ea0e891aaf41b122dff988b9e0852a798b6561bde65895872c663b0a60c398122c6abffe623e16c18b7fe622e78a200840539221cdd7a9e6b4af84a54a880210f35a57c250b17461c5bd38f4fbd2ab449d),(8201,16881702,29,0x1261d3a75ebd3a9ceaa2384a3d3849f9e2c7ebc4a7cb692386f261cf4e1a6c789062cd4a3d3e5489b89475471116a54a270c5c3c7af5de9f2b56bd47a70fb33646fdecb1595c2c891a6644ddbffcc9bc26fccae1b0be1c69b123cf4e3d3e56d5aafe6522985e9c3f96323785e9f2acc88a375f291f6b0bb367eff9963261687199136f4f9534d8f362450b06b2cc8b3365d1872680208af5d187270e9d489acc88984216d57511c34db122de6b88f14237af53897bf98e1308e08d8a12345aa536c48b7fe622879c91369c307bde62caf84f5af32c59c27bbcb16709a2ccc9230ecc8b3364cbbd38f4fbd2a65689),(8201,17403942,31,0x1361c0972a53e7123e1badca9798ec459f1e1cecc9a375ab56a12287c2e8d12287b7a261f096bb76b50e142617c69f9b3d5a87122b0d0fb8961746cd12ba864ac3750895848a456224f873e34fcd9e2870cb72adcb171556b4aba854ac22930e3c552144c593970c125ddbb5a26ee36ae17c6831eadbc8fb98434a7c39f1a3c50e5ddf4715c2d0a1c2cdcb9536a4ca814802080f02ed9bba3ee238653e1cf8d1e6850e112aacda932ac5230e1148816264c9b31ebd5f24508c2ac53d38d8f142c19f973753cd54470947a708bd2a8c3a008205bd32b449d),(8201,536907958,19,0x4b9702d58c6d64ac2c08992566b332ec0a11cb1b59c2c4899b3632b5c2709c625599760508e58dace16244c966448d5b4144e1c6da0ac2672b68270b83269814604981130414081426849b1232b6b2708a35571b55270956050c48c6dacac229d9a7260cb32e2500820cc933226d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(8201,536909878,28,0x102850a10ec59711348c2e853a3c6cd52ca46e151244dc34b691b85f712370d291a3e1a52346c219f0e3c7ca9b51244dc2d4a97e2948dc26b5a51370b42ad8b9633635b6a470db5248e16859a972aa051a5264487664c911294695b6d244dc26c911a16599b256999b66488a30e4d40a7069c195024c0891221d3a6c0911a55a9ba3678d56b5c48ac2e8d1e60509696cce616850b270c5c3c7bad286c35ab30284971e1d95ae1586e2b12e1c7b27313428f8f1a6448b06b5672c6d6709934ccdb324cc897461c98a134e4dab56d05138451eab8daa9384ab32e6c4b8328c393604581270698143080410),(8201,537432118,18,0x40872e4d0976283891a56171b48dc2e2471b85f712370a72e18f8eb9234ac3d4c91b84775b246e10c7a6712370b60cd8f162871d1a3644ca830283d0a092269186a44d2309aa52348c355269184d19284635491c6e11c90d8aa48d1b08e0d1e74c91c6e11cd8f36285ed50e5244dc2e4c9136d8f362ed8a062d66a44d2f091746dc193462c52ca46e1566ccaa34a0c0a461c5c3b12e850e75b51c252858e6d491c2d0b352e70a15226cd2932a0c28141d48b12224488762cba366aad4ad6b891585d1a3c731b662b0b234593862f8ab8ab7f8daae13cdcfa70cdcb172a658140eac58a60444b03080410),(8201,536910118,16,0x1121d5a95329dc430da666dc1a30dcfb63c719122c5eb59666d81825962aa1872c554f0e58aa6e1c6d549c224d98c95c4699122d8ab88ce33aa3616e58b95a952d64e627c78d3336c4cb030718122cccbb12a449d3a6c09114e5d1930e1a9d78f69b1eaf23ed2785d9b3ed8f1a6870316b36b5cb16709a32ccd97b3671b55270b32e6c4c6c46c58c8a8d8719e41b0971c19a1632d0e15606118726c09302251004),(8201,537432358,17,0x40a142a54b76d8491130b8c248e1612446c2f871e0c7d18717cb092384dcba5c48dc34a468986948d1b0d291a5e15c287063c8c38b726dc893270a98a152b54712444c32ea7124708b74283152ee0c9c7479d1b306894787aa38a36abe2ef55d1c2ecd9f1c645b52a5e5c9974122b14c91a5611ce8d12726051937ada89386d4491f0b52e5685a969158ad9922b08e1479c9b975b5b52470b52a5dd1e14e4d9a24e4c19128c5874818a50a0c24889865d291a26116e4db9126675531c2611ce853a36e8f1a2462c79ab08e130d0e6a8e22f1f59911f0876872879aa26e16871c8930d89363c5ccb42a521d0a15df47172fa26e15624d9f615491c37f77d54709f746cd15bf6ae7d22b08aedfc468fb93665b176c789261c605a60e90a062c1225ab56ae2b12b16b870a367aa56cae706c2f871e397327311ca90f7cae57087caea95c22df1fcaec4298992ad8bbe38f871e2c69812606032008c0a10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(8201,537497638,30,0x40872e4cb891ae34a1f0b62e58a5cd9a561b8d286c3bdc69584b1f4e5c344ffc6cdc359f97e9448dc249f163fff0d9b85f1f38517061ce8d1b32a0c0a0f1a2468ed8b9628a850ea952e54d1b0dd39a3612e54e5d21a3612995c68d85b122d70d8b2b8d1b0b624a8d161551a40d86a34b1b0d4c1a361a9b346c2f8fbc2872aa4d1b0993662a48d1b092caa348c3e6551b84c3e38d8a36245aa48a1a36128f8e3e2c6950a1c19187170e5cab5fdada58490e9561f1c1cfcb9f8d95b51d84756bad906c395b549847144e5c37f95ade17c7cb3a2468da932a0c28141d48b12224c89126347b8d284c2d8a172d73069586e34a1b0e971a5612c712140d1fff18370feb9a2617c59e1439e76c1b85f1c3e5d7061ce8d2b3664c0a461c5c3952254b746cd1894f8d161d62eb4a270dabad48ac24aeb6b2b09b3272eb682b098caeb4ac2e891ab66284c36cc50f875b662b0f96cc5616870a97296cc915849656cc261f32b66c2f8e147448d58a2660ac261f1c7c68b0e152ae2b16575a5617448d262c2930e0c1e44ab5e5ac258490e956df1f1cf0a1c8d95b51d84756bad9c6c395b54f84717485037995ac617c70b3a246959b5264c2b148c38b1280404),(8201,1073778870,24,0x40a726addc5c549c27315715d6e7cbb83864aad3ac0a09462c9b024c08909736854a1529ffe728e17a7cdb52e59c9924548d1a6d4b95f35511c2d4a91294685beb9491c26dc1a24f0a3d2a45c19387519316a052020a0488),(8201,1073780790,24,0x1029c99b56a7fe658e16e7cb177a54eb83866addc5c549c27315715d6e7cbb83864aad3a25814461c9b024c08909b42a54a14fce5b4709b664c9166a5de9f2a468d1a16599b244caf9aa88e16a54894a142df2da48e136cc9927069e9522f0a1ca1428d7461d9977a7d99b2649c1a7a54a3922e0e193aa052020a0488),(8201,1074303030,25,0x4d9322055ffcc57c25d187605181120e4d981752879aa88e1232ebeb4aea612e8c38b726dc91305101010f4abd3ef4e1d870245dab56ebee32561c6b70ac26f8cb17309a60493866858f972872e58bb962fab85b973ed0b302468a62e626850e15bb56ed660493866e59c9b3e5d81438c4a91157715715d6e7cbb02855c1c6044c100eb4ea916a4409),(8201,1073781030,20,0x40871e83324cc89727369d3a776eb43855c9936488d1bb7686ae248e124d0b1c7260c91a342853726cc126858cb52254b89a75f59911f096d69447c265a952347547179ad28e17a71c983245a952eb449d464c3a40c129d9ab36ec69e4706c219a163824bcd8d7647d51b0b72e7c3342cd0e092a66cd7f35c69c25de9f7a71e9532b449d606118726c09302280210),(8201,1074303270,4,0x4d874285dbb42eb8aa24e16e5cf923855c992262edd6870addbb55f7111f0b93046ab9226e86afb88e1726c8d097b3e915845127069c91726cc173ed0b1cbb5b77d21f092a0e48b9306db973ed0e342c54ca40c503d9b376edd7dc551c341f712470926e58b9f6850e15226159b461d49916264c39741c917260d873342854a942bffaae8e12ef4f922c723d4a1e3092386a6112f0ba14f4fba36689160cd4bbd3855c9922623d1a1e6b4af85e9f726de1c3067547179ad28e17a71c983245a952e90314461c5ad1275010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(8201,1074368550,24,0x4093224cdabff98af851872ee48bd2b5fcd715f097461dc917a54a3d3ef4e1d566cc8a1776eddd1f715c30f17dc570e8fb88e122acd8b6e1cbe8fb8ae16e5cb342854f9c9776adbc687cac27dc1a28721dbc687cac27eef78d0fe13ee0e1a0e55c9114e4da9166569d12125cd8952a5bbaa2c6c3e547178471affc6d8c3e6552d85d12346fff272f0ffe633e16a44d977a7cb150d1bc3b10ef2e906c3e5521d847062912a55b3fcedaf85c1a36f4f972d52beb3ae8e12ef4fb834588bd2a19e143951e95f31a54c2e48bd2a51c1c327518716a052008a0488),(8201,537006262,9,0x1025cb873ec734144e130eccbb347d997664899b154e4536048c2b145d193566c59096a0529162168f),(8201,537008182,8,0x1361d0a16a947b4d8f06665cb1bbd3bccaa1b0862d53ca1f87ccaa3f096f3ba94c2f8b1f746cf5ef32a9ac3e7395584d965e7fcab11e1ce0e383268a2814623d7bed8f16aea8d89f5521b0f6faa36135b5ca8d84f142b6ae7ca1b08a6469b1e2cbc71f666c3332e489d3af4ebd099b552c2e8d18bcd0e363c50a9b2cbcf924e5d1935e393860e3ec50b14274f7c7cf2d1f51d8aa70e1b0d4e24761464c3b62c1968f7c787143848d2814a4ca83025010),(8201,537530422,11,0x4d911e746a0d8a362458f17aeb8d8af5d3ae3613c54bdfa0d8a36247a83628d89363c5cb065e7d59b404178e10ac50f8f3e4409f6bbe72ab09a3eacdb02440c29323958a0cac7a91025187),(8201,537006502,9,0x12e1cf9f6ac3e3879d9a974ab3028439dca2709614ecd187664fb32ecc90e266e9d3b73e74ea8f8e6c36229b5490d8501008d8b3a3018f1fb77d4f9d85f1e3e38d2932ac517248c9ab362d68f),(8201,537071782,9,0x12e1cf9762860a27098502053b34eccb32e7c99bb722dd3a73afa9f3b08e74789173e60d29328c9ab36ac529102d68f),(8201,537008422,31,0x1361c78f3e8544010840b5ae520d84d30304120428dcab324383372cccd97274e9c0a8fac38986a3e387af9871308e4c18b50e55c4e4c982b5abf8aa43e16870a9eace8f1a9d33e70f847363c5920628122549d51c2b11c60605261cd8f32345ab54715486c2f871c7468f5c715c471b1e6468b3030543302880210246e2544040240ad4df9b3cc0910a5aa58a75f3247611d39d0a7c38f1a248080428dcaa70cdcb17464c389871e057546c55ae9151b09e6048a15b595c98d85f9b3d95c50d84564fa6361766df1e34c89162142a5aa173ec1586e7dc2b09c302991a6c78b50ad72a90d85d1a3d6952b10a6c7991a2c60ab3364921440402068d02b6a3626e54a3324428332490a2020103372cfcf175e3968926bc38f),(8201,537530662,11,0x1363c79f3ed5af39a98c2a4cbe3860f7753e7617c78d0e5628fab365c309b76ad5aa5e652c31db176c18b302078c12331e7468d41b124041b140858f17bf5e836295f2571156c508362458f553ae361a0d8a6554ed616c79b1420d89162e18d2b14bcfab36bc72b123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(8201,537073702,31,0x4d8f3e1c7a95aa3e387900809ac8a0d8520428dcab324dcb33365c98e0d0274ea74df97369158a648a130b628589537449d1b3478553ad49f1a3c5ef9923b0df324561157cc91d85f1e344a9df33e3e199f387c2f8f1b24dcb961d4ebd6552c54dd1b34792142a98b124c393970c129c44e1a9c6a9448ec2389270cdcb146e54bcea73b96d21b0b62ce8d1e249cb86e6fa9bc3cdf51d85f1e3438da830a4ca81480208464c389871a4478cdcb171480404815d51b159915506c323ea8d85e1e38a0518919546c266b3324fcf1b2856f7794e3616648d3f3cccd97b569f9e3795c50d84577926361766cd5ab9f286c22991a6c7999b24dcb9611224f7732561766cc8a402020626bc72d12bc38f),(8201,537595942,15,0x43932e3449726f5cdb25613dc64cad85d1e7448d283064daf3e9cb942c802270cbc70a101e446bd5ee9d71b0973d6afd53b43616c48b9aaf95ca8d85b122ad8a362e78b06401179f566d78e10ac5230e2d689),(8201,537137334,9,0x10e5cf97027d8e68289c261d9a1c4140814cc8bb32ccb9f364e048a6c0898562959b464c829102d68f),(8201,537139254,16,0x4d912645ef3ab8ac27a1de5e7d71e26bc38e14e0d3838c0a302264c0f871e7cf8f51f7101b0bee123617064c1cdb57c6c252a3e392170a6060a1e6e5830e6e5599b3ecc897274e9d89163971b270f2fb84e13ee8f1c1469c9936c0a30304644e9f629d4c07189560508997e6db963e7a74fa751f1c6e5581422e8db72c7cf1aad4db38a270d1b0d0e153533671586f98e2b09fbdc4ce1d84e3b3e68c9b6044a58b16fa99b2b09b7c7ce19b74ea3e38c4ab02844cba36f8f9a3d7e66ce2b0ccd9c4e199640ec381a1c28675ce63b091346ec3e38f8d362879b956e7cb0e154e8f2daa4e16e7db962ae4c9b6051811309c317464c3ad1e25008),(8201,537661494,11,0x1360489f3e3c7b4fb470d84d79b303617c71f1a3d6aa7da3b09a6c78b3028c08862e7d59b526471856288291026459b54b4c9184d19b766beb52e8e12f7aa7952a8e1ffca91c25cb798548e12879c1c2a44d5aa942a794bcae1ffca5ec25ca912de3d8a3b60cd8b9628e0e1e7068c985e7d59b5e3901010ac52b123d187),(8201,537137574,9,0x43973e5cfa1cb051384c587dc289c2f8f1ceb9289c26100420ecd0e14cc8bb32ccb9f364e9dba76e74e81b54d0d8581821b5488d850100819f163d53ed1d85f1e1c6958a2e7c8a932acda3262d68f),(8201,537202854,9,0x10e5cf97027d8a18289c261d9a1c1140814cc8bb32ccb9f364e053916edd3e75611c2fb8d2385f1e39aa388a72fb48e1f39611c2f8e1e6e59a942a5cf9a3045499566d1935628229102d68f),(8201,537139494,17,0x1021cda14edf3aa24e16e54f97e51c5caa893879cd1270972a6dc99314f94491f0b9326f54715fdb55d1c27a74cfa27611d3b6d512b08ad6f991c238f1f9facd887373e59c9b7260cb52a5d2062826bd3af32ca8985a142ab449b2cbcfaf1c9c3272e3c3c78f42bd4ad730a8d86e6151b0be347170e3c54fdfb75ee6153f0be3854d1eb4fb0b1584576fac8e1ddf595c254d54dee615c255f1c7c68f1f4c38b54af5297dc5b0be3c72a38386930e3e5989532ccd985a252140c3d997461c984890e3d4b2ccdad12c4c9662547b32e4e6d3af52b54e5c549c270f153f3f97d6270d87c71f1a3c7d30e2ce4c9b129cba3269c78760603302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(8201,537661734,23,0x10e7cd8f3ed5af36a98c2f8e186c58f54fb47617c78d2b143832932acd893f6a74ed2e361bd54ee3584e36285831ab76a346a14ae889869798130ffa5226138548a020d8a042dfdd4cf84318331a350ffca84c2f8e184041b14085bfbaa9f086347958a5e39589566d79f1e2e7cb973e5d6a341c9832d9c51387550e270eae1c4e1386b5c4e2b0bb3465818401086a8e2726581022dca9414dcb270c39f9e126cfa3169c787),(8201,537204774,6,0x438f367cf8152ce2fb8ce132fb8c1387b7dc2709aef17dcc264c3e3c71214095359141b09440104372acc8b336dcb1f1c24bc0912645ebda5ce1584e16b8ac47bbb8f2b0f7714361b9f58ac2dcb967070fba3ce8d9a5c385193090a04af5eb5ebdc48e0d85c183470a2a362b95206c3530383470c3132476ba41b094b86c429f9b3c54fdfbd66f3838619917664d1bb369f6961b09a5028c52fac361335715951b0956645d9a7664dd9b523ed0d84d281462991f1b099b3e48c0d840a888a22202280231b42a7140a30cc8bb34ecc9b287ebdca9e3612b6aa6f72a3612af8e187e6df1a3f71e50d86cd2c9436132fcd9fb34b278d84cba36f8f9a50605362878b57bf6af57c6a6d5c2559917064e18b35ea57163548ae12854c3322ecc9a5c28d965c7979f1d671a6767099664599b2e802085a247939b4e9d7af027587c71f1a3ca052830987084c10b1f813f9551270a4287d30e093e758e5b446c2f8b1ce6a446c2f8b1a3c7f9a9b470d7e6fa91c27d316343940a40104409fcaa893852143e987045020c15726489b129cba3269c787),(8201,537727014,11,0x4d9f1e0479f22d54fb476135536c58570f3b308e12255f1c7c68f18526559b3e5d31648502061cac5291026446bd5ee9d71b0973d7ed553b4361345ebe372a361b95446c3752a8d84c912ad8a362e78b06401179f566d78e10ac52b123d187),(8201,537923766,11,0x53a7026dbb7552c9185c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,537925686,8,0x1361d0af1e8d0afdd2fb385b1e6468fb33660c862d423d9c69655c26599b50283182accb92a11ed57a9f686c3ddd50d84f1ff32a86c2e0e16beb8f2f3e39c1934ccda81418c332ecc911274e9d7af4e66d5470ccdaa961a66595c2e8f1a7260c9b5e393862c5579f2445397464c38fa162c4f9d3df1f3c1ea7313e3c38d2814708a932a0c2d1e25010),(8201,538447926,11,0x4d81227cf8f1ed54fb47617c78d3024c08862e7d59b52647185628829102645ab3552c9184c9ab56ed794bc96124e0e193d66bea8e22f7bca95470ffe548e12ee891e7070a917064d185e7d59b5e3901010ac52b123d187),(8201,537924006,9,0x43a74e9c0b73a7549223616c5831eb753e89d85f1e3e38d04604089724acdab14a4c8b9f2e84b9f5ab2e0c7b7c8a27096c55289c255d997668f8a665d00420cc933226c723164d68f),(8201,537989286,10,0x10e4cb9f3ec50c144e130eccb32eecd1f1c6d68f132e5c9b57327958570e3ccc93322802332eecfa830ecd19363d409104e6ab1eac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(8201,537925926,23,0x10e6c08d3db9f2d4e9d16d5489c2daa71385d0a34dcfb72c56f70e2476139fecda585f9f3d7a671b3b09c6e7db1e2d51d89d1e7428d1936c0c12a7cea89385c9936c0c56a54ea6ce270b132e851b34dcf9e6e58ab024447109f3a94e48ac42a73a14689372c78fd2992384c3b4c90984f4c91c261992384c2e8f0a344a8eb36222dcab73e587202011386129c787a13e3cf9bac8f8d876d641b09e6e5448e6e5831fb38d2ca1875c69670e34b2ae12ae0d1832b448f666d00420cc933228c393),(8201,538448166,11,0x1367c78f3ed5ad92c5698182049b163ddd4f9d85f1e34a4cab367cb861cac5098d02bcf22e3612f7f2ba41b0b6247ad553c836134d8f172c403478d3ad7f95426134d891e2c5ebdfb543ccaeab0be3860d362478b5eba75c6c27ad6554ed616c48d363c58b86404022f3eacdaf1cac52b123d187),(8201,537991206,18,0x439b029d36d2449c321d0a34c2489385d1a30e4c91373a648e1308e949158856d3242611c7a74c91c2611d21d0a7460f1a9cd8f5f98ec491c50985d1a146db9f6c787164e18b84b56a7b6962b0f8e161c7ad53e5b491c246c3e3859f973c7cdcea739d1e369cb86a8ec56df1f746df163d4ea9123b0ba3c6d3164e5c30e34a052932a0c2008204d7a74ebc990e4c196d6552c339d0a35fb6aa585d1a3c802082a44daf1c9c3165e7d6894e5c7878f1ecd7afde2fb385b1e6468f96c55c454cb322ccd865a247b32e8c393),(8201,538513446,15,0x43932e34b937bfb9b2b09ec96c4e8f3a2469418326d79f4e5cb20089c32f1c28407911af579e45c6c25cf5abf54f20d84b9acae906c2d89362e78b06401179f566d78e10ac5230e2d689),(8201,545263798,11,0x53a7026dbb7552c9185c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,545265718,8,0x1361d0a0cc911a16999b2366d50a59512c2d8b147070f19666d991253af6554e3616448b06a1435a94470c6aa7506c21bccaa3f0be3ed83162accd9128e891e7071c19bd42879954d6128ccd916448b59a1e5588a332445d1b3cbcfb838e0c8e34a05182742850d51c54a8923875a6647096337bfd9e4b0d9da9652c265d1b347af3438d8f162a509119d6e9ba246a97fd3696124e8d1b3ca05185e7d3865e391930e3e858a10e74fb0f8e1f746cf50b153889d85f1e3850728141d99324688a932a0c2d1e25010),(8201,545787958,11,0x1360489f1e7daeea7cec26ad3024f8d1e3ec0886566d4991c6158a20a4409916acd54b2461326ad5bb5fd2f2587ca5e4b0b838d8a360c589193d66f7fe548e13ce0e117064d185e7d59b5e3901010ac52b123d187),(8201,545264038,27,0x43a12e7cb9f6b97ca270988961f1c6060a2e0cf8b1e1c29d9a7664f89932ffc4f2b0bb3f6af3838bcf985c7870a7668cad123d00420cc933224e6ab12ac78b),(8201,545329318,9,0x12e1cf9762860a27098502053b34cc8bb327c99bb7229d3b73aa7d13b08e7478f922260d29328c9ab36ac529102d68f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(8201,545265958,20,0x408f0e350bcc8d363c4a879ab0b61f35c96c26bcd711e30cc9116855a1c2d5af59a1552c9d85d0a3065991666cd12bd43cca65b0986448d34385ad7fb549616c58950ffcdaac24bcab1187c71f1634b85506649991367979f1cb44931f3674f9d4922b1362c4a93e2ce891a147cf52992387c3b4c90f84f4c91c3e1992387c2e8f0a344a8eb36222d0ab43858709bd79a1c2d6e9d3b7fed4a584c916c5891aa5b3cda585d1a254a83a3069b122c6cf2f3eb44af1c3d1930e90304a71e7cd9f6b291f1b09adaa906c2b853e347ad7d948fe134d8f163e24706b38d2ca787fc69670bb3eecd1b32b448f606118726c09302280210),(8201,545788198,11,0x4d8f3ed4fb56b6a9f4b0927c58f1f30acdcfa9fc4f8f1f566cd0e56294990c26ddab502d7f4bc9613c1205afe9484c2d833628782166040c12333a346b3feb52386a551130b428548ffdd54e132f8e16404021eb3660509d2446c354ec2386a9dc4709c2ce8f12485023020608f75533e13218d2f3eac52b36bc72b123d187),(8201,545331238,8,0x1361c48d1ad6552c7616648de55626448d5ab4cc91b5469418156bff32ab0be386df1a6c4970a3cbcf961c52f5ee27706c2e0c1c3552e9d51b095ba7906c252e1b10a3d6ae9ca1b08acae9c6c27acd96644de54ce3613395538d8540a306af5a666ecb336e0c9838d8a3322d8f323448b5ab569992366171eaa7688c3fd539184dd54ce461337b2ab1322459c1c7064c2f3eb8f1a5c28706271235bb74e753d69651c2a0c5e6870a9114d8f123466f4ebdc64e2d84e3a24a0c0a354ffd717fe3cde1f32a88c2e851affcc461a1c2a45b123c6d79f2c511934e1978e0e3ed5ab50db4b1588db3690d8433e1c70f878711b146c18396664c91e373a7ce9f52a9141b0947c71f163e791930e1aa3b15caa450ec3548d1d85b122c538a9c3b09c0d52a5314fb7e54da984da3261df1f2a51f1c7c58f0e34a4ca814a0c2d1e25004),(8201,545853478,11,0x1367c781227daeea7cec26ad6cfb096124f8d1e3eacda9326131648502061cac5291026446bdfdd38d84f5aaa7686c37aa9dc1b09c6c5091afee9c6c278b06401179f566d78e10ac52b123d187),(8201,553652406,19,0x12e5ad1e268499f2f9a0a270bb3429d993eb4789402199720cc933226d18b),(8201,553654326,18,0x10e6c0a36e9dbe75a91c2dca9f2e6b947172da48e19ce8f735621c6b9cdb470b73e5ca9b22a4ca814229d3ad3fa99b4b0ba3439f9f3d3ef4ce6238c8d363c39b9f2c9c31b6050bb02280410135e9d3815ef4e7428d4cdaa9617469b143c54430204578e4e18d965e7d6894e5c7878f663c0a15fba591b09f6c58a08af8b388ab22c40319666d9915a247b32e8c393),(8201,554176566,11,0x1364479d1a83628d89163c5ebceb903612f7e83628d891ea0d8a3624d8f172c1979f566d0105e3842b143e3cf9f1e05ab5e6c90d85f1c6c59811247aa7da3b0be3c688173eacda9323958a0cac7a91025187),(8201,553652646,27,0x43a12e7cb9fcbe51387ae4a2709e1c29d9a7664f89932f164f2b0d6cb164ac25971e1c29d9a767ccad123d997401083324cc8939aac4ab1e8c98b),(8201,553717926,9,0x43973e5f34144e1502053b34cc9332ecc8bb327cd93814edd3b74f55d2470eafb48e16c78b6a8e228fb49238676c9223610cf871e6e59a942a5cf923445499566d1935628229102d68f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(8201,553654566,23,0x10e84f9b1ea4fd64246c38c8c8d84c8e28dcb066e5449fb38d2ca1875c6967094ef1a59c27f16711532b448f666d00420cc933224e6c0894d8126044a109f4a74e48ac42a73a1468f126e58fd2992384c35267121309c3d7af9923b09ff12c56f699b4b09b7c7ce1e2954c91d86648e130df99f48ec27dd1b28e8f0a344a8eb322261d66c4508b72adcf961c808044e184a3269c787),(8201,554176806,6,0x10e7cd8f3ed5aa8f8e6c96229b5490d8500460508126c58f54fb47617c78d2b367cbab142475abd7f2aa76b0b6245cb1ab769e6521b0b62c4ad3cca43616c58911335ea9d71b097caea9ac2d89362e58d1e5e7d59b56295895e3878b9f2e5cfad02b302440a1f4e5d71e4c585094c10723169c787),(8201,553719846,18,0x439b029d3e51c5cb6893879491270f3ba24e12c7cab93244dcebd7cc91d84f8e949158855bea66d2c26ef992270df332961be6491c2dca9132fcd9f1c7a755324761a2648ec22874eaa648ec239d0a746cf1a9cd8f5f98ec544c7098451b6c51b9f6c787164e18b84a74f947172da48e19ce8f735621c68a91373923b15ba9b48ec26cf553247612d51d8adbe3ee8db62c78d0e4e18ba932a052008204d7a74ebde9ce851affa6d2c2e8d1e2a44daf1c9c3165e7d6894e5c7878f1ecd7aad8a16c59c454cb322ccd865a247b32e8c393),(8201,554242086,11,0x4d911abceb903612f7f2b881b0b6247b29c81b0b624d8f172cbcfab361978e401042b143e0479f3e3dab5536c554b0f3b248e12255f1c3c4aa7da3b0be3c692144c58b9f566d4991cac50608ac7a91025187),(8201,671092918,11,0x13645ebd7aa71a230b83070b1aa74ebd7a1d4caa585d1a6c18c156c50b1223faf8a97e962fea5d2c268915fc6c41a83628d89162e7901010bcfaf1cac50f81229b024c08a9326158a20ac7a91025193),(8201,671094838,8,0x1361d0a11e857aefaa90d86e5521b09ea9f546c2e8f1aa59546c264fd75e7c7156c58a281418c332e4a847a15e956e6ea86c278d52acb8f1a1cc4c95b5954d0d879caa6b0b83238d363c58a281418c332ecc911274ebd3af4277532a9617468f281462f3438d8f142c48a91464d3975e7d78e4e1838fa162850e75a91c252858e6a491c2d0b1c2855993246940a22a4ca83025010),(8201,671617078,11,0x4d917a75ebce3440d85c18385831a8f5e83624d8a160d1ae9d71b086a0d893628d83162e7901010bcfaf1cac50f813e3c88f3eb7393e7612de72c0d85f1c7c69b163c7d8110cc093028a4c982eac50e20ac7a91025187),(8201,671093158,18,0x4087368d8a139206aa644ec29030e286b947172c248e19ce8f735621c6b9c12470b42c50a9822a4cab1426850bdff4f2587a992130b60cd8b963d7a757bda54e2b84e156c5c3167478d18233abffb2e9612ed8b1e4818a2f3eac52f1cac48f1742856f3a612c2e8d3c387af4cc62bdbccfb184f991cd0e363cc8d342a5920630ccb94664518b2612243a752a38362715346c2e2a70d8558a52644af1e3b67151b09e3855b162e2ea56a98b8a8d84e1e6468ab32e8c5b22c4c33030c08b02880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(8201,671158438,9,0x1025c39f3eb56485034cfe24c18b56ac90a0666499916e58bd8a2660ac261f1c7c597067c68f1f1c4c548a74e8ca612c5a30aa585a14383a7735247611ce8f1a9d31d89b1e1cd83162a48bf28e29d2a7539fcb088d85f1c3ed8b1774492140c68f4c89c261a74aa6913b0f35308e17c70f1a2fca58b9a924709a2498b06e6644ec2903141c548a9326158a464c58496a0529162168f),(8201,671095078,15,0x10e3c0af5f2c554f0b122d0a156448b57546c58c8a8d84a312256d5af32b86c261f1c6c50f657143611593eb0d87291f1b0947c78d32245978e3e4285066488a428808040d42a44a9fe53b984e363cdcf862d675c69670996060a59ad522633aa3610c70f372cc0a186e7ffc69670b73e64aa008419926644b93af4ebd381426551130d332a2613261a1408c08122cbc7270c44aa3269cbaf3e1d689),(8201,671617318,7,0x12e7cb9f5ab40acc0910289820699f387c298316ad5b57d23b0b0204b57d13b0b02045b95289c3372c5eb78f943e12952c79aa85614010879d6a5613051b952ef8e3e34f8b2e0c78f8a1c265de93fdcf1587fb992b0ffd5c5613058c9e935af70e325617060e16fee64ac2e8c1e326979f4e5c52f1c9c32d123d18b),(8201,671160358,31,0x4d8f0e3cf815aa3e38792140969418caa686c2a0c1a502900410dcab324cc88e6e58b930d0274ea6fa450f8495248ac449b962e7a753a7aa25098754716aa225617c71c983251b95225dd127c58f1a157ccf9d86958be6612c261f1c24f8d1ebe67cec2f8f161d592144c5a9ca48ac42a43a30e851a24987262c793970c127539d4df4911b0b62cfa488d85b162a48f114e5c35f53e761b0f8e1ea9f68ec2f8f1a1ca4ca8148022830211930e261c78cdcb17812245ebda5ce1584e16b8ac47b2b8a1b0dcfac5616e5cb3a24e8f1a3090a0a0952b2a362accc9113cdcb95bd7b891c1b0b83070d5d228361ba4546c374840d879ba41b098baa906c2698996648895b86c429f973c52d5cf943611593ed0d86a7da1b0a81460d55c5f546c255b146644965710361f32b86c2f8e18cae286c229f1a6c51b123cdcb9640104065a249af1cbc38f),(8201,671682598,11,0x1360479f1e7c8adcbe91d84954e71615c255f1c7c68f728e2e5f44ec3cb189f1c7c68f1522a4c983e5d2144c5872b14182291026446bd5ee9d71b0973cbcfdecaa686c35ef54e2a3613855b146c5c91aaffdca8d84ab628d8b9e5e7cb065e3900410ac52b123d187),(8201,1610617014,27,0x10e8499f2ec734144e130ecd0a7664fad1e2500820cc933224e6ab1eac48b),(8201,1610618934,8,0x1361d0a11e86d728361dae546c256baf3e39b1628a050630ccb92a11e85abaa686c3e5588738326999bb4ccdb834e0c9c28a050630ccbb324449d3af4ebd3fe6595c363ff299b099ffcc26c261a1c286cb122a451934e5d79f5e393860e3e858a16286b5388e1a9c491c2d0b15664c91a5028a1c22a4ca83025010),(8201,1611141174,11,0x1364478d6bfcaa6b09aa143fd57470dbffca91c2e0e1affca52c2e0e383464a9822d8a122c5ebdd3ae3612f6aea9a1b09aaf42e5481b0dcaa2361ba9546c264c112ad8a362e48b06566d79f404042b14bc70f811e7cf8f22d54fb476134c09302261499566cb9f562870620ac7a91025187),(8201,1610617254,27,0x10e84b9f2e7d87dc289c27397ca270981c29d9a7664f89932f1b8f2b0d6c6658ac2597061c29d9a767ccad123d997401083324cc8939aac4ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(8201,1610682534,11,0x53a74e6dbb7229699230b8302158a346579f1f6e45be757d1c3cbe92385b962a7d58f306958a522149912488979aac7ab126d193),(8201,1610619174,23,0x439b0225360498112842850a1ca248985c9930488d2a343c4b1343860aea9626a548d1a14dd1b30576d52470b52a44d12a1aa38a8393065a1522d891628808044e184a71e1e84f8f367d4d647c6c251b951c25b960c7ecdac69699c26aa38398d2cab84ab028e0d1832b448f666d00420cc933228c393),(8201,1611141414,7,0x12e5cf973eb567d2387c2c08122933e70f84b44a880804a341c9832d9c513875c8e2709ad7138ac2ecd196061812401086a8e272658102251b956e58bc0add3e91585d1a24fb651387291f2709ac647cac2ecd1960458186048a104c113164e5c30e147cd89972e4ff736561a1c657158483a24e8c1a326d79f4e5c52f1c9c32d123d18b),(8201,1610684454,17,0x43a74e6d7afcbe89385f6d2470f353e8e134a052008239471182c7db491270c87428d72da48e19d3f9a9f4709f0dcd489d8471a502900410c2489385d1a5020c1572644d7af27f6d2470d4da24617429d183422444f296d2c3ff9c5384d34385100410e4c195a24aaf1c9c3165e7c7923736056d52444c36f36d21309b6e7caea9222619f324709847373e54d12d51c54f6d5247092726dc9832d4a949edcfcc762d6644ec2dca8a1c58244d51c4522352855004506149910253864e3cb878f1ebc0ad748f8d84a08ac90a045e38fdab5715894085c385189366ea9a1b0e55621ca052008604576257bcb11f3268b3324b44b336187a30eccb93),(8201,1611206694,7,0x12e5cf973e04cf9c3e1ad3247098496b31c4e1d7198ec26759913b09128dca9799f387c2dcb964c1821f363940814264cb891a5c9fee6cac3c6572d85d1234a0c1936bcfa72e58a20089c32f1c2842d123d18b),(8201,536907990,24,0x40a726ae32aa4e19544aa958453834e4d992ac0a2d0a2518b26c093022426cba34e851a14da972854938346ccdba912c5c26a9729222e125cd488b84d1ba14ea56eb9491c278e72c248e1e74491c270b3a346da9724d4a15a56bca522f09e707093834e4d99228c98b50282a020a0488),(8201,536909910,23,0x43a1362d9b7962a938581434dcf98ad8b2aa187cc5e570b838e0d183d6bbcb16709a6060a372cdcf992a264e33b22e1912319d92b08a7068c1532b4485666d00820cc933224e6c0a722ad36d548ac2e8d1b6e7db962ac0a0a6060948a762c56c9c589c259d1e3869c9936c0a0a60618122242850a1aa892385b16284a835285549922a0c2020204a3269c287),(8201,537432150,5,0x439126440a9962c8b84b3838c0a5ac6ec55bcc6767097d32c59c25871e70718142ac093022e0d1030acd991542850d51205c2d4a9424468d0b342bde48ec43b66144b0bc3878fdea9848ec239b1e6870b3a3448db52e50ad4a09238abac9222e17c78fce9222e12e5893834735511170d77d12c5c3cea88b84d9f2daa388b94a152b577d244bc3cdc92384dbe1c7cf1ca8e0e1ab6fa489784ff2c248e1e74491c270dd4b225e17479c1c746cd1624d4bb528548dab5e5291784f12a143ca544b0deaa948ec239b1e2c50939226dc1c7068c98a16285d4b296154388ab366492a34a0c0a404040b932e4cba14286aa248e1d54491c3ab892385b1e3859d1a24508a020a0c1b329cba52a28423161d689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(8201,536910150,4,0x4d871e83324cc8972742850e51244c2e4c9824469d3a7ca248f85c9936488d1a5439d51270982daa489385b1625436d52470b62c49c983246851a14dc9b3065a1624d48952e511930e261d0a0cc91148509a50e15010),(8201,537432390,24,0x409b0e2c7a16bc6311ea1b54c2585a162469a1c29418491130f35222613449a94225caab14acda9322e8caa92261f25609c2d0e142bcb0893865d0b7cbe89385d1e3e51d12146b94711be65449c2548d0974122b15b7d238ac3d6c91584f1f1d55b176854b3a3448514726dc91328c587130e854a152bbee2c8e17c78feb3b88e16c78b962472a50a95e97d24709fa67491c25cb127069c9b38648a52a90a0b5a252870a12243a952ad99dc585c33b6b8b85f1f3cac538346cb967064e59b553ccb163096ad8cedaf85f9f2fa658dd85f0e2c70f54cb1a96c2e8f167070d2b146ea634acae1cb1a67c25dc1a2ce0e192a2eaa72e94a8760498115a242b02880210),(8201,537497670,24,0x1026c38b1edda95e3070987c631147c7071e3f8b0a89874c551309cbd8d4c1d8477fe62c613cd0e14ef1544c3e778b185a1c28dcb1fe58444c3ce888984e352844d172aacda932ac50b952e57391c4e1744b93b1117478739326cd50c144e1b7950f9385d1e3ee891ae6ba09c26ead5b78d0f95876c682b09ec6848ac249b963fe658d185d127479c1c345ca6344a561cb1a25c2e891a2ae48b93664523161c4c39126ae33b2c61c67657c3de33b384f9c2f52bf6fb08e13facec2384b96afdbee2386e7d12b0be1c78feb3ae8e1ef59d1c27cb9c237bb7f17774efe12e7d50e7479c1c3494aa428acd99142d6894a1c2849b2ecda4912c5c24aa44b1709ab76ad3e9225e12478fd4a9644bc352c89785d1e2459c1c34d4bb528548debd6af3ee2c9619dc485c2dca9791f485c2d0ab62e50b123e72a54b9e6d8c3e6f73184ff974ec612e58af9748c61295ebffa5cde12c57fba76f097ad531b954b0f37248e1225493f2ef8b1f7850e1eb491d8aa6123b0d4e24761aa448ec250e1625e54c1d87fa9b3b0be3e70f0ebcecfb838e8f54762747871a376aa634b25e1a9952b1787ca522f0926a5cb112be5321784a1ea94c8a0b84a5effcc69c279d9f2ae489b7071c1a328c38b50282a008a0488),(8201,537038998,24,0x102b56ad22553566d1931626e1b10a910e5b3364e9ab368c98b5a144ae14383173d269c85628da3262e1caaaa9588adb6e7d99b2f95131586d655d056136b8f061c2a5f39504e115ce588db832689d3566d19316b42892cc0a3024426cba54e950bcecfb8385263b150a6d8b940c39d1e2ce0c9b356af5ee6a48ec2e0c9c1c6ea54b7d72aa587ae734b09736e0c9539e2589e1c287add2ca45e1337af4ee5c486c2d8a063e739a923b08eeb9992c2d83362ed8a1ebde754a584f3b3ee0e19365add39d53e58d843173f6ea7ce2f09f1ce8f3832e8d9a248c98b0aa052020a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(8201,537040918,18,0x1021cdb142c4ea9c486c2d8b06b6f8fba36d8b1ea8ec553891d853160cf8f0e385140a34a4ca83026bd3af3a67d22b0ba342aa3e38d8a3a347a63b14cfa4761546853e3c38f9b4e18b252a9cbad12143c78f5ebd67c6c56b07d21b098a9fc4a851a1c52e7d21b0dd53e3613570d88554fa43615c29f1a1c78f95bf6ad281460fb63cc8d160cccdad1215997461c98891221c7665c9d8b169c2b156cdc48ac25e6731260c5871bb9c48ac374ce1584b5c5620d338915857067c5871e3866e56ac9c31738e8f322c691930e298145a144b03080410),(8201,537563158,20,0x409b0ebd78fabe58b86d3624ecd1b6c7831f2daaea0b8675531c2e11cd83363c58bc7aef8d8ae7cb1b09ea490d8893b346e954910361c2a486c260954f96361766cd0e3f42d79954361f32a8ec238d343861b126c78b066a5cad0b0ca58959b3362d363cacd992c49418546850b972e4d0d59512c3accca584b3a349cb9232a0c0a4e18da52a8c5870b0e5d8a162772e243610d53891d847733383e16c19b172c71d1e246949936a052830b4287522c48891221daadb289c36ac5d5943e1ade6cac2fcf97b8ac419a163962b99b2b0be3e732ae62b0965c1871e326eb564e18be57143e1d72b8ac395d29584a97cae286c21ac7994cce132f8e2e0c39d1b3d62f3eb143e16e5cfe53621d7b2b9f2b09f4c393970de6530f85b176c18f196871a152c683ab16c092d0a284a010c0c10),(8201,537628678,9,0x1160448b125dae5b552c24ab6572a361e72a95c238f72aa4361a9548ec239d1e246a573be4ae16c48d261c58da830a4ca72e50aa8141918b101e1c78b1e45ae58552c24ab6572a361e72a95c238f72aa4361a9548ec239d1e246a573a64ae16c48d261c5959b30a4c974850aab14185ca912a5f331c4e17264d9a303ac58b56ed2456224f8b1f3d5b8d9585c2b15e6858a1fbab6cac375650f85f973e78d9c3343051386dd0fb05617cac579b962e72ea182b0dd4142617850e1e3ee4d993162dbee144e17c78ff35944e13672f76fb25613fc38c9584e657325617448f5ee2b70ac271d9f7478d99ad95131584b3a24e8f3a3660d56ad5a648a130ba3448f17ad5fc9941f0be387cf56d6648ec24bcd66530ffaccbe17c7ce1e2f34aa8f86f7fe4d2e13cdcf976870a94ab72898e1309899c384c272dbe35fcd88dbe3879b9f2f34aa8984adfae6387c26e67ce1f09fb0f8d7936230f8f9ed6638ac394d89b1234dcfb63c5da1c6854a161c2a555ba554ac2553974c592141498706462c3a01011685),(8201,537170070,8,0x1361cb9741991506051b2742859d51205c2ac51bd69445c265a9528469d3d512c5c2d4a972346a54e5c445c3d7288b84f1639ae088b84a735222e1355aa57adcdc88d8433e1c7ce1ee66591c3cac88d86a5913b08e0dd72c2387ae744709c3c5aa7352c8e12ce8f383869a976a50a91a3429b52e50ab834e489936a0518464c585872e833226d40a50609a91625010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(8201,537171990,19,0x11e2c79b7bfdae1b09e6e7edd9818aa48d8581420a0418350195501b0dedb1546c279c1c31b62c8d85818284148832ccdb73e384b72c199912a5e4409126ad4c59285c2ccdb83459c1c2ec0a625626554cac37bac592b09e6e7cbf58aa561665cd8e7069c1c6050a996044c101542851f29505c2e0e198f5ecdeeb6b86c279d9a36fb298d85d9b327ebd4f9c361daa506c2f0e1e3f66bbb3e6dc19343af54d26361bcecf9b7064d5edea7cec27ea6933b0e0767cdb832687363cd0e160cd4b9528a05188f5ebd47dc585c27357d1170eb4be2e13252a3e38d8a1e2c7ecd4ad5f01f3ce0d1cad52bbe3e70f547070d0eb76b7b9f1b0be1c78fd4d2c361f2ea86c279c1ca9a58ec2f8f0e345940a6a50c31325599b0cccb91404042d1215187),(8201,537694230,8,0x4d874286aa222e1b3aa240b8558a365b547117d69445c265a952252cdab6fa258b87544b170973e7adda8efa258d8777d12f0960c78fb52ed4a152346847bdd6d70d84f57a9f386c3d6d50d84f1f1d7bca983b08e6871b1e2c19a972856a54e5c445c3d7288b84f1639ae088b84a47add7288d84f72b22361a9644ec23b9b911b0f5cd48e11c78b066a5da942a44dcebd79f68b1b0bb367cb06a943ca912f0912b670a912f09128e8d9e7072a3b154d1c5e1bd528735227612256a50e170e06a44ab62e50b3b3e6c3547c5bcab114746cf383838d5aa942a47ba92c6c3e55497847066a5cb112b4a858b871a592f0b52254a1ea179d9fffcea9c2ecf9e28e489b7071c1a32a0518172e4cba142c567478d6ae288e1eb5511c2e8d1e39acc895875996470ba3c6b5994470b8b227617c78e2a3438b270c9cb944a5489b32a0c0a462c38587625d0a163971a470f2da88e17c7df0e7c58f1c2942c4ae348e1e656d1c2f8f9e6858e352e50a91366949950294185a143a91625010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(8201,537759750,5,0x4087123c68d6ad6b51c2e16a54d98a8ec46950a1cd8f162e52d5abd7af3ee2c3619dc185c2dca9791f185c2d8bc888c2e122d0a943e70b56aa7386c25ea60e170d4db07617d858ec2dcb9f2b53870b874a9c3b095385aa90e170e35487616a45a972a5075e767dc1cbcecfb83855c91326cc5ebce3440d85c183e72a6881b0de7da2c6c2ecd9f7071c19305aa68e230d4a8d2c71786a5953b0d4b2276122ecf9bc6a9cec2d48b73e5ca96f2a90ec251c1c7064c0e3552a5ce10361af73e58d871b951b0f3722361226cfed74e3612ee0cb83460e15dae906c252a54af54eb8d84bbe3e70aed5483612952a9141b0947c7df1c343aad4aef8f9ca95df1f38648dc590361b95206c372240d8489bba9206c267cb981b0f975236133a5c58d874b9b1b09b7c7dc193975458d85d1b3462c52caa461a592c8c3fd549184d91336fcaa92f099ffceaac26cc3e3ef8e3e3438ab62ed8a163d6959b5469418b86c566ea591b099566d4186c5db145468b1e5438506172624b975a357eb1654c3d6aa23848aa347ebbe3e7071ebdc38b1584e4cb2876199c58ec270775728561eb8b8ac273cea6530be3838f5e767f17195b0eae2c8e122ecf9c5439d1e3458da72ea0c0a289c3194a5518b0e221c88f224d68d53ac595f0f5aae8e122a8d3e3e7071ebda38b1584e4cc2c76199c58ec270775730561eb4b8ac273cea6630be3838f5ec5f656c3abeb238489f707150e7478d1632acd8a4a54ba40c6121416804250e11689),(8201,537956502,27,0x43a126ae32aa4e1c55c464ab32eb4289402083324cc8939b228d0a146f3b3fe754a584f3838e0d153048cd3afaa488b85d9a3e4b547117d69445c2669d8b153889184e1ae70491c2e8d18b14b891184e3b34e4c1924d4b95228080856282a326ac48b),(8201,537958422,16,0x136449914fcc4a170dabcecf9bf31c478aa30e4d812706853838c089930161c78b1f15491b0e2362655406c36b6c551b09e7068c0e6e7d99b3219b9666498912a5c9d3a7229d8b0e158bab9c2b09e396267122b09cb133988e363cdca961c65d1a36293866060b92a7229d8b15a6716270967478e1a7264d8a4e198182ec0911464c3ad0a25008),(8201,538480662,18,0x1026c3a162a44b230d48902e1a92448c362a7112309c7478b3b3ed4b953669948b230d8a5c488c270dd2c96461766cd19231923b1789628fb5491d84b9c3c3921b15491c361daa486c2787068f3aa9923b08e6c78bdabcfb090d85f7121b09c7664ff9524761a9c48ec272a7d23b09f1c6db1e6c5c316b3854897848ba36e0c9a3162858a5c652c2708ab366551a506050b972684bd5b491c3abe92387ad524709e3e9c36b3248e14e18b3a346d3974a548995060523161c2d89742c388e287ccae23843955a15d1e3844d9a5265418502948b12224488762cba366aadec6e48ac27b19922b08ebd8ccc9d847718b8ce138e8f3a366ac3856238d8f6331c5616c7873234593862f8ab8b1959570e35caae136dcfa70cdcb172a643ab162968512c0c2010c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(8201,537956742,27,0x43a1166c4c55246c3962a9384b06c55c464495935e5e58942e114ecd16767e5e256265540ac3e62a9585c1c303853b34ecf9532b4485665d00420cc933224e6c0a74ecdaa595d2c2d8b1e767dd9a32c0c17254ed6b5222e17664d3030d4a976048890a35e9d7d66491c2ecd16247f547117aeecfeb4ae8e1767cb992294aa40c8080456282a326ac48b),(8201,538022022,27,0x439b22d5e48ec522470d8430eb53af48fa43613ed8b86aa648ec354891d8430e305894ebcecfdeaa4706c271d9f7664b06a8ec54ea9113b091fea90ec25dd9f0cecc8e354e953d57445c2d4a912cfcf97af4d247146a9244ec23a44911b0862aecc913ffa589f9f2f4f5491170d8712448c273ae52470982bfd291185d9f7260cb60c45b172c4acd48902e1fea448c2ecf9522eccba3068f2008202ab14ac48b93266cbb5fe2c8b85d9f3ca0c0a76690040b365daff1655c2ecf9e506053b34802052a64455818caa9384244b5962a8d8725711634a0c281419004118ab88c955a144b324cc8b32e8c593),(8201,537958662,7,0x14e9d38136ba248e2614c18b4aaa24e12ae4c894a1421b604091189368d0955484c2dcb122baa24898686a922261d52444c3acc88984b1a726c939306695eda5484c279b9fbd2a47098476d2a42613cdcf9a24dcb152225010089c3270a5d193),(8201,538480902,5,0x1021c68d1f2a963b0da606095476235fe551d85f1f6c48f5ab76bff32a70b83860cbe3e7ad3030d8f12546959b145cb0eaf5f19151b0d691f2c6c369d9a36c0c313279812227cac8b8c2e1c67906c2d48952f6b2ba41b09ecaa906c26ad363cc8d3030d8bb02248b5ab56bcaa4630e355326133548d8d85f1f7c59c193878db02262cd54c8ce132c0c30224b2aa41b0e55622d6699191b0996045818645891a1d7ae91f1b09fb86c47b2ba41b0dd21436164689657483616c48f16b56981824b8f2a343959b14185cb932e356c5948ac2e8d3030487658ac561c96c4e8f1ac5958ac38dcc9584f633325611cc8d303048b56d7258ac3c6b92d84d166049818226cca72e94a8a4e1918b0e421c7a34286b4ae9619d4b291585d1a566c56b4cc7611cd8f163048ca021aa38b5a57470f7ad28e13fad2ba385d9f3665010225d29548185a50e11689),(8201,538023942,27,0x10e6c089169d3e55491c2daa923879a954709a6c7930e2ca0c12229cb95502832932228caa922612bca2489848d39161c48a1309c992284c239d1a14e4c127244cd3af2922b10a90e8c3a1468a924e5d3164c3832010104c0a75e9d7d5b491c353eb2385d1ea91c439d0a347c916af4ebeb4a48e17668f927260b19229cba52a216894e192840a1e3c7815ebd991f585c3948c0b85f1c3ca053b3461d993e5ace322a361cb1915c25940a318d322b84c9510902065a242b32e8c3b324cc893)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(8201,538546182,10,0x1026c3b0e158ae70a1309e38c14489871a0a130b922e4d99315b2b8a1309eca6284c25af4c512261bd33e50984f992ce2450986670a1309638e8f3a36e8c12355ab5bff2984c26bfae61309bb544c50984c3f36f8d1f3c5e648a130cc91c2617478d12ab322389848caa8e2612b6ede5362999384c3322709848cce6238d8f3a3048d19feb984c26db9f6e54b961d7af5cfb85613e9cb9cb8ac55ee9552b095cae7cac27dd1b74613977448d1e4c5930e0c1d58b130e3c991ae2c95875c593b0eb8b2c61d71657c2f8b1c3dae2ca58490eef5c59c268c2b36664c88daae8958757d12b09fd6e44ac278b5af35c5aaf89f1f7c58e1ed52c5acc92384b121ddeb92385d125438d18566cc912e94aa40c2d6894a1c2849b0e4cb8d5ab57eb1652c3d6a923848be387cf1254687658b2b61c5948ac38ccca584712d72591c3aa48958759924708e244725b13a3ce891a2c6d3974a55386321e35e546ae1b11eb4acde57483616c48f2a345832a1c8c38b50602a008a0488),(8201,1610649750,16,0x48910ecd8aaccbb028c4ab024688d5b5962d3384d30245319592b0e32b4ce16448d156244cd5c6b955c255997664999136b4293562c509a726ae32aa4e19544aa958453834e4d992ab42b0282518b26c09302261008),(8201,1610651670,19,0x478f02449aac0a56cb1595c2598146048a996044c10a141992234286ca0c2e1dae506c36599b7064e6d51c3611c55b16284a86aa0c2e1f35505c36999b7069c193859a9528cc9115028c2020216890c16859b5962d3384d198b26462c942e114e0d195a242c98f8aa48d8432d0a26b5a286c5e6250d85c1c1c283383465b962ac0a18666d00820cc933225d187),(8201,1611173910,18,0x409b0e347a15357111709c6a548b6285cb24362baa486c26a850b91185c372488d86ea911b09aba9486c2e0d192a61b1722d8a160c91d8aa9923b096a8ec46aa48e1b0d491c461a092270b86a4913b0d54a47613255b172261b142d52470d86850a9138bc245c19746cc362858d061d62ea594b0aa1cacd99506151a142e5d093425f5aa48e17468d9432454184e5d295149c323161c2c3a1625d8a0e2892387999c470b60c5b995c470952870d9a52648a830a05075a1548b12224589162aad0b0f1959570875a14aba366852916644c8aba62e2b84aad0a24e3030c0a2010c0890),(8201,1611239430,5,0x1021c6891a3eb51c2e16a54b9628a850ea951c1b156ba7706c25d21b1127069c193070ac8a0c2e1c6e906c2d48b52e54a54b9c185c2731b951b0dc890361f2e446c373888d84e18ba9206c3e5d48d85c1c30648e374e3616a44b95cae906c2d89362e50b54716461b55247118491bb3522717848d4c1c2e1a9c385c272a90e17094c6a60ec38d4e1d84e6354876128579a913b09137e5549d85c1c3261a38b230d9a91388c244dd549c4613352a65562f2a38bc2e8db62e48b15f2ac451c1c7064c1a1d70d8acdd4b236132acdaa34a0c165438506172e249971ab74a2476124a8d0ec6e64ac3adc895848e3332761d6644ec24477195cb615439d123458d9950613974a54a0a4e1918b0e221c88f224c6add2e91d8492a343b1b992b0eb722561238ccc9d8759913b0911dde572d8550e7448d16566cc982e94aa4282920616804250e11689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(268435465,17830070,27,0x10e855bbbe2aa184fe2ae23256b5edf2590c27e4e4b204e112eccbb3e68b3c3c75997402083324cc8939136edf49a4613f49b88c8d9d7afa8e2309fa3522711848bb32ecf9a1cf0f1d563d01010ac52b128c98b),(268435465,17831990,19,0x478f5ebdcb953c6c2b871ebd7ef50c56550c240d3324f4cb3226c73c3c74a96b96a56d7243614040412b86c429f1a7e6df165c38f59af6b2b5a5b09a6648b3d2a46d27157b56d4d1384d281459e951025e8d7a65f9b7878e9f0c3e859bb8b2aa184a99bd6b5c9a430b72a68b3c3c76e59ef1650c264f5ad72690c269e997878eb72adcb1f402199b20cc933225d187),(268435465,17830310,27,0x10e855bbbe2aa184fe2ae23256b5edf2590c27efe4b207e1c96c5948b218430e1eeccbb3e68b3c3c75997401083324cc8939b76fa5c370d9be944dc37d2a9b84abf2e45d9a7c38f1fa4dc4646cebd6afa923b0d3e6fa8ec245f972c49e8d7664fdfbd51d8aa91a3b0a608d89062c5dd99767cd0e7878eab14ac4ab1e8c98b),(268435465,17832230,19,0x11e3d7af7285caa07e120d895d62648ae1c7af5fbd534b2b8570a34cc93d32cc89b1cf0f1d2a5ae57b3732a8d84cdab8ac4299922255f1a7e6df165c38f57b36b2b5a5b09a66488da4e21259e957a35e997e6de1e3a7c786a166ee2caa8612a66f5ad72690c2dca9a2cf0f1d8d7b69101b09e91c406c3ac880d84ebe3c39b950cdcb1f401199b20cc933225d187),(268435465,18354470,31,0x5c950e5cf34ac55bab8d2b086e8ac44848d7e5cdc6a4915889202011f9b4e5d3861e1c546811ed5d21436115b0d8893f365ed5d22436124ac52b36fcb8f214a3ed7243611fb2588b924040206461c5be34f8b3e1c7a4c3973e5d1b4e247c3cdb2138432008435b51270911439f97361ed2710f131e7c7a3675b6427089401086a8e2b5948d2384d302480210221873f365e3d7bdddb5358558a345832f1cac4ab36fcb8f461c5bd2af46bd32f0f1d),(268435465,537923766,25,0x17205891221e58b2861644989126e8dab162849a216285087552c918550a52245ba36cc9922269010107a03820e0418),(268435465,537925686,26,0x1723579d4dd1b74485271e5d1930f3ebdd39e3612e3eba3269cba71e1c33e3ef8b3e1c7a03820e0418),(268435465,537924006,26,0x5c810edcb972e856c9f589c25999722e890a123cfd06649991364e8d3a6e891bd51c45e9d3b785492385d0a6e58f97254a9de591384c29830e563db9f2e59d1236548a3262dc1908e0818a162843a7b54ba585d0a2e2d9932265d1b251a9c3a7b48b8d84bab1e2cdcfba43c6c23d18b275f61b117644c906401083e3ef8b3e1cf0c1e),(268435465,537925926,7,0x14e9d38161b612470b93262e3a3ce8c1a086d810244674eb11a9d3d4ac4dca9136dcfb62459004214dd1b7449f163429e183d72f5e6e7cb54762357af373e5a9ba36e89382068518a56ffd9b4b09b24f8d3e3ef8b1e1c9c7a70c5d193),(268435465,538448166,22,0x5cbd7a5cb86b1c50f85b974c1838a371e3dab4ac51b6c48b86461c5c35e1d78b1e7c740a1ae4b2387547117c96444c30ef64b2a8e16e5cf8b4c393070c548cb9d3af59c2a7d1c2455896c5cfa30e3c35531c2614c1870b7429d1b2411c197040d18b16234a9f6ffb9b2b09b1e2918b0f6ad6574856114d8b9b6c4832008f8f997c3883c30f8d1e),(268435465,1074794678,26,0x5c816244887962d218591262449ab1629c9b1264858a12eaa5a230aa148c98b7225c9b2265010107603820e0418)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(268435465,1074796598,8,0x172858a10e9b9373e99913b08e7a7d38f4e18b87664c93d2af46b9126489dbb66ed9a5b44dc2cc99b7068a911ae0ca814a04bc3a61010),(268435465,1074794918,27,0x43a172c59cad409c35f2590270967a5568f1a25d9f352f1b503f0bd1a3dc897a55d9f7668c9dab76cef8aa4e1127dc1a2af0eb83261997401083324cc8939b66ed9a5844dc2c08117668f98a4dc4646d8b3629d4d2e8e16a54bbb3ec091a2242c53a7feb4af85e952ef46bb3e49c9120ecd197860eab14ac4ab1e8c98b),(268435465,1074796838,29,0x162c59b34e1d3fed6c9c2fcf970e4b2b50270b2244ed2710fa31d187665c9bd2ab47bd3e3449ba74ffd5b470bf3ed4a97375f5c9a5b096461d997625599b26c09114010d10af5d18727429c3a73ffd693b0b912389270c9c787373f5c6d3f08f461d99b2680210876e9cfd6944ec2393867225810246938f0ee4db32644bbd2af46bd3e65e18),(268435465,1075319078,24,0x176edd97663d9a5844dc2c08115629d9a2e8c39b172e1bea9a4e16e5c39b8f663ecfa26e16e583302044ba30eacd8b130d7875e2c7951a7e05b970e5daf922615e344a72e9c3071e7efc78f3693710d9fdd4f9d8472b14a46892e18fddb57635d4a43610d4beaa585b972c5492f1cac51fbf6a95d2370d2962a52344c2d83162a4978e5628baf3e355891e8c38ba12eef54a46e11aecf8b970fa48a130a70c1c7ab1629c8924e489b08e0d382065e1d),(268435465,553652406,27,0x43a156b658aa8612c56b3c3cd0b14665d00820cc933224e45ca93df1f7c38b1e9d4aa48e23092bd7e63b1360c5cb3b3e6873c3c528d289a4612349b88c8d563d01010ac52b128c98b),(268435465,553654326,18,0x40a972a50874fa9954b09b6c5c3b32644abe1cd833e3478b5ebd7a1df5247615e3c3f753ed61665d99b267d50a1c6a3d1d70991c2451930ed8bb42ad83167878a08b90e9d4a7d36aa585d1a369c7b73e9c3156c58b87a91d51b1475c3c706461d9972ac8b136044f2010c0a10),(268435465,554176566,16,0x5c872e5cb9f5ba2b1127e5df163fd50d9585f1f1ce8d1b1426b4ab774cd9584dbe3ef8d0a7c38b270c9cb8f0f1e3cf953cd1b10d562453e34fcd9f916b65d21b092566df1a12f8fae1439b160c5e42b14ac48f461c59ebd7ab5687954d0d8550a169c3970c38d3024d0b3c3c51008),(268435465,553652646,20,0x17af5e972e1d6acccb925c1898a1f53ed1d8578f54285c3764dd8b367cd0e80d02342059e1e),(268435465,553717926,27,0x1721d6817af5a932d78f1aa048a7664f8ebd7e5f3954d6112a850f1cecfbb326843408599926645997272275eaa6388c25aa3b11aaa4388c21872b1e802085629589464c5948756b6f962ae12ccc91566459972722a54894db176c483152cac7a0082158a562519316f0a1e),(268435465,553654566,4,0x54a1421d4b932a90985b174c19f1a3c583b32648895bd5ab51664f5c12470b32644b921cf0f342c903342a51010),(268435465,554176806,20,0x17af5e972e1d6ac9cb86744838a3753ed1d85d9b54285c35e1d78b1e7cd0e80d02342059e1e),(268435465,553719846,22,0x172240a71f2b8f1b08f461c9b62e21b120d2a3dc7942611f6e66ca1309b464c3cfb8ac43d3070c2900808f8fbe34f871e811e1c68f7b2ab12a1469b9f1e399926644997a74ebd3d5b491c3ad489185d0a35ca3884eb4a48e17225d9a326cf92234db12bdacc89d8538f1cdcfb62444ba3261e9daca4286c31d70f1c2abe523ed61766cf9a461c9b624d8b86685443c3cd0214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(268435465,554242086,15,0x43895a04ebd7a5c95e35d997448d9a5024f8abf7aa98e230db54c7615e344aa1468daf3e39a151059e1e295a6716130caba6284c229f0e3c5ab3c3cd0b1440202272e9c3079172a44cae206c2d893e34b87062c7ad4691a206c21af5fa9ac4d89172cbcf8e34f0f14566d00410ac52b128c38b),(268435465,1090523318,27,0x10e855ad8acaa184b15aaf0eb42a51997402083324cc8939142854b9527d489c4611c59a977a7de8d7264e9524466d1a51348c2469371191af0e94563d01010ac52b128c98b),(268435465,1090525238,20,0x40bb76ed26e287dd2c9b85d9b26bc38f522469f334e943af4f06d2470e14a44617224cf49621585492385d0a7664d1b3e1c911af1e3d0dae546c24a93436234ccdb132cc911b86c42aee352a3616244caf1ab850e0c3cfa30e4e843a34eed26e252246a70c9c7b73e6cc87664c935225da162a22ed5a7764778b2561156b1a192b08a12804658b4ce1347d99b461c9b024d0b1732c08b42a41e1d),(268435465,1091047478,16,0x5c872e5cbe6da09c3cd0d9385e9f1ae4c9b1426b4aba658ac22a4db36212bc6af3e38b270c9cb8f0f1e3d49522d2b362475b9ef469992f46bd327d59b5624548c9ac4acd899f3de8d3ea870a34d89169ef46bd3e5431790ac52b123d1871676ed5bb761d2cae6e1522578f172e5cbc6834ac2ecd0a362518b4e3c38d6048f976858cb022d0abc3a51008),(268435465,1090523558,21,0x5c8112a53c56550c2c8913a6d8937265e9b024c49b52e44b062142a50a70e7f35227611cac52b1eac48b36cc9922cd4b91404023d3ef4cbd1a7603420d0214),(268435465,1090588838,19,0x12e5cb8172d2715b41e4e17a7ccad1a76eddbb750f9586ea192b0b3225fbba82b09a68592065e3869f32d0abc3a5020f5020509ab55e143b76cef8b8ae1ad8c8a8d8433408d0b14127eb658acae12cf0a3d3e76fe2ae2ad8c8a8d8433408d0b141eecfbd3a64ab324cc8b32e6d18b),(268435465,1090525478,7,0x4089529d360449272e5835360498112842850a972a4cb222617a653062cd4b9d2a488d2af475c12470912ed0abc3a49a164818a202011193),(268435465,1091047718,21,0x5c9f3d1871726cd78f6eda9a3f0c0a9ac4c09104c1071a56283166a5c8a30eacd8bb49c4ac5891ef46bd3ef4c9d80d023420f0e94),(268435465,1090590758,8,0x5ca912a478775a78d86da8f230ae14389c3b4fc56d47938540a1c4c48f9e987271e1e1b7269c3977a35e9f7a64b062a76eddbb49b8a1f74b26e1766c9af0e3d4891a7ccc3af4e9d38dd5491d84775b489610dd258855d7d244dc2bc78d7429d99344889b3e1e3578f748f8d86e9151b0b322ecc9bb86c42aed522a3616244caf1ab850e1e7c3230e4e1dda7769371291234d994e3db9f4e183c6db1906c21918726d48976858abc3a51004),(268435465,1091112998,4,0x1721cb972f9b68270f34364e17a7c6b9326c509ad2a658a1308ab66584c2bc6af3e38b272e9c30f0f1e3d49f3de8d3e987169ef46bd3e54b8690ac52b123d1871676eddbb1e3c35e2c797972e5f541a561766851b128c5af1e1c69f32d0b240cd0abc3a51008),(268435465,1610617014,8,0x142858a10ec52d324615429d9b34a448b664c91922528549742df5ca48e136e0d12464c5a814548b832a04bc2861010),(268435465,1610618934,8,0x50a1421d4a94db5524709b6e5caa814a04960ecc9b83449c1922628508762c53aeecf9bd54491c2d4a97a755331185d0a7224db60cd8b9634643b326488bc3051010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(268435465,1611141174,8,0x142c50b1425cb746c552d32461766d50a172dc9b502948b1248d1132528549742a47b6faa92384fab363e3db6e7d59b1ed8317461cb1270685a814548b832a04bc2861010),(268435465,1610617254,4,0x50a1421d4a96f96124709ba76db9f2ee8dba146a9db6e7cbb936e44b83464a9616cc9922262850aecc9d8b1aae923859934818d192ed0b1268548bc3051010),(268435465,1610682534,27,0x43ab02b57b0ecd3b327c35ab12ffcb16708f767d409322accbb5a3c9c3fe4d2d87fca46b0861a3dd9f50284bb3268b08ac903342c11e18295b2c5657096ad8c8a8d843342cd02142accbb324cc8939172254a93f77d51b0b72e7e9d4aa476125cd489d8488e2a5833834e0c98b13dd9fa8ec55487118430e356a7d291c4611cecf927668cbc3052c5549a4613512a54a55346c34a268d848d549c6e11c54b067851c1a3149b88c8d563d00410ac52b128c98b),(268435465,1610619174,4,0x50a9428548732ca89853066e5c396664c9112a62858a15f6d5247097664c9342c9031922d0abc3051010),(268435465,1611141414,4,0x50a152854871e3ff69e261aa6384c23bfa4d1308d566d58a56247b73e5e3dd6aa8e1bada55c266ea553708d566d58956287a61cd8b861732ca8985b974c1918b0e5891522628508f62c57d5f491c2ecd9f346518b0fb6a92384ba40cd0b1268548bc3051010),(268435465,1610684454,23,0x43890235248ec44aa3b11aa5636a523b0a8126492a3428753d51c54ffd69470b912dcf9b3245a156c48b3c3020a5cad52df4da426136dcf95b751b953ee0cba366894eb733650984db73edcaccb142617448d0a98ec531c50986658e130ba24e8d9a6e7db951438b18a34ec5390e8512346ccea8e291629edaa48e12469c9b12648b42ad0b3c3051008089c7a70c1e05cad52ce2c2a4e1cb1549c269b9f136ae54a1b0cfc5534ac235b9f5c3c70a7068c950d6adcfc6e3cac23e658a130a60c38cb73e29b95b39138b2589130cfba73c9c23d30e0c35b9f12dcab83268b18b1632c5a6709a32903342cf0c140972a546e54b18b36b2c5a6709a32f0c14401043324cc8b3368c393),(268435465,1611206694,8,0x5c89525d48f6ee7d51b0af1c7d59b1f6a7e54b66e11adcfab1e6db122e55c1a461c5a814e0ca81258318872e5a8142635797265d6ead6d2c24951a366454badfda91d8491b50284af1a5579f1d2e5d9b192389d123447fb9b2b0ef75a5615e34fff6ccde15e3579f1dc6572d8550e7448d19362a5d8b5a589c36b67938701faa6389c23895a8e2226a5636cc7611dff18db85d9f34e4899372a5e4db4b6100004c590000a389c64b9d5b470915e7cd9a526578e1aa05096854b272e9c30f0f1e3cf9fb4868d8469faa4386c2a850e6c58b86b36a96992309a32acdab14ac48f461c5bc3051004),(268435465,1627390134,11,0x53a7029d45d4491c2d8b14a96edd54b4ce15428d291265b9f2cd4a152e21810244644d9f46975ca48e124ecd117664fac1c3275271a4611cb060d404158f10ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(268435465,1627392054,18,0x10e05ca74f0512470d79d393861fd615258471fe92c42a7615243610d5ea7d23b0af1e7c73a1468aeb84c8e16c19a152c6c8ceda648ec23938f4e19b162e52854a94e65951f0cfddf551c3bd2fab84c9f0d6ccb2b853861eb06a8126d40a5839b972a588bc283045ca74ea4e6d548ac2e8d0a938cccab84cdb32a4e112b068e6e7cacee8ac4c8d0a6e7db95a3ff53378591a32b06b73edca8e2c9c31b4e3cbb0223100860508078f1e857afb3ea8d84f956c58a55af8bea8d84fb22c55814201999b66447b32e8c393),(268435465,1627390374,16,0x112a44a90f1595430b224dcbb1224e9d36c5c953a73f9a4d1b08dff9a9bc3ce553584d2c1a3958a563db9f5625899365d812228c98b2a18b0c99129cc975ef7cd1b09f665cdcbaebcfb32e6d70a1e35a15462c9b022c09342c1873c1851004),(268435465,1627392294,4,0x5ca942843a94e65951f0db32cae11eb069b6e5ca87664c8922cb07240c323c3a0cc933224cbd7a34b5c1247092225d1930ed0ab42c903241851010),(268435465,1627914534,4,0x172a50a1523c38ffda89f86da593f099566db9f56295892e2c7ef32cae16e5c39522b06922cb07240c323c38f1b5a973b0ab14acdaf3e3878b2f5abce7d2387c23a52456214bc70f3f5e73e91c3e11d3178d5e3879f344a74ba1acc91d8496b32276122287271e5d18b0ed0ab42c903241851010),(268435465,17862806,27,0x10e45ca37696092246124ecd1f234baa52230927668c9ea34b049123092e6a448c26b96d1230f352246134d4bbd3e548d17a55c9132f0f1d404042b14ac48ba1564e2aa04e1138b8aa186562aa056114ecd1e767cc95ad7b7c964309f9392c813844bb32ecf9a2cf0f1d665d00820cc933228c593),(268435465,17864726,31,0x172943814e9d7c1b491c385291185c8932548f4962146e9ed8248e16e548a70cfcd97101e1caeae48ac2290080e40946954b6b921b092404045c362141918726f873e34f8b1ea30e053a75f06d2470e15224617428d1625ca38849ba7ae092385b96249c2bf365c40787279b5127089402039023164d1d6d445c2450101168b88485461c9bd1af4cbd2af0f1d),(268435465,18386966,31,0x43b91a552486c4490101170d885067c39f1a7c58f459345117111404045a2e21215e8d7a65e957878e8bb92a05dbb74a69586ad660488a72e14699adbdc915849372e56e2b106214bab922b092404040a7c39f1a7c58f49817af5b31c4e1abcda893848a72e1871aabbda893848b72e5ad2710521479b512709140404097a35e997a55e1e3a8c587),(268435465,17928326,31,0x17234a875a5dd4144e1ba864ac2cc89912ccd97eae48ac2489d2eae48ac249193566c58a4020240954921b112464c588b86c42a520117158a95c962248c9ab362d008141033e34f8b3e1c7a2c987565db4144e1b68689c2cc91a14ccd97e6d449c2449d1e6d449c245193566c58940202409345117111464c588b45c4264a0116938a8da8e2228c9ab362d00812102bd32f4abd1af0f1d),(268435465,18452486,31,0x10ee46816a3dd2103610afcbab126d21b112b86c42844a9b71b886ab129028a40202067c39f1a7c58f4581663db2102e10cfcbab146d117111b45c4244499d69d8872b149030940202057a35e997a55e1e3a2ee4a815aedd94d284c234cb72a9c29748ac44ae2b106091a6dc6e21aa04a70a190041029f0e7c69f163d26055bd7a63891308e34dcb270c5d127111b49c4142459d69d88728149c30540104097a35e997a55e1e3a8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(268435465,537956502,25,0x17205891221e58b2861644989126e8dab162849a2162850874b25918550a52245ba36cc9922269010107a03820e0418),(268435465,537958422,26,0x5c81229c6b86c41918726e8dba2428850b1429ffb549612ecc99132e8dba144901010f8fbe1cf8b1e80e083810f0f18),(268435465,538480662,24,0x17af5e816ad49a1b289c225c19562cd8a604885ab52ea9923b0d4fa47616c5d1870c2d4097064d92404140a107c71680e08381069e1e),(268435465,537956742,16,0x5cb16a9db972f17d92b08a127d997645918b26c0892876a9d2cae9616c58bbb3ec08925629589176b1b902b0d6665d7067c5870a462d992624499b331a9d3dae5c6c25cdcbff2b86c26d18b275f61b117644c93e3f70d885067c39f16347af5aa77b7c9f5b09f665d18b26c08b8326cb3024f0f383461004),(268435465,538022022,30,0x58b16a5c6b6f8f96ba9646c21950e464c5a8122a1dafe9488c2ecfff4a4461767db172c4958a52245daaffe58b384b7f8b2ae12accbbb3ea048a6649991462c99b4010c88a74ffd974b0922f2edcbadfe571584be57143610ca040932e890a462c9c8af2eb7f95c3610cecc89664918b270ffa97230ab12e890b664cb887428dbe3ef873e2c69e18),(268435465,537958662,23,0x43a166d658b28613466d3c3ce0d38326199b401083324cc8938942858b173fd92130be3ee8db62c78d19244695ebd3247098471a2579b9fa3322709848b72a38b3c3c61010089c3270a8c987),(268435465,538480902,14,0x1720438f7aa9963b0d5324761245aa3b11abd1ed5e99f48ec27c92b365cb2a34282de8f7bba9f3b0bb367cbaa1469316481430bbd5aa9923b092ace890a3531d8af3eb1c5616e5cfe532c7617448d0a2c8c5a60c1c25eb56a1b6b1c5614c183ab166dc1914598124011c1a2062c588d6eb44ff16d2c2c088525113852e6d18b0f6ad57ff66d2c28c587ff6c45c91b5c2833e3e65f16401083e34f0c1e),(268435465,538023942,23,0x438972c48a6e8dba24f870a7c58d1ebd5af4e7d2384c239d0a7064fba3648d5e6e7e63b14c714261996384c2e893a3669b9f6e5450e2cf0f1840202270c9c287b572f40ad67bc9f270896e552050c10fb83302cde996389c29830e6e544846e7dc192ce0418356acf7962ce132f8b1a7860f3324cc8b3368c393),(268435465,538546182,26,0x5c81224de8f1d2050d7ace48e222dcaba2458ba30e7d50e566c58a972a1f331c4e10f0d3070c38dc78f7af7753e7613e3af7793ed613e987362458b869d69d8a3eb52e761d6a98ec25913b1114a54b8d1c90305461d59b176e1be4e295f349c29428da1f244c29c3270a5c39f746d58b142423832e04188d1a448b15bfcae2b0977448c89746d18b14804040f22bed72e3612f2e5d7fee546c25449b462d3854e5c3a00822c488702bdd2aa5612a902844e5c3ab1624ccb502550b10e893a362833e3ef873e2cf0c1e),(268435465,1610649750,8,0x142858a10ec34c964615429d9b34a448b664c91922528549742df5ca48e136e0d12464c5a814548b832a04bc2861010),(268435465,1610651670,8,0x50a1421d4a94f96d24709b6e5d40a5024b150ecc9b83449c1922628508762c57d54491c25e9d7767cdb62ed8316a75dd9f36d4bb50ad0b1534643b326488bc3051010),(268435465,1611173910,8,0x50b142c5096d3259185d9b172dd1b542c54b726d48b50284923444c94a1525d0a91e3db7d244bc27fae524709b0c163b60cd4297461cb1270685a814548b832a04bc2861010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(268435465,1610715270,27,0x10e45ca912a44a74fae5247092234db126a45b9f2e18b052ae0d383262c59fea448c2ecfd48e21d5dd9f6859a972a44d5afe9488c2ecfd29621b5dd9f6855b172c49d9a32f0c14401042b14ac48b8172a54cb1595c258a98ab271b5917099b45c426cd2c9a2e133632694170ff9342e1767cb28146949912342d9b15b2c5a1b0865028d09b55ae1b17f8b2361767c706502453b3465a162af0c141172ad6cb1595c258a98aa902b42af0c14402023324cc8b32e8c593),(268435465,1611239430,4,0x1721c78f16449c6ec572e50d874cae2b096eae48ac24bbb9f2b09f566dc1a22664e2caeae1c5f655c27d59bc52c44951a000023a900004c59c600004752000098b38cfab37d6cba587ad9f4b09f566c92a3444ca62c3854abad549c375a893848b8326bfb573b0dafaa7617d1389c2e4c913e98b0e566d58a125645c6e2a9fcab9b8657d5370bec226e1a657cdc26489f566d2371125468aa62c3854aab74aa9b84af37226e123ddcf9b84f9aa92aa71b86544e370912a98b0e566d499562848d2e1a3c8931aeb562b0dd6a4561245b1b593b0ae89c2e16a548f76be7613e3959b7068c8a8d2b2b715ab922e1d31b49c2579b5127091eed7c9c27d59b706491a2d69d8872b1426a48fee5cdc36697d937099b9f44dc244fccb1c6e199238dc24951a1cacd8a95934bad8727da5b09f566c000117240000a8e71800022e48000151ce33eacd92352b247173aae8e1e757d1c27d59b24688a933fccb9d8667d63b0bec24761aa67cec26891f566d13b111526472b1424b252a34ba40c145c9ab6caa9384af36a24e12356d955270957244c89915513714b726cc9194dc454555951349c2e4c91c6554dc32a269385c99225448d93525513144e1156cd887164a552061294685462c3988f22458b175a51386d98e2708eba534ac334a71b8470d3465a16142518b0e903342a902bc3051008),(268435465,554700950,27,0x10e856c9c590c25ab4ab90286c22a5ae1eb850e0d2bac902b08a7c68b1e665d00820cc933224e44ea9c388c23a752d92206c24a9b62ed89160d4baa92230927c6871e563d01010ac52b128c98b),(268435465,554702870,23,0x43a16b271a4309ab518a1b1068eb832e1ef8f8e151b6c901b0867c39f1f352bcc902b08a7c39b066e7df1a2c7999b402083324cc8939d7af99c3b09fbf338d9d8663b14ce2c76174495081468db73e5874e814a9f533656136dcf96eb648ac2d8b12a6e8dba246884df2994dc235409404040aa5e6d3258493e34f8fbe2c38f270c9c2a71e8c987),(268435465,672141462,8,0x5cb142c5087552c918550a52245b32648d11327a5d1a5ce092384911464c5a814e0d2812e0cbc3c61010),(268435465,672143382,26,0x1723579d427ff29a5611a9c2a01041d12149c797464c3cffee3c6c23eba3269cba71e1c33e2cf873e3e7a03820e0418),(268435465,672141702,26,0x5c810e856bd2ef4be6a7c9c224f8f7428706665d916252e5c9adce532d872b962b0a61c18b332e3478aadce4b1384b332e25992224e8d2a732c889879d57470f3abe8e1d6a691c2ac50f3e98706d51c414b96e70a91c2e8512a54e6ffcca8e16e7c7d32a26e11ad42972dce152385d0a245672b1fcd58872b14248a3262dc1908e0818a102843af9d4ba584b8b664c8ba1410946a7fecb8d84bcfcae3c6c23d18b275f61b117644c906401083e3ef8b3e1cf0c1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(268435465,672143622,23,0x43a17235a286c42b6c901b09adaa406c2b853e34383467c39b062c7af5e6e7cb3834f0f18401083324cc8938972850db3484c2d8b12227a752992384c24af51991384c245b9534dcf961cf0f184e3d010089c3270a8c987),(268435465,672665862,15,0x43b90275ebd1ef456e5578d3ed89172c9029a0d7979fbd1edaa63b0854c18b2f3ee0caf1a68704b4c09383440c58814235d5243610cf8b1208f871a8d6b6b921b092feea86c2f8f9ab4d893e34583467c597061c802107860f2b14ac48b8972c50af2aa90984abe3ee85127c59f0e347ab5e99f584c27ef4cb62996384c2e851234bcf8e2cf0f184e5d010089c3270a8c587),(268435465,1611665558,8,0x50b142c43aa9708c2a8529122cd332648c9197469798248e1244519370685a814e0ca81261010),(268435465,1611667478,8,0x50b142c43a7ab892387599c47096da5712c2dcb154e193854e3cbd54b84617429c89361cd332648c91a342cb336489d2f30491c24ad3336cc91322a053834a04b83261010),(268435465,1611665798,27,0x10e858b39388138449ab58b88158453b34665cb93e7571587ce9b2b0af3e3868f153fce5f2709ff39b49c23e5f5c944e115571955270955a1478d12e0d383261997401083324cc8938162c3b34668f9cb08e1f39a91c26bce58470f9cd48e134548d0f3aa52c249c1a7244c980966c4ea9c686c21aa71a3b08e6048d11b536971917085a5c64dc23581124ecd19a6c093022e0c98401082b14ac4ab1e8c98b),(268435465,1611667718,23,0x10e859c5c650c266dc58dac830b843372c15b953ee0d38326199b401083324cc8938942858b1ab8889865712130b72c54d1924466d1e51244c2469b936e489913e4a689846984e3d010089c3270a8c987),(268435465,1612189958,15,0x438162c52e34ce13466cc5f2944dc2363ea8e22e903058f1edf97308e15e3978d3fe5d52387ff2a470af3ebc68e345c3476a5d2064a34295236a3f9b529610de5b4a5842c78ed8b86f2da52c214b12b54a58a3c7ffca52c25c2f97529610c5979f24bc70d7068c980966d52e34ce13466cb022e0c98401082b14ac4ab362e258a16284b976b848986570a130af1c3450996e853912ecf9b2468899932e5f9d1426114e0d1b33e5a489844d5f25444c247c955130955e386984e5d010089c3270a8c587),(268435465,1619005590,8,0x50a162858874b4c918550a5225d9b16699932464894a942a50b7ce692384db834cc9922ca04b83244abc2861010),(268435465,1619007510,8,0x142858a1621cdd69651c34caca585a162a9c30fa59445c2d4a85a6564dc3ad3892950a367f753ed613f6d4d2386daa56b0954e193851f51d8aa6923b0a62c1aa7f11ffeda9ac2bcf8f1ca46a814273aa9230ba14e449b0e699932464894a15285bcdb491c26d99324e0d2814548b832a04bc2861010),(268435465,1619529750,8,0x142c50b1425cb746c552d32461766d50a172dc9b502948b1248d1132528549742a5b7d244bc2faa92385f491170855e3978d1e7fae524709b461cb1270685a814548b832a04bc2861010),(268435465,1619005830,16,0x5ca9129d4cb1595c259c1a26c09052ae0cb022629d9b58b4ca784d19b1662922e20b2e7ff91a4e1d72245c21470a89b6448d8432d0a3dd9f1a24d5a8c50d8834b9ffe2695875c4a170851a2626b8942e10ab830f767c70a7668c9b462da1626c09342ac08b03051004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(268435465,1619071110,27,0x4391367ff51c2e11c1627f49a4617860a7f49a461fe96cdc2e0d18fe9348c2e0c190a36c44a912a3ea8c2e17d1185c246a7ce1708ebe97cdc234b062a15e1430ecd3b327d58f401042b14ac48b93665a81460458812a860a2708aad5152711548143644e22ce851a78502409543051384556e72949c290286e72589c259d0a34f0a041a62c4bb91b2a9a3b08edb2686c21900429fe588b0f767d40a34a0c08132ec4b50284393026c5ab9171a593708dd71645c21500428a048a1123feb12b08a7225c0831fe388a8f767dd9a32cc933228c593),(268435465,1619007750,4,0x50a942a50872aca89853064a143b32648b112a62850db5491c2cc992685920522d0abc3051010),(268435465,1619529990,4,0x50a1528548f0e3b0aa48e1baa551c26aea554b0b8346559b562558a4c3878b0d2aca89853060f0e3b0b248e1b6a591c26ada564b0b8346559b56295894a3478b48192870a589152262858a1b6a92385a16246520568548bc3051010),(268435465,1619073030,4,0x5c915a324562464c39258ac5d2c915863f572c5611e8c393e8ac46c9169a695886dc5621e90286ad0fa9922b0878f5315522b0b322542a30e4c943ca658ac24fa9962b092996c5d4cb15849072d1d70f48153164c1c30e934ecd4ca554dc2942952392d8b2b962b0a61c18b13746c6b832e891a15562a24e2464c391549c5caa893863f36aa4e11e8c393e49c46c8958f52d996270964a543da4e21e90305ab0f9951270878f532591270b324583230e4c8c3c65549c24f995527091955c5ccaa93848872b1d68f48192954a1c28da756a658ac9e18f6ac48b8568d1e48b240c8c385c55c58daa938528d0a549b936e0d39226449891223d8b14e9ba364a9edaa48e124e4d91464cd190e903342c902b42a284bc3051008),(268435465,1619595270,15,0x10e45cb71224ef8c2e10cbc7055e34fb834e0c98b36a96992309a32f0c14566d00410ac52b122e25c932a82891308ab66244c23a5db41226114e4d99132ae94a1308a5e386989122c58bad289c3fdb3138579f1dfdd2958579f5e3869a32284b42cd0abc3051008089c3270a8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,sideCount,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 3 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top eq (by unfold takeH; rw [show side false = [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] from by decide +kernel]; exact sideCount)
  rw [eq] at hl
  have pick : ∃ ids ts refs, Pair26.certified D 3 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · refine ⟨_,_,_,Pair26.work22,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work8201,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work268435465,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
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
