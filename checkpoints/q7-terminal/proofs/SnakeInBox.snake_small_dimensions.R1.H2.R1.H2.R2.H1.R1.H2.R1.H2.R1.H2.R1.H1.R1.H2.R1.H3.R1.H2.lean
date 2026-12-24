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
    (eq : k = 3) (sideCount : (takeH f (side false)).length ≠ 4) :
    ∃ l ∈ extra d k, ∀ i, i ∈ l ↔ f i = 1 := by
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
  · change a.length ≠ 4 at sideCount
    subst k
    unfold perColor at t u
    have h : (a.length=3 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=3) := by split_ifs at t u <;> omega
    rcases h with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [extra,ok]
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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Stabilizer
def rowM (ids ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some t => ids.contains (bitmap t l)

def certified (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Prop :=
  ts.all (fun t => decide (Rule d t)) ∧
  (extra d k).length = refs.length ∧
  ((extra d k).zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Decidable (certified d k ids ts refs) := by
  unfold certified
  infer_instance

def Block (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Block ids ts l refs) := by
  unfold Block; infer_instance
theorem combine {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Block ids ts l r) (b : Block ids ts k s) : Block ids ts (l ++ k) (r ++ s) := by
  unfold Block
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩

theorem resolve (d : Nat) (k : ℤ) (ids ts refs : List Nat) (cert : certified d k ids ts refs)
    (l : List N) (hl : l ∈ extra d k) :
    ∃ H ∈ ids, ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, d.testBit i.val = d.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨auth,len,good⟩ := cert
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((extra d k).zip refs).length := by
    simpa only [List.length_zip,←len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change rowM ids ts (extra d k)[i] refs[i] = true at h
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
end Q6TwoAxis.Pair26.Solo
end
namespace Q6TwoAxis.Pair26.Solo
def ids22 : List Nat := [3049, 17385, 66537, 525289, 4195305, 33555433, 67109865, 2147484649, 10985, 19177, 68329, 527081, 2099945, 4197097, 33557225, 67111657, 268438249, 2147486441, 82665, 541417, 4211433, 33571561, 67125993, 2147500777, 590569, 4260585, 33620713, 67175145, 2147549929, 2622185, 4719337, 34079465, 67633897, 268960489, 2148008681, 37749481, 71303913, 2151678697, 100664041, 2181038825, 335545065, 2214593257, 11113, 19305, 68457, 527209, 2100073, 4197225, 33557353, 67111785, 268438377, 2147486569, 82793, 541545, 4211561, 33571689, 67126121, 2147500905, 590697, 4260713, 33620841, 67175273, 2147550057, 2622313, 4719465, 34079593, 67634025, 268960617, 2148008809, 37749609, 71304041, 2151678825, 100664169, 2181038953, 335545193, 2214593385, 27241, 76393, 535145, 4205161, 33565289, 67119721, 2147494505, 84585, 543337, 2116201, 4213353, 33573481, 67127913, 268454505, 2147502697, 592489, 2165353, 4262505, 33622633, 67177065, 268503657, 2147551849, 2624105, 4721257, 34081385, 67635817, 268962409, 2148010601, 6294121, 35654249, 69208681, 270535273, 2149583465, 37751401, 71305833, 272632425, 2151680617, 100665961, 301992553, 2181040745, 335546985, 2214595177, 2415921769, 606825, 4276841, 33636969, 67191401, 2147566185, 2638441, 4735593, 34095721, 67650153, 268976745, 2148024937, 37765737, 71320169, 2151694953, 100680297, 2181055081, 335561321, 2214609513, 2687593, 4784745, 34144873, 67699305, 269025897, 2148074089, 37814889, 71369321, 2151744105, 100729449, 2181104233, 335610473, 2214658665, 6816361, 36176489, 69730921, 2150105705, 38273641, 71828073, 273154665, 2152202857, 101188201, 302514793, 2181562985, 336069225, 2215117417, 2416444009, 104858217, 2185233001, 339739241, 2218787433, 369099369, 2248147561, 2483028585, 35305, 98793, 557545, 33587689, 2147516905, 43241, 100585, 559337, 2132201, 33589481, 268470505, 2147518697, 622825, 33652969, 2147582185, 2654441, 34111721, 268992745, 2148040937, 100696297, 2181071081, 43369, 100713, 559465, 2132329, 33589609, 268470633, 2147518825, 622953, 33653097, 2147582313, 2654569, 34111849, 268992873, 2148041065, 100696425, 2181071209, 59497, 108649, 567401, 4237417, 33597545, 67151977, 2147526761, 624745, 2197609, 33654889, 268535913, 2147584105, 2656361, 34113641, 268994665, 2148042857, 6326377, 35686505, 69240937, 270567529, 2149615721, 100698217, 302024809, 2181073001, 2415954025, 2719849, 34177129, 269058153, 2148106345, 100761705, 2181136489, 6848617, 36208745, 69763177, 2150137961, 101220457, 302547049, 2181595241, 2416476265, 369131625, 2248179817, 16779753, 16843241, 17301993, 50332137, 2164261353, 16787689, 17303785, 18876649, 50333929, 285214953, 2164263145, 117440745, 2197815529, 16787817, 16845161, 17303913, 18876777, 50334057, 285215081, 2164263273, 50397545, 2164326761, 19399017, 50856297, 285737321, 2164785513, 117440873, 2197815657, 16803945, 17311849, 20981865, 50341993, 83896425, 2164271209, 50858089, 285739113, 2164787305, 52430953, 85985385, 2166360169, 117442665, 318769257, 2197817449, 2432698473, 385876073, 2264924265, 134220265, 134226409, 134283753, 134742505, 136315369, 167772649, 402653673, 2281701865, 134228201, 134744297, 136317161, 167774441, 402655465, 2281703657, 134242537, 136323305, 138420457, 167780585, 201335017, 402661609, 2281709801, 234881257, 436207849, 2315256041, 2550137065, 134228329, 134285673, 134744425, 136317289, 167774569, 402655593, 2281703785, 134242665, 134291817, 134750569, 136323433, 138420585, 167780713, 201335145, 402661737, 2281709929, 167838057, 402719081, 2281767273, 136839529, 168296809, 403177833, 2282226025, 140509545, 169869673, 203424105, 404750697, 2283798889, 234881385, 436207977, 2315256169, 2550137193, 134244457, 134752361, 136325225, 138422377, 167782505, 201336937, 402663529, 2281711721, 168298601, 403179625, 2282227817, 140511337, 169871465, 203425897, 404752489, 2283800681, 234883177, 436209769, 2315257961, 2550138985, 136339561, 167796841, 402677865, 2281726057, 169877609, 203432041, 404758633, 2283806825, 171974761, 406855785, 2285903977, 234889321, 436215913, 2315264105, 469770345, 2348818537, 2550145129, 503316585, 2382364777, 2583691369, 7593, 21929, 71081, 529833, 4199849, 33559977, 67114409, 2147489193, 15529, 23721, 72873, 531625, 2104489, 4201641, 33561769, 67116201, 268442793, 2147490985, 87209, 545961, 4215977, 33576105, 67130537, 2147505321, 595113, 4265129, 33625257, 67179689, 2147554473, 2626729, 4723881, 34084009, 67638441, 268965033, 2148013225, 37754025, 71308457, 2151683241, 100668585, 2181043369, 335549609, 2214597801, 15657, 23849, 73001, 531753, 2104617, 4201769, 33561897, 67116329, 268442921, 2147491113, 87337, 546089, 4216105, 33576233, 67130665, 2147505449, 595241, 4265257, 33625385, 67179817, 2147554601, 2626857, 4724009, 34084137, 67638569, 268965161, 2148013353, 37754153, 71308585, 2151683369, 100668713, 2181043497, 335549737, 2214597929, 31785, 80937, 539689, 4209705, 33569833, 67124265, 2147499049, 89129, 547881, 2120745, 4217897, 33578025, 67132457, 268459049, 2147507241, 597033, 2169897, 4267049, 33627177, 67181609, 268508201, 2147556393, 2628649, 4725801, 34085929, 67640361, 268966953, 2148015145, 6298665, 35658793, 69213225, 270539817, 2149588009, 37755945, 71310377, 272636969, 2151685161, 100670505, 301997097, 2181045289, 335551529, 2214599721, 2415926313, 611369, 4281385, 33641513, 67195945, 2147570729, 2642985, 4740137, 34100265, 67654697, 268981289, 2148029481, 37770281, 71324713, 2151699497, 100684841, 2181059625, 335565865, 2214614057, 2692137, 4789289, 34149417, 67703849, 269030441, 2148078633, 37819433, 71373865, 2151748649, 100733993, 2181108777, 335615017, 2214663209, 6820905, 36181033, 69735465, 2150110249, 38278185, 71832617, 273159209, 2152207401, 101192745, 302519337, 2181567529, 336073769, 2215121961, 2416448553, 104862761, 2185237545, 339743785, 2218791977, 369103913, 2248152105, 2483033129, 1052073, 1058217, 1066409, 1115561, 1574313, 3147177, 5244329, 34604457, 68158889, 269485481, 2148533673, 1060009, 1068201, 1576105, 3148969, 5246121, 34606249, 68160681, 269487273, 2148535465, 1074345, 1582249, 5252265, 34612393, 68166825, 269493417, 2148541609, 5260457, 34620585, 68175017, 269501609, 2148549801, 101713065, 2182087849, 336594089, 2215642281, 1060137, 1068329, 1117481, 1576233, 3149097, 5246249, 34606377, 68160809, 269487401, 2148535593, 1074473, 1123625, 1582377, 3155241, 5252393, 34612521, 68166953, 269493545, 2148541737, 1131817, 1590569, 3163433, 5260585, 34620713, 68175145, 269501737, 2148549929, 34669865, 68224297, 2148599081, 3671337, 5768489, 35128617, 68683049, 270009641, 2149057833, 7341353, 36701481, 70255913, 271582505, 2150630697, 38798633, 72353065, 273679657, 2152727849, 101713193, 303039785, 2182087977, 336594217, 2215642409, 2416969001, 1076265, 1584169, 3157033, 5254185, 34614313, 68168745, 269495337, 2148543529, 1592361, 3165225, 5262377, 34622505, 68176937, 269503529, 2148551721, 5770281, 35130409, 68684841, 270011433, 2149059625, 36703273, 70257705, 2150632489, 38800425, 72354857, 273681449, 2152729641, 101714985, 303041577, 2182089769, 336596009, 2215644201, 2416970793, 1598505, 5268521, 34628649, 68183081, 269509673, 2148557865, 35136553, 68690985, 2149065769, 38806569, 72361001, 273687593, 2152735785, 101721129, 303047721, 2182095913, 336602153, 2215650345, 2416976937, 38814761, 72369193, 2152743977, 101729321, 303055913, 2182104105, 336610345, 2215658537, 2416985129, 370148393, 2249196585, 2484077609]
def ts22 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530804487568174846533248043246226578850134311142214144, 1529451041471011278576686140956149044131415009773801504, 1526455054547535516735689985164735679171571149110297120, 1526406872092677412414377926629525963251170272789184832, 1529306494106436965612749965350519896370212380810463296, 1530900852477531365737186836795318132733217603450245376, 1530804487567815157094562719724898700892415850808019456, 1529451041470651589138000817434821166173696549439606816, 1526455054547175827297004661643407801213852688776102432, 1526406872092317722975692603108198085293451812454990144, 1529306494106077276174064641829192018412493920476268608]
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD22A0 : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 12], [0, 3, 5, 6, 15]]
def SetD22A1 : List (List N) := [[0, 3, 5, 6, 17], [0, 3, 5, 6, 18], [0, 3, 5, 6, 20], [0, 3, 5, 6, 23]]
def SetD22A2 : List (List N) := [[0, 3, 5, 6, 24], [0, 3, 5, 6, 27], [0, 3, 5, 6, 29], [0, 3, 5, 6, 30]]
def SetD22A3 : List (List N) := [[0, 3, 5, 10, 12], [0, 3, 5, 10, 20], [0, 3, 5, 12, 18], [0, 3, 5, 18, 20]]
def SetD22A4 : List (List N) := [[0, 3, 6, 9, 12], [0, 3, 6, 9, 20], [0, 3, 6, 12, 17], [0, 3, 6, 17, 20]]
def SetD22A5 : List (List N) := [[0, 5, 6, 9, 10], [0, 5, 6, 9, 18], [0, 5, 6, 10, 17], [0, 5, 6, 17, 18]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD22A : pool 22 false 5 = SetD22A0 ++ SetD22A1 ++ SetD22A2 ++ SetD22A3 ++ SetD22A4 ++ SetD22A5 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD22B0 : List (List N) := [[7, 8, 11], [7, 8, 13], [7, 8, 14], [7, 8, 16], [7, 8, 19], [7, 8, 21], [7, 8, 22], [7, 8, 25], [7, 8, 26], [7, 8, 28], [7, 8, 31], [7, 11, 13], [7, 11, 14], [7, 11, 16], [7, 11, 19], [7, 11, 21], [7, 11, 22], [7, 11, 25], [7, 11, 26], [7, 11, 28], [7, 11, 31], [7, 13, 14], [7, 13, 16], [7, 13, 19], [7, 13, 21], [7, 13, 22], [7, 13, 25], [7, 13, 26], [7, 13, 28], [7, 13, 31], [7, 14, 16], [7, 14, 19], [7, 14, 21], [7, 14, 22], [7, 14, 25], [7, 14, 26], [7, 14, 28], [7, 14, 31], [7, 16, 19], [7, 16, 21], [7, 16, 22], [7, 16, 25], [7, 16, 26], [7, 16, 28], [7, 16, 31], [7, 19, 21], [7, 19, 22], [7, 19, 25], [7, 19, 26], [7, 19, 28], [7, 19, 31], [7, 21, 22], [7, 21, 25], [7, 21, 26], [7, 21, 28], [7, 21, 31], [7, 22, 25], [7, 22, 26], [7, 22, 28], [7, 22, 31], [7, 25, 26], [7, 25, 28], [7, 25, 31], [7, 26, 28], [7, 26, 31], [7, 28, 31], [8, 11, 13], [8, 11, 14], [8, 11, 16], [8, 11, 19], [8, 11, 21], [8, 11, 22], [8, 11, 25], [8, 11, 26], [8, 11, 28], [8, 11, 31], [8, 13, 14], [8, 13, 16], [8, 13, 19], [8, 13, 21], [8, 13, 22], [8, 13, 25], [8, 13, 26], [8, 13, 28], [8, 13, 31], [8, 14, 16], [8, 14, 19], [8, 14, 21], [8, 14, 22], [8, 14, 25], [8, 14, 26], [8, 14, 28], [8, 14, 31], [8, 16, 19], [8, 16, 21], [8, 16, 22], [8, 16, 25], [8, 16, 26], [8, 16, 28], [8, 16, 31], [8, 19, 21], [8, 19, 22], [8, 19, 25], [8, 19, 26], [8, 19, 28], [8, 19, 31], [8, 21, 22], [8, 21, 25], [8, 21, 26], [8, 21, 28], [8, 21, 31], [8, 22, 25], [8, 22, 26], [8, 22, 28], [8, 22, 31], [8, 25, 26], [8, 25, 28], [8, 25, 31], [8, 26, 28], [8, 26, 31], [8, 28, 31], [11, 13, 14], [11, 13, 16], [11, 13, 19], [11, 13, 21], [11, 13, 22], [11, 13, 25], [11, 13, 26], [11, 13, 28], [11, 13, 31], [11, 14, 16], [11, 14, 19], [11, 14, 21], [11, 14, 22], [11, 14, 25], [11, 14, 26], [11, 14, 28], [11, 14, 31], [11, 16, 19], [11, 16, 21], [11, 16, 22], [11, 16, 25], [11, 16, 26], [11, 16, 28], [11, 16, 31], [11, 19, 21], [11, 19, 22], [11, 19, 25], [11, 19, 26], [11, 19, 28], [11, 19, 31], [11, 21, 22], [11, 21, 25], [11, 21, 26], [11, 21, 28], [11, 21, 31], [11, 22, 25], [11, 22, 26], [11, 22, 28], [11, 22, 31], [11, 25, 26], [11, 25, 28], [11, 25, 31], [11, 26, 28], [11, 26, 31], [11, 28, 31], [13, 14, 16], [13, 14, 19], [13, 14, 21], [13, 14, 22], [13, 14, 25], [13, 14, 26], [13, 14, 28], [13, 14, 31], [13, 16, 19], [13, 16, 21], [13, 16, 22], [13, 16, 25], [13, 16, 26], [13, 16, 28], [13, 16, 31], [13, 19, 21], [13, 19, 22], [13, 19, 25], [13, 19, 26], [13, 19, 28], [13, 19, 31], [13, 21, 22], [13, 21, 25], [13, 21, 26], [13, 21, 28], [13, 21, 31], [13, 22, 25], [13, 22, 26], [13, 22, 28], [13, 22, 31], [13, 25, 26], [13, 25, 28], [13, 25, 31], [13, 26, 28], [13, 26, 31], [13, 28, 31], [14, 16, 19], [14, 16, 21], [14, 16, 22], [14, 16, 25], [14, 16, 26], [14, 16, 28], [14, 16, 31], [14, 19, 21], [14, 19, 22], [14, 19, 25], [14, 19, 26], [14, 19, 28], [14, 19, 31], [14, 21, 22], [14, 21, 25], [14, 21, 26], [14, 21, 28], [14, 21, 31], [14, 22, 25], [14, 22, 26], [14, 22, 28], [14, 22, 31], [14, 25, 26], [14, 25, 28], [14, 25, 31], [14, 26, 28], [14, 26, 31], [14, 28, 31], [16, 19, 21], [16, 19, 22], [16, 19, 25], [16, 19, 26], [16, 19, 28], [16, 19, 31], [16, 21, 22], [16, 21, 25], [16, 21, 26], [16, 21, 28], [16, 21, 31], [16, 22, 25], [16, 22, 26], [16, 22, 28], [16, 22, 31], [16, 25, 26], [16, 25, 28], [16, 25, 31], [16, 26, 28], [16, 26, 31], [16, 28, 31], [19, 21, 22], [19, 21, 25], [19, 21, 26], [19, 21, 28], [19, 21, 31], [19, 22, 25], [19, 22, 26], [19, 22, 28], [19, 22, 31], [19, 25, 26], [19, 25, 28], [19, 25, 31], [19, 26, 28], [19, 26, 31], [19, 28, 31], [21, 22, 25], [21, 22, 26], [21, 22, 28], [21, 22, 31], [21, 25, 26], [21, 25, 28], [21, 25, 31], [21, 26, 28], [21, 26, 31], [21, 28, 31], [22, 25, 26], [22, 25, 28], [22, 25, 31], [22, 26, 28], [22, 26, 31], [22, 28, 31], [25, 26, 28], [25, 26, 31], [25, 28, 31], [26, 28, 31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD22B : pool 22 true 3 = SetD22B0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X22_0_0a : List (List N) := [[0,3,5,6,9]]
def X22_0_0r : List Nat := [0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_0_0 : Block ids22 ts22 (X22_0_0a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_0_0r := by decide +kernel
def X22_0_1a : List (List N) := [[0,3,5,6,10]]
def X22_0_1r : List Nat := [2,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,2,2,2,2,3,3,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,2,3,2,2,2,2,2,2,2,2,3,3,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,2,2,2,2,2,2,2,2,3,2,3,3,2,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,2,2,2,2,2,3,3,3,2,2,2,2,2,2,3,3,3,3,2,3,2,3,3,3,3,3,3,3,3,3,3,2,3,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_0_1 : Block ids22 ts22 (X22_0_1a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_0_1r := by decide +kernel
def X22_0_2a : List (List N) := [[0,3,5,6,12]]
def X22_0_2r : List Nat := [4,5,4,4,4,5,4,5,4,4,4,5,4,4,4,5,4,5,4,4,4,4,5,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4,4,5,4,5,4,4,4,5,4,5,4,4,4,4,5,5,5,5,4,4,4,4,4,5,5,4,4,4,5,4,4,4,5,4,5,4,4,4,4,5,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4,4,5,4,5,4,4,4,5,4,5,4,4,4,4,5,5,5,5,4,4,4,4,4,5,5,4,4,4,4,5,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4,4,5,4,5,4,4,4,5,4,5,4,4,4,4,5,5,5,5,4,4,4,4,4,5,5,4,4,4,4,4,5,4,5,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,4,5,4,4,4,4,5,5,5,5,4,4,4,4,4,5,5,4,4,4,4,5,5,5,5,4,4,4,4,4,5,5,4,4,4,5,4,4,4,5,5,5,5,5,5,4,4,4,4,4,4,4,4,5,4]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_0_2 : Block ids22 ts22 (X22_0_2a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_0_2r := by decide +kernel
def X22_0_3a : List (List N) := [[0,3,5,6,15]]
def X22_0_3r : List Nat := [2,5,4,4,2,5,4,1,3,4,4,1,3,2,2,0,2,0,2,2,2,4,5,1,5,5,1,5,5,5,4,3,4,4,4,3,4,4,2,5,4,1,3,4,4,1,3,0,2,2,2,4,1,5,5,5,4,3,4,4,2,5,1,4,3,4,1,3,2,2,0,2,0,2,2,2,4,5,1,5,5,1,5,5,5,4,3,4,4,4,3,4,4,2,5,4,1,3,4,4,1,3,0,2,2,2,4,1,5,5,5,4,3,4,4,2,5,1,4,3,4,4,1,0,1,1,1,0,1,1,3,2,3,3,2,3,3,3,2,0,2,0,2,2,2,0,2,0,2,2,2,2,0,0,0,0,2,2,2,2,2,0,0,2,2,2,4,4,5,4,5,4,4,4,1,5,5,1,5,5,5,1,5,1,1,1,1,5,1,5,5,5,5,5,5,5,1,5,1,5,5,5,3,4,4,4,3,4,4,4,3,3,3,3,3,4,4,4,4,4,4,3,4,4,3,4,4,4,3,4,1,3,0,2,2,2,4,1,5,5,5,4,3,4,4,2,5,1,4,3,4,4,1,0,1,1,2,3,3,3,2,0,0,2,2,2,5,4,4,4,1,5,1,5,5,5,3,4,4,4,3,4,4,2,5,4]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_0_3 : Block ids22 ts22 (X22_0_3a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_0_3r := by decide +kernel
def Grp22_0R := (X22_0_0r ++ (X22_0_1r ++ (X22_0_2r ++ X22_0_3r)))
theorem Grp22_0 : Block ids22 ts22 (SetD22A0.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_0R := by
  have h : SetD22A0 = (X22_0_0a ++ (X22_0_1a ++ (X22_0_2a ++ X22_0_3a))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_0R]
  exact (combine X22_0_0 (combine X22_0_1 (combine X22_0_2 X22_0_3)))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X22_4_0a : List (List N) := [[0,3,5,6,17]]
def X22_4_0r : List Nat := [6,7,7,7,6,7,7,7,6,7,7,7,6,6,6,7,6,6,6,6,6,7,7,6,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,6,6,6,7,6,6,6,6,6,7,7,6,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,7,7,7,6,7,7,6,6,7,6,6,6,6,6,6,7,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,6,6,6,6,6,6,6,6,6,6,7,6,7,7,7,7,7,7,6,7,7,7,7,7,7,7,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,7,7,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_4_0 : Block ids22 ts22 (X22_4_0a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_4_0r := by decide +kernel
def X22_4_1a : List (List N) := [[0,3,5,6,18]]
def X22_4_1r : List Nat := [8,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,9,8,8,8,8,9,9,8,9,9,8,9,9,9,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,8,9,8,8,8,9,8,8,8,8,9,9,8,9,9,8,9,9,9,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,9,8,8,8,9,8,8,8,8,9,8,9,9,8,9,9,9,8,8,9,8,8,8,8,8,8,8,8,8,8,9,8,8,8,8,9,9,9,9,8,8,8,8,8,8,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,8,9,9,9,9,9,9,8,9,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,9,8,8,8,8,8,9,9,9,8,8,8,8,8,8,9,9,9,9,8,9,8,9,9,9,9,9,9,9,9,9,9,8,9,9]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_4_1 : Block ids22 ts22 (X22_4_1a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_4_1r := by decide +kernel
def X22_4_2a : List (List N) := [[0,3,5,6,20]]
def X22_4_2r : List Nat := [10,11,10,10,10,11,10,11,10,10,10,11,10,10,10,11,10,11,10,10,10,10,11,11,11,10,11,11,11,11,10,10,11,10,10,10,10,10,10,11,10,11,10,10,10,11,10,11,10,10,10,10,11,11,11,11,10,10,10,10,10,11,11,10,10,10,11,10,10,10,11,10,11,10,10,10,10,11,11,11,10,11,11,11,11,10,10,11,10,10,10,10,10,10,11,10,11,10,10,10,11,10,11,10,10,10,10,11,11,11,11,10,10,10,10,10,11,11,10,10,10,10,11,11,11,10,11,11,11,11,10,10,11,10,10,10,10,10,10,11,10,11,10,10,10,11,10,11,10,10,10,10,11,11,11,11,10,10,10,10,10,11,11,10,10,10,10,10,11,10,11,10,10,10,11,11,10,11,11,11,11,11,10,11,11,11,11,11,11,11,11,11,10,10,10,10,11,11,11,11,11,11,10,11,10,10,10,10,10,11,10,10,10,10,10,10,11,11,11,11,10,10,10,10,10,10,10,10,10,10,11,10,11,10,10,10,10,11,11,11,11,10,10,10,10,10,11,11,10,10,10,10,11,11,11,11,10,10,10,10,10,11,11,10,10,10,11,10,10,10,11,11,11,11,11,11,10,10,10,10,10,10,10,10,11,10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_4_2 : Block ids22 ts22 (X22_4_2a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_4_2r := by decide +kernel
def X22_4_3a : List (List N) := [[0,3,5,6,23]]
def X22_4_3r : List Nat := [8,11,10,10,8,11,10,7,9,10,10,7,9,8,8,7,9,6,8,8,8,10,11,6,11,10,7,11,11,11,10,8,11,10,10,9,10,10,8,11,10,7,9,10,10,7,9,6,8,8,8,10,7,11,11,11,10,9,10,10,8,11,7,10,9,10,7,9,8,8,7,9,6,8,8,8,10,11,6,11,10,7,11,11,11,10,8,11,10,10,9,10,10,8,11,10,7,9,10,10,7,9,6,8,8,8,10,7,11,11,11,10,9,10,10,8,11,7,10,9,10,10,7,6,7,10,7,6,7,7,9,8,11,9,8,9,9,9,8,7,9,6,8,8,8,6,8,6,8,8,8,10,7,7,7,7,9,9,9,9,8,6,6,8,8,8,10,8,11,10,11,10,10,10,6,11,10,7,11,11,11,7,9,6,6,6,6,11,7,11,11,11,10,10,10,10,7,11,7,11,11,11,8,11,10,10,9,10,10,7,9,8,8,8,8,10,11,11,11,11,10,9,10,10,9,10,10,10,9,10,7,9,6,8,8,8,10,7,11,11,11,10,9,10,10,8,11,7,10,9,10,10,7,6,7,7,8,9,9,9,8,6,6,8,8,8,11,10,10,10,7,11,7,11,11,11,9,10,10,10,9,10,10,8,11,10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_4_3 : Block ids22 ts22 (X22_4_3a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_4_3r := by decide +kernel
def Grp22_4R := (X22_4_0r ++ (X22_4_1r ++ (X22_4_2r ++ X22_4_3r)))
theorem Grp22_4 : Block ids22 ts22 (SetD22A1.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_4R := by
  have h : SetD22A1 = (X22_4_0a ++ (X22_4_1a ++ (X22_4_2a ++ X22_4_3a))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_4R]
  exact (combine X22_4_0 (combine X22_4_1 (combine X22_4_2 X22_4_3)))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X22_8_0a : List (List N) := [[0,3,5,6,24]]
def X22_8_0r : List Nat := [2,5,4,10,2,5,4,1,3,4,4,1,3,8,8,7,9,0,2,2,2,4,11,1,11,10,1,5,5,5,10,3,4,10,4,3,4,4,8,11,10,7,9,10,10,7,9,6,8,8,8,10,7,11,11,11,10,9,10,10,8,11,7,10,9,10,1,3,2,2,0,2,0,2,2,2,4,5,1,5,5,1,5,5,5,4,3,4,4,4,3,4,4,8,11,10,7,9,10,10,1,3,0,2,2,2,4,1,5,5,5,4,3,4,4,2,5,1,4,3,4,4,7,0,1,1,1,0,1,1,9,2,3,3,2,3,3,3,8,7,9,6,8,8,8,6,8,6,8,8,8,10,7,0,7,7,2,9,9,9,2,0,0,2,2,2,10,4,5,4,5,4,4,4,6,11,10,7,11,11,11,7,9,1,6,1,1,11,7,11,11,11,5,10,10,10,1,5,1,5,5,5,8,11,10,10,9,10,10,7,9,8,3,3,3,10,11,4,4,4,10,9,10,10,3,4,4,4,3,4,7,9,6,8,8,8,10,7,11,11,11,10,9,10,10,8,11,7,10,9,10,10,7,6,7,7,8,9,9,9,8,6,6,8,8,8,11,10,10,10,7,11,7,11,11,11,9,10,10,10,9,10,10,8,11,10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_8_0 : Block ids22 ts22 (X22_8_0a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_8_0r := by decide +kernel
def X22_8_1a : List (List N) := [[0,3,5,6,27]]
def X22_8_1r : List Nat := [2,0,2,8,2,0,2,0,2,2,2,0,2,8,8,0,2,0,2,2,2,2,6,6,6,8,0,0,0,0,8,8,2,8,2,2,2,2,8,6,8,6,8,8,8,6,8,6,8,8,8,8,6,6,6,6,8,8,8,8,8,6,6,8,8,8,0,2,2,2,0,2,0,2,2,2,2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,8,6,8,6,8,8,8,0,2,0,2,2,2,2,0,0,0,0,2,2,2,2,2,0,0,2,2,2,2,6,0,0,0,0,0,0,0,8,2,2,2,2,2,2,2,8,6,8,6,8,8,8,6,8,6,8,8,8,2,0,0,0,0,2,2,2,2,2,0,0,2,2,2,8,8,0,2,0,2,2,2,6,6,8,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,0,8,8,8,0,0,0,0,0,0,8,6,8,8,8,8,8,6,8,8,8,8,8,8,6,2,2,2,8,8,8,8,2,2,2,2,2,2,6,8,6,8,8,8,8,6,6,6,6,8,8,8,8,8,6,6,8,8,8,8,6,6,6,6,8,8,8,8,8,6,6,8,8,8,6,8,8,8,6,6,6,6,6,6,8,8,8,8,8,8,8,8,6,8]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_8_1 : Block ids22 ts22 (X22_8_1a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_8_1r := by decide +kernel
def X22_8_2a : List (List N) := [[0,3,5,6,29]]
def X22_8_2r : List Nat := [1,5,5,11,1,5,5,1,5,5,5,1,5,7,7,7,11,1,1,1,1,5,11,1,11,5,1,5,5,5,11,5,11,11,5,5,5,5,7,11,11,7,11,11,11,7,11,7,7,7,7,11,7,11,11,11,11,11,11,11,7,11,7,11,11,11,1,5,1,1,1,1,1,1,1,1,5,5,1,5,5,1,5,5,5,5,5,5,5,5,5,5,5,7,11,11,7,11,11,11,1,5,1,1,1,1,5,1,5,5,5,5,5,5,5,1,5,1,5,5,5,5,7,1,1,1,1,1,1,1,11,1,11,5,1,5,5,5,7,7,11,7,7,7,7,7,7,7,7,7,7,11,7,7,7,7,1,11,11,11,1,1,1,1,1,1,11,5,5,5,5,5,5,5,7,11,11,7,11,11,11,7,5,1,1,1,1,11,7,11,11,11,5,5,5,5,1,5,1,5,5,5,7,11,11,11,11,11,11,7,11,7,5,5,5,11,11,11,11,11,11,11,11,11,5,5,5,5,5,5,7,11,7,7,7,7,11,7,11,11,11,11,11,11,11,7,11,7,11,11,11,11,7,7,7,7,7,11,11,11,7,7,7,7,7,7,11,11,11,11,7,11,7,11,11,11,11,11,11,11,11,11,11,7,11,11]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_8_2 : Block ids22 ts22 (X22_8_2a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_8_2r := by decide +kernel
def X22_8_3a : List (List N) := [[0,3,5,6,30]]
def X22_8_3r : List Nat := [3,4,4,10,3,4,4,4,3,4,4,4,3,9,9,10,9,3,3,3,3,4,10,4,10,10,4,4,4,4,10,3,4,10,4,3,4,4,9,10,10,10,9,10,10,10,9,9,9,9,9,10,10,10,10,10,10,9,10,10,9,10,10,10,9,10,4,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,3,4,4,4,3,4,4,9,10,10,10,9,10,10,4,3,3,3,3,3,4,4,4,4,4,4,3,4,4,3,4,4,4,3,4,4,10,3,4,10,4,3,4,4,9,3,3,3,3,3,3,3,9,10,9,9,9,9,9,9,9,9,9,9,9,10,10,3,10,10,9,9,9,9,3,3,3,3,3,3,10,4,4,4,4,4,4,4,9,10,10,10,10,10,10,10,9,4,9,4,4,10,10,10,10,10,10,10,10,10,4,4,4,4,4,4,9,10,10,10,9,10,10,4,9,3,3,3,3,10,4,4,4,4,10,9,10,10,3,4,4,4,3,4,10,9,9,9,9,9,10,10,10,10,10,10,9,10,10,9,10,10,10,9,10,10,10,9,10,10,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,9,10,10,10,9,10,10,9,10,10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_8_3 : Block ids22 ts22 (X22_8_3a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_8_3r := by decide +kernel
def Grp22_8R := (X22_8_0r ++ (X22_8_1r ++ (X22_8_2r ++ X22_8_3r)))
theorem Grp22_8 : Block ids22 ts22 (SetD22A2.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_8R := by
  have h : SetD22A2 = (X22_8_0a ++ (X22_8_1a ++ (X22_8_2a ++ X22_8_3a))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_8R]
  exact (combine X22_8_0 (combine X22_8_1 (combine X22_8_2 X22_8_3)))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X22_12_0a : List (List N) := [[0,3,5,10,12]]
def X22_12_0r : List Nat := [0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,0,1,1]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_12_0 : Block ids22 ts22 (X22_12_0a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_12_0r := by decide +kernel
def X22_12_1a : List (List N) := [[0,3,5,10,20]]
def X22_12_1r : List Nat := [0,0,0,7,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,0,0,7,7,7,0,0,0,0,0,7,7,7,7,0,0,0,0,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,7,7,7,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,7,7,7,0,7,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,7,7,7,7,7,7,7,7,0,0,0,0,0,7,7,0,7,7,0,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,0,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,0,0,0,0,0,0,0,0,0,0,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,7,7,0,0,0,0,0,0,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_12_1 : Block ids22 ts22 (X22_12_1a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_12_1r := by decide +kernel
def X22_12_2a : List (List N) := [[0,3,5,12,18]]
def X22_12_2r : List Nat := [1,1,1,1,1,1,1,1,1,1,1,1,1,6,6,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,6,6,6,1,1,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,6,6,1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,6,6,1,1,1,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,6,6,6,6,6,6,6,6,6,1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,1,1,1,1,1,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,1,1]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_12_2 : Block ids22 ts22 (X22_12_2a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_12_2r := by decide +kernel
def X22_12_3a : List (List N) := [[0,3,5,18,20]]
def X22_12_3r : List Nat := [6,7,7,7,6,7,7,7,6,7,7,7,6,6,6,7,6,6,6,6,6,7,7,6,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,6,6,6,7,6,6,6,6,6,7,7,6,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,7,7,7,6,7,7,6,6,7,6,6,6,6,6,6,7,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,6,6,6,6,6,6,6,6,6,6,7,6,7,7,7,7,7,7,6,7,7,7,7,7,7,7,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7,6,7,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,6,6,6,6,6,7,7,7,7,7,7,6,7,7,6,7,7,7,6,7,7,7,6,7,7,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,6,7,7,7,6,7,7,6,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_12_3 : Block ids22 ts22 (X22_12_3a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_12_3r := by decide +kernel
def Grp22_12R := (X22_12_0r ++ (X22_12_1r ++ (X22_12_2r ++ X22_12_3r)))
theorem Grp22_12 : Block ids22 ts22 (SetD22A3.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_12R := by
  have h : SetD22A3 = (X22_12_0a ++ (X22_12_1a ++ (X22_12_2a ++ X22_12_3a))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_12R]
  exact (combine X22_12_0 (combine X22_12_1 (combine X22_12_2 X22_12_3)))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X22_16_0a : List (List N) := [[0,3,6,9,12]]
def X22_16_0r : List Nat := [2,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,2,2,2,2,3,3,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,2,3,2,2,2,2,2,2,2,2,3,3,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,2,2,2,2,2,2,2,2,3,2,3,3,2,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,2,3,3,2,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,2,2,2,2,3,2,3,3,3,3,3,3,3,2,3,2,3,3,3,3,2,2,2,2,2,3,3,3,2,2,2,2,2,2,3,3,3,3,2,3,2,3,3,3,3,3,3,3,3,3,3,2,3,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_16_0 : Block ids22 ts22 (X22_16_0a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_16_0r := by decide +kernel
def X22_16_1a : List (List N) := [[0,3,6,9,20]]
def X22_16_1r : List Nat := [2,2,2,9,2,2,2,2,2,2,2,2,2,9,2,2,9,2,2,2,2,2,9,9,9,9,2,2,2,2,9,9,2,9,2,2,2,2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,9,2,9,9,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,9,9,9,2,9,9,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,9,2,2,2,2,2,2,2,9,2,2,2,2,2,2,2,9,9,9,9,9,9,9,2,9,2,2,2,2,9,2,2,2,2,2,9,9,9,2,2,2,2,2,2,9,2,2,9,2,2,2,2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,9,9,9,9,9,9,9,2,2,2,2,2,2,9,9,9,9,9,9,9,9,9,2,9,9,9,9,2,2,2,2,9,9,9,9,2,2,2,2,2,2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,9,9]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_16_1 : Block ids22 ts22 (X22_16_1a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_16_1r := by decide +kernel
def X22_16_2a : List (List N) := [[0,3,6,12,17]]
def X22_16_2r : List Nat := [3,3,3,3,3,3,3,3,3,3,3,3,3,8,8,3,3,3,3,3,3,3,8,8,3,8,3,3,3,3,8,3,3,3,3,3,3,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,8,8,8,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,8,8,3,3,3,3,3,3,8,3,3,3,3,3,3,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3,3,8,3,3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3,8,8,8,8,3,3,3,3,3,3,8,8,8,8,8,8,8,8,8,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,8,3,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_16_2 : Block ids22 ts22 (X22_16_2a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_16_2r := by decide +kernel
def X22_16_3a : List (List N) := [[0,3,6,17,20]]
def X22_16_3r : List Nat := [8,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,9,8,8,8,8,9,9,8,9,9,8,9,9,9,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,8,9,8,8,8,9,8,8,8,8,9,9,8,9,9,8,9,9,9,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,9,8,8,8,9,8,8,8,8,9,8,9,9,8,9,9,9,8,8,9,8,8,8,8,8,8,8,8,8,8,9,8,8,8,8,9,9,9,9,8,8,8,8,8,8,9,8,9,9,9,9,9,9,8,9,9,8,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,8,9,9,9,9,9,9,8,9,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,8,9,8,8,8,8,9,8,9,9,9,9,9,9,9,8,9,8,9,9,9,9,8,8,8,8,8,9,9,9,8,8,8,8,8,8,9,9,9,9,8,9,8,9,9,9,9,9,9,9,9,9,9,8,9,9]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X22_16_3 : Block ids22 ts22 (X22_16_3a.flatMap fun l => SetD22B0.map (l ++ ·)) X22_16_3r := by decide +kernel
def Grp22_16R := (X22_16_0r ++ (X22_16_1r ++ (X22_16_2r ++ X22_16_3r)))
theorem Grp22_16 : Block ids22 ts22 (SetD22A4.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_16R := by
  have h : SetD22A4 = (X22_16_0a ++ (X22_16_1a ++ (X22_16_2a ++ X22_16_3a))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_16R]
  exact (combine X22_16_0 (combine X22_16_1 (combine X22_16_2 X22_16_3)))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp22_20L0 : List (List N) := [[0, 5, 6, 9, 10]]
def Grp22_20R0 : List Nat := [4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem Grp22_20P0 : Block ids22 ts22 (Grp22_20L0.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_20R0 := by decide +kernel
def Grp22_20L1 : List (List N) := [[0, 5, 6, 9, 18]]
def Grp22_20R1 : List Nat := [5, 5, 5, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 5, 5, 5, 5, 5, 10, 5, 5, 10, 5, 5, 5, 5, 10, 5, 10, 10, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 5, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 5, 5, 5, 5, 5, 5, 5, 10, 5, 5, 10, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 10, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 5, 10, 5, 5, 5, 5, 10, 5, 5, 5, 5, 5, 10, 10, 10, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 10, 5, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem Grp22_20P1 : Block ids22 ts22 (Grp22_20L1.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_20R1 := by decide +kernel
def Grp22_20L2 : List (List N) := [[0, 5, 6, 10, 17]]
def Grp22_20R2 : List Nat := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 4, 11, 11, 4, 4, 4, 4, 4, 11, 4, 11, 4, 4, 4, 4, 4, 11, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 4, 11, 4, 4, 4, 4, 4, 11, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 11, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 4, 11, 4]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem Grp22_20P2 : Block ids22 ts22 (Grp22_20L2.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_20R2 := by decide +kernel
def Grp22_20L3 : List (List N) := [[0, 5, 6, 17, 18]]
def Grp22_20R3 : List Nat := [10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 10, 11, 11, 11, 11, 10, 10, 11, 10, 10, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 11, 11, 10, 10, 10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 10, 11, 11, 11, 11, 10, 10, 11, 10, 10, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 11, 11, 10, 10, 10, 10, 11, 11, 11, 10, 11, 11, 11, 11, 10, 10, 11, 10, 10, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 11, 11, 10, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 11, 11, 10, 11, 11, 11, 11, 11, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 10, 11, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10, 11, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 11, 11, 10, 10, 10, 10, 11, 11, 11, 11, 10, 10, 10, 10, 10, 11, 11, 10, 10, 10, 11, 10, 10, 10, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem Grp22_20P3 : Block ids22 ts22 (Grp22_20L3.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_20R3 := by decide +kernel
def Grp22_20R : List Nat := Grp22_20R0 ++ (Grp22_20R1 ++ (Grp22_20R2 ++ Grp22_20R3))
theorem Grp22_20 : Block ids22 ts22 (SetD22A5.flatMap fun l => SetD22B0.map (l ++ ·)) Grp22_20R := by
  have h : SetD22A5 = Grp22_20L0 ++ (Grp22_20L1 ++ (Grp22_20L2 ++ Grp22_20L3)) := by decide +kernel
  simp only [h,List.flatMap_append,Grp22_20R]
  exact combine Grp22_20P0 (combine Grp22_20P1 (combine Grp22_20P2 Grp22_20P3))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def refs22 := Grp22_0R ++ Grp22_4R ++ Grp22_8R ++ Grp22_12R ++ Grp22_16R ++ Grp22_20R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work22 : certified 22 3 ids22 ts22 refs22 := by
  have e : options 22 3 5 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids22 ts22 (extra 22 3) refs22
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD22A,SetD22B,List.flatMap_append,refs22,List.append_assoc]
  exact (combine Grp22_0 (combine Grp22_4 (combine Grp22_8 (combine Grp22_12 (combine Grp22_16 Grp22_20)))))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def ids8201 : List Nat := [5046, 6838, 21174, 70326, 529078, 2101942, 4199094, 33559222, 67113654, 268440246, 2147488438, 529206, 23094, 72246, 530998, 2103862, 4201014, 33561142, 67115574, 268442166, 2147490358, 545334, 594486, 2626102, 4723254, 34083382, 67637814, 268964406, 2148012598, 72358, 86694, 594598, 2167462, 4264614, 33624742, 67179174, 268505766, 2147553958, 610854, 2691622, 4788774, 269029926, 2148078118, 7090, 529330, 72370, 594610, 596530, 7092, 529332, 72372, 594612, 596532, 536871862, 536887990, 536937142, 538968758, 541065910, 570426038, 603980470, 805307062, 537396022, 536889910, 536939062, 538970678, 541067830, 805308982, 537412150, 537461302, 539492918, 541590070, 570950198, 604504630, 805831222, 2684879414, 537477670, 539558438, 541655590, 805896742, 536873906, 537396146, 537461426, 537463346, 536873908, 537396148, 537461428, 537463348, 37302, 53430, 102582, 2134198, 4231350, 33591478, 67145910, 268472502, 39222, 561462, 55350, 104502, 563254, 2136118, 4233270, 33593398, 67147830, 268474422, 2147522614, 577590, 626742, 2658358, 4755510, 34115638, 67670070, 268996662, 2148044854, 55590, 104742, 2136358, 4233510, 33593638, 67148070, 268474662, 577830, 626982, 2658598, 4755750, 34115878, 67670310, 268996902, 2148045094, 643110, 2723878, 4821030, 34181158, 67735590, 269062182, 39346, 561586, 626866, 563506, 628786, 629026, 39348, 561588, 626868, 563508, 628788, 629028, 536875446, 536877238, 536891574, 536940726, 537399478, 538972342, 541069494, 570429622, 603984054, 805310646, 2684358838, 536877366, 537399606, 536893494, 536942646, 537401398, 538974262, 541071414, 570431542, 603985974, 805312566, 2684360758, 537415734, 537464886, 539496502, 541593654, 570953782, 604508214, 805834806, 2684882998, 536877478, 536891814, 536940966, 537399718, 538972582, 541069734, 570429862, 603984294, 805310886, 2684359078, 536942758, 536957094, 537464998, 539037862, 541135014, 570495142, 604049574, 805376166, 2684424358, 536893734, 536942886, 537401638, 538974502, 541071654, 570431782, 603986214, 805312806, 2684360998, 537415974, 537465126, 539496742, 541593894, 570954022, 604508454, 805835046, 2684883238, 536959014, 537466918, 539039782, 541136934, 570497062, 604051494, 805378086, 2684426278, 537481254, 539562022, 541659174, 571019302, 604573734, 805900326, 2684948518, 536877490, 537399730, 536942770, 537465010, 537401650, 537466930, 536943010, 537465250, 537467170, 536877492, 537399732, 536942772, 537465012, 537401652, 537466932, 536943012, 537465252, 537467172, 536908182, 536924310, 536973462, 539005078, 541102230, 570462358, 604016790, 805343382, 537432342, 536926230, 536975382, 539006998, 541104150, 805345302, 537448470, 537497622, 539529238, 541626390, 570986518, 604540950, 805867542, 2684915734, 537513990, 539594758, 541691910, 805933062, 536910226, 537432466, 537497746, 537499666, 536910228, 537432468, 537497748, 537499668]
def ts8201 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900663897394314649119918822676262572675626300905728, 1387233643014898192800282554312399730683396617917747235, 1387233454434401452273530312818429982565136180434212899]
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD8201A0 : List (List N) := [[5, 9, 12], [5, 9, 15], [5, 9, 29], [5, 12, 15], [5, 12, 29], [5, 15, 29], [9, 12, 15], [9, 12, 29], [9, 15, 29], [12, 15, 29]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD8201A : pool 8201 false 3 = SetD8201A0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD8201B0 : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD8201B : pool 8201 true 5 = SetD8201B0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X8201_0_0a : List (List N) := [[5,9,12]]
def X8201_0_0r : List Nat := [0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,0,0,0,1,0,1,1,1,1,0,0,0,1,0,1,1,1]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_0 : Block ids8201 ts8201 (X8201_0_0a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_0r := by decide +kernel
def X8201_0_1a : List (List N) := [[5,9,15]]
def X8201_0_1r : List Nat := [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2,2,2,3,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3,3,3,3,2,2,2,3,3,3,2,3,3,2,2,2,3,3,3,2,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_1 : Block ids8201 ts8201 (X8201_0_1a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_1r := by decide +kernel
def X8201_0_2a : List (List N) := [[5,9,29]]
def X8201_0_2r : List Nat := [0,2,2,0,2,2,2,2,2,0,2,1,1,3,0,3,0,0,3,3,0,3,0,0,0,0,0,0,0,0,3,2,1,2,2,2,1,1,1,2,3,2,2,2,2,2,2,2,2,3,1,3,3,3,3,3,1,3,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,2,2,3,3,1,3,3,0,2,2,1,3,3,2,3,3,0,2,2,1,3,3,2,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_2 : Block ids8201 ts8201 (X8201_0_2a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_2r := by decide +kernel
def X8201_0_3a : List (List N) := [[5,12,15]]
def X8201_0_3r : List Nat := [0,2,2,0,2,2,2,2,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,0,2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,0,2,2,0,0,2,2,2,2,0,2,2,0,0,2,2,2]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_3 : Block ids8201 ts8201 (X8201_0_3a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_3r := by decide +kernel
def X8201_0_4a : List (List N) := [[5,12,29]]
def X8201_0_4r : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_4 : Block ids8201 ts8201 (X8201_0_4a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_4r := by decide +kernel
def X8201_0_5a : List (List N) := [[5,15,29]]
def X8201_0_5r : List Nat := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_5 : Block ids8201 ts8201 (X8201_0_5a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_5r := by decide +kernel
def X8201_0_6a : List (List N) := [[9,12,15]]
def X8201_0_6r : List Nat := [1,3,3,1,3,3,3,3,3,1,3,1,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,1,3,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,1,3,3,1,3,3,1,3,3,1,3,3,1,3,3,1,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_6 : Block ids8201 ts8201 (X8201_0_6a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_6r := by decide +kernel
def X8201_0_7a : List (List N) := [[9,12,29]]
def X8201_0_7r : List Nat := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_7 : Block ids8201 ts8201 (X8201_0_7a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_7r := by decide +kernel
def X8201_0_8a : List (List N) := [[9,15,29]]
def X8201_0_8r : List Nat := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_8 : Block ids8201 ts8201 (X8201_0_8a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_8r := by decide +kernel
def X8201_0_9a : List (List N) := [[12,15,29]]
def X8201_0_9r : List Nat := [0,2,2,0,2,2,2,2,2,0,2,1,1,3,0,3,0,0,3,3,0,3,0,0,0,0,0,0,0,0,3,2,1,2,2,2,1,1,1,2,3,2,2,2,2,2,2,2,2,3,1,3,3,3,3,3,1,3,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,2,2,3,3,1,3,3,0,2,2,1,3,3,2,3,3,0,2,2,1,3,3,2,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X8201_0_9 : Block ids8201 ts8201 (X8201_0_9a.flatMap fun l => SetD8201B0.map (l ++ ·)) X8201_0_9r := by decide +kernel
def Grp8201_0R := (X8201_0_0r ++ (X8201_0_1r ++ (X8201_0_2r ++ (X8201_0_3r ++ (X8201_0_4r ++ (X8201_0_5r ++ (X8201_0_6r ++ (X8201_0_7r ++ (X8201_0_8r ++ X8201_0_9r)))))))))
theorem Grp8201_0 : Block ids8201 ts8201 (SetD8201A0.flatMap fun l => SetD8201B0.map (l ++ ·)) Grp8201_0R := by
  have h : SetD8201A0 = (X8201_0_0a ++ (X8201_0_1a ++ (X8201_0_2a ++ (X8201_0_3a ++ (X8201_0_4a ++ (X8201_0_5a ++ (X8201_0_6a ++ (X8201_0_7a ++ (X8201_0_8a ++ X8201_0_9a))))))))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp8201_0R]
  exact (combine X8201_0_0 (combine X8201_0_1 (combine X8201_0_2 (combine X8201_0_3 (combine X8201_0_4 (combine X8201_0_5 (combine X8201_0_6 (combine X8201_0_7 (combine X8201_0_8 X8201_0_9)))))))))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def refs8201 := Grp8201_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work8201 : certified 8201 3 ids8201 ts8201 refs8201 := by
  have e : options 8201 5 3 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids8201 ts8201 (extra 8201 3) refs8201
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD8201A,SetD8201B,List.flatMap_append,refs8201,List.append_assoc]
  exact Grp8201_0
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def ids268435465 : List Nat := [17830294, 17832086, 17838230, 51384470, 2165313686, 18354454, 17840150, 18356246, 19929110, 51386390, 2165315606, 17832338, 18354578, 537923990, 537925782, 537931926, 537940118, 571478166, 605032598, 2685407382, 537925910, 538448150, 537933846, 537942038, 538449942, 540022806, 542119958, 571480086, 605034518, 2685409302, 537926022, 537932166, 537940358, 537989510, 538448262, 540021126, 542118278, 571478406, 605032838, 2685407622, 537934086, 537942278, 537991430, 538450182, 540023046, 542120198, 571480326, 605034758, 2685409542, 538456326, 538464518, 540545286, 542642438, 572002566, 605556998, 2685931782, 537926034, 538448274, 538450194, 537991554, 538515714, 537926036, 538448276, 538450196, 537991556, 538515716, 1610617238, 1610619030, 1610625174, 1610682518, 1611141270, 1612714134, 1644171414, 3758100630, 1611141398, 1610627094, 1610684438, 1611143190, 1612716054, 1644173334, 3758102550, 1611149334, 1611206678, 1613238294, 1644695574, 3758624790, 1610684550, 1610690694, 1611206790, 1612779654, 1644236934, 3758166150, 1611214854, 1613303814, 3758690310, 1610619282, 1611141522, 1610684562, 1611206802, 1611208722]
def ts268435465 : List Nat := [1529451041471011278576686140956149044131415009773801504, 1530900852477891055175872160316646010690936063784440064, 1529451041470651589138000817434821166173696549439606816, 1530900852477531365737186836795318132733217603450245376, 1529450852890514538049933899462179296013154572290267168, 1529450852889975003891905914180187479076576881789018144, 1530900663897394314649119918822676262572675626300905728, 1529450475728981522838401431192247982840056006821863456, 1529450475729161367557744092952911921818915236988917792, 1530900663896854780491091933540684445636097935799656704, 1530900286736041144156930112313408888378436290999556352, 1530900286735861299437587450552744949399577060832502016]
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD268435465A0 : List (List N) := [[12, 20, 24], [12, 20, 29], [12, 20, 30], [12, 24, 29], [12, 24, 30], [12, 29, 30], [20, 24, 29], [20, 24, 30], [20, 29, 30], [24, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD268435465A : pool 268435465 false 3 = SetD268435465A0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD268435465B0 : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 13], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 13], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 31], [1, 2, 4, 13, 19], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 13], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 13, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 31], [1, 2, 8, 11, 13], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 31], [1, 2, 8, 13, 19], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 31], [1, 2, 11, 13, 16], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 31], [1, 2, 13, 16, 19], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD268435465B : pool 268435465 true 5 = SetD268435465B0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def X268435465_0_0a : List (List N) := [[12,20,24]]
def X268435465_0_0r : List Nat := [0,0,1,0,2,2,3,2,3,2,2,4,4,1,0,5,2,1,0,1,0,0,3,2,5,3,2,3,2,2,4,6,4,7,8,6,4,6,4,4,7,9,5,5,9,5,9,5,5,6,4,8,8,10,8,10,8,8,10,8,7,10,8,10,8,8,11,7,7,11,7,11,7,7,11,7,9,5,11,7,7,6,1,3,9,6,9,10,11,11,4,0,2,5,4,5,8,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_0 : Block ids268435465 ts268435465 (X268435465_0_0a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_0r := by decide +kernel
def X268435465_0_1a : List (List N) := [[12,20,29]]
def X268435465_0_1r : List Nat := [1,1,1,1,3,3,3,3,3,3,3,1,1,1,1,3,3,1,1,1,1,1,3,3,3,3,3,3,3,3,1,1,1,3,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,1,3,3,1,3,1,3,3,1,1,3,3,1,3,1,3,3]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_1 : Block ids268435465 ts268435465 (X268435465_0_1a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_1r := by decide +kernel
def X268435465_0_2a : List (List N) := [[12,20,30]]
def X268435465_0_2r : List Nat := [0,0,0,0,2,2,2,2,2,2,2,0,0,0,0,2,2,0,0,0,0,0,2,2,2,2,2,2,2,2,0,0,0,2,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,2,2,0,2,0,2,2,0,0,2,2,0,2,0,2,2]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_2 : Block ids268435465 ts268435465 (X268435465_0_2a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_2r := by decide +kernel
def X268435465_0_3a : List (List N) := [[12,24,29]]
def X268435465_0_3r : List Nat := [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,10,6,6,6,6,6,6,6,6,10,6,6,6,6,6,6,6,6,10,10,6,6,6,6,6,10,10,10,10,10,10,10,10,10,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6,6,6,10,6,10,10,10,10,6,6,6,10,6,10,10,10,10]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_3 : Block ids268435465 ts268435465 (X268435465_0_3a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_3r := by decide +kernel
def X268435465_0_4a : List (List N) := [[12,24,30]]
def X268435465_0_4r : List Nat := [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,8,8,4,4,4,4,4,8,8,8,8,8,8,8,8,8,4,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,4,4,8,4,8,8,8,8,4,4,4,8,4,8,8,8,8]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_4 : Block ids268435465 ts268435465 (X268435465_0_4a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_4r := by decide +kernel
def X268435465_0_5a : List (List N) := [[12,29,30]]
def X268435465_0_5r : List Nat := [0,0,1,0,0,0,1,0,1,0,0,4,4,1,0,0,0,1,0,1,0,0,1,0,0,1,0,1,0,0,4,6,4,4,4,6,4,6,4,4,4,1,0,0,1,0,1,0,0,6,4,4,4,6,4,6,4,4,6,4,4,6,4,6,4,4,6,4,4,6,4,6,4,4,6,4,1,0,6,4,4,6,1,1,1,6,1,6,6,6,4,0,0,0,4,0,4,4,4]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_5 : Block ids268435465 ts268435465 (X268435465_0_5a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_5r := by decide +kernel
def X268435465_0_6a : List (List N) := [[20,24,29]]
def X268435465_0_6r : List Nat := [9,9,9,9,9,9,9,9,9,9,9,11,11,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,11,11,11,11,11,11,11,11,11,11,9,9,9,9,9,9,9,9,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,9,9,11,11,11,11,9,9,9,11,9,11,11,11,11,9,9,9,11,9,11,11,11]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_6 : Block ids268435465 ts268435465 (X268435465_0_6a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_6r := by decide +kernel
def X268435465_0_7a : List (List N) := [[20,24,30]]
def X268435465_0_7r : List Nat := [5,5,5,5,5,5,5,5,5,5,5,7,7,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,7,7,7,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,5,5,7,7,7,7,5,5,5,7,5,7,7,7,7,5,5,5,7,5,7,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_7 : Block ids268435465 ts268435465 (X268435465_0_7a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_7r := by decide +kernel
def X268435465_0_8a : List (List N) := [[20,29,30]]
def X268435465_0_8r : List Nat := [2,2,3,2,2,2,3,2,3,2,2,2,2,3,2,5,2,3,2,3,2,2,3,2,5,3,2,3,2,2,2,3,2,5,5,3,2,3,2,2,5,9,5,5,9,5,9,5,5,3,2,5,5,9,5,9,5,5,9,5,5,9,5,9,5,5,9,5,5,9,5,9,5,5,9,5,9,5,9,5,5,3,3,3,9,3,9,9,9,9,2,2,2,5,2,5,5,5,5]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_8 : Block ids268435465 ts268435465 (X268435465_0_8a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_8r := by decide +kernel
def X268435465_0_9a : List (List N) := [[24,29,30]]
def X268435465_0_9r : List Nat := [8,8,10,8,7,7,11,7,11,7,7,8,8,10,8,7,7,10,8,10,8,8,11,7,7,11,7,11,7,7,8,10,8,7,8,10,8,10,8,8,7,11,7,7,11,7,11,7,7,10,8,8,8,10,8,10,8,8,10,8,7,10,8,10,8,8,11,7,7,11,7,11,7,7,11,7,11,7,11,7,7,10,10,11,11,10,11,10,11,11,8,8,7,7,8,7,8,7,7]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem X268435465_0_9 : Block ids268435465 ts268435465 (X268435465_0_9a.flatMap fun l => SetD268435465B0.map (l ++ ·)) X268435465_0_9r := by decide +kernel
def Grp268435465_0R := (X268435465_0_0r ++ (X268435465_0_1r ++ (X268435465_0_2r ++ (X268435465_0_3r ++ (X268435465_0_4r ++ (X268435465_0_5r ++ (X268435465_0_6r ++ (X268435465_0_7r ++ (X268435465_0_8r ++ X268435465_0_9r)))))))))
theorem Grp268435465_0 : Block ids268435465 ts268435465 (SetD268435465A0.flatMap fun l => SetD268435465B0.map (l ++ ·)) Grp268435465_0R := by
  have h : SetD268435465A0 = (X268435465_0_0a ++ (X268435465_0_1a ++ (X268435465_0_2a ++ (X268435465_0_3a ++ (X268435465_0_4a ++ (X268435465_0_5a ++ (X268435465_0_6a ++ (X268435465_0_7a ++ (X268435465_0_8a ++ X268435465_0_9a))))))))) := by decide +kernel
  simp only [h,List.flatMap_append,Grp268435465_0R]
  exact (combine X268435465_0_0 (combine X268435465_0_1 (combine X268435465_0_2 (combine X268435465_0_3 (combine X268435465_0_4 (combine X268435465_0_5 (combine X268435465_0_6 (combine X268435465_0_7 (combine X268435465_0_8 X268435465_0_9)))))))))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def refs268435465 := Grp268435465_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work268435465 : certified 268435465 3 ids268435465 ts268435465 refs268435465 := by
  have e : options 268435465 5 3 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids268435465 ts268435465 (extra 268435465 3) refs268435465
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD268435465A,SetD268435465B,List.flatMap_append,refs268435465,List.append_assoc]
  exact Grp268435465_0
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  Solo.ids22.map (fun h => (22,h)) ++ Solo.ids8201.map (fun h => (8201,h)) ++ Solo.ids268435465.map (fun h => (268435465,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(22,3049,28,0x44852aa322cc881a2542d5c8140e13d678b500709de10c464d52590281c259e1e7068c10a542954a4c49957874b3a3c60d52a5c42b2185f1e2cc4ab83069893204511214b06ac1c328d2b52ac57d70857c25df1f32f0e8e3d5f3c215f097644cd4ec0ec57b08583b0da726ccaf1a7f0aa13b09a1e39e1e7874c221449a1622d0ab42090614),(22,17385,21,0x448546a322c4ea4aa2ca0583859550070bd3a6dc1832b068b38c8d322cc89902542952553401c2dcb962752e53c93401c24dd1b3c5acf15a00e137c2188c9c542cd52a4aa680385b972c4ea2caa00e1a2e0cb7265dd1e2ce0e1a30411121432651a562f60f300e13c6191a44289342c4c6b438d08241852944a962de7842c61366191a2c32c34398318ae353ae8f1a6870c352ed0b241851899442893126c4811)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(22,66537,28,0x44a346152e194c1c2ecdb8306854a956b664b070bc3079d9b163991a4428919270a952996e742fa66e1d6b84dc25c7be3cf4e9f9d599971ee8f1b1aa85b1324d50e342a54ab59c291d85993375f6d615f0977c7de1d3c2c757d73857c25d913348851222d0b342a5214aa92a8f0c960e1766dc18333a7be3e7ad84f2f0c2faa5e1ced84bc25df1e3f6c279785e9f3a3eb5e767cbba3c6d899222cab226c8b1a254a95abdbac98385b973e6eae972a0e12af0e9e2c4e7db59e0e11ea859aa54aeda7861e1e3ac4c9662549cfb6b84fc23d50b344511214b06ac1c90a0c),(22,525289,28,0x44852aa322cc881a2542d52ab72a80384abc3a58f59e2d401c277843119354aaacaa00e12af0e967879c1a3042950a552eeeb626e5cfb13255e1d2ce8f183552edb0ac8617861e1e3ac4c966254811444852c1ab070ca34ad6d8429613d3b085c3b0eb8427613b842e1d875c213b09d1e3abeb842be12ef8fbc3af871e353b03b1610a4761c2144ec2e0c9a1e39e1e7874c221449a1622d0ab42090614),(22,4195305,13,0x44950a55e71a5e15e3c5921d4a9519976f4cd070b281a0e1653341c2ecd982e7edd681a0e17260dbd3e76d2e3d7971e5e7cd8f542c734386589168548134448542a332757c215cdc25df1f746de1d3cd0a9cc2138dc36f3c2b8709b5e2d79f1e3a760762b6bc5af3e3c73a3ce8d9822c89b2204a652a33e73e3c7e73c3c76dd9c2b84dc261e9d3f5c279b875ae13f09d7461997767cd8f62648936841a1538a872a168890a3452a54852991a2572e5cf200e17a7cf1da545c19357ae7900709ec93401c2e8d9a266111214c489520b072428b0e0c),(22,33555433,26,0x4289329342cd081c2942e717200e13dc2188e54a8b2a80386f373e5ca967479c1c3042a50a54aa312a4cb3a3c60e54a5c42b2185f1e2ce0c1c6255893204521418a85aa1c2a8d4b932bbe3fb6784384b8e3dc610a385a15393b03b1610b0761c2144ec2d0a9c1ee8d8e7478c24185191622c89b22088512),(22,67109865,19,0x42a1469342c54a44a972a2a9a00e16e5cb1d2b668f09a00e1ad92c80384b3c3cf4f9b2a778431195838e54a8aa680385b972c568aa9a00e1acf0f372c5cabc3ae0cac1c70c0c9946655baca668385d9b3e5ee2e3c3ebded5e5c1c278bbd3e746aa166472418d0e342cd0a94202a8d4994665cd95341c3b3c68385b9f2e79e9d1a6510a1c9063438519162ac8812a94ac5dd70858c274c34385abd8b333ed708708e7a35e1e3a730631610bec617879e1d3860fb336ccbb22c498994830a312ac4811),(22,2147484649,10,0x52a54ad5a8973c80386b40a070d97875d9916b069cb90c43d70e1878dc4a8aa680385b972ab26803868e8b200e12a6dc195839e1e3830c342859891264224ca4d0b342070a54a952e53b93401c24dd1b3d4564d007093746dc197478c312254b109f75b59f847ac1a7121418a85aa1c69112),(22,10985,10,0x52a54ad5a8962e790070bb3e66840a070ac10f8f9cb90c43d70e186cf44a8aa680385b972b42c80385e1e38a040c30d0a1662449909942840c070d6a16401c25aea100709e39442819869510ac8617c78b1c62558932241214ad42d8af546e54fd2a8dca937040e3a365cb2428e8f1818a842a1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(22,19177,26,0x4289329342cd081c2942a50aa00e1b1528590070d0ca00e1746de9f3c58c9d2b56855007095b68401c27560d39529510ac8617c78b1c62558932242b50b62a9528590070b1225485f7877ea311f385cb3a3ce8d98485062a102a8d4918550918444cc2a848c222dfd8428e16854fbc3ae04383271d1e746cc24185191622c89b22088512),(22,68329,10,0x44993262a1038694a9529d3a579d1e346db9f2eb2a98385b97274ac510b0b61b6dcf97746cc2a106989362648dea5bad8899f546a93726a8d175c787152c90a0c894a94c542150e344da166854a52ad3df1fbada0fc23cf1ab53df1fb683cac23cf4f58fc43e9fd442b6123be542d8499f9f47ea215b0916e55b933f6d0b1f847977c78d16ad42d8a7d07e21f568856470d10ac5617068cb72645b953e5cb3c3cf0e985835608485160e1871112),(22,527081,28,0x44a34a4610a44619d5427118476d8424613c6844ec0ec584291d8666109c6e11ae041a1e39e1e7874c221449a1622d0ab42052550a10281c35a859007096ba8401c278d54bb6d10a184eb132598952242b50b62a57aeb832dca9f21528595070dd6e7d8992255c10345cb3c3cf0e98444852c1cb06ac1090a0c),(22,2099945,10,0x52a54ad5a89631b9007099d2e401c272e4310f5c3861b3d128590070d08140e15c38f694200e138a040c30d0a1662449909942e5d4200e13d5a859007096ba8401c27960d394ac6944286138c4c96624c8904852b50b62bd528590070dce68856c27589922dc9903f4afbc3adcf937040e17746cb2428e8f1818a842a1c69112),(22,4197097,26,0x10a8c4a9296085838e0c91330aa12308ec21448c3c6109184ceb8424613ad0a9c113b03b14caa1388c223ec213b09c1e39d1e746cc2418508b226c88129942e5d4200e13d43880386da100709dba8401c27960d3952edb4428613ab06b13271895624c890a97ae54a3426803849b12255c193a7c850a5518952645c1038e8dba3c6121418a842a1c8890a),(22,33557225,18,0x4a956a25ab15da15644c8576855f1f386f6231176c58a1e89468e0c100e16870a93c21608c384271185e1e3845810286160c103a8d491736c212309ee30848c270424193b03b15eef084ec27f08513b0b42ae041c1e3920c746dd1e305191622c89b2206910a),(22,67111657,28,0x1128d2913b6c212309ec2a848c23844ec0ec584291d86ee109c6e11ac4cb32e4c78e7879e1d308851222d0b342ad08149542840a070d10a05612242b50b629f41f887fd42c5613e5cb3c3cf0e98444852c1ab042c1c90a0c),(22,268438249,26,0x4299428d2d28401c258ad4ca8401c25954d0070d6ba8401c278be54200e12c549d2a21590c3442ba1861696430be3c7f3a214309b2ec4c9662558932242b50b62bf750b1f847d3fa8856c245b933ee8d972ce8f18485062a10a870aa35244edb0848c27b0aa12308e113b03b157c215cec25fec213b09f1e39d1e746cc24185191622c89b22088512),(22,2147486441,26,0x10a650b975080384f56a16401c25aea100709e40fc43d60d39529510ac8617c78b1c62558932242b50b62a9528590070b12254850fa8856c245c1038e8d972ce8f18485062a10a870aa35245cdb0848c27abae4622ed0a9c113b03b14caa1388c223ec213b09c1ee8d8e7478c24185191622c89b22088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(22,82665,26,0x42a346254e19541c2f4eac10e0c1c1932e71b100e13ce0c08687120c2864ad48952559b6f4fdb09e5e17a7c79dace8f5d767da9d2e6e88552f0e74425e12ee8f3c3ae8d98626560d16b041c185644cafae70af84bb42ae8f1c31736854230dc6a74aec4622e7abe70ae4612ed0a9cb7542591845ba36e0cba3ce0e18109061422c8b32264a24c994a8f0ca60e1766dc183366dbd3e76b3a3cccb9ba214cdc3ad109b84bba3cf0eba366189922d0a931ad0b1c2952e58b96e8653070b1224df1f3a65d1b3c5a7d6f96c547ea215b0916e55b932e59f1e3f6d741f847ac1a71214ad42d8aa5b6e7db932b6dc19fa8c47ce172ce8f3a3690a1818a85aa108890a),(22,541417,28,0x11214aa8c8b322068950a542c80386ad0aa00e12af0e9e2d56855007095b68401c27550b3552edb4428613ac4c966254890ad42d8a95dbadca9f706485d7067ea311f345cb3c3cf0e98444852c1ab040ca34a4610a4461c21708c3ae109184eed8424613c6844ac21488c222efd8428e13ee04383269e1e7874c221449a1622d0ab42090614),(22,4211433,26,0x42a352254b1f6144385d1e30b041c6264615915fec21230e10a84617c70f1fc215c8c25ec3132d0e15112a67d8425e1382edd509646116e0c88746dd1e309061422c89b2204a644994a8d8c2884dc2f0eba366189922d0a936840e141b428d1a19401c35d080384d992b950803849d4b75d10a184db132b069c62558932242a52a151895224ce5ba13401c2c48937065c1c20e8dba3c6121418a85aa108890a),(22,33571561,10,0x14a952b56a258a8aa680385b972a22ad0aa00e12af0ebe3eb041c1878dc4a18401c342c80385e1e38a040c30d0a16624499089329342cd081c2942a54a16401c34e84d007093746cf162bc5080384e54e28850c271895624c8904852b50b62a952db726dcf95217de1dfa8c47ce172ce8f2428e8d9818a85aa1069112),(22,67125993,16,0x112154b952e58a2aa680385b972622d790070bd1af4f993c58e95ab42a80384adb4200e13ab06ac1072a54a15401c343080386840c070bd1a64e962b468550070957875c1938a04181546a51655401c2f4eb8306560838c8b15644d10a24328c299478408070b830644342c2991226d0ab438906148952a42bb6d10a184eac1b7560d7874c2c10299122c70652685981228c4cb12ac4991),(22,2147500777,26,0x42a352457b0c4cb43857085723097112a67d8425e1382edd509646116e0c88746dd1e309061464588b226c881299126526859a1038506d0a75d080384dd09a00e1ae8401c26c9d2a9442b2185f1e38c4a96624c8904852b54a16c5528590070b122dc9952e43ea311c2c90a3a3ce8d9818a85aa108890a),(22,590569,18,0x12a54ab56a258d9e488c2ecf99aed0abe3e736231176c58a1e371261c6964615e3c6a4716461bcbcf8f6859e1e3850c2c1838588a912a4a58396083830aca913251c5e2746e62f1a3c5ba3c70c0eb93265caf65d1b7a65a912bb1188bbe3e7468e3d47885123091e08c465a15393261c6e2bd79c69184f9dbcbcf8f1a39d1e7070c084830a322c6910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(22,4260585,13,0x449932e5c8562d3ca100e17a55c917a7cd99b75d7231177a54cb226e8dbe3e6891e3b0a51c6964615e3c5dc96717885ba36e0cdb5e2dc19746d79f1e75d1e3448c2a142075fbf7d737151657341c2f0c3b3465991266cb9e9d3a65aa559a40386b84d23091766499b444950b10f0c3e3428f7d79c6e17c7871fbb568b2b9a0e1ad7341c2ec59b265ebeb0ae6e12ec4991333255bad9348c2e0c19546ab70d230d1e6b84dc245c19308892a34fcf1b14bc5885e38f8fa37ebf3ac26e1b5ceb94384d33243c99bd57c56b285a5f0b2246999b265c8bd32f0c3c3cf4f9d6854e14a92ae587a64edeba8798c27ae5e7a7ceba3c6911230296082ab072428b0e0c),(22,33620713,24,0x42952a24a9871a5918578f1b7af38b2309fbcbcf8f6859e1e382ca2c18384548929608583861c9d2ce2f10bbd3178d3f2a62f1a2dc08383c7241851d1b644d9167478d12a54a250c62a16c579b9f2eb073c3c71408193262a1c21a1c4830a16273150ead42d8af546e54fdfa7f510ad848b7267de1d38a85ba365cb3a3ca87242831508348890a),(22,67175145,12,0x152a42b972c5b4180e17a35891327570e3d4318a8615070db4300e17a34eb12264c5cb93d50bbadc43d60d3a7950e506040aa3729dcbb430a83856081b29d8b7c38f9e36629dab2a0e1b5e541c32ad54b0708b582077f6aa0e11e79c987a7cdbd1a76e5eb92a860b0708b726cc2c1039b9f3ad8f17337652c1cb040db1cd10b184c4eb6179dc32b7b612f08b7e6cf9e956c2b1186eb612309ee6d858c26058f583960d1076e363cd4e9762648b226885122c5654f9f5a87dc5b0fd6d0b613b47ea215b0916e55b932e5aa56a4dc9972af0ebe2c78f8bad75b42d84b54bada15c36d0f1f85f9f2e56eb683f0be3e59e1d3c3d112ad42d8aed5fa8856c244fcfb6858fc23db9f2a5cb2224f0ebc3c6052c1cb06ac1071214),(22,2147549929,11,0x42991264c38d2c8c2bc78d1050754a92a52c103991a644cb154850644952a771b16461746cf1a94e0d1811468ca64b201c2ecdb8302191a2666beb9c2be12f2a138b230da84e2c8c2f0f181e2191a666c9911cd0ab42c5252c10b072c1a90a0c384a9529962d587664d9ca955e1d38b2a98385b972b4318a88585b0bc3c71899226121418a841626a872224a8d0a),(22,2622185,8,0x10a24e388c56ae51e0e201c26591038c8b1a1e3a76c7100e11d67664807099952a66c9100e16841e1d38bc68e16e8d3f3e6c7ec4622ed8b1e9d8427118476d8424616c58f3020468ca9530d2c8070af1e35c1c1c2dc1a333b084e2308edb0848c2d8b1e22c0818292aa32206960e583561c4850612a54a24fbadacfc23d60d542d61c18d0a1620a8d2a1c8890a),(22,4719337,28,0x44a30a94c542150e342a4610a4461c21448c3c6109184ceb8424613a6844ec0ec584291d87ec213b09a1e39e1e7874c2214488b42ad08149542d5d4200e13d95080384d2c1b632a214309a62658952241112a57ad5da15401c2c489536e0c9f2142a5d9f5d109f847aa16e8d9f6264a917040d2c1af0ebc3c8891814b042c1c90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(22,34079465,28,0x112951918428918444ec2144ec239e1d7878c1144289342cd0ab420525509f3e950b200e17c78b2a342cfdb4200e11f527cfa21590c2f8f2a342cfdb4428611e598952242b50b629f4ad4fa16401c3808b72a7cd9054685dd6d0b611e5cb3c3af0f18583511214b042c1c90a0c),(22,67633897,28,0x1128d2918429118444ec2148ec239e1e7874c221449a1622d0ab42052550ab42a80384adb4200e13ab06d4ca8850c2598952242b50b629f6d0b1f847d5fa8856c245b953e5d60d7874b3c3c6111214b042c1c90a0c),(22,268960489,26,0x10aa51a322771b100e13dc1c403878d880709e1c2254ac0e2c1c22dd1b74787381060c95913b6c212309ec21388c3b6109184f0e113b03b15fc215cec25fec213b09f746c78e7478c114830a322cc88129942840c070cfb343280384cd74200e1367c6d74200e11ea85d4ca8850c2598952242b50b629f5d0b1f847d4fb2a16c241b953e5d50b746cb3a3c6121418a842a1c8890a),(22,2148008681,28,0x1128d2918429118676109c4611db6109184f1a5c8c45c44ec0ec584291d87ec213b09a1f82f88b8e7879e1d308851268588b42ad08149542d5d4200e13d3d03f10f542cd2c1b52c6544286134c4c966254890ad42d8a95d595401c2c48957064850fa8856c245c10345d60d7874b3c3c6111214b042c1c90a0c),(22,37749481,28,0x1125509f6aea100709e54685db4200e11f4b8a214309a624c890444a950a9498932a44d5eb54a7d74621eec593367dc1a208893c3cf0e9814b072c1ab040ca34a15298a872a1068513912b8c212309ac21448c36999b646898e108854ec0ec533084e3708dc21388c22078e4429e1e7874c1222d0ab42090614),(22,71303913,28,0x112550a10281c33fea100709f176d0803847dd4200e13d76da214309d6265895624c890a15293126548dda15401c2c4895706483c3af0f18444852c1cb06ac10328d28562659ae1348c26eb84d2308f9dad7091847bc3dac2b9185e9f666cb9d1aa85aa1c22eddfb084dc27de1e1af0e986264513913a66109a4611af0e9ec21388c3778c21230997c7de1d3c38422153bec213b08e7879e1d4428c1222d0ab42090614),(22,2151678697,26,0x10a650b943c80384f4f40fc43d60d39529d744286137442ba184b9c62558932242a5ba13401c2c48937064850a5518952645c1038e8dba3c6121418a872a16a840aa35225494b072c10706159172658c21508c2c4aba366471efb0848c32b084b2308b746df0e3cb9188bb42a70424193bec213b08e747920c746cc1422c89b22088512),(22,100664041,28,0x1128d291c610918444ec0ec55f08573b097fb084ec27c78e7879e1d308851268588b42ad081495438a10070f14428612242b50b629f6d0b1f847d5fa8856c245b953eb06bc3a5cb3c3c6111214b042c1c90a0c),(22,2181038825,12,0x54a952e5c8573c80386ea10070aa106ae4310f5c3851e3b0a8610070d0b200e17478d281028c3224598912a42550b575080384f714200e1354b8a214309a624c890444ab50b62a54a8590070b1224c854fbda16c255c10345cb2224f0f3c3a6052c1cb06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(22,335545065,22,0x10a250a16401c375080384f50b200e15c787510ac861a21590c37510a184f510ac8615c787176265895624c890a14aa312a4c8d0b200e1ba8401c27a8590070ae3c3a88585b0d10b0b61ba8858c27a88585b0ae3c38bb132c4ab126448189f75b59f847ac1aa85aa1c20652a3630a2163098990a669186b84d2309bd61348c276b853230d709a461d6b848c274d8fc2160dc38570b1847981aa85aa1c22eb73f6e62a1ca840b6e7ceb3365d89922d0a934831a10282a8d489630a2163098950aa59186d84b2309dce12c8c26ed855230db096461ced848c26ce8fc2160bc385b0b18479858345ac1c22db73f9b78aeca58396081a2db9f6a74d976264615913b084e2308e6c7844efb084ec239b1e30906362ed0a9422c89b22088512),(22,2214593257,30,0x11264c8572658d9e508c2f4a99d9e201c2c0890d88c45c69ddb0788c2c08186c5892a142075291476c2123091685443c30885126841a163852a548552e790070b1225570e14c89102d2a85d4200e1ba8850c2448222429608786160e3890a0c),(22,11113,26,0x10a8d4b9336c2a8708e3d5f5cf0870976854e4ec2a84ec239d1e746cc24185191622c89b2204a24ca4d0b342070a50a5518952646e5c8180e13d4784d0070d6c96401c259d1e364f8431193951640c070967479c1c314aa710ac8617061f1e3859895624c890485062a1c8890a),(22,19305,21,0x44a146a322c4c942a549340a070b72e589d4b972cf0ca00e132e8dbe3e74f16e15401c3c5a8038560d3bc2188c9c354a9268140e16e5cb13a8b2a803868e4b200e12675c197478b383868c0aa9459550070bd3ae0c19583591a4428e322cc89922032651a562f60f300e13c6191a44289342c4c6b438906342052954b16f085b6309b30c8d16b0d0e60c62c2a858c269a1c30d4bb42c51899442893126c4811),(22,68457,28,0x1128d1854b8653070bb36e0c1a152ad5aaaf0eb32e78ddabcecf9b7878c0e646910a24649c2a54a659e3585ac2f0f1dacccbba3c6eb5def584dc27cbba3cf0eba36606aa1c69899262a74aafb6b9c384bb226e8c1a3d5f6d7387097ae70f8b684e1f09eaebcf8f0eccb931c8851222d0b342a5214aa9478655070bd3ae0c19b36de9f3b5b8ce1730b53a5dd1e373ab5b3c27e1ced84fc2dcf872e3dd1e7875d1b30c4c912ac89b22c6894f9f5961f13e3c58fcfa4dc9b72c7cb87ad56eb5657095b6758fc375ab1f85b9f6e543972d4aa59746f8bb1192a6aeb4f2b0be3ef8d167860f56bad58ac3c5d6ad84d167879e183a3d11214b072c1a90a0c),(22,527209,28,0x11214aa8c8b322068950b572050384f59e2d401c2778431193549640a070967879c1a3042950a552eef0acae16e5cfb13255e1d2ce8f183552edb0ac8617861e1e3ac4c966254811444852c1ab070ca34ad6d8429613d3b0aa13b08eafae10af84bbe3ef0ebe1c78d4ec0ec584291d870aa13b09a1e39e1e7874c221449a1622d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(22,2100073,24,0x10a952a511640a070ac9a00e1bcdcf971d7205038570e3da2c80385e1e3831a142cc489321322526859a102872b5fa7deeb278499fbd529dce67856c2dc3bf1e7589922dc9903f4295f7875b9f2645c10385cb242831d1b5439d1e342a544a3470614070dabcecf9b7878e1964589e0c62c2160ec30b0a2585b163ce4db12666f60762b584291d85993363cfb42cf0f1c22c0814a95191620b0e242830754a2c89cec2a84ec23920c225191674799103488512),(22,4197225,16,0x4289468d2a771d1ee10c470d9a32568d4e10281c3c2188d1c32aa6803867b73f3a1887b70e5ca93a34a8b83268ad4a2e0c9c553401c33db9fba7401c23db872e54998a552ef16c28613ab06b83070d3132c4ab12646d5cbd52d610070b122f4c953e74c2c38b8f2a34b87ac1a3864c994a8b29a00e1650341c369e40d070bb3eb879e3a6ed3299a0e1f13341c27570f3d75d9f7274d9832c4893546870d6871a154830a0a95128b42ac0894a946d32aa00e1b4f3680385e9f5c3cf1d376adbecaa0e19d9541c2dc3977a74fae1e7ae3cdaa0e1c0a8f883ae1efcb9f3ce4e9b30658912ab0e2c1a90a0c1cc8d322688512),(22,33557353,26,0x10a24ca4d0b342070a50b9c5c80384f708623952a2caa00e1bcdcf972a59d1e7070c10a942952a8c4a932ce8f1839529710ac8617c78b383071895624c811485062a1c2a8d4b9336c2a8708e3dc610a385a15393b0aa13b08e7478c24185191622c89b22088512),(22,67111785,28,0x448546a322c4e8d1655401c2f4eb830659162ac8990a952efd0acae17c79b973f3ad8563f0bd3e3de1e6a5ceb132598932b5191662558932044950e10281c355540a070957874c10a551895274aedb0ac5617878eb13259895624c811444852c1ab070ca34abd9afdeb84384f9d666d89927b6b84384bcec2a84ec239e1e7874c221449a1622d0ab42090614),(22,268438377,22,0x10a250a56ad5c8140e15c38f1b27478c9007093e10c46550e354964d0070d1aab2680385340a070ae1c79b9f726ce996e54b93a392c803849b832e8f2a1c68c10a54aa312a4d50e354a9d7abf730ad84e9f7478ddbfa7856c2dc3be3c7f3856430ba30e8f1b2ec4cb12aa871a624c811194a9519977b8533709fd61753c3deb0a784f9dbbac2ead84ebb3ee8f1bbadcfce9e174fc2dc38f6c79b9f3accd971ac4c9168549aa1c69a104830a0a9546254b16f085b6309b30c4c95196b08583b0986c7920c284591364407323488512),(22,2147486569,28,0x44852aa322cc881a2542d5c8140e13d678b500709de10c464d52590281c259e1e7068c10a542952a8c4a932ce8f18354a9710ac8617c78b312ae0c1a624c811444852c1ab070ca34ad4adb0852c36189927b6b84384b8e3d5f3c215f097644cd4ec0ec56a16d83b0b9326f0aa13b09a1e39e1e7874c221449a1622d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(22,82793,18,0x1128cca372e3091a0e17468f187a74c8d6870acab5b2658386d3cc160e17870c173d46c5ed9e601c278c3438ccb957664d8b64689d7db5ce1c25e65c85848dc371d1e34618991ad4eb438d4b95956a16142f0da7878e1862645b336c8d332ec4a93236a55aa3ce70b1848dc7274cb2266c5986871b1e6468b14a952b59e19541c265e183d478655070b2aa40e1cd5481c26de1e7068c19b38b2a8384cb336c8d132f46d3c3cc8d137861e993b76b5bce1552c26df1a3d6f385c6b0dbcea84bc22cc3e3c6a7e73c25e116dc3bf1efcf1b2e7eb3c3cd4b9d6265893225560d392a8d1a769b1e2f7efd7b551c1c2bc6871e7af3ca980e17a35c983cf4e1dbda66a8385e9d38d8f17767cd992b6ed54b4f0f1c6254c19a9579ce1470b93274e58d33856c3a670ab85e1d3c739ce1630986264adae73858c2e4c986c78b9b22c898b6468b24283110a),(22,541545,28,0x1128d2b5b610a584f57aff6108f8439fdb5c21c25ebbe3fb6b84384b9e357ad42c248e17264d9fbb64289b846b83269e1d7878c221449a1622d0ab4205215495528516552c1c37ed595070cea9e0e16e1cb8f767cd997875e1e316308582f0f3842c6136f0f3c3a6189922545b2345a554b5659550070997874f59bb5a754b070aa58e0e10efc7973e6dc197875e1e30c489516c8d322c40950a94a852bbbc2b2b85b973ec4cbc3ae8f1a3058a91a56aae8aa00e12af0e9e2d678b500709de10c464d52a2b2a80384abc3ae0cbc3c59c1a3152edb0ac8617879e183ac4c966254890444852c1a90a0c),(22,4211561,26,0x42a312a54b3f670b985d1e377edf39db0e1363de9f6a5de1e3b6f0aa12f08b746de1d30c4cac1a70a8cb9630859530eb842a613ac4aba3664f57cf0857c25ebfd8423e10fae784384b9fb3c610b384cbc3ae8d9e6854e4cb9ce10b185c993a36dfd8623ee0c9c7479d1b309061422c89b2204a252a3428dc98f469d7479a1c32e8d982b6ec7d0b49e17c78e7d8429e17478c59c21614c3f6b84385d1e3863ed61530fdae238fcf1d2e7ec5fbbceb5c384e8f767d9977478e3a306d899625489399468f19200e17060c93b972db126e8d9e6264eb03045a151ad0e1029429546254991b9529e49a00e126e8d953d678ad00709be10c464e54a3926803849ba36e0c957479c1c3152df15c286136c4cb83071895624c890485062a168890a),(22,33571689,17,0x10aa549512a5ab59c2dab85f1f6c5de1d3c6f08582f0e7842c6136f0f3c3a6160d38305b23458ad8c21491c2d0b342a72e610a88e1b8d4e95db3c21c25dd1b3dc610a385a1538c8b1ac18c5842c2385a15397ae42c288e16a54e9faf9e10a384bb42a71d1e746d916346120c292ad610b05e1302d99b64689d464598956051893204a952a94a65cb9ac2ea785f1f6c5dd1b3c770858370eb842c613ae8f3a36606b4389061628c4aaa16689d2a512a710ac8617c79c183831a142cc4aaa1669893208890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(22,67126121,28,0x112842b3c5a80384ef086233568aa9a00e1badcf9726e0c957874c0a2146a322c4e8d1655401c2f4eb830659162ac89904428942a551895274aef16c28617860eb13259895624c80aa952efd0acae16e5df1e3f6f3b616f09b7a7de186a5ceb132598932b519166255893208851222b068ca34abd9aff6b84385e1e3e7599b62649edae10e12f77ec216309faf9e10a584bb12665e1e7874c221449a1622d0ab42090614),(22,2147500905,21,0x112842a54954d0070b72e589d4b94f24d007093746cf16b3c5680384df0862327150b354a92a9a00e16e5cb13a9f2c80385d1e2ce0e1a3028854a3519162672a51e19401c2caa80385e9d36e0c1938c8b3226c8d10442890ca34af58c1e601c26367b1173cc8d221449a1626d08343890614a512a54b16f085b6309b30c8d163832c60c62b8e8f353ae8d9a30d0e241851899442893126c4811),(22,590697,20,0x10a54a38bc56af307627664fde9a71b886bc3a7da163860dec91c5e16c58f4cbd75a157874f2f3ed0b1c5e3478b1d3261c6e2bd71850e370bd3261e953e76f2f3e3ee57b2e8dbd32d4895db55d4c2d4a977c7ceba307868e9d4783b138306669c6e21b5ce1f107d4ec45ce91a2e3270386beab9c0e12ef4f9d7060cd7d615cec25eef10b87617060caf1a7ebfdac27613fb6b09d84b9d223c7579d3256cb9a5e116e8d8d1e5df1f7875f0e3cd0a9c6458d12a53265cbd6ab58e370bf2e6d78f3e76ebe3f3edd6d9a3e1361db177c7ceae1e786aa16d0a8e6870b4c993af56ae75cdc2bc3977a74f8f9ef8fd7bab5cdc25df1f1ef0e9e1aa85b42ad0b1c5438d22242920c),(22,4260713,24,0x42952a24c60e34bc2bc78d98c1c6978578f1a64e2f14d38dc435e1d376aeb42abc6bc3abcf9b1ef0f1c2952eb05e2e6d60bc26ed6310f3ab06dc6152c1c2b879eb582c1c36b058385c9b1e7560d6244c95485161c182c751a34e25cbd7eddb5160e116b068f1cf4f9d1971a9d4830a172ae0e19b76e75509c5e11d3a160c2f0fd6c25e139cdb09784eaf1a90a0c5e3878b3f72e242831c9d7070c917479913746cd12a512651b732b60d0708dad8c43cdaa165665a613341c2b879ead8341c35b068385c9d1e6c6aa1664751ab6af5fbb656683846aa163c73b3e6de1e2e65e1d6854e14a8c2a98386db09e26e5cf9dbac2b89b973f7b97980709e6154c1c2dcb9f3a6f1613070e2c2a0e17274d992b6af51d18541c255e1d7664f9b787960e3890a0ca97758585309d4830a312b12eac1af0e8cb5779ae1630bb16ccb9f36f0f3c3a906146254e3132449cc893add9b7f655c3849917874fb8323ca1cbd72a5bc984c1c2c48937a64a9d3f66ddbbab06b12a4cf917875c193890a0c747950e542dd1b348890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(22,33620841,26,0x428952a4a9d5af713e25e1cf971fc178b8bad2f08f746cf2c1a2cad6bd3a554f7b9cbc2f0e955e1c58f746cf977478c2c1c706519932e5e7a7ced3746f8d8d070ba30d4e973c347343856bccb971d183cd4e8e6870aeb9c28e16a54b914830a322cc8992893294c9d5af713e25e1cf971fc1b8b8bab3708f7875d1b3c35a15273af56a533bae73708d7875a156e1c997746cf8f7478c342c70a4fa93ee547a54ebe3c7cb2c3836b5fa7756b278499fbab9d6c36db936e7c397ad6c57b8af13a3071f9f2e6cb54b7c65757849be3e5b8bb11c7461d1b3c3d21418a85aa1c8890a),(22,67175273,28,0x44af5ebce9868f89e9d1a28e1f156444853e3c3a62f1abc72f163c3933f468f0ce2e35641c27614fe2b341c2378af10f762c53324ecf9b2746f4e993bd9cd070af0e3c68a3f7feed90709fbb61c6838675cd070af0e3c6bb3e6c73c3c4de1d306696b9c29612576ec2d6784dc2dc38ad6784dc2bc38f1a7d899666d992277a63d1a7f8d61470c2b7f71ac384fb336a858a664898ee35c465e187878e912ed0b342a527cf9f56a55e2d847c2f0c3d3274b11547c50bea8f86942aa43e1247b48551f096626589322f4e95a8dcb372adc9970e2cfd5ab76a7d6cf0e16e1cb3f3c7cb91a34ed655070dacaa0e1957de1e767c59b3088512335aeb550709ed2d541c2589db3aa0e1bb6b2a8386f372cf0f1832dcf872f76b5d6c2ae13da5b0ab84b5b3c27e1a56cf0a58490b6e59f9e7e6db872e7d899624c895a37b8d2d070967a7cadea8f4a9fe2d856c36ed9f1370e4cbf3c5b0e137f716c384f9623c5b88cbc30f0f1d1eb06ac1c90a0c),(22,2147550057,12,0x54a90a92caa60e16e5c9d35954c1c24e9dc7460db7265e9e57260e126e8dd3bab4c1c24dd1b1e7950b5438d0a954655aa6d8bae1e7ae32a960e16152c1c26170f6c5cf5a7160e1b552c1c2d8b9e7262d3930b8f0f3a6d60d166472214c8d32264a942b75c2dad85d1e36a85aa1c28d58b79c2db184d98646893132c49912c56542a92a756b675cfc347db5507099ced84bc39db0b985d186264d910f45e996a44e971f6782f1197461e1de2eb4bc2e8c3c3a3dd1b3c2cab226c8b12354a95ab5577d16570957874c1bb556d3c307599136dca979f6acdd62548bb326de1816f0edab6b3cac2ac59b7861e1d1e789969f75b59f847aa166911214b06ac1c71214),(22,2622313,13,0x11214a947178ad6071a5e16040c1bd8e34bc2d8b1e5e3c58ea372632a1a0e1d99501c2e8dbd3e7471ee19341c2f4e9c998287038473a3ce0e1833736c215309e9d85909d8474edb084dc2f0ebe3e3df0e3c72760762c2150ec385909d84e2f3e3c73a3c608b22cc881a254a9342c426526859a1038a871a4448514a95215eb972f6f93eb619edc397542dd1b7064fad1e74c1ab18dc80384cdcf200e1b90341c3e5c80384e9f3162e858370f3742c613a618992395c803872ba1430917460d5cbb73c8038589133756c1587dbab2b0995e2df9b3ee8d185a7479e14c891620b072c3890a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(22,4719465,10,0x44994a6519d5c2d23878ae16b09985c44dc3ad70a384ed70b86e17274c9b1f3df1fbab84dc23de1d3d3b0ae1370bc3a3dd1e3045a151aa859a6840e529945940d070dab55a06838570f3c6cedcbb5595cd070b268e0e10efcd973eb879eb6f4fb93674c19b0c4cb03045a151aa85b4384151a1c52854a542a5d9f75b5c3847aa167dd1b5835e1d6265d1e3860d15236ad5cf200e1ad0281c373c80386cbc3aecc9f16b069cb90c43cd9eb995c80384f719200e138a859abd73c80384f51d15401c2f0e957065e1e39532550070deb50301c2f46aa167dd1b3ae0c957479c1c3462a5db595b0a184d3c3cf0c1d626560d38c4a91214ad5abd72dadb630b9327560d3eb879b542cc2c38b8f1054687242831112),(22,34079593,28,0x44852aa322cc881a253e9529f6ad4f587c41e7b70e5cdbc3a61f1e3e5882a342eb5fab75ab2b84a9fbad9d6c375b956e7c397b56c57adad63f0aa1669f9f2e74b50e2eb50c241e187874f0f444852c1ab070ca34b0852470f18428e1353b08513b08e7878c221449a1622d0ab42090614),(22,67634025,20,0x4c9972e5dbfb3cc1b84bb42cd0815a583091b84955a271a10387664d070bf36a858a325da15604581220f8b1f307af5fd4e341c3ac271b848976854b51aef2e68384bb42c42beb09a3e10f0bcb9b85b162e468bd32d08352254f51afac271b85f1e2d7c268f843eb09c6e17e78b917a65e953e76bd76858addb93bcb9b85a163c5759d7070eb3e222d4a9d2ebc3af16bcf8f1a3a8d2c21491c3c610a584ceb8429613a8854ec2148ec23910a7879e1d3049a1622d0ab4207120c),(22,268960617,22,0x428942a50a56f78585b09f746d50b9e1616c2dc3977478d313260a91a3c2c803878b900709ee10c468cacaa00e1d27401c2dc3972b568d5b573c80385f9f3ce4d9d7068c97595401c3a4e80385b872e54c5dab767cf0a06e19e160dc26151a177573c38578b1edc39f2e36d85d330cf9f6b98585b098ba158bc2fcd9ed6784bc2fcd973ea8d0b587c5742b0f84f6b0ba3e16e7cb875a3c69d6265895224295ab53e7ac3e20f3db872e7d70f5834daa166082a34b8f0e194694c9d7f5ae1370cf0ae7e1ae1751c3ad70b585c98321ce97fab9e1c2bc39fae144dc3ad70a384ef15c26e17274cba306c7dbe2164dc35f8d611f0873a65f1f746db177460f0d543950b3445a15684120c282a54a896b060e070e10b07612261b1e2952851b4c2a58385b175c3cf30b2a0e1e98541c279d9f54e2c1c36b0a83847b73ed8f177274d99316308582f0f3842c613661899225560d485060e16c8d322088512),(22,2148008809,28,0x112542a8c8b322048d52a56aeacaa00e16244ab832f0e98ab72a80384abc3b758997875895237218aeb61430911ef0c1e2c427dd6d67e11ea859a444852c1ab070ca34ad6d8429613d3bec213b08e99b6109b846bc3af871e348854ec0ec584291d87ec213b09a1e3910a7879e1d3049a1622d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(22,37749609,26,0x42a352254953a7be3e7b8b612f08f9dc676c3847ba3c6e7616c25e11ee8f3c3ae8d9858345ac1c706159972de15425e116f8fba36787718428e16854e24193b03b1610b0761fb084ec27078e747920c746cc1422c89b2204a24c994a8c2e346e19ef8f9ee2b84dc23f8d616b0bc3c767570b86e1e35ae1c275997767c7ba3c6e7615c26e11ee8f3c3ae8d9822d0a931ad081c2942854a55189526e8f1c3046e717200e13dc2188e54a78a6803849ba3655d1e7070c549f6d70a1847ac1ae0c1c6255893224121418a872a168890a),(22,71304041,16,0x448552e5cb9e401c2b871e3a56cd1e34401c254ef086232b071ca94d54d007093b8f2a8038570e3c5e8e4c200e1276a0603867aa1639e9fb50301c2b870f7a34c9d2b474550070957875c195838e1815468b2aa00e1a771e5715d583474a9ea8f883ac1ab878e762cf9e3771e54c070ca54d2c1c373ca838478b1b7560d1d2d954b0708b7e3df9b3e78b989f3eda8b0708b1cf4fdeb5ec47b8b50070d3b76d458384597726cc2e3c39e9f1ef469de34401c2e0c1c3255913442890c994615198ca068386eb299a0e1766cf98cab341c23e7e468e0e10f956983872ad0070b9306c7bd3e746aa1664532244c7342ad0e241852254bb3fee2d870bc3c7f8b61430cae2d85dc3f716c384f8b442893c3c3de183ab06ac1c7065d8532bd3b8fcf1b3f32e42f3abe17e7cf0d2e385303075a1c483181228c4cb12ac4991),(22,2151678825,26,0x10a8d4a912559b6168bc2f0f5b0b45e1787879d9df676c3847ba3c6e73a3d85b097847bc3ae8d9858345b132b070c385665cb1842ca9875c215309d6255d1b327874eb3c610b384cbc3ae8d9efb084ec2f8f0e6854e24193bec213b08e747920c746cc1422c89b2204a644a546659fb585ac2f0f1d9ce8f570b86e1e75ae1c275997747879b9ce8f615c26e11ef0eba36606b13245a1526d08143952a5cb9e401c27a8e49a00e126e8db832e8f186244a909f75b59f847ac1a7121418a85aa1c8890a),(22,100664169,28,0x449f3e7d5547c5ec2a8f84895a9f5ab0f84b3c3cf4a9da8dcb372a5c38b3f76fdebf6ced9f84db726dc3962f2a15d6aa0e1e2eb61c246d550070b12241e18242e87176220f0c222428f15ab52afd6cf0e122dc3962f5bdb5657096ad52d9d5070b122409372cdc3972b53dbad570957e5df163c7e854a9c5b0ad84b352ef4f9523c5b8883c30f0f1d1eb06ac1c328d2c21491c35fbe30870b3367c9edae10e12e8854ec2160ec23910a7879e1d3049a1622d0ab42090614),(22,2181038953,10,0x14a952b56a25cf200e1e2e401c272e4310f5c3861b3d12a62c200e12ab2680386abc3adca975839e1e3830c342859891264224ca4d0b342070a54a9538590070f17200e13cb2a803869ba36dc9977478c312254b109f75b59f847ac1a7121418a85aa1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(22,335545193,16,0x42895a95cf200e1624499ea3c64803849f086233456550070e93a00e16e1cb95593401c394e80385b872fa6480384a93314eac2eb6b61fb9856c2fcf1f3a6eddb9e130bc33c26978759e12f09d1b74f0ad85f9e1edc39f175c2d9586ee70b66e1ce158dc2fcf1f1bceb9c384eab1e2cd976265895624c8969f3eb2c3e26e5cb1f5c783ae1eb06aa1638652a3c268038594d0070f15a00e1762cd97af56bf698e0e10e74fd57274dcf9d3341c23674cb0708bae74c1c3dce9838458fbaca6683846de4ce1c1c3ad69838550b1e3b57930709e3adcf87bb59a50386cacd0708e9d7341c359a5038578e0e3c6b93aecfbb166cb9832d0ab1224da164830a0a89528f0aa00e1655401c3c5a80385e8d3a5ebd3afeaa3838439b3f4dc9b3b3e754b0708b9d5341c236d9d5070fb3aa0e11a3edb2a960e117795387070d6daa0e15e2c78ecde541c278db73e1edda6160e1b6a2c1c23a75cb070da6160e15e3838f16e4dbd3ef469d2e60cb12254651685581128c8b322688512),(22,2214593385,17,0x10aa548952559ce16d5c39c2e3785b1e2e6fec21630bc3c6277d6c2b616a5c7bc3cf0c1d626560d16b071c18598932b32e6d842f616c58f0e9df6109d8476d842961b2ccdbc3ac4c93db5c21c25cf342cd0a9c998318a6610b06e11ae4eb12ae4db1266474efb084ec239e1e6859a15386120c295191662558936050812a55294c99630858370e10bac613a618991aa858e687120c2c51895274a254bb6c2ea185e183ac4cac1ab071c18d0a166255893208890a),(22,27241,8,0x428962d51c2c848c245a153cd0b1ca3855091848b226c8b1aa2d0ab226c08b438c8d10a346f60f100e13cc8b34385591a270a891186d6784246136d8bb63c5b0852230b42c570854230b22cc4a93c2c848c2730aa12309a22c08182952a322c4161c4850612a54a944b55154d0070b72e54f2c38a0c0c6850b31224c82a348890a),(22,76393,28,0x1128d1854b8653070bb36e0c1a152a5716100e1706040e646910a24649c2a5315085438d0aaf2ad5a7860f33363991a27b6b9c3859932e8851222d0b342a5255aa56aea1b2b0dd436561ba8281c2c4899266df1f2c7ab53a164c1c24e885a5b0d7d28856c257ea215b09f379510ad84991a3a50b0384ae542c0e127442d2d873a215b09bfa8856c27f4a215b095ca8856c24c8972d5a954ba84c1c2c4895746c9be3e5df163c6ab50b62bd49b933f7ecfd442b61227dd1b7064d3c3a5cb3c3c6111214b042c1c90a0c),(22,535145,12,0x54a952e5c85631b9007099cae401c26ae4310f5c3851d3d0a8590070a06140e15c38f654200e134a040a30c89166244a909542840a070d6a16401c25aea100709e355288502b0e544286134c4c966254890444ab50b62bd49640a070d10ac56122dca903f52fba36dcf957040d3c3a5cb2224f0f1814b042c1c71214),(22,4205161,26,0x10a8c4a9296085838e0c91330aa12308e9d5f0857230977c7dd1b3d655091847342a7044ec0ec532a84e23088fb084ec27078e7479d1b309061422c89b2204a650a10301c3474a1007095ca8401c24eea100709e3944281986cd10b48617878ed10b8861e68850c275d1e36c4c9c62558932242a5eb952840c070b12254eb8327c850a5518952645c1038e8dba3c6121418a842a1c8890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(22,33565289,20,0x13265c8572c57644da1521b54e9185f1f34776231176c5891e85470608070b2344f0858230e15424613445810246150a103a8d2916b6c212309ee30848c268422153b03b15ef7084ec27f08513b0b226e041a1e3910a7875e1e3049a1622d0ab4207120c),(22,67119721,28,0x112550a10281c344281584890ad42d8afd0b1e5611ff50b1584fbc3a5cb3c3c6111214b042c1c328d29184291186ceb8424613accdb1324f5c2123097113b03b157d7084ec25fec213b09f1e39e1e7874c221449a1622d0ab42090614),(22,2147494505,26,0x429942840c070d6a16401c25aea100709e39442819869510ac8617c78b1c62558932242b50b62a951640c070b12254850fa8856c245c1038e8d972ce8f18485062a10a870aa35245cdb0848c27abe10ae4612ed0a9c113b03b14caa1388c223ec213b09c1ee8d8e7478c24185191622c89b22088512),(22,84585,22,0x10a252aab2a98384ad4ab69e187878e9c6e54b93b952e58a7432983849ba36f4f993a54f7d42c0e17c78e50b62a742c983849ba365dd1e30a841aa552c3133442b1585e1e30b041c62549dca9618992a7bea215b0be3c7285b154b8d4e95fa8856c271d1b2ee8f185420d11193294ca2c9a40386adc6c78b98bcca640387c79307098793201c2e4c1b6c5cf3d3e74cddb1ceb0b184c1d626488d68549aa3421a1c4830a0a9512d363d7ad5ca3ae7091848b42a74d9f6c78c3438d8b94a9459548070d3bb7302a3e20efc79e3e6ee363c5cc5bb5b201c2e4c1b7a7ce99bb639b61630983ac4c915834aac3890a0c10c89b23488512),(22,543337,28,0x44852aa322cc881a2542840a070d5a15401c256da100709d3552edb4428613ac4c966254890ad42d8a95dfa858ac27dc192175c19fa8c47cd172cf0f3c3a6111214b06ac10328d291842911870aa12309a108854ac21488c222efd8428e13ee04383269e1e4429e1d3049a1622d0ab42090614),(22,2116201,26,0x4299126526859a101a50e50a5468650070d0b200e17478d992d52b509a00e1746cf1cca8401c2589d2b1a510a184e3132598932242b50b62bf5287715f5a3c6b83241e1c3b4fea215b0916e4cf972ce8f3a366121418a840aa352461542461116ef383866bdf0be3e199f6108f84e2f1a3c3ed9e10e12e7dd1e746cc2418508b22cc89b22088512),(22,4213353,26,0x42a352254b1f6144385d1e746cc2c107189918564615424611132dfd8623ee0c9cc2a848c221d1e746cc2418508b226c88129912652a3630a21370bc3ae8d9862648b42a4da1038506d0a3468650070d0aa00e1b9a5080384e3a3cecf973664ae54200e12752edb4428613ac4cac1a71895624c890a94a85462548933972a51a13401c24d8912a75c19707083a36e8f18485062a108890a),(22,33573481,20,0x13265cb90ac57644da1521470aa123091644d91035b1188bb62c48f1d85470608070b2344f0858230e154246134458102462952685882a348890a1a228d2916b6c212309ec2a848c268422152af5a6d2448c2cc99b3e226610a26e1644c6b8106910a7879e1d3049a1622d0ab4207120c),(22,67127913,12,0x54a952e5c85420503868e56a00e127c5a80384cda8621eb06881474f42a10281c2a040a30c89166244a9085528d4b18510b184c3132548b2265aa51655401c2f4eb830658912ac89b22c40950a10281c344281584890444ab7d42c5612c8893c3cf0e9814b06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(22,268454505,18,0x12ad44b4f118abd876659102640f883bf1efcb9f36d8b143d128d1c18201c36b07880709ec15201c2e4eb32e6ccb22c549c2a24461b59e109184db63cd8b96c21488c2d0b15c21508c2c8b312a4c8b02050c54a352c5bc216d8c26cc3132548b2265aa51e10201c2e0c196244ab226c8b10485160d18228d491855091844241932dfd842c613f842a1b85c9d6254c8dc2a848c22120c746dd1e305191622c89b2206910a),(22,2147502697,20,0x4c9972e42788c5b54f1184d362c48f1d85468dec1e201c2799162ac8d13bd6b085b2309b644cb610bc4613d85509184d116040918a549a1620a8d222428688a34a45ac21788c27b0aa12309a108854abb642691846b8322267d8426e11ae0cb8106910a7875e1e3049a1622d0ab4207120c),(22,592489,10,0x528962d4f7c7eeb682b08f583560e3c72a50c62c68601c2c48992b7ad50b62a2758ac2dc3bf1e5cd9f787560d5839e1e3862d5c9f69f9b3e76e5d6e23a3d60d3cb0e2830a8708193262a1c21a1c4831a15285a65ca963bcaea3099746cb1ead3d61f107bada16c23e7fd950b613f75b42d847972d3df1fbada0fc2f8fbc3a3df163cb069c4852b50b62bdde542d84fdfef2a16c27de1d7064e172c90a3a36e8f1818a872a1069112),(22,2165353,12,0x152158b93ee58bf3e8647070dd4423e122dc9872ee8d993a35f1fb172874f330ad1a74cba36f8f8f5438f1aa54318b1a18070b122649d0b62bd4ee42c2c8e17264e91746db933e5d50e7478d18b572eb5e770da7e6cf9db975b88e8f5834f2a34a0c2a1c2054a94b0708646910a245a55aa5a5d41584b1ead3d61f107bada16c23e7fda50b613f75b42d847972d3df1fbada0fc2f8fbc3a3df163c69112ad42d8b4a162b0ddfb4a16c27dc19345cb2224f0f3c3a6052c1cb06ac1071214),(22,4262505,8,0x11214ab56ac5c98f2840385e951afcfb92274cddbbc58691846996855e1d7c7ce1b3c3a8dca331e8d3275a1c2b32a84e230dbe2a848c265f1f746cf0ee21448c3c1188cb42a708b2266a54cb97af38d230af1e7ce9c6900e178d201c2bcf8ff14201c3e3040385e992a76138d230c2f1a4615e7c7eb0a84616a54e913c368ddfa1388c27c8b832d0abc3af0f1c1d32e547100e1aa1388c245913746dc193ae8f0e7070d18253294ca2c9a40385c187a74cce85e348c36701a3e20eccb9b3ef0c1ebb3c26918617d3370f33c26e136f0f18d6784dc25d7873e3ed3c3cf0c1d626488d68549aa348891c5438514a90a551655201c3c5a40384eb83066ece85e748c33ed8481f0876a5dd1b3ee8c1eb975b09184f5b0ba7e1b6784fc3bdb08f843ba3c7dd1b30d4b8f3ac4c91644cd12b96a7daf621f61e993e78ea830a8d22242960d2ab072c3890a0c),(22,33622633,28,0x44854a62a10a871a154654ae0e201c3c6c40384f55d8e201c25de1d7878c081cc8d13af2a55a666ed3336f0f18103991a27ae70a3859932e4510a24d0b342a5255aa53df1fbada0ac23cb1ead3eda163f08ffb8a16c27e7db42c7e11ff7142d84f972d3df1fe2eb68c23df163c6960dad42d8a86162b0dffbba16c27dd1b34b06bc3a5cb3c3c6111214b042c1c90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(22,67177065,20,0x4c9932e5c85b54a11876a9e230bd3e576231176c5891d3d0aa38d230d7aec89965e7f6aa7230b62c5d7871e48c2a1438688854a8d5acf0f1d9933864d070d071a0e17878c4eb9a0e15e7d71e5e1c78e1bc3240385c18113262a1c21e8d3a5ccd6af338853230cce21348c234dbc3021f0e3ef0e9ebb77bd613709f666c6de99ac271b8759f12f0e3c6aa103a671ac246110f469f787999b7860e976264893152254c38dc55e75ce370af0e5d79f1e35e1d7878718a377884d2308de35848c2748f0462333aa388070d509c46122e0cbc3a39e1e302110a24d0b342a7120c),(22,268503657,26,0x42a346253ace8f1bbfb32a8384f4fbfb5ac8385d185820f0e9d73c1c37ad78f0709eb5a641c380c2c10b8f0e0e3de8d3bdb2a8385e9d3f7b3655070f19da0e13ab06ba30b040e7479d9f365c653aeecf9b9d34e3710dda7381c3b32703876cce0709b5e7c38f1db3389d18746cf353a5d20c2864ac4a95abcae21548c35f88481f0877e3ceba3021f0e3ee8d9eb76739e17f0d13c2c61b6784fc2b0688fb39e1c2387b70ee8f186a74fdebab068e9df6709d8473f1e7dd187479a9d365d8992a32bd7af34d1f10d98bc6af1c3c3b132d4e9f2bae70a985a952e9061422c8b32264a651a74a8f1a500e13258b95ab528f19500e13258bd0aa60e1ad750f0385b9f3cdcb172a4e9510b4b61afa510ad84afd442b613e6e885a5b0e7442b6137f510ad84fe9442b612a5eea215b0dbe2ea21c265f1f2ee8d9e2d532a215b0d9ca885dc275b9f666cbb132598952646b50b62bf44f8aea16070dd442b6122dc9871f4fea215b0916e4cfba365cb3a3c6121418a842a1c8890a),(22,2147551849,22,0x42894aa2caa60e16e5cad0b140e1ba8281c27a858a070bc3c616085838e13b952c50caa0e1b68301c2f469d3254f7d42c0e17c78e50b62a742c983849ba365dd1e30a842a1c6a954b0c4cd10ac5617878c2c10b071c62549dca9618992a7bea215b0be3c7285b154b8d4e95fa8856c271d1b2ee8f18542150e344464c98a840e687120c282a54a896a8dcd61388c2748b42ad8b986871b1e28b0608644c7323488512),(22,2624105,26,0x10aa4a91328b832726610a27617479d1b7064e11303a8f6c900e19d51c4038473a3c6cccc9db6109184f1cc2a848c2388d170670851230b83244c084830a322cc88129942a56ba8401c278e654200e12d62cd10b88617478ddb4428613ab069c6264890ad42d8a854a21591c2e0c9c237bbca85b09f70708172ce8f3a366121418a872a108890a),(22,4721257,28,0x449542840a070e54200e13576da214309d6265895224295aa1bc5774a1b2b0953e6dc192142a5dfbba21c27dd1b6264a917040d3c3af0f18444852c1cb06ac10328c2a53150e5420d0a918429118674cc21348c235e1d3d8550918471a113b03b1610a4761fb084ec26878e7879e1d308851222d0ab42090614),(22,34081385,28,0x112951918428918444ec2144ec239e1d7878c1144289342cd0ab420525509f3e8407070873f6d0803847d49f3e88501f0873f6d10a1847966254890ad42d8a7cf6e1cfdd6d0b611e5cb3c3af0f18444852c1ab042c1c90a0c),(22,67635817,17,0x449932161542461604092a1420752918429118444ec2148ec239e1e7874c221449a166855a103852a54625484aa144281584856a2158ac259e1e308890a582160e3890a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(22,268962409,26,0x42a9468c89dc6c40384f715100e11c2257781c0e1746dd1e1ce0418325644edb0848c27b0aa12308e113b03b15fdb084ec25fbc213b09f746c78e7478c114830a322cc88129942a654200e12d5aea100709eca8401c258ad4ca8850c2598952242b50b62bf44f8aa65750b6120dca871ff7742d84fba365cb3a3c6121418a842a1c8890a),(22,2148010601,28,0x44a34a457c21207c21f085723097113b03b14cc2138dc237084e230881e39e1e7874c221449a1622d0ab420525509f420383843d081e0e11f5288502b0e544286134c4c966254890ad42d8a7d4bae0c906e543db42c7e11e5cb3c3cf0e98444852c1cb06ac1090a0c),(22,6294121,10,0x52a56ad44b9e401c3a5c80384e5c8621eb870c3c6e2508140e1a13401c37a8610070bb327cdae3c3b4a100709c5020618993150e10d0e2418518912642650b975080384f694200e139634a214309c62658932241214a972f51a13401c24e9d10ba661a27857c37d108f8438d7e3cbb12644f9d7064850a57feee88709f78758992645c1038e8da428e8f1818a872a1069112),(22,35654249,18,0x12a55a896ac36462b8fce9f644c836462d9b201c2cc8936841f1f386f6231176c58a1e89458508070e07100e17878e322c4f0858230e109c4617878e116040a18583040ea3524610a2461109064ec2144ec23920c746dd1e305191622c89b2206910a),(22,69208681,28,0x112951a322771b100e13dc54403847089533038d0708d7875e1e1ce0418324e44edb0848c27b0aa12308e113b03b15fdb084ec25fec213b09f787478e7878c1144289342cd08149542840a070d10a05612242b50b629f42c795847fd42c5613eb06bc3a5cb3c3c6111214b042c1c90a0c),(22,270535273,18,0x4a956a25ab1b284038708542309133478d88070996045913206f6231176c58a1e89470508070b22c4e1512230e109c4616c78b610a846164589916040a185830708a3524610a8461109064ec2150ec23920c7479d1b305191622c89b2206910a),(22,2149583465,26,0x429942e5d4200e13d5a859007096ba8401c27960d394ac6944286138c4c96624c890ad42d8aa5ca1dc4eac80386885d5b0915a3c69d7064850fa8856c245c1038e8d972ce8f18485062a10a870aa3524610a84619d5427118476d8424613c7044ec0ec5842a1d87ec213b09c1ee8d8e7478c24185191622c89b22088512),(22,37751401,26,0x42a312a4a582160e383244cc2a848c23b8c212309c113b03b14caa1388c223ec213b09c1e39d1e746cc2418508b226c88129942e5d4200e13dc5080384e54e28850c271895624c890a97a9d462548f7462267c850a5518952645c1038e8dba3c6121418a842a1c8890a),(22,71305833,28,0x112550a10281c344281584890a15293126548dd550281c2c4895706483c3af0f18444852c1cb06ac10328c2a56265985b348c30b86918701a3e20eccb9e3f0b669186170d230bf3c7c79b9dac299187585b2309b8573c8c3803b3365de9f1ef0f1d1aa8708bb77ec213709f78786bc3a61899262a44e99842691846bc3a7b0aa12308e113bec213b08e7879e1d308851222d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(22,272632425,26,0x42a352258b36c2e9186d85a230cfb61207c21da973c7e174f230db0b44617e78f8f3b3b3b612308f7478dac1cb0688b72a77d85b0e11eb0688c28858c2b040e3ee8f3a3661899185644e993b085e230e109a4617e74ff184246132e8d8f1a7b0aa12308e109064efb084ec23920c7479d1b30508b226c881299428e94200e12b950803849d3b3ad10a184e97abcd10a184ee74428612ee8f1b6265895624c890a542a312a449d1d28401c256dd3bb442f9b87eba88708f1bceb44384e976254fb12645c1920e8dba3c6121418a872a108890a),(22,2151680617,28,0x1125509f420383843d081e0e11f76885d4309d6265895624c890a15685500709521529312656eb132c4a9022f0ebc3c6111214b072c1ab040ca30a95298a872a1069899262a457b0c8d31324e785723097c21207c3ae109184b87113bec213b08e7879e1d308851222d0ab42090614),(22,100665961,28,0x44a34a471842461113b03b157d7084ec25fec213b09f1e39e1e7874c221449a1622d0ab42052550e2840ac242b50b629f42c795847fd42c5613eb06bc3a5cb3c3c6111214b042c1c90a0c),(22,301992553,26,0x10a650e28401c3c510a184890ad42d8afd13e2ba8581c37510ad848b7261c7fddd0b613ee8d972ce8f18485062a10a870aa352471842461113b03b157cf084ec25fbc213b09f1ee8d8e7478c24185191622c89b22088512),(22,2181040745,26,0x10a8d491de109187085b2309b113bbc213b08e7479d1b309061464588b226c88129943ba10070d6a16401c259d1e374aa714428613859895624c890a74aa3838c4a9023dd1889ba366121418a872a108890a),(22,335546985,16,0x10a2508140e1ad42c80384b2e3cb87ac1a3a8f09a00e1a3c2a803878b50070ac1a74a9b27c2188caa1c22840a070d6a16401c25971e5c3d60d1ca0418a54eaf30b6b613a6eceb4428613b442da184ddba27858c2dc39fa216d8c26cc5db61750c27560d5439418105d8992cc4ab12644652a35fb4f11faeecf9b9931940d070f1aa00e13aca668386838d070d0f1a0e13c6efa0d0709fa27341c2bc38fd684c1c2e4d9d30347708100e1706041732d0ab1224d20c6858a0a89528d3af5abaa3e20efc79ef55c434fd77a7ce9b94caa803878b500709da19541c39d0a8384ddb41c0e1b68781c27a75cf070e00eb8f0f7a7dc9b3a6160d1dc2040385c18105ccb12254651685581128c8b322688512),(22,2214595177,28,0x1128d2913b085e2309ec2a848c23844efb084ec239e1e7874c221449a1622d0ab42052550a10281c344281584890adf50b1584b3c3c6111214b042c1c90a0c),(22,2415921769,26,0x10a8d49165d511230b52a778c2123099cf0848c26c44efb084ec239d1e746cc24185191622c89b2204a650ad42c80384b5d4200e13d4a8856430d9a21750c274bd10b686136c4c9662558932242b50b62fa8581c3f510ad84897746cb3a3c6121418a872a108890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(22,606825,22,0x428962d58b5768655070b12255f1f3665e1d5834f1cb962e54c68641c2c48957c7ce99746cf7d950b617c78e2a166aa50c62c68601c2c48992b42d8ad5da1b616c342ca83858913256afd442b6122dca9f365de1d5835e1e3942d8aa5cca8581c2d489d6e7cafd950b61385dd1b542dd1e3462d5ab172a56f360e17a7cab92274c9b542cf2c38a0c2a342064c99459348070dab4f3640385e9f3c6cedcaad8b9eb6f4fb93674c19b5735851230da726cc9d3d735858470b932761611370dbc068f883d73c26e15e1c79f726cceb0b08e17264eb62e78c1168546aa16a8d08687120c282a54a8969b1eb57ae51858448c245c993ad0ab62e7cdb63cd0e182952d5cb18da40384c9d3d72f2ca960e16e5cfdeb4fcd9f1e76ee2f2a0e1df1541c27ccf96aa0e13ad8b9e3162ef36c2c613a61899225560d5871214182c4323488512),(22,4276841,24,0x4a852afccb952da0c2f0bd1a54ea42833e2f11c3f7edcca275cbc231c1c336e65fb6830bc2b469d18e0e190e5e65b4185e15e34651fa784bc2bc3917064e1f1ee8f3226e8d8b246a644997ed52ae834ac2ec59337f1b88d1fa56aba0d2b0ab166c9dd7067eae8370aa167cd0f78791126855e1d1a50e52a94318b1a18070996244adabb5d0c1585d8b3f571a15070956244cbc3ab069b7878e13a972ddb4306617a34fd3c684c1c24d8913274adbfa8c47dc1938e8f3a36a859a4851112182a14a8932d5cbcc1a5918578f3ee4c9d36f1a591867792230cef284619de201c2c4895273bd88baf0e3de34b230af1e7cf0db5461491230b32645a157875c1936f0f1c2952e5dbacaa58385d9b3ec48993d6bcb5e2f09ee6d60bc2e4c9bbd69f9b3f6bd89f9f3c3ce955835214587060ba36edfd5425e13e2c8b832e8db226e0e3a3c68944a56ed5b98ca668385e9d1af2898385b952e7cf3838c48999973aade3709ee6b60dc2e4c9d1b36cadb370fd6566e13e35e1d7065e1e3932f5c7e74fd6f627e7cf0da3cd70b787ee6b8709f22d0abc3ae0cbc3c7079b265150b444951a5030508),(22,33636969,26,0x428952a4aa759d1e377efbc3c77b54b070bd3a7ed54b070dad160e17861e1e7a7ce8fcdc541c3c6768384eba30ecfba3c6cbd6aef8f9ebfde709784fe76c25e11ed4edfced85cc2e8c0f7479d9f6a74d9722b068b2ab041c194665ce36201c27a9dc6a74bba36e8f1810d0e15af72e3a3079a9d6870aeb9c28e16a54b914830a322cc8992893294cab59e1e3b59d1e377fb4cd0709fad3341c23f54cd070eb5a60e11ef0f3d3e76feb59a0e13b3ae78386b70d070f1ad60e13a1dd181eecfba3c6cbd6aef8f9ebfdeb09b84feb5c26e11f7f5ae16b0bc303de1e7a7ceb3365c88d68549b42c70a54b96ee54ca8593c2dcb953a4df1f746cf169f5bee285b0967c78ff16d74611eb069cad42d8aa5b6e4db9f2b7de1dfa8c47ce172ce8f3a366121418a85aa108890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(22,67191401,30,0x11264c85b3c69185e2316cf284617a55f973e776792230ecf28461d9e201c2c489527b3c69187cd9e2309d3fb3d8b678d230bf3a7cb986c589527944c1c2f278ab7930709b2bb3c683875794070b52a74bd7d61794c25d895224e93c99a0e17944c1c2f4a9dade4c1c26f678d070bf3a5e1794370eb0bca613ac4cb12a4499fab468e4f260e17a7cc933b76ed7347c41d8933376b9e1370af0ec49991e7ebeb942f61274f2853370937e6de997e3cf9d22d0ab62e5950b444850d1146af1b320e12e66152bb66bcd347c4343bf1eec5b32e6cfb1324c557af6599b626499fd73852c2cc9972445e186855e1d6858e14a9521535954c1c24e9d19de6c1c344ef038550817fcef03847b70e64db73edc99715469dcbaf30a83856081b430a83867aa3e20eb06bf1e21d8b3e60d99442a8d3b5e541c2f469b7a7cca214759136c5c942a6f36b2b86ec2b2a6e17e3c69f85e6d6c2fcf9d3775b9f6a74b8abb76c510b0ae130b040d3f6f385e6f09bb76c261786daa12f0882c7c41de8d7e3c5bf367cea214d8b9262658932254b429552cf0caa0e13376ce70aa961624df97367d8992256fd5d2d541c3a5b0ab848951ed8bbe3e58592a95a950f2a0e16e7d891265caddbb432a83858913255f1f2c8890a78616085835e1d3890a0c),(22,2147566185,12,0x10a54aa9528d3655201c373a7950709e316aa40385c983a6ed5ab8e4e9b30d8f173362de70b6c61366189922c89965834aac3820592a54aad1a956da16070bc3cf0c2c1a756083864bacaa60e16e5cad4b17560d7874c2c107189562648932c8890a8552a4aa3c3258385d9b7060cd6b2f0eba36e8c1eb39d109784c353bf670b985d1e6a75d18365d899222d6085834e1564599132552b52a95a7ac1b5d139f847b70e5de1d2ae8d933c72e54b1727db4183e10f5d0799847bd1a75d1b3254f7cb629ff50b0f843d742c7e11eb06977c78e16ad5285b153fa8856c245b932e57ea311c2ce8f3a366150b54211121469214),(22,2638441,26,0x10aa51917365080709e699201c2e32403867d67900e11ef469d767dd8b37c6c40384f1c1131c1c7020c1991842a11870851230f184246133b6109184f1c113308542308895842897845b832e041c746dd1e304520c28c8b32204a24ca4d0b342070a50a995080384b4fa101c1c21eba100708f5834e58b36d10a184ed744286136b069c6264890ad42d8aa5bfb2a16c27dc192143ea215b0917040e172ce8f3a366121418a85aa108890a),(22,4735593,28,0x1128c2a532c5fee164dc27eb85c370ba3c6eb859370d70b86e17478d8f7a74cfd8510e17478c0d542d508342a4610a4461fb0848c376c84d2308d7c7de1d746cf1a113257d8426e134370851230b83221e1d7878c2214488b42ad0814950a554a145c1931630a212f0ba3661899225591034485d0a343280386da100709d33a5080384ad8ca8850c2698996254890a542a5dfa8c47d8992a44d5da15401c2c48957065c1a20f0ebc3c6111214b06ac1090a0c),(22,34095721,28,0x44950a55464599101648d50a956da100709d2d8d080384ad4a21590c375f1f7874f6544286134598952242b50b62bf7689f1370e547d4a16401c3f510ad848b83441b953e5cb3c3af0f18444852c1ab040ca5464610a2461117708513708d99842891844610a26e11a7de1e7874c1144289342cd0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(22,67650153,22,0x4289432a10070e54428612242854fa8856c2f0f1c23950803872a21630e5442b617878e312ac4c912062e4fa9bdab0f84ad46e54b87a195b5a18480f3ab0e2830b06aa16206519932e6b0a2461b9ac2f1185e9f3ce4d993b842c2386ef78426e13ee4db93a64c0d542c4343845a154831a10282a8c4a153ea15070bc3af0f2c1070c0c6850ad48952c61442c6130b041c6264615b932e6b8424613a20c3438906363cd8bb42a508b22088512),(22,268976745,26,0x42a9468c8e19201c2caa40386ff15900e11eec59d7479d9f37c6c40384b8895de0583845ba36e041832564610a8461b37fec212309f7478db53ac4cb52e5444ac2160bc22efed8424612ff6109184f88bfde10a984fb93ac4ab81065d1b7478c114830a322cc88128932851a4d0b1531478650070f15a00e136e0c196859a15214ac5fee164dc27eb8593708fbf5c2d2d86b9e13f0eb5c23e10e787fdac2d616c78bbd3e77eae1370ba3cecffd5c26e17479d9f1ee4e9b33f6144385d1e746cc342a5acdbad5ef84d1f0877e3cf6b0b46e17e79f8f2e7ced70b66e1fab84dc2e8f1fd6b84dc276b570b6be17e7cbba3c3cdb132d0b312ac0c102234a50a995080384b50aa00e1ad66865007099746cf17ca8401c258ad4ca8850c2598952242b5ffaba16c23fea311f2ce8f3a366121418a85aa108890a),(22,2148024937,28,0x44a34a457c21207c21f085723097113257d8426e134370851230b83221e1d7878c221449a1622d0ab4205254295519166440d121742adb4200e13b42a80386da100709d2b52c6544286134c4c966254890ad4a85b15dfb4a16c255c192e43ea311a2cf0f3c3a6111214b06ac1090a0c),(22,37765737,26,0x42a352254957efb53a5fe2f13e3c7ed8552f0e76c25e12fddb09784ffd6c25e17879a977a7ce8ffb384bc3f676c3847fd9c2e616a74bbb3ee8c3a3c6c5ac105560d18724610a2461b8d4eb4385445fb79e10978459799f610918447d862387dd1e746cc2418508b226c88129912652a37fdee13709fae14cdc3ad709b84bf75c26e13e3fed614f0fdac26e1fb5ae1c23cbbd3ef0f1dfab84dc35c2e1b87ed6b8709d665c7bb3ee8c3a3c6c89368406b42a50e50a34eba100709b2b950803849d4e28850c271895624c890bf6efdb4625a34e931f52a5cfada0cc2f469d2a43ea311c3ee8f3a366121418a85aa108890a),(22,71320169,16,0x44a972e3cae2a3bbca83849d0f2a0e17020c9f3d72ed0f2a0e17020cd1799541c2fcd996e4cf9e2e6215c790c565f9b7a64f9e1546e5af200e13cf4fbd1a659132546150c200e15020532244eda0c070bd1b6d060385e8d14e04193074ac2ab42a80384adb4200e13a2a8d1e34401c264ab2264aae942a0e12af0e98583560838328d19992040385c181065912269063438d0a94a912efd6c2ee1aff0f883fdadb0e12e7de1efad85dc3f5b88fbc3c3de183ab06ac1030e5daf4ee3f3c6cfcc8532dd70b646136a858d1420ba41875a1c606181228c4cb12ac4991)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(22,2151694953,26,0x10a8d48952c7d8510e130b04585821d183c718991856457c21207c21f085723097b0c4cb4385444cfb0848c223ec311c7478c2418508b226c88129912652a363ec288709862648b42a4da10b143d85937091746ccbc3ad083a3078e141b429d74200e137950803849d4fa8850c36d899746cf1c62558932242a5ba13401c2c48937065d1b21f5188e3a3c6121418a85aa108890a),(22,100680297,20,0x13265cb909e2316cf1a4617e3cfb62c48f1d85830403870858230916040918b972950a50bce91875853230bf367db1726d0a912dc3ce9187878d230bf1e7da15685881e3b4a951c2160dc3ae10b184e916854996a356e6cf1a0e13c5ebd6ede4c1c278fbada60e1acfcf1f37aba98387bd530709fadd6c1c2fcf9b2e75a1626d0ab02240c2224a858a1a228d291c6109184422153308583708dbbf6109184fd909a4611a2110a7875e1e3049a1622d0ab4207120c),(22,2181055081,26,0x10a24ca4d0b342070a50a9528590070d3a13401c24dd1b3c58af14200e139538a214309c62558932242b54a942c803858912a43ea311c2ce8f3a366121418a85aa102a8d49173085e2309ee30848c27044c9984269185d511230b52a74688fb0851c2d0ab81071d1e746cc24185191622c89b22088512),(22,335561321,22,0x4289428e94200e12b950803849d10ac861b3ad10a184ee7442861365d89962558932242850c62a4c499923474a1007095ca8401c24e88585b0d10b0561b7442c2d8688582f0bf1efce9e3e2f3a216309b2ec4ab126c4c912062851e32401c24f843119b75c2da184db132c4ab1264482830b06aa1620652a362ceb0a6461d61748c2dcf973b3eb84d2308dae1207c21eed709a4611bad709184e8f665cdaa16230a21630dbfb0858c3842c2785b173c7f0ae16309b542c41862648b42a4da104830a0aa312a58b39c2a9187385b230b73e5cdcfaa12c8c22ed8481f087b7542591845e76c2461363da973ab0688c28858c377ec21630e10b0ae16c5cf1fc2d858c27560d10618992a32bfd8423e16c783b62ed0a9422c89b22088512),(22,2214609513,28,0x112850a9618992a488c2a34b4a10070962b56da100709da15401c36d080384e95262a8d1655401c2f4e996458ab2264aed4fad85dc2f0f16624ceb132c4a91210a554a9f50a8384ab02242a51fb0a21c2459132ac88167878592adf5188b3c3c8890a7874c2c1ab040ca34a4610a4461b3ae109184eb336c4cb32e4c4221577ec213708dfb0852c2c49b8106510a7879e1d3049a1622d0ab42090614),(22,2687593,11,0x42993224c38d2c8c2bc78d282075495296081cc8d1648506449d2a471b16461746c43a3068f1c5e2bfb2e71784bca48e2c8c221d9a3e6f648e2f0be347abcebe22ebc3af3e3c7342c5252c10b072c1a90a0c384a94cb5627ac1b6959b1ef8f9c3d4318af5d4305e1eaea18c26eea310f3c66f50b62b5a50c2d85d99563cd977874fbc3c7121430315082ca872224a8d0a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(22,4784745,24,0x10a64c8932d5741c6e1adbc55d0d8385c9132bcf8f36f0f1c28a85aa34386deba8798c27ad5e9f5d1887dd9fa50c0f84395766558f167de1d36b06bc3c72f54b995b41985e8d3a54fcfbadae8c23d60d38e8f3a36a859ab54318ae393a64daa16b8f2c38a8d0e485064c893275aadbc55ced9b857873ef0eb8326c7bc3c70a0d543950b503151a102a54a951261c6964615e3c6a47164619d2388c2bc38f7878e14583070b112a544992edb832bcf8f1a51c1c583040e9c7178ae5b41c5e13ab06a428b0e2c103074e9572f776ce5e15e1cfb83275214587160d1032fdfb675cbc27578d2ebc3af3e3878b7479d1b3488512),(22,34144873,13,0x44952a14a38d2c8c2bc78b242075299315081cd0e342a59112150a74c95c1189c1810f0e9c3c71b8ab9c3e20fb6a71b84bdf6a5de9f2a7666c71a46110f8e1eaf3af8b69d7370b53a54baf0ebcf8f1cc8b1298a842a1ca85a22428d14a952558b9727aa16b47bd3e78e9aa18c5950c2d85d1e346111214b04162ab072428b0e0c),(22,67699305,13,0x11264cb97216cf2446148e348c2bc79fd88c45db162478ec238dc491c69185b163c91c69186fb62e59838d230bd32f4a9ff0e348c278ed7aed0a969d7488c2d8b175e1d79f5e2c79230a85081d5efae6e2d97347c21cf17ae68f883ce38dc5f1c68387584e37091444950b542050e9d338d8d230bc30a858814f871e2e7ebcebe2bdb3cb9b84f2f1c1cbcc955eb9d7370975e1d112aebc3bf2efcf1b14bc5885e38f8faf7a8bd33ac2ba385e992238bbd3ef0f1d6859a153852a549572c3d3276863165430b61caea18c279e9d328891814b04162ab072428b0e0c),(22,269025897,10,0x14a25ab16aeae82b0dd43c6619f750f0f8438d767c5dd5e2562c79b32b871ea18c5430b0386ea180709ea18581c2b8f0ea21616c3442c2d86ea21630ae1c78bb93ae4db12a44c98b56a7ac1b7578879b542cf2a1ca0c08193265ab543071b86ba1b630af3e3cd989f6eb6cd1f09b0ef8fb62eb879e1aa858e993ad5eae758dc2bc3bf3afcb9f363e7cf347c56de997e6ce9f0f6eeae7370af0efce9fbab79bc2fcf9b1ed8b9e1aa85aa1c21a154830a16995a7cfad3ea372a1cb8d3f52b5d5d0f617e7cb951ee8d9eca8581c39510ad848e9950b612b950b03872a215b091d32a16c254bcf7c7f2baba308f746cf164852b50b629f75742d847fd950b613e5cb2428e8f3a366062a1ca85aa1069112),(22,2148074089,26,0x10a65ca93ec7795d46132372baba308f746cb1e9f6d741f847ac1a71214ad42d8aa5cca8581c2d489d2bf6542d84e172c90a3a3ce8d9818a872a16a840a895252c1cb041c192a44c95f7671785d1b1671d1e303ae4c9972beca103e10f65e996a44aba37b1188b9d1a38f51e21448c2478231196854e4c9871b8a59c5e216e8db83276e3aa1c4619ce201c2d48959d7388c25d7873ae0cba36bc58f1a39d1e7070c084830a322c88512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(22,37814889,14,0x42892a44c947178a62f1a3d913746c5ba3c70c1ab52ad4c38d2c8c2bc78dbbc58691846b42af0ebe3e70d8b3d7265cb7c54591845b226e8dbe3e7469ee08c470d4a9871a5918578f1b6a69c6e21af0eb42b75a15787578d5e7c79b7878e0b997259c5e216e8db2276d913746d78b5e7c79d1ae8f383868c08292a554b972d74b070be3eb87ba3678ed0c160e1746cc5cb96c2e9785f1f5c3dd1b3c7688582f0ba3660895644d60d16b0e1a4851608184a9449932d5aadb341c2f8fae1ef0e9e3743068385e1d316ad570b66e17c7d70f7874f1ba2160dc2f0e9822d0a8d3852c2c394318961c30309aa16a842a348890a),(22,71369321,13,0x449932e5c84f1c69185438d230bd2a7e7794230cef100e16a44ace4622ebc3af16bcf8f2478ec238dc4f1c69185438d2309c6900e184e348c244a9f3d7d438d230b52a5fe38d2309ff0e348c278ed7aea9a403867608070bd32758912a4d750d230ce71a4619de348c278aceba84616a54e975e1d79f5e2c79230a85081d7efddbf324573ae6e1e2b347c21d50b143b8371087860d993c5e74e9947884d23091e0dc465e18542c40a3df1b89f1e1c7eed5a33ae683866326900e1706042f1c1c997afac2b9b84bb12644ccc955ce68386b9e137091fab9cdc2fcf175e1eafd5c26e122fcbbf3c6c52f162178e3e3e8dfaf7ebf3ac23e10ef0c1b263e76b09c6e11dacf8a74ce35848c22052f1c1c7bc305c8bd32f0f3d3e75a153852a4ab961e993b4318a8615070b122f4e9930296082ab072428b0e0c),(22,2151744105,13,0x448532652a357d64d070fb41a0e1305fdacd0708f7a74cd8b7442db184d9862648b42a4d50b38a8d0e994a8b29900e1e2b201c26dc18336eb85b370d70b6461e6b85bc2619971e6d89922d0a93542ce2a34a8708152a54899f1d8a52f163dd1e3860d0e956a51c6964615e3c59e1d46e517a64eb43856e4cb9ac2a1185a953ae8d8e3dc42891878231196854e11644cd4a9471a5918578f163a67c71a461b6e0cb226e8daf163c73a3ce0e1a302110a2452558b9628799370d47a54e99746d50bb8b4e8f3c6aa5ca1ec4e8d1ea18c56e8613070b1224dd1b542dd1e34f4cad1e74a98444852c1cb042c3890a0c),(22,100729449,13,0x449932e5c85c6cf1187638d230af1e7f6231176c5891e3b09838d230d7aec8996da7608c2d8b175e1d79f5e2c79230a85081d5cd1f107bf4afc2e36341c2f0c0a6644d93d8dc448f4efbd38dc23a74ce0dc4f0c0814f871e3e5ebd75e1cfcebe2bd7e75cd070b3226c76d3ae6e13c4e74cf6b9cdc2a858814bc73f3c7ef42dae78dc22a52f16885123cbc72f3e1cb8faf7a8c8d4e341c3c6b583847aa168890ad6c201c221e18272296b09c6e1d67c4bc38f666c9a2242b5b2123088786088e2ef4fbc3c75a166854e14a95255cb9750f15867dd43c3e10e2de9f5a3cf1da18c46111214b04162ab072428b0e0c),(22,2181104233,11,0x10a6449930e34b230af1e344141d52a4a94b040e64699132c55214191254ae08c46a538346041c5e2af9ae71784bd7387c41d997266ebde7163e10f2b638b230887c68b9eaf3af8b69d72f0b3364cbaf0e3c7342ad0b1494b042c1cb06a42830e12a54a658b56a7dd42c3e16e5c3ab1eb069e3672863150b62b5430b0385991365de1e386121418a841626a872224a8d0a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(22,335610473,22,0x42894e9d10ac561afa510ad84aac3e20eac78b36468593070e5442b61224e7fd44eb613f7513ad847d1a21587c37510ad847b73e45b956e4c3979f3e7dd42c5e1ba8581c37510ad8489bcaea16c24eea272f0bf365cf8d17750b0f86ea1e1f0b73e5c3dd5d0561bada0cc37513bd857875e7c6ab362c79e9ff2d8a7b70e5cfae1eb06aa16b8f0ea18c5474a1807095ca8601c24e88585b0d10b0b61a21798c27a89e1630b70e7dc9d2ee4db12ac4991fa8616c2b8f0e32627f175b5e11eb06aa16a0c2a1c20651a393298386be498e0e10fde498384f9dcab4c1c2ec59b9f94e683846ccca7201c35ce7838550b3023eca70708e1edcfb63cdc397324e64cfa138dc36fecab87093fab9e1c2bc39b1ff4271b8578f3f7db177c7e7eb09a3e10ed8bbe3e7570f3ca858e1b327cf856347c268f8b584d1f09d3c7f584d1f0970f4f5ae7870db5e7c397b79573c3857873ec4c93af5d7873fae75c384be55c26e1d72ae1c275899665c99b1e3550e542c411685520c282a251a34ebe8a8e0e10fee8a8384f9bd2d541c2f469d9fa4e583845cad27201c36ce7838560d3023ed270708e1edcfb63cdc397325654afa138bc377ed2d87095fad9e1c2bc39d1ff427178578f3f7db177c7e7e70963e10ed8bbe3e6d70f3cb068e172a7cf8562c7c258f8b384b1f09b3c7f384b1f0970f573b67870dd5e7c397bba5b3c3857873ec4c95af5d7873fae76c384be96c25e1d33b61c26d8996a5ca9d1e2d60e5834411193abfc762aebc38f3ed8bb42a3920c6c78a322688512),(22,2214658665,28,0x11254f9f5961f15d42c3e13c5ab5d43c3e13d4688561f0dd4423e13c45b956e4cb17161eb5d6d0b612d5d079586cdd6d0ce132acd8b7874f0f444ab50b62abf510ad848fda50b612a5de1d2c8893c3c6052c1cb06ac1032152a356b3c3c76ad67878ebb166e670c9a0e17a746cc64d201c2f4e8d543950b1133da0d0708d7875c08305ccd7ad74d1f15709a3e15e2c78d7874f07bb6676b09c6e11d3c2b9b875ae1370af161c7bc3c6199b1b3266b09c6e1fb5ae1c23c6aa163b8d6123088787999b7860e976264893152a44a9979c697846cc5e3478b7878c0ea377884d2308de35848c2748f0462333aed871a4611ae0cbc3a39e1e302110a24d0b342a90614),(22,6816361,10,0x44a53262a1039a1c21315085438d14a56ad5cf200e1d2e401c272e4310f5c38f1bbd43c80384f5eb55d08038550b367d70f5c787694200e138a0418b1a510a185608397a885e6309eb5cd10b184dae3c3ad73a510e136f0f2c1c7140830c4c9121432a10070e54428612242a5eb9950803879ca8870913ae0c9f2142dfd4428e13ee0c917040e2a16e8dba3c615085438d242831112),(22,36176489,26,0x10a650c68401c372ea214309ee28850c2708904852b50b62a97bbca85b09f21428856470917040e172ce8f2428e8d9818a872a16a840aa92264a9581c58385d1b1639d1e3862e6ca100e13d3b83880708ee36201c278e60a100e17070c08918428918444ec2144ec239d1e304520c28c8b322088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(22,69730921,28,0x449542b5d4200e13d95080384b59a216d0c3442e2186ea214309e3e6eda214309d6264890ad42d8a842c2c8e1bfdd10ad84fb936648e9950b61205cb3c3cf0e98444852c1cb06ac103295191c244038444ac12381c2f0f0e7020c19918429118444ec2148ec239e1e304510a24d0b342090614),(22,2150105705,26,0x10a650b975080384f4fa103c1c23d60d39627d10a07e11eb069c6264890ad42d8aa5cca8756c275c192143ea215b0917040e172ce8f3a366121418a872a16a840aa94645cd94201c27a7707100e11dc6c40384f1c1131c1c7020c1991842a118676109c4611db6109184f1c113b03b1610a8761fb084ec2707ba3639d1e304520c28c8b322088512),(22,38273641,11,0x42991264c38d2c8c2bc78d1050754a92a52c103991a205521419128c8c21448c2227610a27611cf0ebc3c608b42ad081494b042c1cb06a42830e12a532c5aba8401c27ad5d4428613c44e54bd750f3184f15bd6a7d03e2a101c1c3808b72a5c3ac1aac79b7874fbc3c70c24283150820a872224a8d0a),(22,71828073,28,0x112550ca8401c39510a184890a152efd442c613ec4c9523768550070b12255c1920f0ebc3c6111214b072c1ab040ca30a64cb10b871b86fd70b66e136f8f9eae170dc2b8f0f7a74cfd8510e17878c2a16386cc9f0b8691867c26903e10e78feb09a4613b5c2891878ae12309985b448c3c5709184c9b1f84289b85e1d7064c0d543950b102a4610a4461108854ec2148ec23910a7878c1222d0ab42090614),(22,273154665,26,0x10a650ca8401c39510a184890a152dfd442c613ec4c95236f2a10070fd9510e1227dc1920e8dba3c6121418a872a16a840a8952851952bba0b0708b746dd1e1ce04193162559b612c8c27675d767f9b612309d1ee8f1b58345ac1c230a21630ca9d85b0978560d1e2d60e10e8f3a36618992254651a322770c900e1746cf707100e1e19201c2e8d9e1c2257d81c0e174787381060c95913a561096461746c59ec21388c36ea84b2308be30848c265f1f746cf0e113bec213b08e7478c114830a322088512),(22,2152202857,28,0x44a30a94c542150e342a4610a44619d33084d2308d7874f6109c4617c7871a113bec213b08e7879e1d308851222d0ab42052550b543c80384f654200e134b06d8ca8850c2698996254890444a95da15401c2c48957064850a93eba213f08f542dd1b6264a917040d2c1af0ebc3c8891814b042c1c90a0c),(22,101188201,28,0x44a34b08524709222d0b342ad081495438a10070f14428612242b50b629f3e7b70e7c5dd6d0b611e5cb3c3cf0e98444852c1ab042c1c90a0c),(22,302514793,26,0x42a92a74e95c6c591845ba37b1188b8f7460f089183070385d1ec2160ec2e8f1131478388070f1b100e13c578c2123091c0e201c2e8f6109c4617478898103920c28c8b32204a650e28401c3c510a184890ad42d8a7cffbba16c27c6dd5d0b611ee8d972ce8f18485062a16a842a1c8890a),(22,2181562985,28,0x44a5464610a2461113b08513b08e7878c1144289342cd0ab420525509f420383843db4200e11f527d10a03e10f6d10a1847966254890ad42d8a7d29eb203838688561f0916e5439054685dd6d0b611ef0e972cf0f18583511214b042c1c90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(22,336069225,22,0x10a250ca8401c39510a184890a15286313132548e54200e1ca8858c2c4cb12a448189f75b5ad8685d6d686120a0c1e1eb06aa16a8708194664cb17fb8593709fae16cdc3ed709b84f9b33442c1b84c4f85638dc2f8f1fd61347c21f584e370b63c5cefd5c2b61fb5ae1c25feae16f09b5e7d71e1e3550b1d3274f85e347c3bc268f84f876c5cf570a2461e2b848c266b858470e15c26e17274c9885b448c3c5709184cc2db08e17264c1b1e3550b5438411685520c6840a0a8952851952a8615070db4300e13ab068b1d2a7aa3e20ecaa58386d595070daf2a0e13c6f7b550709f1f3ad9d5070b70e3db1e2fdda58385c9beed2c1c2e4d8f3ab068b583841931630a21630989566eef0aa4616e5cf9bb612c8c36c2e91877b612309f6a5c79dbb842c2b85b973f85b0b184e9858345ac1c21899225464ea3f6109d848b42a39b1e4830a322088512),(22,2215117417,28,0x1128d2918429118444ec2148ec239e1e7874c2214488b42cd0ab420525509f420383843db4200e11f532a21430966254890ad42d8a7cffa8587c21c5dd6d0b611e5cb3c3cf0e98444852c1ab042c1c90a0c),(22,2416444009,26,0x10a650b343280384cd74200e137532a214309662548904852b50b62a1f510ad848fd950b61205cb2428e8f3a366062a1ca85aa102aa51a3238648070cae0e201c239d1e762cdf1b100e12e225778160e116e8db81060c95913b084e2308edb0848c27844efb084ec239d1e304520c28c8b322088512),(22,104858217,28,0x112550e28401c3c510a184890444a854a4c49952356855007095bb5689e15f0fd4423e10f75b44384797624cfb12a4483c3a8893c3c6052c1cb06ac10328d28532642e1c6e1bf5c2d9b84dbe3e7ab85c370ae3c3fed614f0eb5c2de136f4feb09c6e1fb5ae1c23d99b7a7cbbc3c770a2163098542c70d99c42691878d612309d9cf0f615c26e11ef0e981aa872a162051391c6109184422153bec213b08e4429e1e7874c1222d0ab42090614),(22,2185233001,12,0x152a5c8572e790070ae1c7851d85430803868550070d3a13401c24dd1b542ceba3ca871a502051895296081cc8d2214c89926244a909542d50f200e13dc5080384d2c1b4b8a214309a624c890444a952ab42a80384ab1224c850a9f7b44384a917040d3c3ab06a224f0f1814b042c1c71214),(22,339739241,21,0x112851a14654aa182c1c2ecd8b1d2a7f65e23eb06f76960e158347bb362d60e1064c22144c942d28401c3c68803844694200e15020c0aa32a571a200e1d282c1c3a50a8385c9d366160d163b4408070b83020ca214c8992214ac510b0961312a148b230e70a446137842c2584c2c1a2d60e10c4ca21449893624088ca3468429932860d070bd3a3550b1d327fa6e23fed6683847bd3a3550b543840a312254ac182c1c2ecd8b1c62770f100e13cca6403859548070cfb6b201c23de8d3aecfbb166f8648070b3365c74ec1e201c27b04c8070e0a900e17275d8b3783240385a9d666cb8e302110a24649d291842911844610b09616264c2214d4b92624c8b42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(22,2218787433,28,0x449543ea10070d0f200e13d76885d4309d6265895624c890a15293126548dda15401c2c4895706483c3af0f18444852c1cb06ac10328d2856265985b348c26fed61230bc3c746aa16a8708bbf6109b85e1e1af0e986264513913b085e2309ec21388c376c84d2308de30848c265e1d3c38422153bec310e787910a7874c1222d0ab42090614),(22,369099369,16,0x4289c5080387843108a18401c2a04181946bd5ad5d31f1077e3cf1ded3c42ebd698e0e10f55f9d1eec59b3f338408070cc9f3db873f5ce98386f56f260e13cbcf87bd5bd88f3f3e6c78d542cc08997eb6cd0709bf67341c2dc39fd5d341c3aa668385f9b3e76b9d7070af3ebc38f1aa85aa1038bb42c4da154830a0aa312bd3ad5d51f1077e3cf7aae21b59f9e3a6cfcae10201c32a7cf6e1cfdb3aa0e1bd6bca8384f2f3e1ef5af623cfcf9d1eb068b302255fb5d2c1c277b9cb070b70e7f36cb070e6a960e17e74f9bb675c1c2bcfaf0e3d60d16b040e2ec8b0c6850ab22688512854a257a756bac3e20efc7fcb621cfcf1d367f8a21430d10b0b61ba8858c278c4fb6b850c23d60d542d41811f510ad8571e542071718d0a16155191660509312ac4991),(22,2248147561,28,0x1128d291c610918444efb084ec239e1e7874c2214488b42cd0ab42052550e28401c3c510a184890ad42d8a7cffa8587c21c5dd6d0b611e5cb3c3cf0e98444852c1ab042c1c90a0c),(22,2483028585,22,0x4289428590070d0f200e15c38f4fad03c1c23d50e583550b1142c803868790070ae1c7940830428510ac8619e15d0c36ecd10ba8613a2e885b4309b0e5d8996255893214aa312a4e88585b0cf0b0be1b7442c2d86885e6309e54385d10b6c61361cbb132c4ab12640c4fb6b84fc23d50e583550b1044652a3630a21630989967585d2309dae16c8c26f0858370e10bac613b5c2db184d981aa872a162189922d0a93684120c282a8c4a9630a21630989566174b2309dce16c8c26f08582f0e10b6c6136605ac1cb06886264a8c9df6109d847363c9061422c89b22088512),(22,35305,28,0x448326a312ac483126648d5a1468d464589a2146492a8628575aaa18451894c8d221448850a346a322c4d10a324a15d6aa861150aeb554308a312991a44289102e5685a8629488532344883c3cf0c1d42444ac1cb068ca34abeb9e0be12f6191a62649cdc0dc435e1d308851242248b42cd0ab42090614),(22,98793,28,0x1120d1a33214a64689525469112143948b26a4699130a95292a85b1324cd0a9366cbc3076be6ba25e12ecc99b175f6d735f097624cca2144908922d0b342a520c9a92614a64689525469112142cb3126c4a99235614aa32948b32c899a254eeb554f093444854295465291665913344ab5d6acae12d678bad570997860f222428b95a37acd1856d78950b14c89133669e9f2b69c9be2dc469e9532f0c3c3c7509112b072c1a90a0c),(22,557545,28,0x448326a312ac4819235614aa8c8b322068950bad550c241112150a5546459910344a85d6aa861208890a2e5685a86294c8d22144883c30f0f1d42444ac1cb068ca34ac599dae089d8473c3c74d5a9bb6091b846bc3a7a6f18386e1e36c0dc2786cee35c0ec239e1e3a68ccdc0dc435e1d3088512685908922d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(22,33587689,26,0x10a24ca4d0b342070a56a9c5cb2186a5cb2a8616244a982126dad6270895834e54e2e590c352f373e54c10936d6b13844ac1a70b96a17218aa312a478bb11c20e8c3a367921418a872a162a8d4b932bbe3fb6781d84b8e3d5f3c17470976854e4ec0ec439d1e3090614645908922c89b22088512),(22,2147516905,25,0x10614aa2c89b2206895389328b42ad081c2942dad34309048506449945a156840e14a16d69a1848242830b93a15a18a634389061420e4c393a6d11214a46a91626954b16a6fb9e06e11ae4e9b395f5cf05f0976458d4bc0bc42dc9b3090614625510a24c49b12084491),(22,43241,8,0x41851254c9d5f3c17230976854f1c6459913347118b6c0e230b62c7874a98e0e1ac0ec5b6071185b163c38c302052554645991034b07242830952a4c4990546950e4448511a346144a2d0a945030532244c8293284889),(22,100585,28,0x44932aadd6d0ae12b5aeb685b0967878ed5bada15c255e1d308892122284ac10b072c1a320d1a3314885234c93130a949a4a8d08626498a91324cde35388c274c8e348c55de9fd48c45de993a364cab0e348c239c1a78746b83260422144908922d0b342a90614),(22,559337,28,0x1128d291324cdd70388c274c8e348c5ae069184e8d93822691846b832604221449a1642248b42ad0814932a85d6d0861208892122284ac10b072c1a90a0c),(22,2132201,28,0x44932a85d6d0861208892122284ac10b072c1a32941a3466291aa4419262644c9334e2313c3c74c8e348c563044d230b22669e993a364e06e278746b83260421124510a24d0b342090614),(22,33589481,12,0x54a906a5cb50c4b469d854b1a1843093ba8590c2a873a3c6852810619122c258912a424cabada09c2284ac10b072c1a71214),(22,268470505,8,0x4185126499bae071184eb12ac49991c6918b5c0d230b52a746cc9335c9d323b03716b81a4616a54e8d30c081493518956240cac1cb06a42830952a4c4990546950e4448511a34614c543940c14c891320a4ca91a84889),(22,2147518697,20,0x4c99720d284a851ac0dc44981022620ccd4e348c2a850e6a5489d5224688a34a458b338e2310e7878e9aaeb9188bb1266510a113703710d7874c12685908922d0ab4207120c),(22,622825,28,0x4483466291aa4419130a949542d508342a45993aa26918469db5c6c91184f7046234664a489a4611af0eb834e0c98108851242248b42cd0a94935655d6d0ae114b0715424655aad75b42d84b1a444852c1cf0f3c308489d12b06ac1090a0c),(22,33652969,26,0x10a25494b072c1070641a3326291a21a1c2a2645c99c6c7118471ee08c47264b38bc42dd1b1ce8f383860421124520c28c8b32264a4d3997574278462a1d32eae84f08c5438b9399738baba309c485062a1ce8f3a306d09112a85aa108890a),(22,2147582185,25,0x41854a4aa16a841a152a55aa930d2f10d4830a3838e4e988934d2310d7274a4a5838639306c588af536d735f0942ec8b1a44289312ac4991954e65b5d09e118a4693444a65cab6d742b84a9c48506291ae4ea224e4c1b14a45a91084889),(22,2654441,25,0x10654ca16d742184824288890c14a44291aa4589854a949542150b3458544a92a52c1c2191a2c324499581c6918470d2c8c52b038b2308e7668d8b9581789c9b16e0d18109061444289312084491),(22,34111721,28,0x1128d291824891878c112309a442844dc0dc435e1d3049a1642248b42ad0814932a85d6d08612156eb68570957874c2122284ac10b072c1a90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(22,268992745,25,0x10664aa16d742184824288890a18a44291aa4589a90a95292a85aa1068b0a912655871a4611c34b2314ac0e2c8c239d9a362e5605e2726c5b83460422144920c28c4ab12084491),(22,2148040937,25,0x10654ca16d742184824288890c14a44291aa4589a90a95292a85aa1068b0a912656071a4611c34b2314ac0e2c8c239d9a362e5605e2726c5b83460422144920c28c4ab12084491),(22,100696297,28,0x44a34a460922461afdf18118599b3eccb939b81b886bc3a604221449a1642248b42ad0814935655d6d0ae114b074abada15c22960e2e5685a86294b0722144883c307509112b06ac1090a0c),(22,2181071081,10,0x52a50695ab55a18958b367a254c68610c256ea16430ac1cf0f1c18a04186850b096244990934e65d5d09e118a8713424685686298a8724185082122e8c1b12a85aa1069112),(22,43369,20,0x132e5c8546f51644cd342c5703b111604091d310abd8c2760ec26191064689d8c18387c262bb42ac89b030436a8e1f09a0fb4f8ac60c1c3e13145a156045913606086d51c3e1341cbb62c48f52a4d0b105469112143a8d2b3627616547611cf0f1a3b5f5cf0a7097624cca2153b03b10e4429e1e7874c12685908922d0ab4207120c),(22,100713,22,0x4289068d1553c4b2b8ae5712e1c78dacaa64e15a34eb72e549d5a76acaa7849d2a7774b675709c6e7cd9a6e4db872e569da9e2b67c4dc39726e4d9d5234c89935295cbcf4fb52e76cba30e8d9e5438d31265561c1b4aa70b62e27c5c5cb0f843ac1aa87177c79c1838c4a9a624cca1124464ca5320d152644dd6266c6b3b06e1607c41cc3133acf89b872e750892235a1526a8d0e687120c282a544ae70f883b42ad8bb438d8f14a906e5d7c7db173d46d3930e4d993a264b132844915834aac3890a0c1cc89b23488512),(22,559465,16,0x11264c830a92a34298122345499424448e1ad0e342cd0a94835215492b069c14c89166255899230aa4a5838e322cc8d12aaaa18acdce31550c270c972b6a18968d3b56b2cae2b95c4b871e2d5a759543096ba7c4b871ead72a80f8570e3cdcb373e1cb95a352d590270f96a04e13c59e1c2ae4cad1a74c2224290911290a0c),(22,2132329,28,0x44a5068d1956ad393662d57050304060a0c0206c61d997767dc9d36f0c1e1ca46b2344cc89b1667615227611ce8f1b644cd5ab5b6782584d9e9dc6151d84757e36c07c21f8db3c30977c39d1b3c69893333b03b10e7878c21124510a24d0b3420520c9a52aa322c6910a24c49b120648d1b32aeb4a2708a7069e1e304214aa2c89b22068950e2eb50c2e0c104448519a16a18a52214c8d1220f0c3c3c7509112b072c1a90a0c),(22,33589609,16,0x428906952b57218970e3c589dcb90c4a871ee10c470d52a5516553430b72e56e5902b0ac1cf0f1c2c4ea54b96550c374eb2185b872e5550e2ce8f383868c09a552970b62e2e590c2a87177c78b38307189534c4991194a62a1c69a16687120c282a544a8b0e0ca2d0ab022507322cc89b23488512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(22,268470633,22,0x10a25083468acaa68616e5ca93a56ad5c8625c38f1b27c2188d19a3456553430b72e549d2aab2a9a184ad57275b956e1cbb9364dc1a3260490a54aa312a4cd52935d61f107ba758dc3add3ad84ee774eb61376ee6d61f09b6e7c397b2e8c3a367950e1ac4a9a624d8992084491194a9519366cba306f59dd370eb3a66e1766cfea99a3e1d56347c2e8f1b0facf89b872e746b1328449168549aa1c69a104830a0aa32a25492b06b1325465ac0ec461b1e4830a0e42248b226c88323488512),(22,2147518825,20,0x4c9972e41a549f1a2d81b889302044c1e835f59dd370b1324f574d1f0eb49a3e1321f59f16ae9a3e1d69347c2643976a5489da345a1520a4ca1222470da34acc9b13aca8e3708e7878d0d3b5f5cf05f097624cca2153703710d7874c12685908922d0ab4207120c),(22,622953,22,0x1121419326c54bd73188f2a1c54c2c383551a17524dab4e4c1bbaf8fbc3a7950e54685ac1a7189532468d8b97318970e3d6b18968d3a62ce96b0ae13169e187878eac1a72ce56d64e15a34ee5756b615439d1e36a859a2b571b6b57095b5c656d784d39307548dab8db5ab84ab93aa469b522cca1222454aa92a0c962648dd5266c5ac6230a4ca122744ac1a2caac383991a442890c9932e5d7c7cf41aface71b85f1e3fa9c68f864da7261c9b32a85aa348890a0fa9d8af6b3e26e1cfaa348890a6c78b913b45499424448e1ad0ab43890614),(22,33653097,26,0x428952a4aad7b89f1370e7cbf05e2e2eb4bc225d1b3cb068b2b5aa5e95dcef97845bc3adc39f746ca977478c2c1c70641a33255cbcf4f9daf4dd1b0f6df1f746cb9e1ca458d6870a89af5e61a3e21ad4eb438543edae68e16a54ba1124520c28c8b32264a24ca532b5ee27c4dc39f2fc1b8b8bab370897875d1b3c35a15274ab5e99dcef9b846bc3ad0ab70e7cb93746dd1e30d0b1c295aa5d3acae1bd6ceb1985e8d3e74af0b62a774eb27849ba3660e2c3e20f52f373e5789f15fba77d6c27de1d746cc1ca372c88f848b72adc9872e5aa5bb9532b964f0b72e54e937c7cb7176238e8c3a367921418a872a168890a),(22,2147582313,28,0x44a3068cc852991a254951a444850e523548b2624cd2854a4aa16c4c93146abedae6be12f5e4963e2666c5b1321d997268851242248b42cd0a9493064d4852991a254951a444851662545b12644cd5950abb22cc89923575b3ab8452a3e20f2a151f6d9d5c265913246aeb675708aa3edaa8f84cb7261cb95b52910a25468d9e2dac9c2ec59b26578b711934f0f3c307509112b072c1a90a0c),(22,2654569,26,0x10aa41a332538d32761e2d68ec2778adc3b0b93a6df1e1ce0c1c523548b3226c599d26a44e2f08b1ce8f1b397266d8287611c7a771834761e3070ec2e4ebb166c74ae36c0bc22dd1b7c38f1c333b03b10e7478c21124520c28c8b32204a0c9a52624c6870a5458712141834b3120648c49949a166840e14a15aead643096b90c4e8c1e2090a0ca15a18a634389061420e8c3a3c6d09112a872a168890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(22,34111849,16,0x112141a56ae4312e1c78b5cb90c4a871ee10c470d52a98b0b21871b98430ae1c78add6ac861583560e7878e16a995cb218550e2ce8f383868c09a9524f172c861ab7677d62f090181109088188096336dc39f2ef0e98baf8fbc3a7950e54685ac1a58e312a84491155252c1c71916646910a243264c854951a1571818832948b12c8d1e442981124386b42cd0ab43890614),(22,268992873,26,0x10aa41a34655ff7b7cec27efb52ef4f9dbfc6d59d85c982eecfb93a6ebf1b1c3e10ef8ff1b327616a74bba30e8d9e1ca46a91654c89b32676151c5e11ce8f0b375f8c141f087db5c14c25d895333b03b10e7478c21124520c28c8b32204a0c9a94a4dff7b7cdc27efb62ef8f9ebfc6b59b85c982eecfba3c6ebf1a9a3e10ef4ff1ab46e16c78bb930e4d9d1a5920c28c4ab120648d1b36ecd1895a06138568d18d0a153a7dd1e304265d6d666118a4699a15a18a8b42a538af11920e8c3a3c6d09112a872a168890a),(22,2148041065,16,0x1120c2a366d4312d1a74adce2dad0c272d4311d523548b3346930b2a861798550c2b871eb5d610c2b469dd16550c2f0f3c3a70b54c96550c36bab218568d3ae8f167070d15a98daaa18548d7274ab838e0d19302aa4a5838e322cc8d2214484d492b069c6255899422488c99320d152644c2a4a8d0a422581222386b42cd0ab43890614),(22,100696425,19,0x106150a349a162a52254a9c658a184b15e10c472a54cb1610c258ad5c6d550c255e1d5834e1819326574c7c41eb9d3370eb5ce9e13b5a668f86b7531f09d6e7c397af58f883d73e2adb347c35bad8f84eb73e1cb9b1ca458d4831a1c6859a152840551a932e5caef0f8b678e1f0a214383bd3e79a973b2983b16d8307613c3948b4428c0d4831a1c28c8b156440909a94a65c60dc462e4cd6774dc3aba68f843be3e38f6b8306e131acf89b872e746b4385abd796885763e216ccd9f0ec8b332e490894830a312ac4811),(22,2181071209,9,0x42a54a944b57218970e3d52abc3a716553430b72e54c0c6850b13202a54a89328b42ad08342c70a54a951916205561c48506291a2c722144a153eeb9d3c298f883f75ce9e1eeb4c7c21cb93a15a18a634389061420e8f3a306d50e542c551644d910645910a2469091),(22,59497,8,0x106144af5da162b5d91662549ce4622e40f8b3c081f0b3265c3d7aed0b15aec8b312a4f09f117c07c59e040f859932e1cc302052a54625482c3890a0c254a931264151a4448511a346144a2d0a945030532244c8293284889),(22,108649,22,0x428906c58ba8589c2a873e3c70d58b54aea132b0d5ba854ac255c9d364d60e3c72ea16330f1750b613952ea15330d3ba84ccc24dc9b3a55f1c3ca871a33468acaa64e16e5ca93a74278a89f1370e5c9b93664c2810264d2a95d61f107e2e9d6c3c5cb0f843aa1c5df1e7060e312a6989333629312665418587151a1084491193262a1c21a1c4830a0a952a25aae70f883b42ad8b986871b1e28b060e644c4323488512),(22,567401,8,0x44a9520c2a8c8b1250284b1225482c38320d1a2d0a9052644c2a549a102ca8d0a9c7118876d84e461207c41f6231176c58f30213b03b10edb0488c2e8d6d8622ed8b1e6040c2214490892290614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(22,4237417,8,0x106144955e63438559133584e7118474e4622e40f8b3c081f0b3265c3ca98e0e1ac27388c23b09f117c07c59e040f859932e1cc302052554587191034b07242830952a4c4990546950e4448511a346144a2d0a945030532244c8293284889),(22,33597545,16,0x10a241b16a840a270ac1c78e5d4204e15438d52a5430813868590270bc3c70b13a942c81384b3a3ce0e1a30a0409a552957587c41f8b96430aa1c5df1e2ce0c1c62550895420d31264464c98a8708687120c282a54a8945a156044a2c1839916644c4323488512),(22,67151977,28,0x44955ae9d62b0ac3e20f74eb1586e58a1f0872e5a85c86292844b1324483c30f0e9e444852c1cb040ca34a457207c41f6d7023097113b03b10e7879e1d308851242248b42cd0ab42090614),(22,2147526761,8,0x41851255764599133584e7118474e4622e40f8b3c081f0b3265c3ca98e0e1ac27388c23b09f117c07c59e040f859932e1cc302052554645991034b07242830952a4c4990546950e4448511a346144a2d0a945030532244c8293284889),(22,624745,28,0x44932aeb68270d5bada15c254cdd6d0561ad75b42d84b1a7878ed5bada15c255e1d308892122284ac10b072c1a320d198a44291a644c2a53150e5420d0a91664ea89a4611a76d71b244613dc1188d1992922691846bc3ae0d383260422144908922d0b342a90614),(22,2197609,28,0x44854a62a1ca841a15220d99338e2310e787869db52b8d8e2308e3dc1188d199569244e230b3266c73c3ce0d38326088895228b226e0c98354655ab5748808c04844400c4b19c3e20eccb9f7874d98b2f0ebc30787291ac8d135264421222510a24d0b14932ab5d6d0b612d75b41386eb682b0f175b4613465e183c8890a583a55d6d0561ad75b42d84b1a444852c1cf0f3c307509112b06ac1090a0c),(22,33654889,28,0x1124cabada09c2284ac10b072c1a320d1854a62a1ca841a152a55aab6999b2ef0e98e36388c2f0c1e1ca4688646910a244c4d2854a62a1ca841a144e45a95c6c7118471ee08c46a54d38dc435e1d1cf0f383460422144908922d0b342a90614),(22,268535913,25,0x106254854a4d7587c41f8ba75b0dd44eb6131c5cb0f86ea161f0986e7c397a774f8ae64d1f0f1adc3e13adcf872ee8dba307950e1aa841a152a52c1c2191a4428916190a95298a872a1068b0a912ad7199c461363b82311a9536938d2308d7275c9b1ce0d1810885124830a312ac4991995614a955d916644cd0e256d13ab8452a3e20f0a54ae2d9d5c36d13ab84c322cc899a1c4ada275708aa52a5716aa3e1b68547c260d373e3910a24dcb37261cb95852a551a76cf8ad68e1f0f1b5a3e13cdcf872ec8b15644cd0e254ed716d09e1344d11214e4db9307521418a44291a84889),(22,2147584105,28,0x1124caab75b42b84ad6bada16c259e1e3b56eb68570957874c22248488a12b042c1cb068c83468cc522148d324c4c2a52692a3421899262a4579c8c45c81f16da903e12e1e4cab0e348c239c1a78746b83260422144908922d0b342a90614),(22,2656361,8,0x44854a9342c4151a150671c4621db613918481f107d88c45db163cc084ec0ec43b6c12230ba35b6188bb62c7981030466516840e291aa4ca1222510a2452a5485064ac1ac4c915024532245882c3890a0c),(22,34113641,12,0x152a41a972d4312d1a76163430861cb1a10c26852810619122c258912a424cabada09c2284ac10b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(22,268994665,21,0x41890a5546459910354652c1cc8d283041499104a858b36a18968d3a6b1b68430a91a669694308612d5aea1643096747950e354b4c68430967068c982088928102865198a46a91065a104830a099326259a4d0b606e22461a9d28b060d62404313284491),(22,2148042857,8,0x44a9520c2a8c8b1250284b1225482c38320d1a2d0a9052644c2a549a102ca8d0a9a691886eb84e461207c41f5231176a54eb0213703710dd70448c2e4ceb8622ed4a9d6040c2214490892290614),(22,6326377,28,0x1124caa175b42184822248488a12b042c1cb068c83468cc522148d324c4c2a52692a3421899262a44cc27388c23b09cd2308d9c8c45c81f1678103e1664cb879381b89e1d1ae0c98108851242248b42090614),(22,35686505,28,0x1124cabada09c2284ac10b072c1a32941a32a55ab57bdc1f3b0b32e7de1d3662d6cd9c4617c7de1d36f0c1e1ca46886468989916a56d81c4611c7b8c11230b2266a5607621cf0f383460421124510a24d0b342090614),(22,69240937,28,0x112549bada0ac22452c10b072c1a3295183466291aa4419124e449348c538e2310e7878e8de30488c2c4999422444ec0ec439e1e304510a24d0b342090614),(22,270567529,9,0x10a952a512d5ab90c4b871e3742c9a18689f1370e5d4083031a142c4c80a952a8d1644c82c183948d5264422144a14ca15aea1643096b90c478853a13c544f8aea131f0872e4dd1e746cc24283150e5420551644d910645910a2469091),(22,2149615721,28,0x1124caa175b42184822248488a12b042c1cb068ca5068d198a46a91064989915ec3234c4c939c8c45c81f16d8103e12e1e4e06e278746b83260421124510a24d0b342090614),(22,100698217,12,0x54a906a5cb50c4b469d85430813868615430ad3a3452810619122c258912a424cab68289c2284ac10b072c1a71214),(22,302024809,16,0x42a54ad5a897218970e186cf4482c2c9a18689f1370e5c4a81030c3428598912732b5d3ac861ba89d6c26161f107ba7590c37513ad84c5cb203e19372c80f86ea161f0981a844b73e45b956e4c3972d7218a949a774f8b8b901f0877c7cbba36350896254b312645d183c90a0c5439508342a54a8945a156044a2c1839916644c42214c8d12),(22,2181073001,28,0x1128d291375c1d2309dc29348c23510a113703710d7874c12685908922d0ab420524cabada09c2284ac10b072c1a90a0c),(22,2415954025,25,0x419957db67570aa3e20fedb3ab87db551f0872e5685a86294c8d22144883936e4c1d48506291aa4409a552457c17508c25ed363cc8d16113703710d7275c9b309061444289312ac49b12084491),(22,2719849,26,0x429332ce3757461335aeae85b0967478dd6baba16c259d1e746cc24283109112a842a1ca858a895252c10b071c192a74c95c6c591845ca522c49c7460f08992244a98a468b4245c191260e1c462b366dace2309d36a4ca122a46a9162662871a46152246b8386044cd94388c2e8c087c70f0e4830a322c88512),(22,34177129,28,0x1124caab75b42b84adae2eb68c269e1e3a88955bada15c255e1d4448c2122284ac10b072c1a320c2a53150e5420d0a953148d172a5707627060d4a7c68f0e523548b1088512130a949542d508342a470922461e08c46a52489c4611cf0f383460422144908922d0b342a90614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(22,269058153,25,0x10625485264dab4e4c1bb5750c1784c5cf2c6e1fee78dc25dd9f7274d9e54386aa342ed49583550b36a0c2a342054a94b0708646910a2458648856a54d348c435c9d166f82311a9534d2f10d72745b936e0d1824224cc54385d2936adfb73e6e16c5cf9ee2b348c2e4c1b543b8d4d230b930e4d9d1aa85965468422242920c28c4a919532adb5d0ae12b6b8b6ba309a7260ea4283148d9956dae85709548506291ae4eb9306d11214a45a91084889),(22,2148106345,28,0x1120d198a46a910644c2a52550b5420d0a91664ea89a4611a76d71b244613dc1188d1992922691846bc3ae0d383260422144908922d0b342a524d59575b42b8452c1c5655aad75b42d84b1a444852c1cf0f3c307509112b06ac1090a0c),(22,100761705,28,0x1124cae2eb68c375b43184c0a12b042c1cb068c834614c995d31f107ae74cdc3ad73a784ed699a3e1d6b4c7c275b9f0e5ead73e2adb347c2dcf872f5b699d875adb3b0977a7de1e3a6c729163662a1ca46a916a0c08152254c523459895c1d8b8d8e2309e1ca46a9175655d9cec4dc39f7878717787548d522cc084428913134a148933150e16624f06e2e35348c2746aa1726b5e9cdc4dc39f2ef0f2a1cf0e8d542cc08144e4704629b38e3710e78786bc3a60422144908922d0b342a90614),(22,2181136489,26,0x42895252c1cb041c19068cc98a46886870a899172671b1c4611c7b82311c993259c5e216e8d8d1ce8f383860421124520c28c8b32264a4d3997574278462a1d32eae84f08c5438b9399738baba309c485062a1ce8f3a306d09112a85aa108890a),(22,6848617,16,0x41932614492b068c605092a142c431324614a94a45886468944993148d10d0e14b38db4218548d335a18958b36a0459b57518970e3ce0d19b68c4b469dae8c4ac59b5020c2428311121484889),(22,36208745,8,0x10a2419c7118876d8224616c58f30213b03b10edb0448c2d8b1e6040c11953257139c461e0e207c21fee0e2309f70619107c7871c523591634a45a12224a54a8c8b10583561c4850612a54a24192b06aa16b0e115024634285882a348890a),(22,69763177,28,0x44952685d6d08612088921222452c10b072c1a32941a32948b5220c8991824891878c1223099422444ec0ec439e1e304510a24d0b342090614),(22,2150137961,16,0x41932614492b068c605092a142c431324614a94a45886469916251294c5420d342cd0e14acb218ad6542c861345cb5c8625c38f28115a85b14ebac861a16407c21cb96ba8c4b871e5020c2428311121484889),(22,101220457,28,0x44a34a460922461113703710d7874c12685908922d0ab420524caa175b421848212375b43186eb6843090444909130284ac10b072c1a90a0c),(22,302547049,26,0x42a9068c8952a6291a2c73a3c6257139c461387c41f8d8e23097bfde0f9d84fdfdb07cec27da9d2ee8d98e36388c2e8c1e1ca46a91620a89918288918669a4621ad4eb52e567607621ce8f1810844914830a322cc8812933285d5d08612090a0c543a85686298a8724185083a306d09112a85aa108890a),(22,2181595241,28,0x44a34a460922461e30448c26910a113703710d7874c12685908922d0ab420524caab75b42b84aa12342eb684309078610913a284ac10b072c1a90a0c),(22,2416476265,25,0x41992a85b5d08612090a22242862910a46a91626a42a54a4aa16a841a2c2a4613a8461b4d8f32345a723117207c5ae040f84b879b81b886b93a60422144920c28c4ab12084491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(22,369131625,16,0x4185138ae8430f16d086152345d7430861b68610c2a468b30a040ca3326574c7c41eb9d3430d13b09e1315a668f86b7531f09d6e7c397af58f883d73e2adb347c35bad8f84eb73e1cb9b1ca458d98a87291aa45a8302120c68589b42a50551892a557547c41ed9d5430d13b0ae1316aa58f86d6d51f09b6e7c397af68f883db3e2b5d2c7c36bad8f84db73e1cb9d1ca468b94b072916a0c0818c8b34285510a644c909854a249935d61f107ba7590c344ec2d84c5cb163e1b9b587c26db9f0e5ebdc3e20f74f8ae78b1f0dcf363e136dcf872e7950e1a2e4ac1aa85a830206342858554645981424c4ab12684491),(22,2248179817,28,0x1128d29182489186b903e20eccb939b81b886bc3a60422144908922d0b342ad0814932a85d6d0861208890a42444ac1cb06ac1090a0c),(22,16779753,28,0x44a349a1699364d7d70c45d893327474e955f5cf05f097644cd1ebec38dc35f5c2c5f0975e7c78e1a8852112d0b1222d0ab420524c1a8c4ab12044cca8545913644091aa13e8d3a4dcb172b56a372c5f7553430b72e5499fbad40fc23c822242909112b072c1a90a0c),(22,16843241,14,0x10a241932e4ca975f6d735f0976458d9a6255893323c6cd93326d7db5cd7c25da163a71895624cc8fbce34bc2bc78d1646551a331a1c5234cb22c5591335468cc6870a93526548d16848892952554832589923454994244495644d60d16c8d165871214184a952832589923128cc687148d32d0a94a9bacaa785b972ab8f2c38b87ac1a90a0c424449626a85aa348890a),(22,17301993,12,0x54a9520c2dd6550c376ea932367cf54385da8621eb469d6e7cb8a125aa322c498912a420c9a8c4ab120648caa30a5323448829322e84fb6b40fc23e8d9b4f0f1d566d51a2aa4cab1e2c822242909112b072c1a71214),(22,50332137,14,0x10a241a34654c687148d16c8d322c549d1685591320264cb952f3c1b3b0af3ee8f1b644cd0f1b3664dd7074ec2bcfbc3c75a15383e938d2f0af1e345a112c08112952a32205961c4850612a54a944836ab6d6430ac8626e5cfac386c4ae3c31891685081626a85aa348890a),(22,2164261353,28,0x1128d2685abc9b369e1e3ac8d33362d89927b6b82f84ba214844b42c488b42ad08148326a312ac4819232a8c2a2c899220a4c8ba13e8d9b4f0f1d546959b26a4c8bbad40fc23c822242909112b072c1a90a0c),(22,16787689,10,0x14a9528906843128102463428c48902c4e6419349890624cc91a142188824288488918a842a1c69112),(22,17303785,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214),(22,18876649,10,0x52a54a241a10c4a040918d0a312240b1399260c9a4c4831266488da142188824288488918a842a1c69112),(22,50333929,12,0x54a952141a10c4a040914c48b22440b15952685086220848a2242452c10b072c1a71214),(22,285214953,9,0x51a346144a10c4a040c14d0a322440a93992a14aa2c8832266890ea142188824288890a18a44291a65091),(22,2164263145,9,0x51a346242a10c4a040a18d0a322440a93992a14aa2c8832266890ea142188824288890a18a44291a65091),(22,117440745,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214),(22,2197815529,10,0x52a54a241a10c4a040918c48b42840b13992685086220848a4282462a10a872a1669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(22,16787817,14,0x10a241a3468dec19553c3e6d82784ef5b60ae17274ded83cce16e7da9d666cb9e687191a32559162626bedae78612f6ae6b9e07613a6da1c6469b1e6c5cb57c07c55d79f1e1da976858ad7c07c55d79f1e1d997645989526844918345a15644c4b022c8b102952a322c412145870612a54a252a8b2189b972ab0e2e3c586526858a31224c82224a8d0a),(22,16845161,28,0x1120d199461525468555d9c64ec2ccddd7c7cf17b4e4dbc3c7591a44289131ca4699130a949a566ebb3e6eb5e7a7cbbc3c7550e3435899262abc9b369e1e3accdb2343589927376d733708d9db6b99d8473c3c759932e8851242248b42cd0a948326a42a5569b93676eb8d32b61766cfcfb5a58fc23dc9b7a7ce977c78d0a94c8d221448b3126c4a99230a551a35a9ba367af38d32ae1766cfcfb5954fc23dd1b7c7cf177a74cb22c55913344aad3ada2caa784b13a5467dd6aa7e11edcf992d5a7dd6aa7e11edcf9e6e589972b5a7d17a65e953f6ad8aeb563f0bf3e5c7967878ea2242909112b072c1a90a0c),(22,17303913,28,0x44a349a1699364d77a7f5c3117327474e955df1fdb0c45cd1ec2c38dc35f09f1175e1c78e1a8852112d0b1222d0ab420520c9a8c4ab120648c295519166440d12a13d01f14fa8dcb372a7cb87ab75aaa184ada8623a3c822242909112b072c1a90a0c),(22,18876777,14,0x112141a34665abcecf9b9bb60ca7876c273f0f5b603e10e6e76573f0d6001a0a284e604a630eccd971ef8fbc3a78e3234a469964589d198d0e291a65916644c8099b2664daf9e0b9d84bb42cf4fbc3c74e3126647e0762db038dc2d8b1eaf5d9162784f88baf0ebcf8f1a844b02044952a4d081654691121452a54830af5ca4b2189b972674fae1ea8d2e3c284c9626508922c89102cb06ac3890a0c),(22,50334057,28,0x44852aa3220c8b1a250695462549d2a556bd39eb0f883bf1e6cf9dbbf38b2184feaeac861fb5590c27ce977c78d1662558932046856590c547459027095716409c36ac81384eb72a4cb969f72051385f1a7c58fdc8621e78821222511214b072c1a32951af2ad577c7cf33363991a27ae7823859932e844a2144493420d0b342a90614),(22,285215081,13,0x41890a952a5675c1d4f0f7ae09e13e76eeb83ab613aecfba3c6eceb83ad616c79b9f3accd975438d3132598952749a16624c80a9d2a757aebc39fdb0c45cf322cc899a1f85871b86bd762549e13e22ebc3af3e3c72214c0812290a5546459910344a95462549d2a54ebd5fb9590c274fba3c6ecdbd5a590c2f8f1f3b9b6b2187ecd64309f7478d9734c4c966255893208890a583921418468d1a311543159854ab3a3c6851b6e7db962eb4e8c685191220549a93284889),(22,2164263273,14,0x4289068d1a331a1c5234c9564589899b266ccafae188bb42c70eb12ac49991f85e71b86bd76858ad764598952784f88baf0e3c6a112460d1685591312c08b22c40a54a8c8b10485161c5834612a54a252a8b2189b972ab0e2e3c586526858a31224c82224a8d0a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(22,50397545,26,0x10a2549552756bddcee3585e9d766d7873e5c7cfaf74eb9f860ed9dc5e123b5d6ab85091121cb8f7c7de1d746cf1558345ac1c70641a33254bbd71e9d3e6ee2d3a3e9ba376df1f746cb9e1ca458d6870a89af32e5798f871f3cd4e8d6870aedae68e16a54ba1124520c28c8b32264a24c994a756bddcee3585e9d766d7873e5c7cfaf74eb9f860edadc6e123b5d5a785091121cb8f7c7de1d746cf342a4c6b42c70a498352953bd71e9d3e6ee353a5e5ba376df1f746c79e2cc4995587088d9f52e4fa8f8b1f3cb4e9558706dd6d64e15a347a1222521418a872a168890a),(22,2164326761,28,0x1120d1994614a64689525469112144c72916a4699130a949a4a8d0b626498aafb6b3af84bd79366d3c3c7591a666c5b1324f6d735f0b3265c3a2144908922d0b342a520c9935214a64689525469112145989316c4a99230a55194c8d1352645929f75b39f847cfa366d3c3c7551a566c9a9322eeb6b3f0ab163c3a2242909112b072c1a90a0c),(22,19399017,14,0x10a241a32a64b9ae4e9b71a64ec385ad1d84ee15b87617274d8f7c78e322c6948d522cc89932e4caaebcfb22c68ce13e22ebc38f1b364ccaebcfb42c70ce13e22ebc38fc0e34bc2bc78d1684491bd0654c5234589832a6291a2c4973cd0e3234c8b302240a54a8c8b1058712145834612a54a0c4b572dad64309d36b0e2e3cb87ac1a304c9626508922d0a1620a8d2224a858a),(22,50856297,28,0x11214aa8c88322c68949834a955bd6a7ac3e20eac79b3e76f5a9edc3ab1e6cf979af0edd7c7de1d1e78b312a4151a222e84fa56a7be3e7959b2ca8d0bb6b409c2ac58f2084889444852c1cb068ca5467607629385889d846cdd7044ec27578d163c75794f8d3e1c7f6c31173c844a2144493420d0b342a90614),(22,285737321,11,0x106144a9524ca646960e1ac4c962a3264d93375c27770af3f84f88b9d6254caf0e3c74e953b6c277b0af3f84f88b9e6458d2f0e3ec38d2f0af1e386a41852254645989518c0a10254a4d28966d3cea05e1b9640bc2fcb9f5a3cf1dbb567590370ac81a3e10efcf173eeb6b218512d30252a000f0531ac3e20efcb9feb9b90c278eab1e6c63428598951ac4c9054691125438511a3462429e80f8a7b73e5c3ab1ea870a9566d3cea05e1b5540bc2fcb9f5c3cf1dbafaa81d848b4a824b2001684b19e547c41e75503b0aa81c3e10efcf173fcda81d87ae6d4309e3aac79b1cc8d322c8851218d0a1520a4ca122a4689),(22,2164785513,12,0x54a9520c2dd6550c33e7ac1c367aa1ca468b9d0c43db872e28496a8c8b126244a908326a312ac4819232a8c294c8d1220a4c8ba13edad03f08fb369e1e3aa8d2b36a4cab1e2c822242909112b072c1a71214),(22,117440873,16,0x1061449f5a0513847cfa95101f1372e58aac381d70f1d3ea2a8143e15a74aac381d68f58386cf9f4fb431133eacd87563d50e523458c150a8cc9972aecf206e1d9340dc2fcd9f2eb879eadaba81d8754d03b0bf367cbd7f13407c21fcdb5430973cb479d1ca458d687120c68589b42a28a518952556af4e7aa3e20eac79b3e7a75ae2a8611f3fdd954309fbad550c23cf179d79e9f1ef0f1d16b072c1a706322cd0a15644d10a242615289524cdb9c590c375f1f3c3ebd39eb0f883ab1e6cfcffb5590c27eeb564308f2ef0f1d16b06ac1c706342858554645981424c4ab12684491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(22,2197815657,14,0x10a241a34654c687148d16c8d322c549d1685591320264cb952f3c1b3b0ba3cc8b1b644cd0f1b3664dd7074ec2f0f342c75a15383e938d2f0af1e345a112c08112952a32205961c4850612a54a944836ab6d64309b587171e1231891685081626a85aa348890a),(22,16803945,8,0x4185130231302050954a8c4a90485161c194a93126411125468511a346144a2d0a945030532244c82122a4c89),(22,17311849,12,0x152a548506843128102453224c48902c5654193518906254c91a142188822248488914b042c1c71214),(22,20981865,8,0x4185130231302050942955161c4851910344960e194a931264151a4448511a346144a2d0a945030532244c8293284889),(22,50341993,18,0x4a95062604626040a1189468dedb04c8c3d6d81184ded83c4616e7d99b2e79a1c6458a93a2d0ab22640a21222560c1c228d4645a460462109062112c8b1422c89b2206910a),(22,83896425,12,0x152a54830a84312810284b224c48902c5654193518906254c91a142188822248488914b042c1c71214),(22,2164271209,10,0x14a9528906843128102463428c48902c4e6419349890624cc91a142188824288488918a842a1c69112),(22,50858089,12,0x54a952141a10c4a040914c48b22440b15952685086220848a2242452c10b072c1a71214),(22,285739113,9,0x51a30a250862502060a951252c1c3043234885322c49a14205664a852aa322c90a32206890ea142188824288890a18a44291a65091),(22,2164787305,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214),(22,52430953,18,0x12a5418981189810284624ca36b06ce230cd44c0b494b81c0014c670f883b32e74fe0d9c461c1c388c2fce9f1e6e6ed826461db06c8c26e75cf230d6001a0a284e604a630eccd977c7c7bc3a7991626d081c28848a91a2560c1c228d4645a460462109062112c8b1422c89b2206910a),(22,85985385,12,0x54a906150862502050993256081ac4ca112c49916448816932a850862208892122284ac10b072c1a71214),(22,2166360169,10,0x52a54a241a10c4a040918d0a312240b1399260c9a4c4831266488da142188824288488918a842a1c69112),(22,117442665,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214),(22,318769257,18,0x12a54189811898102846251a36b06ce230bea9c46144c0b494a83c0014c670f8839dc15388c2fce8f3eccb9bdb04c8c3d6d81184ded83c4616e7d99b2e799162a4e8b42ac899028848a91a2560c1c228d4645a460462109062112c8b1422c89b2206910a),(22,2197817449,12,0x54a952141a10c4a040914c48b22440b15952685086220848a2242452c10b072c1a71214),(22,2432698473,9,0x51a346144a10c4a040c14d0a322440a93992a14aa2c8832266890ea142188824288890a18a44291a65091),(22,385876073,8,0x41851302313020509429352a4fc0b207c21f09cb230e05903e16e5c38f9f9e1391847e78103e10f9e139185b872e6cb312656a322cc4ab1264160e16b06a42848649894a94bc274c8c3ae139184be09903e16e5c38f9f857391847e06903e1c2b207c23c3b32e6cb312a4e9342cc49905438a2c183550b4448511852a251a32f09d3230ed84e4612f82640f85b970e3e7e15ce4611f81c40f870ac81f08f0eccb9b6458a93a2d0ab22640a2c183894c543940c14a46a91684889),(22,2264924265,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(22,134220265,28,0x44a34abeb9e0be12f6191a6265997273703714ec2c38dc239e1e1e35e1d3088512685908922d0ab420524c1a8c4ab12044cca8545913644091aa13e8d2e10c468ca6862a8dcb372a5c99fbad40fc23e8a68144e170689b83260822242909112b072c1a90a0c),(22,134226409,26,0x42832693126c4819233e750ad5beb21868b726dca972c41214194aa3e393120c6870a3a3041f163c7eb3f1449945a156840e14a175681f84824283263e397578861e3e3d09112a85aa1c2aa51af61899b8d4eba3c61a1c2bae782f85a952e84491644d20c28c8b322088512),(22,134283753,25,0x106152934a24c6870a545871214185950e1aa859a155e54aaf7be71785f1e3f5d79f1e385b2345aa44a92991a5839b1e3830b6dae6be16c58a17442893126c4a91852a5518931a1c295161c48506322c54732266894fa54a7d6fac9e17c78fcf6e7cb9626a8d0e99126525469a165c78e141d75b59f8570e183d11214a45a91a84889),(22,134742505,28,0x1128d2b1664eb8348e1787869d356a56d832961787471e9bc60c9b846f1ae0d617879e8d3a68ca2153676161c6e11cf0f0d787510a3049a1642248b42ad08148326a312ac4819232a8c294c8d1220a4c8ba1668cf7a7ed4310f2a76d52e2e650c2f0e963dc2188d19a34b4595430967878abc3ae0d383260822242909112b072c1a90a0c),(22,136315369,26,0x42832693126c4819233e8d19f5a6343890614dd3c45a24c6870a54587121418dcb173e4c82932366449949a166840e141b75b59f8568d183d09112a85aa1c2aa51af9e0d29876cf05309e9d9e0d1d8473e3c70fed9e0be12f3abe076292bc5af1a3cfe78622e39d1e3084491644d20c28c8b322088512),(22,167772649,26,0x4289329342cd081c29064d4a8c4a905870691a13ee2d3b7169d7478c2c3836b40f270ad1a3c821222521418a85aa1c2aa51af71a9db8d4eba3c61a1c2b9e0ba385a952e84491644d20c28c8b322088512),(22,402653673,25,0x41852a8b226c881a253e952a512b593430ae3c31a142c4c82a343a644a549a1620a8d141d6d67998570e183d11214a45a91a26a52af69b1e959e0c1d85b1e1c6191a2d9e0ba985b162e88512624d20c28c4ab12084491),(22,2281701865,17,0x49933a14aa8c8b2428c881a2432f2f10e852aa4c9db6781784f1c9ce8f184830a322cc89b2206892f1c3e952624c82a348890a1636a52af6191a6870b6b9e0be12f36bdc6c79a1c2d9e188b8d7274c12624d20c28c4ab12065089),(22,134228201,25,0x10614aa2c89b220689449945a156840e14a162e5d4206615438f1ab575081584f71434861e2ea10c278d2c1c72a5cea8550c279c9d2ae0d383860824283111214a4409a94a4678524611088512624d20c28c4ab12084491),(22,134744297,28,0x1128d2915f0491230d9d70448c274d4da59348c235e9d327f5c1723097c12448c2e0d3832604221449a1642248b42ad0814932a84fa10289c366da102709d35568655430957a74c9fb6840fc23e840a270b834e0c982088921222960e12b06ac1090a0c),(22,136317161,26,0x4299064d492c4c905870691a172a58ba840cc2a46992c7ab50d2c8612d75081386ea19430997875f163cb069ca9739a164309d7064b3a3ce0e182084889485062a1ca840aa946457cf0508c39e0d1185f1e387f323117cf0508c2e0e181084491644d20c28c8b322088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(22,167774441,28,0x44a34a45a955df1fd88c45c71ecf0448c2c899a9536938d2308d787473c3ce0d181088512685908922d0ab420524caa1420513878a102709aa10289c2e0d18208890a583909112b06ac1090a0c),(22,402655465,17,0x1264c4b30ac6b8284616458d302049a953b0a5616304611d3aca8e2308e74799163449810314a931264151a444950e145160c1a22a52af22d363cc8d22142244acf0388c2d8f0e10885323460b6782ea616c58b92624d20c28c4ab12065089),(22,2281703657,28,0x1128d29162cc9d70688c2f0f0d3a6abae4622ec4999932ac38d2308e78786bc3ae0d3832604221449a1642248b42ad0814932a8508144e1b36d081384e9ab575081584f71432861e2da10c274d1940fc43e840a270b834e0c98208890a583909112b06ac1090a0c),(22,134242537,8,0x1120c2b1624d95164611670d57b0d0e32345b3231176255893332702f160c16461c2c2c8c2730a8b2309a1e2e56149646116e0e383464c30204a4d2624d1126240caa16288d1a2d0a9052650911252a548366151644c91d526541850284b1225482c3890a0c),(22,136323305,26,0x10aa51915f3c14230e78344617c78e1fcc8c45f3c14230b8386042112459134830a322cc8812992684fae840cc35d0d2185f1e387eb4310fae840cc2e0e182084889542d21418a872a108890a),(22,138420457,16,0x10a54a8945a156044a2c183843234c899283264aa162189962548c499315081cd0e14aaaa18ae6942a861385cadaae8690c2a859aba840cc2f0e5c8621eb871e3aa0455a15c5734a154309cba8550c2b871e2e56a51e684d0c24dc992af0e1d5020c242831091128890a),(22,167780585,10,0x52a5129555954d0c256a5aaaf0e9eaaf0e9838dca97624498c6850b1099268574204e1215aba16270967478c09542d21418a872a1069112),(22,201335017,17,0x1264c29d51c59184754a8c4a9058712145838644b1675c0b2309d6854e30205224c9cf0f1cc2a2c8c238a302062a54625482c3890a2c1c30792542840ba552bc8b8d8f343890608b8d8f2418d0e393a60b6782e9616c58b94625510a24c48312665089),(22,402661609,26,0x10aa51919e0a1186cb53ac4c95cc8c45f0511230cec2c388c239d1e2b9e188bb8326042112459134830a322cc881299268574206612084889542d21418a872a108890a),(22,2281709801,26,0x10aa51915ec3132d0e15cc8c45e66781c4611ce8f3832e0e181084491644d20c28c8b32204a649a15d081986ba10270f15d0861327103f10fae840cc2e0e182084889542d21418a872a108890a),(22,234881257,12,0x152a41a972e42b6840cc2b87281028f2d1a76157430861a1840cc2a87291a2c52810619122c258912a424caa1420513867d5e28550c2578b684309d3eac78b44488212356856a16550c25882224550917879e1d302960e12b06ac1071214),(22,436207849,10,0x52a506926862b557f7534309d6e7cf372a5e8613430a81061a142c25891204e4cca1c57421848574184e19fed743f8569d3ee8f0dae8c43cc0c543909112a842a1669112),(22,2315256041,10,0x52a54b7593430b4285a95aa95623c1874e1ea95623c1874e186e55a142c5d891204e4cc9f712145a7561cb890a2d3ab0e3a3c6068c543a65d5d07e118a870f12a842a1669112),(22,2550137065,17,0x49930a4de69646158306c995133c0b230b22651910351254e7478d146040c2f1cb060d1e4950a102e954af22d363cc8d24182254acf02c8c22d20c10c8d182c51895a9ae782f84a312a5d10a24c48312665089)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(22,134228329,26,0x10a8d4af61a1c6264aedae78616a54bd7b8e8f353ad0e3132573c31173090614645908922c8832264a24ca4d0b342070a41a551895274aa70d2c8617c79c1838c4c9662558932046851a2aa6813853431268184e1e13409c271b962e74a93e1a40cc3c5c81984f708623866a2c8184e12ce8f3838e0c982084889485062a1c8890a),(22,134285673,28,0x4483468cc854951a155767193b0dd9a40446024262004258d7871e7cc5d7c7cf17b4e4c3c3c7591a442890e26a4699134a149a566b5d9c8088a0282a2008298d7871e7cbba3c62b5e7a7cbbc3c7550e3435899144ebcddb5ccdc2375cf11d2f26557b0e347c2bc7871cc8d0d6265997268851242248b42cd0a948326a42a5c2d8b8cda5b0977c79c18342a53234885122cc49b12a648c295468f0ae2e33655c25de9d7060cb22c55913344a8d2a746971a32ae17060d3d3a64b962b56b68b2a9e12c56a55a33ed5933f08f6e7de1e3274b56a53ed5533f08f6e7de1d3479b962a5c9a2242909112b072c1a90a0c),(22,134744425,28,0x448326a312ac4819230a5546459910344a859a36a051386d6902709a7878a9db5c5c81584f7086234668aa8144e17068abc3ae0c98208890a42444ac1cb068ca34acc9d70491c3ae0d2385e1e3434ecdc2964dc236d71ae0d6134f0f3d1a74ccd9d85871b8473c3c35e1d3088512685908922d0ab42090614),(22,136317289,26,0x10a24ca4d0b342070a508372a4fb8b4e8d7c7ee4310f2c7acf16a04e13ab06f08623272a5c590309c2b469d7064b3a3ce0e181242a50a52560d7064b3a3c60e49a972e5ec0b0f883f39ceb616e1cb9f5a3ce98b33ee7501f0877c7d68f3ae8c1e624cb2c38358992084491485062a1c2aa51af5e6e179a3e11b3178e5e347873f3b3c2a3b08e7478c4ecf0a8ec23b6cf11e2e84491644d20c28c8b322088512),(22,167774569,28,0x44852aa322cc881a2506a52624cad4a5c34b2185f1e7060d31265989520468708144e1e10c46a92c8144e12cf0f383460821222511214b072c1a328d2b52abbe3f9e0923859932e38f719e08e1644cd4e9b65271b846bc3a39e1e3088512685908922d0ab42090614),(22,402655593,25,0x41a552bda6c7991a2dae782985b162e9064dcf0a4dc235c9d4830c14625510a24c4831264624c85468dad99553c35f67931f0877a7cecdff6799c23db9f6a74b9e9b7bdc183b09feb6c18c2787b93a6191a6458a93a2d0ab22640952a4d0b1054691121438a42a351916274655ae19550c3c5af2185e9f3ab879ead5fde9f570ae1e7cf5ef739d5c2dc39feb6cd5c278bb93a6073234c8b15644c812a14a970b268614d030ac2b871e2c4f84311aa54aae2aa68612ae4e9626e0d18208890a48506291a84889),(22,2281703785,28,0x44a34abeb9e0be12f6191a6265997273703714ec2c38dc239e1e1e35e1d3088512685908922d0ab420524c1a8c4ab12044cca8545913644091aa13d01f151a4dcb15a8dcb372a4cb87bad40fc23e8a68144e170689b83260822242909112b072c1a90a0c),(22,134242665,16,0x106144a346ca6862a959e1e38dcb173a549d2ad340ac24f8ad0330f0862386ab4310f522ccd1a359655343096a551c1c34dcb172a4eb40c2b0a916e0e383464c0ca3469715a68617060d2916668d2e2b4d0c2e0c1a522cc9768589b42a90614154653234a4599442991324264c2a4a8d0aa8c8b302849895624c5b13284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(22,134291817,26,0x10a0d19546254587065cb8e4c1daef8ff1b66ce17461a9d2e79a1c4830a151ca4599135e4d72c7c41ebd75e1cf8f16c4c954226a44a966f4ece7c4dc38f3ee8f186a758995838e0c2b3b6d733b08e48336cf11e6a54a21125c8b226c8b128326944a9c2d8b8cda5b0977c79c18383263438906142cc4ab126648cf9f4d31f113a2dcab7265c39f89328f15e27060cb42cd0a9c295ab5b1573e2a2dc9b72a1cb96babc479214183d09112a85aa1c8890a),(22,134750569,28,0x44852aa322cc881a25420d1b36ab64d2c8612c69e1e3a56d52e2e650c2f0e963dc2188d19a5474595430bc3a54b3c3ce0d383260490a94a85292a85b13269e1e3058ad4936aadd9df58bc244600424220620258c7b70e7cbbc3a62cbc3af0c1e54685b132598952084491444852c1c328d2b1675c1a470bc3c74d5a95b616258471e9d858d1d84771b60ce17875f0e3c68ccec0ec585889d870b123b0b834647bc3a39e1e3088512685908922d0ab42090614),(22,136323433,18,0x4a9504e2f144db038bc2d8b302050f54a8c8b10587121418460d7aec8b135e7f39f133265c8af0e3e8d164409a932848891c2e8d4af2cb1f10baf2978e5e2cf8f48303d7af80f8a52f1cbc58f0e7dd1e31b67835876cf11ecf0c460b94645908922c8832266910a),(22,138420585,26,0x42a352249a93acbc3ae8c1eb33b479787368b1f0877a7de1e3b9e0a9785e1d303d60e382d8991856bcb2c7c42ebca5e3978b3e3c3d868718992b3b03b15ccf050ec2d4a9dcf0b0ec27078e7478c241852a4493673c182f0cece7c58179f0e3dd1e5838e186a745b13230aeb9e08e1d73c19c2675cf11dcf0c46120c6a54a1742248b220c8992832693120c4999233e9a63e2273e8b72adc99f2e1d09189328b42ad081c2942b4315d5a06617070c104852eaf11e188488f12a872a168890a),(22,167780713,26,0x4289329342cd081c2906a50a5529312654b3a3c60e54a9c34b2185f1e2ce0c1c6254811a1c5681386b40c270b83862ead02708f2084889485062a16a870aa946bdc6a76e353ae8f186870aeb9e08e16a54b91644d20c28c8b322088512),(22,201335145,20,0x4185624d99d6547178473c3cd0b1d685459caf71b1e6870b6b9e09616c58bb12ac4999c18c526754c1c5e11cf0f342cf0eb42a2ce57b8d8f34385b3c31177275895624cc986040952a52663438a870b6264b312a4e9342cc4990444851185468d19572e57d9e4c7c21de9f6a5cf1db9830aa7876c1e630b73e5cf393a61a1c1ca45996458a93a2d0ab22640951a349a162a4e8d1abc569a185c986870ea916668cce2b4d0c3736ade4f0ed5ce9e16e1cf9e7274c715a6861b8e4e985c7878e687148b325da1626d0a904448521222520c),(22,402661737,26,0x42832693126c4819233e7d34c7c44e8b72adc9970e7e251a4d0b15a3c5789c1832d0b342a40a50bab40cc241214183d09112a85aa1c2aa51af65a9d9d858c1d8473a3c618994224aeb9e0a616a54b91644d20c28c8b322088512),(22,2281709929,26,0x10a0c9a4c49b120648cfa698f889c49945a156840e14a15a060f878ad01f09cad0307c2e0e182090a0c2e1eb3f1449945a156840e14a175681f84824283038f42444aa16a870aa946bd86266e353ae8f313261a1c2bae782f85a952e84491644d20c28c8b322088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(22,167838057,28,0x44854a6529d06b71ad6d612e478af1091f3ebf1b5d5e12e3df1f7874f13542c6d6bd3a67b5ce6e1ae7c42550b5e1c68f3ef0e977478c2a1c68541a32a54db4f0c1dbcbcf8faaf0edd7c7de1d2e7948d163991a2626bca955cb1f107aebc38f163991a27b6b9a3859932e8449144289342cd0a94852aa4a9d5a0f19dad6113c67888971f3ebf1b677612e3df1f7874f32262cacebd5aa4af739d5c39cf888b2262db872a5cfbc3a3dd1e30c8b1a25064d2a556d3c3076f373e5e6bc3b75f1f787479e625499654685919f4a94f4c7c41e7b70e5c99654685dd6d64e1562c7a1222511214b072c1a90a0c),(22,402719081,25,0x106bd7af0a97cfac3e17c78d0a9658f885a2144a4af16bc68f0e7cb52854a4cf9edc39fe27c5c675b3878d73af09d5e7c38f54386c99fee6f9b84fd73ae7e1f73ae7c27e26b9d66e1299dd5ad8521418bcf871ea873a3c35c9d30a859a145aa6dae6a61292a5665e2ce7c4bc38f1639b1e6469b142c885122ec49b12a467cf9f0a57cf9c3e17c78d12a698f889a2242a8b726dca970e7c74a852a8d7aebc39fe27c5c675b3878cedaf09d5e7c3976458ad1afed6fab84fd73ae7e1f73ae7c27e26d9d6761299db5ab8521418bcf872ec8b3a3c55c9d30c899a243a65d6d6661194a9569e2ae7c4dc397265971e546970c1c8890a1ea45a91a84889),(22,2281767273,26,0x10a0d1954624c6870a54587121418547291aa4599135e4c9ae58f883d75e1c78d16c4c95a912a49626560d3830aedae6be16a54a1742248b226c8b1283264d28931a1c295161c485061662546b126648cfa3467a63e20f3db872e549a9323664499454996854e141b75b59f8568d183d09112a85aa1c8890a),(22,136839529,28,0x112941a32a54fe1a387c21f8ada3b08f7c79c18343948d522cc89932a4f18326e17a7469a333675871a5e11c36bcc5e3978d3f84eb9784bcc5e3978d0e3c5cd9d85871b8473c3c35e1d308449144289342cd081483264d4852991a254951a44485166240c8b230a55194c8d105264592a13eb4310fb369e1e3aa8d29322e95dd1f590c27eee93ac8616e1cf977878b3c3ae0d383260822242909112b072c1a90a0c),(22,168296809,28,0x11214aa8c8b322068941934a95a9b76a9018110908818809635e1cb9f1ef0e989af0edd7c7de1d1e78b312a4151a164685aa53df1fb90c43cb1ee10c46a955c56550c255e1d2cf0f383460821222511214b072c1a328d2b5b6092384f718348e1e36c11c278d4e9b62271b846bc3a39e1e3088512685908922d0ab42090614),(22,403177833,16,0x41853e7d2895ac80f8571e18d0a160ea8d0ea312ccff6b550c27cc2d3ab070c6850aa93236644a4a8d342cd0a941d75b5998570e19128a932d0a945a3068f9946cd2d2d40cc258e95a34b4610330962a6121418a872b1ea46aa34a4c8b152a5518966d3cea05e1b5540bc2fcb9f5c3cf1dadd3cc2b85f6152f0ae1e7cf5d9d854bc2dc3af1e7cbf36b05e1e6d758c2bcfae3c3ce98645863428547291aa4c8b646910a24264c98952159b4f3a81786e5902f0bf2e7d68f3c76add9d834bc2dc3af1e7cbf2c2c5e1e6e60bc27968f3a6151a14c891658386598549a16546853024758184830a312a345b13284491)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(22,2282226025,28,0x1128d2932a4f18326e17a7469a333675871a5e11c36bcebe22f3178e5e3438f173676161c6e11cf0f0d7874c221449a1642248b42ad081483264d46255890322c8c295465323441499164a84fad0c43e7d9b4f0f1d54694990eac78ba34b4595430967878abc3ae0d383260822242909112b072c1a90a0c),(22,140509545,11,0x4185364cda939e1e5838e2428c49b93075890323271a5e238bc471a58985438d2f0b020f0e143c7474a9d512145870f32206960e183494293326d75e1d79f3a3aa4ae3364bc3c6769784eb8306960e3890a0cce7c532566b985e1e335cbc2e0c1c485179f343178e0e5d8936240ccaaebc3cebe25e1cbaf3ec89b2206978e1a487d2a4c499054691125438511a34614cb1674b534309d393e7a63e20f3db872e7cc2428a8d0c543958f14c891320a4ca122a4689),(22,169869673,26,0x10a24ca4d0b342070a49a906a70d2c861bd727ac3e20eb479d3f7ae4f6e1d68f3a7cb989ef8ff1756861746079e624cb1120b0e0d9f52e2d3b7169d7478c21224161c1b75b5938568d1e2521418a85aa1c2aa51af5f3c111f0873f3b3c113b08e7478c6d9e08e12e84491644d20c28c8b322088512),(22,203424105,28,0x44a5460d19536b7193b0f1b56ce13c3e7bd3fc5b59d847bc3c766e15a6761db0acec25fdc2b3b09f1ef0f393a607291aa4599124e4c9b33aca8e2f08e7878e8d17c678258589332844ce9b85871b846bc3a8448e7878c1144289342cd0814852a6ce7878ec193538cd92f0f19da5e13b9e0b1785e1e7274c673e2cdc64bc380c7f9da5e13abcf876c78b96624d89032447d1a2c89905265091122c949832693126c4819222e859a3c5a9a18499de10c4668d6c964d0c259e1e26f0eb83260821222511214b072c1a90a0c),(22,404750697,26,0x42832693126c4819233e8d19e98f883cf9edc39f2e4c829323509199128d1ad3c5c569a186f573e25e1cfba3c6169d2e4da1620a4c941b75b5998568d188488f12a85aa1c2aa51af5f3c141f0873f3b3c143b08e7478c6d9e0a612e84491644d20c28c8b322088512),(22,2283798889,26,0x10a8d4af2cb1f10b932978e1b9e058f8458f9d9e070f8473a3c603a41851916a9b6782f84a322c5d08922c8832264a0c9a4c483126648cf9f4d31f113a3453407130cc6870a569a03e148506372c409a9325c68789328cc68708293234a5d6d67e15a35214183d09112a872a168890a),(22,234881385,12,0x152a54b9720c2bad40cc2b870ab50c43d68d1278ec184c2caa1867d73b0861522c6d73e2562c7b70edcfb7265c50930c89166244a909f3e7d5f5f547c256a7cfac3e12cf0f3d2a76a372cdca970e2cfd5a976ad4fb39d6c2c49b224dc3967e78b9f20460df950b8bad570bc30485dcae2147bdb5f570fb75aae13c7ed9d53f0fb6ceae13f7aeb5e5709e6e59b9f0e5c4c9a94b35952f0e772a5e13c885673e26e1cb92624cb0b422589022564c1a9528716ac5e144289166a5de9f2b538b56430b2245989520f0c1117438b7110786109112f0f1d1eb072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(22,436207977,26,0x10a7cf9f5a9263e2a4c48112653e7d61f0be3c5a93726dcb372a5c39f1b064c4a54ab593370d6eac9e13bf56b2784fd73a67e1bab4c7c21df1f3dad739f85b9f6e1cb932d49893685981821498936240a94ad56ead657095bab9d6c39dd5ad85b930e5cb50e2ec441d183cb4ea42830691996d661384644a3469342c549d1e2bc55a78ab9f15e5e7c3ba3cd0b17304da1520b4e945a306a122247aa16a870aa35ebd49a9067b9e06e148306b53a50aa1127ea4edb3c0ec23b6cf11e4830a21125c8b226c8b322088512),(22,2315256169,26,0x4289329342cd081c29064d4a8c4a905870691a13ee2d3b7169d7478c2c3836b40f270ad1a3c821222521418a85aa1c2aa51af71a9db8d4eba3c61a1c2b9e0ba385a952e84491644d20c28c8b322088512),(22,2550137193,25,0x10614aa2c89b2206894fa54a944e2b4d0c35ac9a18571e3031a142c4c82a343a644a549a1620a8d141d6d67998570e183d11214a45a91a26a52af69b1e959e0c1d85b1e1c6191a2d9e0ba985b162e88512624d20c28c4ab12084491),(22,134244457,25,0x41a5524678524611090614625510a24c4831264614aa2c883226689449945a156840e14a14a8d2a16550c33b2aa18689d0330bd3875b9f9d0c43db872e58a9a4d0c544e9a186a372cdca872e4e9509a056126e0d182090a0c44485291084889),(22,134752361,28,0x4495064d4625589032468508144e1a342a813868690270bc3c74a9ab575081584f71434861e2ea10c278d19a10289c2e0d383260821222511214b072c10328d29182489186ceb8224613a6b0a52230f185246134670491230b834e0c981088512685908922d0ab42090614),(22,136325225,26,0x4299064d2624d8903246850d20661ba840cc27ab50d2c8612d4aea13430937c58f1ca942c81984b3a3ce0e182084889485062a1ca840aa946457af9e040f8439fcc8c45d089113a46151c461108448e7478c11644d20c28c8b322088512),(22,138422377,25,0x10614aa2c89b220689449945a156840e14a1628690330dd4206613ca871ab575081584f71434861e2ea10c278d2c1c72a5cea8550c279c9d2ae0d383860824283111214a4409a94a4678524611088512624d20c28c4ab12084491),(22,167782505,26,0x429906854a5529312654b3a3c70c54a9c34b2185f1e2ce0c1c6254811a1420613878a102709ca10309c2e0e182084889485062a1ca840aa946bdc6a76e353ae8f186870aeb9e08e16a54b91644d20c28c8b322088512),(22,201336937,28,0x1128d2916675951c4611cf0f1de30a48c26675951c4611cf0f3c3ae0c981088512685908922d0ab4205254193498936240c91a1420513878a102b0994244856a142c815848212259e1e302511214b072c1090a0c),(22,402663529,26,0x4299064d2624d89032468508184e1e2840cc266840c270b83260821222521418a872a102aa51af22cb53ac4cceb2a388c239d1e6264c084224aeb9e0a616a54b91644d20c28c8b322088512),(22,2281711721,25,0x41852a8b226c881a25126516855a103852858a1a40cc375081984f2a1c6ad5d4205613dc50d21878ba84309e34b071ca9ed0aa185c9d2ae0d383860824283111214a4409a94a4678524611088512624d20c28c4ab12084491),(22,168298601,28,0x1128d291824891878c112309ac12448c2e0d181088512685908922d0ab420524caa1420513878a102709aa10289c2e0d18208890a583909112b06ac1090a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(22,403179625,9,0x51a312cc2b68409c2a040a5a34ec2a5a50c2184b56ca8590c259d1e5438d0a5020c4a94b0708646910a645890c6850a90992a14aa8c8b32206890ea14ad508185615c38f16e2840cc2a871a4448855a18d0aa1848222455c9d302921418a46a91065091),(22,2282227817,28,0x1128d29182489186ceb8224613a6ad6d8244613dc60c91878d702309d34670491230b834e0c981088512685908922d0ab420524caa142051386cdb4204e13a6ad5d4205613dc50ca1878b684309d3466840a270b834e0c98208890a583909112b06ac1090a0c),(22,140511337,28,0x44932a8694204e1d2840ac3c6942184d19d28409c2e0c98208890a583909112b06ac10320d198a46a910644d2930a92a3428431324e458cf0448c2c899acf0488c3c6781184d664622ec4999932b0b0d2308e78746b834e0c98108851242248b42090614),(22,169871465,26,0x42a352467822461115e467822461109061f7478c6d9e08e12e5191642248b220c899299260d4a572e4fb9d407c21df1f5a3ce9eb97b02c3e20f9d13ad85b872e7d68f3ae8f182cc4990587088da172a5c750309c2b469d2c7b8a10270ac1a72a5c590309c2b469d2ce8f383860821222521418a872a108890a),(22,203425897,28,0x112941a33148d5220c899126cceb2a388c239e1e3a373c12230b126664cea8e348c239e1e78746b83260421124510a24d0b3420524caa1420513878a102b099a10289c2e0c98208890a583909112b06ac1090a0c),(22,404752489,26,0x10a641932693126c48191a468514d0c565340c270ad1a74b93e2840cc2a4699ada50b2184b3a3ce0c982084889485062a1ca840aa9464678284611084491644d20c28c8b322088512),(22,2283800681,26,0x4299064d492c4c905870691a162e5d43c861ba840cc2a46963c66cd0ea04e13bc50d21878ba84309e32b069ca9468593430932ce8f3832e0e182084889485062a1ca840aa946457cf0207c21f323117cf0508c2e0e181084491644d20c28c8b322088512),(22,234883177,28,0x44a34a460922461af5f8c081f0873e4f6d70230979b852691846bc3a604221449a1642248b42ad0814932a8508144e1208890a583909112b06ac1090a0c),(22,436209769,26,0x4299064d0a9498932a62a57ab5d61f1075a3ce9faef8f9ecda590c39d0b1b873a1d5b09dfb3a16c27f3ba85b08f31c6772185d183c5d8932cc4a901a468508184e1abc50aa184aad3ab478dad42d8a8d0b2686127a50b2184a972ce8f182084889485062a1ca840aa9473c14470c8e33c08c33b0a8e2308e7478c084224ae78288e16a54b91644d20c28c8b322088512),(22,2315257961,28,0x1128d2916a54db29348c235e1d1c7b3c11230b2266910a113646149a461108853c3c35e1d3049a1642248b42ad0814932a8508144e1e28409c2691122157da15270957874c0a583909112b06ac1090a0c),(22,2550138985,8,0x106144af5da162b9e040f843e64622f6191a62649d7aed0b15cf0207c21f3c3117932b0b182308e1ac8d31324cc3020524d4625589032b072c1a90a0c254a931204d51a4448511a34614c543940c14c891052349a93284889),(22,136339561,26,0x10a8d4915f3c081f087cc8c45f3c11230b83260424185191642248b220c899293126526859a1038528574204e1ae840cc3c5742184e19ae8409c2e0c982090a0c89329342cd081c2942b431574623041214183d09112a842a168890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(22,167796841,26,0x4293126516855a1038528574204e12090a0c89328b42ad081c2942ba1027090485060f42444aa16a840aa946bdc6a7665c6a75d1e42244186870aeb9e08e16a54b91644d20c28c8b322088512),(22,402677865,16,0x106144b146840c270aa1654d57420661522ccd1a342681984995a54206158548b2ce0d1930a040ca34a8f15a686126a45b8306920c5220cb42cd0a94152a529162191a44289099326154645981424a850b62544313284491),(22,2281726057,8,0x1120c2b1624d95164611670d57b0d0e32345b3231176255893332702f160c16461c2c2c8c2730a8b2309a1e2e56149646116e0e383464c30204a4d2624d1126240caa16288d1a2d0a9052650911252a548366151644c91d526541850284b1225482c3890a0c),(22,169877609,26,0x42a9464678224611084491644d20c28c8b32204a649a15d0813848212375741384789542d21418a872a108890a),(22,203432041,28,0x112941a32948b5220c899126ccea8e2c8c239e1e3a2f3c12230b1266676161c4611cf0f383260421124510a24d0b34205254193498936240c91a146cd6a164d0c259e1e3a4eba102b0a91666b6942c8612cf0f383260821222511214b072c1090a0c),(22,404758633,26,0x10aa51919e0a118442112459134830a322cc881299268574206612084889542d21418a872a108890a),(22,2283806825,26,0x10aa51915f3c081f087cc8c45f3c14230b8386042112459134830a322cc8812992684fae8407c21eb4310fae840cc2e0e182084889542d21418a872a108890a),(22,171974761,26,0x10a8d4895252c1cb041c185644cc1a388c382889186e353a55f1f3c3b8cf02309c999e071185d1e1ce0e181090614a912a4a58396083830aeb9e08e16a54a1742248b226c881299268574204e12084889542d21418a872a108890a),(22,406855785,25,0x419532252a356b4d03b0bcea6861c07d31f1073ce4c1dad340ec35bc9a186b653430bf3a7cf57426761ae8793c27bdae84f09f7274c1726d0a905468a0ea15d081986d2e3ca8d0ea55d09a1849b834608242832644a546b4f15aae7c58179f0ee4e985c78b93685482a345075d5d06615c3860f444852916a4409a94a4678284611088512624d20c28c4ab12084491),(22,2285903977,25,0x106954af233c081f0880e906146256a6b9e0be128c4a97442893120c4991951265298d0e105468714a13ec2c38a8d0eae8407c21e95742686126e0d182090a0c893294c687082a3438a5d5d07e15c39214183d11214a44291684889),(22,234889321,12,0x152a41a972e42ba840cc2b87281028f1d85430813868610330aa1c2c52810619122c258912a4254983429546254998a556bfdc2c8613e778cd643097abc6772184bbc3a7aabc3b9d0b17873ba85b08ff73a16c27de1d2ef0f182cc4ab1264088ba1420513868d2e34a10c258af142686126ac78b4244856a15685954309520848bc3a59e1e302511214b072c1071214),(22,436215913,10,0x52a50695a4d0c555d4311d6e7db952e7a8613430a81061a142c25891204e4ccae8309c23150e12a842a1669112),(22,2315264105,10,0x14a944a555655343095a96aabc3a79608aaf0e9838dca97624498c6850b1099268574204e1215aba16270967478c09542d21418a872a1069112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(22,469770345,25,0x419532250a349a162a628d74c7c41f8ad3430d7426761ae8793c27bdae84f09f7274c1726d0b342a40a0ea1c5742186ad742a8612ae4e982090a0c99129516854b56a35cf8b8ad3430e07274c2f3e1c9976855a1620b8f141d5d06158570e183d11214a45a91026a5291c67811870512230d7f73c08c27dc9d2d9e188b981088512624d20c28c4ab12084491),(22,2348818537,28,0x11254193498936240c91a146cd14d0c559e1e6e58b933a56ba102b0a916668fb42a8617874ab83260821222511214b072c10328d291675c1d2309dcf0488c2c4999933aa38b2308e78785bc3ae0c981088512685908922d0ab42090614),(22,2550145129,26,0x42a35ea678283e1f73c07c2d4e95281ea6782ea616a54a17645908922c8832264a4cc9f5d060f8438c543a65741e66118a870f12a842a168890a),(22,503316585,13,0x4189224cc543858a852b8c2c2308ec292c8c22c970462210a5616304611d4b0591845926040c52a53e7ee99a3e13edcb87ae74cfc35ce99b875ae74f09d3f5a668f86b7531f09d5e7c3eb5ce7e16e7db872e3cb312a4e9342cc49b12ac0c10444950e542c5082926550a54aa312a4cb18a55ebdeb163e13e1e7e739a5e1d739cbc274fe66963e1cdd2c7c275b9f0e5ebe774ebe15e7cbaf0e3d8952cc4990485111214b070b58206119532250a35d0c2784998a35d31f107ae75d3c35ce99b875ae74f09d3f5a668f86b7531f09d6e7c39768589b42a40a0e9f5d050f843ac1c31112424665fae7c45d79f5c7969d5e1c72d183c52910a4589),(22,2382364777,28,0x1128d291375c1d2309de30348c3c6b81184e8d9bee0691846bc3a604221449a1642248b42ad0814932a8508144e19fc5080f8438bbada10c23eafb42a8612af0e98208890a583909112b06ac1090a0c),(22,2583691369,26,0x10615491c678118676781c4611ce8f1810906146459910644c949542150b44485118545910644c94ca1c5742186b5742c8612ce8f182090a0c5439508542d1121484889),(22,7593,14,0x42891a8d8c18c576ee14b06e11a7dc9d3261810687191a42248b42ac89962849306),(22,21929,18,0x448d46c60c62b76f02f15d727578d1e2cfb93664c3020d0e32348449168559132c51106),(22,71081,14,0x42891a8d7b0c1d88c4938dc4f4e8d38bc4ecd8b332578d5e2c7b63c7db17687191a42248b42ac89962849306),(22,529833,6,0x52ad4aa59a366b7fc2e8612e6de9f2a77843119a8c4a917060e1a3c411124c59214),(22,4199849,14,0x4289468c1a362de0c2a9e16e5cfb93ae4d98687191a523548b3224a93b1664d8fb3c0ec2e8f1c166d913355ed587c70f7d8347617c78d67828961c1c48ec2f8f1c7275d9a367f5cf05f097625589333264de71a5e15e3c68bb78178adaf3e3c5ddfb050ec27dd1e7070d393ae4db12ac49993084491a2d0ab226c08902849306),(22,33559977,6,0x52ad4aa70862a4c49917060e1a3c413164851112),(22,67114409,6,0x14a941a95ab549f3d48d177218ae795430bc3ae0c981e9871c3cdcf972a2589126413164449214),(22,2147489193,14,0x42891a8d8c18c56ef60e2f0dd727578d1e2dc9b3261810687191a42248b42ac89962849306),(22,15529,6,0x52a506a56a55aa50d26861ba8409c2ecc9be2e408c221b9f7060e5c7e26e7c79e345ca8962449904c5930e4851112),(22,23721,6,0x14a954ad06956a967169343099b36d0813878b502308840fc43de8d3aecc9b6e7dc183878d092e5589126412144c59112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(22,72873,14,0x10a246bd466c9d6f7cec2e4d993b79d886dd9369c98726cc9d5e347a11245a15644db173ed0e3234d8f162849306),(22,531625,14,0x44851a8d8bd81d8a4dd7274caf1a3cfb63cd8ba112608b220d0e3234d0a962451306),(22,2104489,6,0x52a552941ad5a7dd42e86152214991b721887be3e78b8970618912070d134c5930e4851112),(22,4201641,6,0x142954625499183468d9b362d5cf368617a7cf1cc954d0c3732b9e4309ed32b50c2f469c2eecf9a3a6ca939f56e50e2a8613856a3d38f4a9d3f6d081f847a91aa4419a3468553430dbca84d0c26af50f368613d79c1c7478d1b6e7cb95274ad50f268613ce0e39364dc1a33468deb9e550c375af2184ea91a79c1c7068a9352644181326959a9c38811864f0da04617a7c69d386cd527068c0862650896255893224130e4851112),(22,33561769,6,0x14ab52a94aa718dc8612a4e9312645c183868f104851316444930e),(22,67116201,14,0x44851a8d7b1f6071184460762bbae169d84eaf1a3cc1f6c5da1542248b226d0e363cc88162451306),(22,268442793,9,0x11a24685459136440916283aa52a95ab4fba8790c2a440db9e40fc23db9f3c5ca9344488262c90a261c19091),(22,2147490985,14,0x42891a8d8c0ec583089d86ed0c1c6e1a4e348c221c9b1ae4e991ed8f362e61810687191a42248b42ac89962849306),(22,87209,6,0x52ad520d6a552cd97860eb4caa9e17061e9d33667d67e21ef46bb1675d187664d9c3479b9f12c48952e4d3164851112),(22,545961,18,0x11235eb1477c18470dddf07cdc235c9d726cca11244c362e7db1e687191a68559102c51106),(22,4215977,18,0x44a346c51836e86154f0b72e7d48d522dc9d726d4881264c3438c8d152726c589327064d2f0bd3a35d9b1670d312ac4999b1664d8fb3c08c2e8f1c166d913355ede091646117832a11878c192309cd70508c2f4e1d359e091185d9a367f3c1723097625589332224c99379a59186ddb64689e0da4461746999336bcf8f1a2c45bb78178b05122f0c97020e2f1a3cf8b93850a17845b810e0e1a7275c9b625589332610892345a15644d8112051106),(22,33576105,18,0x448d46c57c18c58308918441f6c5cc3020d0e32348449168559132c51106),(22,67130537,18,0x448d46bd8b173ed702309d3223ec18470ddfb07cdc235c9b7274c986871b1e3ed8bb42a84491644d9102c51106),(22,2147505321,6,0x14ab52a906b52a966cd74204e1b6b408c22103f10f7a35d8b3a6f1693430bb3665c183868f092ac48932e412144c59112),(22,595113,6,0x15ab54a5527cfb9734bc2a44bd3a345c1bab5cfc375ab9f8548d16264dce2e6e192e04181a844b132d4e911ef8f9c3454b9e4c59214444930e),(22,4265129,25,0x10a246835f5cd74b0eb9ae761d735d4c3ae6b9d85f1e383f55f11d359af88d979326f38d2f0af1e345c9348c4bc7bd3a36f38b230af1e2c44b9a6978868b92bc6af163dc9d726cc1f6255893233edae83f08fa3629d0d327617c79a9d2eecd9a6870ad8b4f8f3b36d0a9c646899fbf4eae342a9e12a4cfd0762b6ba0ec23edf5424761a1850ec2f0e372a4df8f3ee8d1e2ee4eb93661488523548b424448e284a0d2a9264f0d1a5e1e2e68bc23dd9b1a2f8231087060e312a69893233edae83f08f9f6d741f847b93ae4d98522148d522d09112987242888906),(22,33625257,6,0x14aa41a552b569f3d48d17c6375186ea3118e2ec4e0c081e79b9f2e70d096244a934c5930e4851112),(22,67179689,18,0x112351af1a69c6e21bf6a89d87ed5f3b0b93664ec95e3578b1e39a1c6c78fa11245a156c5d9132c51106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(22,2147554473,19,0x10a3322c4ab54835a9549fedca9b85e9d1bddc99785d9b1775699f86eaf11bb37518948830a4cab362c79c347930e12c48952e98b242888906),(22,2626729,22,0x42897ac41a3bd18948832277c311130d8b9f687191a6441b1e2849306),(22,4723881,25,0x42891a0d1b0d0e15b0d0e3234d0a90a3777a3150762f30a0ec27b0b6ba308f2e7dc9d6871c9b2ac0818523548b52204c99379c6978578f1a2e4e071a461b7832691875c14230bd3874d6159a4617274daf3e3c6e0716461bbae169184eaf3e3ce34b230af1e345eb82e4612e224c9c2834bc2345e0a244617071c1a10e4eb9366189560410892238a1283427d74207e11ea46a9173eba103f08f523548b30414881351895624108922987242888906),(22,34084009,6,0x52ad4aa54e31b90c256a312a4530e7060e1a3c411124c59214),(22,67638441,14,0x428d128d8b9635c0e230884224e99c0ec583089d86efdbe07613ee4e991e8449822d0ab62ed0e363cc88142c49306),(22,268965033,6,0x52ad4ab548366e797430bf3e6f8c6e4309913721887d9b9e5d0c2fcf9d746dc1930c48952e68f104851316444930e),(22,2148013225,18,0x11a2518d6303b160c22761bbbe071b846b93a64798687191a6c787211245a156c5d9102859106),(22,37754025,14,0x10a251a306c50c629fb9d89b973fd60c1d84f616d6c611ea46a91620c3438c8d092a4e4c9bce34bc2bc78d175f044e230c95e3578b1e7f05d123097b172fba36f8f9e6a74d3438d4b95b16afbc3af8f9e38ccdb234ccbb12a4c457c0ec582489d85d1a3d2578d5e2c79fcf05d1c25eecd92bc58f3f81b8afdff33c0dc26cf2f3e3c6b53ad4bb43856dcb92bc68f3f8178afdfeb5c0bc274f2f3e3c5b336ccbb234c4a933084491a2d0ab226c08902849306),(22,71308457,14,0x4485064d89325238d2f0af1ef4e8d1671895624ccd8b3275c0e230bc3c35a153a730512230f182446139ae091184eb12ac499911264c938d2c8c2bc78d1622eddc1448dc234ffd8247617878e3936e4eb12ac499930c0811a3468d8bbde143184fb936e4e98522148d522da1c2a4ccd1685591320848892451306),(22,2151683241,8,0x42891a0c99379c69186de0c9a461d70508c2f4e1d359e159184d8f5c8c45d895624cc8dbce2c8c327048b230f7816461359e091185d9a36b9188bb12ac49995e3478b9326db834e4db126646de7164619382459185c1a726d89332bc68f166181023468b22641499523548b424448e284a0d0934e949ab51034b230f17204611e70e8d346c5b132b9188bb12ac4990a5518952749c1a624c81823427db5a07e11ea46a9164109112987242888906),(22,100668585,18,0x468946bc6fb044ec239a1c6c78fb62ed0a91644d9102859106),(22,2181043369,14,0x10a344b145913c1844ec2d0ab22644c3438c8d363cc88142c49306),(22,335549609,6,0x14a941a95ab4f9ea468bb9ec43d30e3cdcf972a2589126413164851112),(22,2214597801,14,0x44851a8d8fb0388c22303b160c22761bbf6071b846b93a647986c5da1542248b226d0e363cc88162451306),(22,15657,6,0x14ab569f4aa372a4df9b3f74f887a61c793072e413164851112),(22,23849,7,0x42891a8d8c18c576ee14b06e11a7dc9d3261810687191a42248b42ac89962849306),(22,73001,6,0x15a9549edcf95275ae9f11e1e5d2144c591124c39307),(22,531753,7,0x11a1468870f89b1ea379a1c646979f6c788b42a3db176440a162439306),(22,2104617,7,0x42891a31c3e2bf79a1c646991336bcf8f1cd8f362ec88162849306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(22,4201769,7,0x10a24683266eb81c3e13b9e070f84bd7d73c17c25d79f1ec4ab12666f38d1f0af1e364cdbabcf8f7275c9b62558933379c68f8578f1a6181023468d1387c563060e1f0986870f3234a4699a3bdaa8f86c3234d0e393074caf1a3db972a4e8b42ac8990424448e2849306),(22,33561897,14,0x10a246b145913c18c444c3438c8d3220d8f162849306),(22,67116329,6,0x52ad4aa419edcfd6ba7c4787a61c24ab1224cba60e412144c59112),(22,268442921,14,0x10a2468c70f8afd7685591336bcf8f0ed8bb63cc88162849306),(22,2147491113,7,0x10a2468c70f8a8d8c18387c2608b226bc68f1cd8f3438c8d362ec88162849306),(22,87337,7,0x42891a8d7b0c0f88c49347c4f4e8d2c7c4ecd8b32d8f495e3578b1e7db17687191a42248b42ac89962849306),(22,546089,6,0x14aa52a95ab4f9f3ae697854891a2e74313830c488f4c1cbbe3e78e1a2a413164449214),(22,4216105,7,0x10a24193265e781a3e1379e068f84bd7d73c17c25d79f1ec4ab126646c92c7c59e058f84de78163e12f5f5cf05f0975e7c7b12ac4999bcd2c7c2bc78d17264cbb6bcf8f726d895624cc8d938178aeaf3ee4e8f726d895624ccde6963e15e3c68b30c0811a3468cfdc7c47d48d522ccd1dedac7c2a46a916647b72e549d1685591320848892849306),(22,33576233,22,0x4289628b227831888986441a1c6469b172849306),(22,67130665,6,0x14aa41a942b4f9ea468b9d0c55a7795430bc3a79c19303db9f2e40e096244a934c593074449214),(22,2147505449,7,0x42891a8d8c18c56ef60b1f0dd727578d1e2dc9b3261810687191a42248b42ac89962849306),(22,595241,14,0x42891a31c3e2bcbcf8f6855b170ed0e3234d8f162849306),(22,4265257,6,0x4f9f0679a5e2a8f4e3d2a74fcfa4ecd3b267cd91522468ba75e957a7258994225d8b367cd152356e9d54f095a95eac962650897a34e9f38c4a91274ebd7a6fcd9f2a46add3aa9e12b5eabf3a7d895224cf5ebd69f9b3e72f5c7e74fdd3b8d6183264ced2e5e1cee9d7c26ee9da2f0b3364d79f1a2c8d1a3a6574f84a9342444b83260e1aba7c478b8f48511124c39307),(22,33625385,6,0x56a5527b73f5ae9f11e1ec4895265d2144c591124c39307),(22,67179817,6,0x15aa52a93d30e6e7ca93395ae9f11e4c387a60e5d1124851316),(22,2147554601,6,0x56a5520cf9ea468bad74f88f0f4c384b122549974c1d3164851112),(22,2626857,6,0x52a94ab4f9d7c43eb3e3c7cb9038693164c393074851112),(22,4724009,7,0x42891a0c9c0e347c2bc78dc0e2c7c2bc78b9381c68f8578f1b81c58f8578f166181023468cfdc7c47e7b73e5eeaf3fbdb58f85a973a3da1c523548b32568dd387c5e5a70f84f3937ada70f84bdb5e7dc9b1e75a1c646948d522ccb030d0a90424448e2849306),(22,34084137,6,0x52ad4aa70862a8c4a917060e1a3c413164449214),(22,67638569,7,0x46851a21c3e2bf5b670f84daf16bcf8f6c79b176440a162439306),(22,268965161,7,0x11a1448c70f8afd6d9c3e16468daf16bcf8f6c79b176440b142439306),(22,2148013353,6,0x15a7cf9d734bc2a448d175ae9f11e1e5d3164c393074851112),(22,37754153,7,0x42891a0c9c0e347c2bc78dc0e2c7c2bc78b9381c68f8578f1b81c58f8578f1661810234689c3e2b0c0f88c34387991ab6b247c2bc6af163db972a4e8b42ac8990424448e2849306),(22,71308585,6,0x10695462549d79f3e75cd2f08d175275f17d74ebe13e72e9f11e1e5d895624c811a13eeae74308f9f75b3a1847a91a2e7dd5ce8611f3eeb674308f523459820848894c393074851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(22,2151683369,6,0x41a551895275e7cf9d734bc2345cebe21e5d895624c811a13eb9d03f08f9f6ce81f847a91a2e7d73a07e11f3ed9d03f08f523459820848894c393074851112),(22,100668713,22,0x42891a31c3e2bf5b670f84daf16bcf8f6c787362e1d9102849306),(22,2181043497,14,0x10a246b145913c18c444c3438c8d363cc88162849306),(22,335549737,6,0x15a9569f4aa372a4cf97ad74f88b8f20792144c591124c39307),(22,2214597929,18,0x11a246a31bec0e1f0b63c39a1522c89b62e1d9102859106),(22,31785,6,0x52a506a56a55aa4ed26861a27409c2ecc9be27408c221b9f7060e1e3539f89b9f1e5ca8962449904c593074851112),(22,80937,6,0x14ab549edcf95ad74f88f0f2e4d3164c393074851112),(22,539689,7,0x44851a31c3e2bf7991a6871a153abcf8f1cd8f362ec88162451306),(22,4209705,16,0x10a25168559136044a129f4ebb12a46aeeaa68612ac4893a54eceb3b4be17e78ea112c4cb12a46e4ee348617060e3f3afcf1b35568f73a686132fcd9d6e55891265cfd79d340fc2c4893ba740fc35d895233a681f85891274ee9d33f0937e6cf1f9cfc56ae9da3f09a7e6df9e3e5c7a61c983a42888906),(22,33569833,6,0x52ad5a7d2a8dca933f74f887a61c793072e413164851112),(22,67124265,6,0x14ab569f4aa372a4cf97ad74f88b8f3c412144c591124c39307),(22,2147499049,22,0x42891a35e3e26c5e8d8a18387c381c40f84418687191a6c79a1542248b226d8bb2203c7072849306),(22,89129,7,0x10a246a35e6c9d6f7c7c2e4d993b78f886dd9369c98726cc9d5e347b438c8d363c7d08922d0ab226d8b962849306),(22,547881,7,0x44851a8d8c07c57a4dd7274caf1a7db1e1ed8ba112608b220d0e3234d0a962451306),(22,2120745,7,0x42891a8d8c07c57a4c9df0207c220caf1a7db1e1ed8ba112608b220d0e3234c89962849306),(22,4217897,6,0x142954625499183468d9b36345534309cc954d0c26a7d85221e9c1b3a1887b73e5ce9b2a4e7d5550c544eaa184b95a8f4e3d2a74fd13a07e11ea46a910668d1a154d0c344e813867550370d13a6861e689d0c26de9c3a35b9fa27c43cb95274a84f1513a68612ee4d937068cd1a3767daaa68616e5cfdb3a07e11e7548d7071c1a2a4d49910604d7933ae8118693834604313284497625589322413074851112),(22,33578025,7,0x10a246a36306111f0b62e61810687191a42248b42ac89962849306),(22,67132457,6,0x14ab52a9067d6a8f2a81b85e9d38786b73f39f8a75503f0ad3a35b9f1e24ab1224cba60e412144c59112),(22,268459049,7,0x448d0a8d7fb0bc7c2d8f1f68548b22746bc9fb0207c2210895e34fb63cd0a91644c7b62ec88122c51306),(22,2147507241,7,0x42891a8d8c07c583088f86ed0c1a3e1a4d207c221c9b1ae4e996c787b62e61810687191a42248b42ac89962849306),(22,597033,14,0x10a2468c70f89b17bcbcf8f0ed0e3234d8f162849306),(22,2169897,14,0x1121468c70f89b17bcbcf8f0ed0e3234d8f162451306),(22,4267049,6,0x4f9f06ad4a53b8b9b85f1e356599b626499c2f26c9a462a571d1e7070d1836c49886264a91a8f4e3d2a768d9b0ecd1b26a4cd1a3bd0aa785b972a4d49930848a91024f8da75e957a726e9d53708d7e750896264d9f34548d5ba7553c256a57ab75b39f85e8d3a7ce312a449d3af5e9bf367ca91ab74eaa784ad7aafce9f62548933d7af5a7e6cf9cbd71f9d3f74ee35864b83344f884b81060e1aba7c478b8f48511124c39307),(22,33627177,6,0x15a9549edcf95275ae9f11e1e5d2144c591124c39307),(22,67181609,18,0x46891a8c6387c4d8f575e7c78e22d0ab226d8b872859106),(22,268508201,14,0x46851231c3e2bf5da15644cdaf3e3c3b62ed8f142459306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(22,2147556393,6,0x52ad520d2ad527dd3aa6e17a746dd3e21e9871c3c6930712c48952e4d3164851112),(22,2628649,22,0x42891af6e3e28cbc70f6c5cfb438c8d32201db1e2849306),(22,4725801,17,0x468d0a2499379c68f8578f1ac4a99c0e207c326eeb85a4613abcfb12a6578d1e2301f16b81c3e16a54bc9babcfb93ac4a995e347986040a121c1ea5093269547070d0d10618992b26a599366bae4622ef4f9b1a74e547070c0862658952090a2224987260e19089),(22,34085929,6,0x52ad4aa54e31b90c256a312a4530e7060e1a3c411124c59214),(22,67640361,7,0x46851a21c3e26c7afdfb5b387c27578d36bcfb63c3db176440a162439306),(22,268966953,7,0x46851231c3e26c7afdae9c3e16854eaf1abcfb63c3db176440b142439306),(22,2148015145,6,0x15a954ad74eba184f31225485d3ae7e11e5d2144c591124c39307),(22,6298665,9,0x468d12151a36191ac28387c36d098f86da18530e16d07617878e175e7c7b93aa46b936c8d185220c93a361a1c646948d522181832c89902450707a13e8d8a1a4d0c33dd9f366948826a4c8da774e9a1849ce8622e3e7d19fbd09a18689d3430d13a06e17e75d9a365cf9352646dd44e8611f467db3a07e11ea46935264418208892428987260e19091),(22,35658793,6,0x52ad4aa52e31b90c24e931264530e7060e1a3c412144c59112),(22,69213225,7,0x46851231c3e26c7afdae9c3e16870eaf1abcfb63c3db176440b142439306),(22,270539817,7,0x11a2468470f89b1ebf6ba70f84eaf1abcfb63c3db1764409162839306),(22,2149588009,6,0x15a952ad74eba184f31224c85d3ae7e11e5d1124c592144c39307),(22,37755945,21,0x44851a341a3baa70f84e1f179b9c3e13c7771f11fded547c3bdae8f84eaf1abcf8f6e5c989b040f884603e2317578d6a7579f1ed4bb126844911c1da1c6840914a1067cfa1540dc2f4e9f52206dd3aa8619d0c45c7cf9f42a81b85e9d3e36ea274308fa57b1b9e4309e70709b83420c09214989362408a61c983a22490a06),(22,71310377,6,0x41932693126c48191b42bceba04612ec4ab1264295462549d47071895624c818104684fa2740fc23e8e5426861a3634ca84309c2a6c9a932367ce81e4611ea46889f44e81f847d1a33e8553430b72e7eea274308f2a4d4991b3ed9d03f08f523441820848894c393074851112),(22,272636969,6,0x41932693126c48191b42bceba04612ec4ab1264295462549d270698932060411a13e89d03f08fa3474a15430cf7a7d68f3a549a932367ce81e4611ea46889f44e81f847d1a33e8553430b72e7eea274308f2a4d4991b3ed9d03f08f523441820848894c393074449214),(22,2151685161,13,0x42891a35e3e2bcec579c68f868d1644c82932848893c5d78f1c1ca12834aa312a4ebae6e2d675cdc27675f10f2ec4ab126c4c9023428d1b3614887a70e9527468d0ae2a27550c25e8553430d13b0861ca89d0c268bad1ef4e1d2a4d48830a4c9042444a61c983a42888906),(22,100670505,14,0x44851a8d7fb044ec27da1522c89b62ed0e363cc88162451306),(22,301997097,14,0x42891a8d7fb044ec27da1522c89b62ec8d363cc88162849306),(22,2181045289,14,0x10a344b145913c1844ec2d0ab22644c3438c8d363cc88142c49306),(22,335551529,18,0x11a246a31bec0e1f0b63c39a1522c89b62e1d9102859106),(22,2214599721,7,0x11a14689f5e70f868fd81c3e122c89b62ec880f6c78a162439306),(22,2415926313,7,0x11a24685f5e70f868fd81c3e122c89b62ec880f6c789162839306),(22,611369,18,0x11235e8d72c5ab040f88439126cc9dbb7be68f846f9bb03e182e48b91264e9893bdb58f844af1abc58f0ed8b9f6c79a1c6469a152c51106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(22,4281385,25,0x42891a0d7d735d2c3ae6b8f875cd7530eb9b2be17060e0fb7ae6b97845b93074d5dd735cdc235c9d7260d979326f34b1f0af1e345c9348c4bc7bd3a36f2c81f0af1e2c44b9a6978868b92bc6af163dc9d726cc1f6255893233edae83f08fa3629bb36dcb9a6870ad8aaf4eb72ed0a9c646899fbf40f8adae81f08f3f7e8b72adc99fb76db933ee8d1e2ee4eb93661488523548b4244487284a0d2a95e7ae5e2766c5cebe21f3b8d2f85c18fa7c43df1e3e5ce312a69893233eba273f08f9f5d139f847b93ae4d98522148d522d09112983a42888906),(22,33641513,6,0x14aa41a552b4f9ea468badc6344f8689f118e27c4e0c083c3db9f2e70d096244a934c593074851112),(22,67195945,7,0x42891a8d793f5e68f846fd7963e116844b4392578d422578b1e7db1e22d0ab226d8b962849306),(22,2147570729,26,0x10a3322c4ab54ad4aa419fecea9b85e9d1bdce99785d9b175ce99f86b9f11bb344f8948830a4cab362c7896244a932e9839c3c98b242888906),(22,2642985,6,0x52a552b569f3e75cd2f0a912345cebe21e983977c7cf1c34412144449316),(22,4740137,11,0x10624685264d8b179a58f8578f38686b12a6702c81f0c9bbae169184eb12a6578d5e7c788c0bc580f8b5c0b1f0b52a5cdc9bae4eb12a6578d5e7c79860409072942a49a5524b81070d0d6264a9893524b881a461aeb9188bbd3e75c1810718951ac4c9044493074850311a346cd8b33e1322498307563dd9f3668ec4bba50aa184e4fb6840bc3cdb42184dbd387eda310f3a983a22419a1430a44291a5482122a4c89),(22,34100265,6,0x54a552941adc633a184b8970618912070d154c593074449214),(22,67654697,7,0x428d128d8b9635c081f0884224e99c07c583088f86efdbe03e13ee4e9942247986871b1e22d0ab62ec88142c49306),(22,268981289,6,0x52ad52b5283667797430bf3e6f8c6743099133a1887d99de5d0c2fcf9d746dc193068f312254b9048513164449307),(22,2148029481,7,0x44851a8d8c07c583088f86eef81a3e11ae4eb93665b1e1ed8ba112608b220d0e3234d0a962451306),(22,37770281,6,0x50a55189526460d1a74a9cedae861ae7690c2fcf1f9ea46bb3e2e74310f3668b95ab52aceeae861b67710c2fcf1f9ea45bd3e3674310f3a70be2aa68619f3d48d16dcfce8621e5ca93a34e953a27550c344eba185f9f3ae8f38386cd172b56a55a274d0c344eba185f9f36f0f1d7068e17a154d0c38d13a184b95273eb9d03f08f523548b10604d7a55389d7430b83070d4ebe2a5f4ed2f85f9e34fcd9f1e84497625589322412144449307),(22,71324713,7,0x4289468c1a361a1cdf0a07c2614883225b972a4e4d89325234b1f0af1ef4e8d1671895624ccd8b3275c081f0ea4622e34eb42a7304881f0e78244612ec4ab126644499324d2c81f0af1e34588af80f8a4af1abc58f3fae782584bb93ae4db12ac49993084491a2d0ab226c08902849306),(22,2151699497,6,0x1064c993498936240c8d1742bae4622ec4ab1264295462549d270698932060411a13e8d9ae86d0c395742184d1b26a4c8da2740fc23e8d9b0ecd1b26a4ca91a2e7a07e21ea46a916227d1a342a9a18689d3430d744e861365ca9352646d13a07e11f468d0aa68619d340bc344eaa186da274309d7668d97a2740fc23ca93526548d173eb9d03f08f523548b106082122253074851112),(22,100684841,28,0x44a55ab52a98cef21853076e7cab1224cb9e20889262c1a3342c90314)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(22,2181059625,6,0x14aa41a5528718d0861e10c421c182070d096244a934c593074851112),(22,335565865,6,0x14ab52a906b4f9ea468b9dec43cf373e983892ac48932e413164851112),(22,2214614057,7,0x428d128d8fb0207c22301f160c223e1bbf6068f846b93a647986871b1e4225a1522c89b62ec88142c49306),(22,2692137,6,0x14aa569f3af887d67c78f9738693164c393074851112),(22,4789289,29,0x11a3448470f8a8c1d6d387c2a468933a9d888b52a5efbc91c3e17468df9b9c3e13eba870f85a957e7cbf491c3e17468c3c387a4af176edd743aa61e2dae8c2731b6ba309552210917260d19b6bc46d78b12bc6af3e3c9141c1e7cfa8f4e3d2a34fd7bd7b4cae9f09a3856d6574ed6134fcd9f9d7c57b4ba75f09c2afcf97af73d8b2ba77b09abad9cfc2f469c2b74f88bbf3e787a22490a261c98386),(22,34149417,14,0x42891a31c3e2bcbcf8f6855b170ed0e3234d8f162849306),(22,67703849,7,0x10a3448c70f8afd6d9c3e136bc5af3e3db1e6c5cb141c49306),(22,269030441,7,0x46851231c3e2bf5b670f8591a36bc5af3e3db1e6c5cb142439306),(22,2148078633,6,0x15a7cf9d734bc2a448d175ae9f11e1e5d3164c393074851112),(22,37819433,6,0x4f9f3cd2f1547a71e953b49d9a764cda9123459faf5ee9d54f0b122549d7a74a9dcba7715c271f9d3668895ab52adaba7693c269f9b3a708dd3aa9e16244a933f5ebdd3aa9e16244a93a77278aabf3ac4a9126fcd9f3d7af4ebe2d2e9d7c2572ba76b0dd5ce7e1762cd93386ad5cba771ac271f9d34fcd9fba7c478b8f48511124c39307),(22,71373865,6,0x13e7c19e6978aa3d38f4abd3274fcf9269189134b230aa6964619cd2c8c25ca98115d744d2f0977a54ebb32ec99f36454891a2ebd7ba7553c2c4895274ebd3b974ee2b84e3f3ac4c9b2a472ba74f0d4fb2ba7c271895224cfde9d7c5a5d3af84ac1cae9d7c3a6574f84a89cae9d7c2c4a912672e7d74ee6138fcebf367cbd7cae9dec24e9e574e9e126fcd9fba7c45cf0f4c393074851112),(22,2151748649,25,0x10a2468d064c938d2c7c2bc78d1724e3481f0af1e34e2c81f0af1e2c44bbce2c7c22e4af1abc58f7275c9b30c4ab126468d8de8387c372864e1f0ba3679a9d2f6d740f86dae8670b53a5edae83b0ba3ce4e9b1e69a1c2b637a0e1f0daa19387c2f0e9e666cbdb5d0ce1b6ba0ec2f0f1db6ba07c2ccb9b1ed0a9c64689d03e2b6ba07c23e83b15b5d07611f6e8798530bc38dca937468f177275c9b30a44291aa45a12224707284a0d2af527ae5e2766c5cebe21e70bb12a69893233edae73f08f523548b42444a61c983a42888906),(22,100733993,6,0x15aa52a93d30e6e7ca93395ae9f11e4c387a60e5d1124851316),(22,2181108777,6,0x56a5520cf9ea468bad74f88f0f4c384b122549974c1d3164851112),(22,335615017,6,0x56a5527a61cdcf95275ae9f11e4c387a60e5d2144449316),(22,2214663209,6,0x15a7cfb9e34bc2a448d175ae9f1171e793164c393074851112),(22,6820905,6,0x142950a925c084225c193860d118366ccfad0c43e7ab1ea468b3a6e7d13a07e11ea46a916a44199f3d48d177513a1847cfa2740fc23d48d522cccfae740fc23d48d522d49910604c99326cd940d2c8c374e8118479d36345c99379e34b230dd3bc4611e79c1c706868b3021899422489048511124c39307),(22,36181033,6,0x52a94ab4f9d7c43eb3e3c7cb9038693164c393074851112),(22,69735465,7,0x46851231c3e2bf5b670f84daf16bcf8f6c799106c5cb142439306),(22,2150110249,6,0x569f3e75cd2f0a912345cebe21e5d3164c393074851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(22,38278185,6,0x41a9429549327da0d2f0dd44e6e11ef4e8d16e041c3460ad49f3e7d59d734bc25cfcf7a7ce8d175eac9bad9cbc2fcd8b7a34e9f9d7c574ee2f85f9d3e5ebd57e74fdd3e22e7879c6254811a13e7a91a2ed5d3b48613572188f0f9f3d48d177513a1847de9ea45dd3bc8611e79c1c706841820848894c393074449214),(22,71832617,21,0x42891a341a3630a184b0985220c89df0487c2d4ba11245a1c6840707284a0d0ca8550c39513a184bcf9d03c8c23d48d522c46542a861ca89d0c25e7d73a07e11ea46a91620c1013424c99350d2f136696461f4d2c8c27cddd39a4611ef4e9c1a2c431326189042248a61c983a42888906),(22,273159209,7,0x10a24683468d8de8387c33db9f2f6d743386dae81f0b52e76dae83b0ba3ce4e9b1e6948d522cc95a356da0e1f09db55d070f84dbcb9c3e1a19387c2fcebf367cf17b6bcfdb5d0de15e7dc9d363d91a523548b32d0a90a3470a0e1f0e16d74611ee4db93aa46a91664ab020628d1685482932a46a916204c99271a58f8578f1a2e49c6903e15e3c69c5903e15e3c5889324e34b1f0af1e345c938d207c2bc78d38b207c2bc78b1061810422488e2849306),(22,2152207401,6,0x106855de8550c25689d7430979f3a0791847a91622aef42a8612b44eba184bcfae740fc23d48b106080993264d4625589032345d093664d5a881a59186e9d02308f387469b16c4cae4622ec4a90a9264d2a8e0e1a1a2d8992b51c1c625481810844914c393074851112),(22,101192745,6,0x52ad52b6374e8613cc48952e412144c591124c39307),(22,302519337,6,0x52ad52b6374e8613cc48952e412144c591124c39307),(22,2181567529,6,0x52a95b19d7430a60e5d8912a411124c59214),(22,336073769,7,0x42891a351fb0387c245a156c5d9106c78b0e2849306),(22,2215121961,6,0x15ab5d3bcbe13c5d3164c393074851112),(22,2416448553,6,0x15ab5d3bcbe13c5d3164c393074851112),(22,104862761,6,0x41a551895275e7cfee75cbc39ceb9784d8b3f3af8aa5d3b8be17e78e3f3a7c7976255893204684f9ea468ba774e9a1849ce8622e3e7cf52345dd44e8611f527dd5ce8611ea4595707041820848894c393074449214),(22,2185237545,6,0x10695462549d79f3e75cd2f08d173af887976255893204684f9ea468ba774e9a1849ce8622e3e7cf52345dd44e8611f4af4f522ee7b10f3ce0e13706841820848894c393074851112),(22,339743785,6,0x14295462549919f3d034b070d79d734bc25d895624c8a912345d3aec4a91ba74d0c2c48939d0c50689f1573a07e1522c409313af89895624c8d3fae9d7c2c4a91fb2ba7c24df9d7e6cf97b9ec54ee9de4f0937e6df973e7879048511124c39307),(22,2218791977,9,0x11a34289468ee3e2dedac7c2bc6af163db972a4e8b42ac89902848707a13e7a91a2ee5d3b88613972188f0f9f3d48d177513a1847d1a33eb9d03f08f522ca9352644182090a2224987260e19091),(22,369103913,6,0x14ab52a93d30e6e7ca93ad74f88f261c3d3072e412144449316),(22,2248152105,18,0x11a246a31b044e1f0b63c39a1522c89b62e1d9102859106),(22,2483033129,6,0x569f3ee78d2f0a912345dcf621e793164c393074851112),(22,1052073,6,0x132952994a0d9a2f4a9d52644b830c4890386898d4c5930e4831112),(22,1058217,12,0x428d1a8d8c18c56f0a582f08b4225c9b32608b220c8d32265961c1c49206),(22,1066409,6,0x14a9528366ccfa371e553430ed5bc8612e79e9c2a36b4310f767cebb166f8693430bb3666651b36de9f3b79d9f7478d95522c6b838e0c9812c4890344d3164831112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(22,1115561,12,0x10a346bd064c99b69c983abc7bb362cc91a36ee3930e4e9b522cca12224fdbbb3ebd882c48a91267ceb1182a2db173a6df1f5c3cf2c38c8d3226b06961c49206),(22,1574313,12,0x10a346b1068d1df0615c375b9f2e55c9d322706315d6255c9d3244c3220c8d16587160d1c49206),(22,3147177,12,0x10a346a3624c9b78178978f3ee4d99168449822c883234c8996587160d1c49206),(22,5244329,6,0x132641a526959b3ae0697875c1a2f0bc3c3ce98766cd312a2d8992726970d205e1e1c40dc35dd9fd735d0c25ce9b7060d312a2d899624c811a3668bd2a768db9dd5681b85e1d3d46b57136aa07e16e7cb955a7479b522dc1a2660829328488938351124c3920c),(22,34604457,6,0x132952994b84313122e0c10386898d4c5930e4831112),(22,68158889,12,0x428d1a8c99376beb85e5e15e3cfeb9e05e1726cb9d625459942248b220c8996587160d1c49206),(22,269485481,12,0x428d1a8c9935f5cf05f097c2f38bc2f8f3b36bc79fb78178978f3ee4d98625459942248b220c8d32265960d1c49206),(22,2148533673,12,0x428d1a8d893758957275c9b328449822c882c38c8d3226b06961c49206),(22,1060009,12,0x428d1a8d8936f0bf150fb0b61cf0a18c25d71e727479f726d895328449822c883234c8996582161c1c49206),(22,1068201,6,0x52a54a0d9b34664c553408c2e34811878d902309e2e81f8878839314887a70695767ce9b98a46a910644c198e0e3810e0c8930c4890344d3164831112),(22,1576105,12,0x10a3469362863151c28615c255c9d32c882122604ac10b0e3234b06961c49206),(22,3148969,6,0x4ca5320d2624c8a912348084c591124c3920c),(22,5246121,6,0x4c99320d9b35e96ae34461c1adc7918479e34c4813d48c45cdbd3ef4a9da5c348c2f4e99a4e0d3820e0c9822a4488383530e444920c),(22,34606249,6,0x4ca5320d2624c8a912348084c591124c3920c),(22,68160681,6,0x4ca5320d2624c8a912348084c3920c4c59112),(22,269487273,6,0x4ca5320d2624c8a912348084c591124c3920c),(22,2148535465,6,0x4ca5320d2624c8a912348084c591124c3920c),(22,1074345,12,0x10a351b162c2c3820cdb93d678318561ccf0c45c41bb76ef2f160fac5e1f3ac0bc27b07d62f0bc3c735cf02f0971ec4ab93a7c5b93664c21124591064699132c49206),(22,1582249,12,0x11a146b1064c9c2860bc2e4d8b5870c91a3470a18570b93a55c9b522d61c328488930c8d32205892c1039206),(22,5252265,6,0x132641b3664d2a5aba81185895767c81aa4c483b344c59b3b498936240c91a146cd99f45e953f5a1887a91674d9320848a9322693820e0d1810711124c3920c),(22,34612393,6,0x14a94c994b8431312241c181070d134c5930e4831112),(22,68166825,12,0x10a346a3624c9c2860bc22dc9d726cca112608b220b042c38c89961c49206),(22,269493417,12,0x428d1a8d893270a182f08b726cca112608b220b043234c89961c49206),(22,2148541609,12,0x10a346a363063149c2860bc22dc9b4224c9822c883234c8996582161c1c49206),(22,5260457,6,0x1064c9b3664d2a55d7231176255d9f206a93120ecd13166cec9a54b034b230de696461c1d2c8c2c4aaf3e3dc1c3aecd9a2749c1a624c80b30206d2624189332468d1b3668cc993d03f10f522de9f107262910f4e0d2a74dd199328553430d742a861522dc1a36f4e9c1b31c1c523441530409cc522148d3284889444920c),(22,34620585,6,0x52a54a0cc99c349a186b71a430f15a6861e36ad0c25cf3b3f5a18879b522ce0d99c2188e291a2263838e041812c4890344d3164831112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(22,68175017,8,0x10a246a3264ddafae059185c9b7260feb9e05e1726cb9d625459942248b220c8996587160d184a95283328f09a0461e2b408c26cab8307148d522d49912c48902698b241888906),(22,269501609,6,0x52a54a0a6862b3c349a184c97b33e8d6aa6861c1b56f2184f172aa440dad0c43cebb3eeccbb166c4c199468553430dba1540dc3cd742184eba3d5d081f8479b6e7cb95522c6b810e0c8930c4890344d3164831112),(22,2148549801,12,0x11a151b16161c11264e05e293850c178561c1a3c5b936664c9bac4ab93a2dc9b32b06ac382108930c8d11644d9102459206),(22,101713065,6,0x4ca5320d2624c8a912348084c3920c4c59112),(22,2182087849,6,0x4ca5320d2624c8a912348084c591124c3920c),(22,336594089,6,0x4ca5320d262408a9122098d4c5930e444920c),(22,2215642281,6,0x4ca5320d2624c8a912348084c3920c4c59112),(22,1060137,7,0x428d1a251b18318ade17e25e3cfb93ae4d993045910587191a644c60e2c49306),(22,1068329,7,0x10a246a362c57b7ae783784d979af4ee0e2c3e17c79e9d1edcb9f5834e312a66df59e0de13780f8a4e0c183e1c1f587c2f0f39367189532bc68f6e5cfe0c627871c993a6108922c883234c89961849306),(22,1117481,6,0x4ca54a6569d7bb9dc6b0bb36f4e9f1e5ebcfdae9cfc23cbbe3e79307386898d4c5930e444920c),(22,1576233,7,0x1121468d620d1a3830a8f85b9732544c9bae4eb12a6508922619106468b2c38b068e2431306),(22,3149097,7,0x42891a351b1266db5e7c7b93ae4d994224c11644161c64699135834b0e1849306),(22,5246249,19,0x44851a35883468e0c2a3e16e5cc9513831898992261910587160d1c1d91a243264c83468d97a7554f136aa6861dd54d0c27cdceaa06e19d540fc23db9f2ef4eb8346081552644d29f5f59d73f0971f65e9d766cf9a6241895626508922706a61c983a22490606),(22,34606377,6,0x4ca54a652e10c4c48b83041307386898d4c5930e4831112),(22,68160809,6,0x4c994a941a35fd5534309f9d540dc33aa81f847b73e5de9d2aa4c8962448134c58e0d4c39307444920c),(22,269487401,7,0x10a2468d464d7b7ae783784d979bae178f84eb72ebc79fb785ec0f8578f3ee4d986254ca1124591064699132cb068e1849306),(22,2148535593,6,0x4ca54a65283668bd2a7549912e0c312241307386898d4c5930e4831112),(22,1074473,7,0x10a344a362c57c1c587c2f8f3d3a7ed363dae783985b1e6e7dc9d365d895386701f15bcf0607c26eddb5e2cfb936647db6e7f3c311b2e6108922c883234c898c2c49306),(22,1123625,7,0x1123428d7af58e1f0af1edcb9fb77ec417225c913277a1f11836f8fae1ed8b9e587191a644cb121c31306),(22,1582377,7,0x44851a358834706151f0b72e544e0c62bbbe0c0f85b973ee4db93ac4a994224898587191a6440b0e2431306),(22,3155241,7,0x10a2468d46c60c62b7852c17845a112e4d993045910587191a644cb0e1849306),(22,5252393,7,0x448d0afdfbfe74f0f85d1a37e0f88c1d3d2e4c1cf0bc7c2c4811764cc9ba3bdea8f84ad1644371f1152684889bc7c42cfd1a3068dbceb407c2e4c1b646948b3224a90979de58f845c9d73c07c2c4ab120673bcb1f08b3684491a2dcab220cc8932f7adc98371c9d2265d18a28488936c89b2206979f5c7978b1eb0e121c31306),(22,34612521,6,0x14a94ca5c218989170608260e70d134c5930e4831112),(22,68166953,7,0x42891a351b15eeeb9e0ee13a5e5e785e3e13778f885b72ebc79f6254ce0c62bb85ec0f8578f3ee4eb936c4a99308449164419132cb0e0e1849306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(22,269493545,7,0x428d12351b15ef58e1f0be3c7ebaf3e3ed363d9e070f873c2b6f0af163dc9d6e7db1e365d895338318ade14b05e116e4d993084491644191a644c70c2c49306),(22,2148541737,7,0x10a2468d46c60c62b7852c17845b936844993045910587191a644cb0e1849306),(22,1131817,6,0x52a506bd7acaa78a63d38f469d3c7ebbb3e6cacf9fdce99784fa932ecd8ba33db9f2aa4ca91636b9d33f0d95a754991b5cf88dd9a36ced278665b3b49e17878e182a75499566d48d163cb89af664ea5e2d67c43c59d6265089666cbb12a44d134c591124831307),(22,1590569,6,0x52a506cd1b332bf13ae8612ef4f9cb95e7797430977a7cf3d3834e95373384311c5234c8983328d9ace8f1b9d540dc35ceaa1847979ef4fad1e74aa91635c1912e0e189326bceb9a5e19d7c4bcf8f2ec4a8b1ac4ca11244d104c1d316444920c),(22,3163433,7,0x10a246a362c49b79e058f8707161f0f59e03e13ce4e8f9b81b1e1ee4e973785e58f8578f3e2d60d3866de0db08e17264de03e292bc6af163db973e6108922c883234c89961849306),(22,5260585,25,0x42891a0cfb76d9133576dad53f0957275c98363e8d3deb547c26db977a74ad1644375713d3a55b9764689d5a7bab88995a2dcab7265dc9d726cc1f523548b135f5cf05f09793625bb36bc79a58706e17963e15e3c59f97817885df92bc6af167fac1e4b0db5e2cfba34787b93ae4d986241895624d089221c61283327d34cfc44eb3f11b9cfc45e9d73a67e1274dd93375cee1f85f9e7a75f9b2e7c79c523548b1349890624d08922983a41888906),(22,34620713,6,0x14a952837264fafc6b3a184bbd2a7d68f522c69de10c4726579f5ce81f84797af8aa9a184af73a68612eecd9f522c6b838604b12240d134c593074831112),(22,68175145,25,0x10a2468d46bcdc2f347c2364963e216e4dbd1a764af16bc68f3f76eac3835b9fb7ae7817845b936dcf9d2ec4ad7c07c52578b5e3479fbed8f373e5d8957275c9b308449164403b22658612a50694ce10c47263838608291a258912698b241888906),(22,269501737,7,0x428d128d8af2cb1f10b9b85e68f846b93a6e4af16bc68f3f69b1ed73c0cc39e068f873c2b6f0af163db1e1ae4eb73e6cbb12a6706315bc0bc56d79f1e2dc9b326108922c883234c898c2c49306),(22,2148549929,7,0x10a246a362c49c2f2c7c382c58f87064b1f0bc3a7b07161f0f59e03e13ce4e9b1fae7817866eb9e0e616c787b93a6cbb12a2d60d3866de7836c61376f02f160c185e1c162c7c3ae781784bbc3c71895727578d1e2dc9b326108922c883234c89961849306),(22,34669865,6,0x4ca54a64ee2771ac23e7d7e27c45c7be3e7a756bddcee3585e9d766cf971f3ebed74e6e1bab9cfc2a45892e3df1f7875d1b3c60e1a26353074c591124c3920c),(22,68224297,7,0x1121468d064c9ae58f89d9b3fae658f84baf1ec4a8b32468d19ea8f89e9d3f6d6a8f847b72e5548b3284889644cb2c38b068e2431306),(22,2148599081,6,0x4ca54a641afaceb9b8759d7370eb3e23a3cbb12a467d73a67e1ae74cfc35cf88d971ea45a12224e1a26353164c39307444920c),(22,3671337,7,0x44851a3588346eef8303e16e5cfb936e4e9913266c95e2c7b93a650892261910587191a5834b0e2431306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(22,5768489,6,0x4c99068cfb2b4ed1ae7550c35cf88b90363caa916a4c899f5e4d29dc54dc384ea9b84c3d3a6989016c4c959d7c52694ee2e6e1c275cdc261a9d34c480b6264a971f3cd2f15271034bc33b03f2e78c3132c4a907668d8b934b89dc370b831aceb9b84bb12a6989032bc58f7a74fa11244e0d4c39307444920c),(22,35128617,6,0x4ca532970862afaceba184bb12a8449170608260e70d0d4c5930e444920c),(22,68683049,6,0x1326528326bceb9a5e19d7c4bcf8f2ec4a8b62648d9a2f4a9d9f66b9db4309b5a747a9166149942444904c1ce0d4c591124c3920c),(22,270009641,7,0x10a2468d064c92c7c535c9d37ae058f84baf1ec4a8b32468d19f6d6a8f847ee3e25e3cfb72e5548b3284889644191a2cb068e1849306),(22,2149057833,6,0x14a65299067d73a07e11ea4589afaceba184bb12a844917060e1a1a413164c39307444920c),(22,7341353,7,0x11214683266c92c7c4e4d993b273c0b1f0b120664cd7274c9b664cbaf1e2c8d1a362de0c263e16e5cfb93ae4d98646948b324e8dbad0387c3d5680f84f393b9d680f84bdc5c79c9d1ee4c1b646948b32c899042444ac38b068e2431306),(22,36701481,6,0x4ca54a652e10c4c48b83041307386898d4c5930e4831112),(22,70255913,6,0x4c994a9419f5ce9a186b9d3430d73e2365c7a916a4c8962448134c58e0d4c39307444920c),(22,271582505,6,0x4ca54a9419f5ce9a186b9d3430d73e2365c7a916a4c89624481a2698b0d4c393074831112),(22,2150630697,6,0x52994a0cfae740fc23d48b12c48931a413164c39307444920c),(22,38798633,6,0x4c9906952afef0e1b85e9d3facee1b878d67370eb3e21e74bd7f7070dc2f8f3d3a7f5c27370ced67c43de1e3a5cc1a62549d7d675cdc3aaf89e9f3a5d895624c8119f57dae757095a746b9d343090ae7553c2549d73e2365d69d1ea45a12224e0d4c39307444920c),(22,72353065,25,0x1121468d06ecfb746b5531f0b72e5591026e4db9303ced1a3b8f88a93a2a8f89e9d2ac8990a2dcab7265d78f3ea45899382458f858905e3d895624c5a1124561c583470724326419949890624ce1152246a61c983a22490606),(22,273679657,6,0x1320d2934ace0c1a5e1c2760bc23cc3b36685b132c4a93afaceb9b8759d7370eb3e23a3cbb12ac4990233e9d95a75499a35ce9a184829326c9d1a3467431573aa8615a74c1526414992e3d48b424448d4c39307444920c),(22,2152727849,16,0x10a2468d064b132468d1b75b6a8f873adb1f097b6b6d0c2e4c0f36a45992a84889587191a644d60d1c1c61299320d7d675cdc33af887976255893233eb9d03f08f522d09112706a61c983a41888906),(22,101713193,6,0x4c994a9419f5ce9a186b9d3430d73e236b4e971ea458962448134c58e0d4c39307444920c),(22,303039785,6,0x4ca54a9419f5ce9a186b9d3430d73e236b4e971ea4589624481a2698b0d4c393074831112),(22,2182087977,6,0x4ca54a652e10c4c48b83041307386898d4c5930e4831112),(22,336594217,6,0x4ca54a0d9b33d48b5a3ce9b9f5cec21847a9166149912c48904c1c98d4c5930e4831112),(22,2215642409,6,0x52994a0cfae740fc23d48b12c48931a413164c39307444920c),(22,2416969001,6,0x52994a0cfae740fc23d48b12c48931a413164c39307444920c),(22,1076265,7,0x428d128d8b161608386701f15bcf06c7c26ede0fac3e1f3ac07c27b07d61f0bc3c718957274fb936647db6e7f3c311b2e8449822c880c64699132c49306),(22,1584169,7,0x44851a3588326ef7850c613ee4eac38c4ab936648d1c28547c2dcb95424449864699102cb040e2431306),(22,3157033,7,0x10a2468d46c49b77d0c0f8578f3ee4d994224c11644191a644cb2c10b0e0e1849306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(22,5254185,6,0x132641b36679e4621f39f8f7e79f977a54f9d37498936240c91a1468b8aa04619e81f887bd3e74a935264821222693820e0d38326041c4c39307444920c),(22,34614313,6,0x52a532652e10c4c489070604260e70d134c5930e4831112),(22,68168745,7,0x1121468d46c49bbde143184fb936c4ab93a650893045910582161c644cb0e2431306),(22,269495337,7,0x42891a351b126ddf4303e15e3cfb936650893045910582191a644cb0e1849306),(22,2148543529,7,0x42891a351b126fa181f0d0c2c3e1cf0a18c25d71e7275c9b1ec4a994224c11644191a644cb2c10b0e0e1849306),(22,1592361,7,0x44851ac585820e5183468571372e55c9d523540812664c9583445d92b041cbbde143184fac10b0e0d6255c9d726cca11244c3220c8d162431306),(22,3165225,7,0x42891a8d8b16161c1066de78368e1376f01f149c1f587c3d6f80f84f2c382178d1ee4eb72e7dc9b326108922c883234c89961849306),(22,5262377,25,0x44851a0c9b0b0e0dbbae040f875cf0230973ab0e2c1a224ddbe8347c2bc79f58706dd587160d10e4eb93661895624d8902346c32344e8d8a15407c3432aa18686d54309b6e7cbbd3a7191a2ac8990a3468571372e549d1a15c56db9f6468b95644c8393ae4d985235488424448724320d2624d890233148d522109112983a22490606),(22,34622505,6,0x52a54a0d79f3389d7430f18ce8612a714881b3a188797ed0c4ecd9f98e043838604b12240d134c593074831112),(22,68176937,7,0x44851a8c9b0b0e0d93775c081f0eb9e04612e7561c6254cac1a224c9bbde143184fb93ab0e312ae4d991b26eb93ab0e312ae4d99583441842248b226c88162431306),(22,269503529,7,0x42891a8d8b15f5cf023097c2f207c382c40f8706481f0bf3a7b3c081f09b1edcb9f58344312a66df59e0de13780f8a4d0c183e1c1f587c380f393ae4d886254caf1a3db973e6108922c883234c89961849306),(22,2148551721,6,0x52a54a0d9b34664c553408c3c4e81184ba07e21e20e4c5221e9c1a54e9bed0c4ecd99130663838e04383224c312240d134c593074831112),(22,5770281,6,0x13264c8366bbd3fa9188bbd2a76970d230bd3a6693834e083832608a9122130738351124c3920c),(22,35130409,6,0x4ca532652e08c441c1852244260e70d0d4c5930e444920c),(22,68684841,6,0x4ca5320d7d675c8c25d89522a448d2098b084c393074831112),(22,270011433,6,0x4ca5320d7d675c8c25d89522a448d2098b084c39307444920c),(22,2149059625,6,0x4ca5320d7d675c8c25d89522a448d2098b084c393074831112),(22,36703273,6,0x13294c834989322a448d20213074c591124c3920c),(22,70257705,6,0x13294c834989322a448d20213074c3920c4c59112),(22,2150632489,6,0x13294c834989322a448d20213074c591124c3920c),(22,38800425,6,0x13264c833e99cf2308fa5c348c2f4e9fa4e083834608a91220e0d4c39307444920c),(22,72354857,6,0x4c99320d9aef4fea4622ef4a9da5c348c2f4e99a53ecbee1a461c079997367f09cd2308faef4feb84e4612e7589526e083832608a9122130738351124c3920c),(22,273681449,16,0x1121468d268d1b7436aa185c9d377d080f8578f3f6e9b72e7dc9b3054ca1222560858347076469913243264c834abceba04612ec4ab8306989362648a912206a61c983a22490606),(22,2152729641,7,0x44851a4d8b16191a2066edb43a4e13b76857151be8547c38171e1ee4db23441b932e55c9d326109112b042c38b068e2431306),(22,101714985,6,0x13294c834989322a448d20213074c3920c4c59112),(22,303041577,6,0x13294c834989322a448d20213074c591124c3920c),(22,2182089769,6,0x13294c834989322a448d20213074c591124c3920c),(22,336596009,6,0x13294c834989022a44884c1c98d4c5930e444920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(22,2215644201,6,0x13294c834989322a448d20213074c3920c4c59112),(22,2416970793,6,0x13294c834989322a448d20213074c591124c3920c),(22,1598505,7,0x1121468346c51c28547c2dcb95522dc9b30a44191362c2c38224c9be82c7c385058f86fb63c5dc9d5e7c78b726ccdedf0587c2dcb9ff3ac07c2d8b9e587041842248b234c88162431306),(22,5268521,25,0x44851a0d8b1270bcb1f0d7cf05cbc25d79f1eecd8b386ac57c2f207c27ebe0c903e1d70207c27578b766cf8fd73c08c25cd2c3821895937d058f870a0b1f0e142e5e12ebcf8f176f0a522f08b5871c1a10e4eb12ae4d98624d8902346c32344edd74203e1ae840cc346ba15430957274e0f36c8d32264148ba3468571372e5591a276d91a644c8393ae4da91661488424448724320d2624d890233284fabecee2184bfa8622af4e9fae740fc23c8527069c10307148b522109112983a22490606),(22,34628649,6,0x52a54a0a6862aeecf9b9da4d0c33dd8b767cdce8621e5c4c198e0e381024c312240d134c5920c4c1d112),(22,68183081,25,0x42891a351af6f5cf02f08bbb275cf0730b63c2d60838e4e9b2f270bc81f088bc7c42e4e0c903e1d70207c2770ac81f09b587042f163db973f6eedf7878e0bc07c52707d61f0e03cb0e085e2c7b72e7dc9d726cc312a8449164419132c1c612a5066529e81f887fbc388617a74fb83040e2910a458962449a62c983a41888906),(22,269509673,12,0x428d1a8d8b16f0a4b2308bcf0207c3ae781184b9b62544194226de05e2b6bcf8f17d6780f873c3117368449822c883234c89960e49206),(22,2148557865,6,0x14a95283668d9ad54d0c35ceea186b9d0270d73a04611070b9d2a81f887bb166fb693430bb366663838e043832604b12241307344d3164831112),(22,35136553,6,0x529932970462e10c48488920e0c084c1ce1a4c5930e444920c),(22,68690985,7,0x42891a3588326860b1f0af1e2c8d1a18547c2dcb95424449858719102cb040e1849306),(22,2149065769,6,0x4ca5490231575c8c45d895233d03f10f522d09112e0c1a2098b084c39307444920c),(22,38806569,24,0x11a246937d058f8578f16b0e42a18c545913354686151f0deea8798c279b9f2e559136468812424561c12b040e181e64ca4e0d2224e081c10987241898386),(22,72361001,7,0x1123428326c6143096130c483126648d8b14685501f0dba1b407c26db9f2f6d79fae8550c2e4e9b1e5548b644c819a18c545913217e81f1516e55b932e7efae3cbcf8f522dc9b7274c9842444ac10b0e121c31306),(22,273687593,16,0x44851a34192c4c91a346dd74203e1ae8550c2e4e8f36a45992b468d0ae2b6e4da9165dc9d3254c21222591a644d6081c1c90c9906beb3ae4612ec4ab126467d73a07e11ea45a122244261c983a22490606),(22,2152735785,6,0x4c9906cd9934a96aea0461625481aa4c483b344c59b3b498936240c91a146ccf40fc43d48b364c82122a4c89a4e083834604260e711124c3920c),(22,101721129,6,0x14a64ca5c218989170608084c1ce134c5930e444920c),(22,303047721,6,0x14a94ca5c218989170608084c1cd134c5930e4831112),(22,2182095913,6,0x52a532652e10c4c489070604260e70d134c5930e4831112),(22,336602153,6,0x4ca54a0d19f5ce81f84795522d49912c48902698b084c393074831112),(22,2215650345,6,0x4ca54a0cfae740fc23d48b12c48932098b084c39307444920c),(22,2416976937,6,0x4ca54a0cfae740fc23d48b12c48932098b084c39307444920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(22,38814761,6,0x1064c99132952ef034bc3de1397847bb36698952749c1a624c81c30345d2a55fb693230bb367f59da230b3365cd312a4ebceba04612ec4ab12642952995fbc13230bb367f5c27230971ae0e1a62549d27069893206041199327d1abece81b84b90f55c5ecea9b84b957a74fd5f6b9d5c2569d1ae74d0c242b9d54f095275cf88d975a7479c522c6cfa75ce99f849d3ae74cfc24eb9f11b2e3d48d522c4212225307444920c),(22,72369193,25,0x42891a0c9936161c1a2e4ddd70488c27561c16b068893850917845dd587160d10e4eb93661895624d89023468ef42a3e16e5ca93a342a80f867b73e5edae84308f2ac8990a3468571372e549d1a15c56db9f2e5591320e4eb9366148d522d4884244487184a0d2624d890233148d522109112983a41888906),(22,2152743977,7,0x1121419326f1f1677963e1664cbaf1e345c993775c1d2309d587302f15d5871c9d70687b93661895624d890322d60d10468d864689d1a36eba1b4309b646948d522cc95644c851a3850a8f85b972a4e8d1b6c8d3936a45992ac899031468b22641499523548b10848892431306),(22,101729321,6,0x14a94199327f0e206e17a74ff15ce8611ea459c1b3384311c523444c993fda10370bd3a7eba274308f522ce0d98e0e291a20c0962449904c1d316444920c),(22,303055913,6,0x52a54a0ccaf3e74310f2fc349a185d9b3ea458de10c4226579f44e81f84797ee84d0c2ecd9f522c6b810604b12240d134c593074831112),(22,2182104105,6,0x14a952835f15534309599c4e8118444c9da4d0c3c573a184da916714881b3a18879798e0e3810604b12241307344d3164831112),(22,336610345,7,0x44851a8c993270bcb1f0af1e2c69993278c081f0eb9e04612ec4a8b32b068893264e14305e116e4d8d33264e05e2bac4aaf3ee4e8f16e4d99583441842248b226c88162431306),(22,2215658537,8,0x10a2468d464c9bbae0e9184edd7274c312a2cca11245910644cb07587160d184a952833eb9d03f08f523548b52644b122409a62c983a41888906),(22,2416985129,6,0x14a95283667d9a35aa9a186b9da430d73bc8613c5ca9d52206d68621eec59be1a4d0c2ecd9999468553430d13a6861ae89d0c26e89d03f08f2e5548b1ae043832604b12241307344d3164831112),(22,370148393,6,0x13294c834989022a44884c1c98d4c5930e444920c),(22,2249196585,6,0x13294c834989322a448d20213074c3920c4c59112),(22,2484077609,6,0x132641a5498902698b11522440d4c39307444920c),(8201,5046,21,0x4d8742cdddf1815c27cde2ae23242850b38b2a8184cb3366095960631819570b03065a166048814bb41992c59c56dc1a30cc910666ccb73e5e850bb59e1e6858e186264a3324c48332e449dda74e9dbbf41a947460f1a24c4817228c9ab366579f5e3958a163e7cfb7639a9b63098a7469dc747981460609102f7e9ba247b9ab1186a5c89a5628da326385bd3ef4e3d32b479d),(8201,6838,28,0x136edda142bb42cd4bb126508e2e32ae168518912101c087040c192b02850a17ab289221e16a54bb890c1e10c6aeb8ca21e1712443c2ecd1b32d8bb42a599932444a5abd6a8b69221e122cc99b7064b125029c1a3022438562ace0d8837da385612c6855ead22e70a1b08a0cc091a6858a4abda50e15858142cc090a7068c201042b56a6fcdd066449b02049f1a7860a53b56ae8d21b0b0206095c362144df9b7c6833f2ef8b1e5e38f8f9f7efd16d7443c245993365edd8b08041036f8d3c3079e997a5472d1ef4f9d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(8201,21174,15,0x5dbb76850aed0b352ec4994238b8cab85a1462448407021c103070c95872edc064ac58d0c9584c31224285066488a020a0c0833420281062b567e78bd9c99286c2672a0a1b0980dbe4f9585f1e6e5cb20104283322e8c322048d0aab5ab3f3c19992a1be58ab848332458ab322eccb32e6c9af167d69d),(8201,70326,17,0x43a74edcdb6f4c9d5e3cfdfbcbc70f9baae92385a953abc79f915409118443a30e851e353a72b143efdf3227616e54faf1e39b066c51b1e2c48bcd91cc0891844728e230ac557bf3e9f2da48e124ac53e3438f166a5de9f2ae4c9d563cd8b972efdab76aea0a030a81061895327ab6573e361b86c47836f93e8e1ef7c9fc2677cb1157c78b1a664978e3eccb8a5a747a316ccd93),(8201,529078,15,0x5dbb76850817efd06d2203c35b69078453a344958b3679a166a5c411298b8cab85a1462448407021c103070c95952eecaa1768388901e12254a2020e0c0838ecc9b357a05ed1c283c2d0a16216ab70a0f09b506041cb37603820a041c3173b7190f09cee8283c2a04383860cdca15b850785008217683a24d08152871d187664d9a152eb56b92283c2e8d1229bdd30784b5c362dee183c25833f2e29f9b3cbc72f167d69d),(8201,2101942,27,0x10e84b912aeb838b4e9a303e6cfacfcf6f9625612cecd1f3b777c6b2b0af1c7d69d1e2a5625629f7d71e5a747bb3e3853b346500820cc9332ecc8939b02453604981130428d07260cd0b1cd489184d12e51c461c9922808083aac52326ac78b),(8201,4199094,24,0x1029ca9f571a152b0955a747e544c561ca8286c21870abb2e5ba146d68f3ae0e38326918b26c08b028c0910970e5d06645992364c7cda54e84fe6ac439d9f22e0c9b356e9b922668f296222e4c9ba3524897848b832e8d9a24769db5e7e9db5e7dc19226892b36bc70f464c5a81480808),(8201,33559222,10,0x1021cf97367dac6860ac2f4e187e79d9a3e759926644d8eab56eda6063bcb12b09a5e39b96666cf976048a62562cb154ac3962a95872c4f2b0b73eccdb0305ca623620d96388b32246afdf666cbae3cbcf8e2b55997605189560488ad3a3c9cda74d81222acda3267558f164285087367d87a71e953e7550e566d51a563c5b326488a83080808),(8201,67113654,15,0x176edd87428407020c14c55c5a62cab8599b2ed0a1062449d3a7420381061a946240b91464d59b1670c95872e059ef164ac266eb12ac4c91216685066488995061010102aad6accc906dd5c575a1c2859f9e2acc8bb32ccb9b5e389af167d69d),(8201,268440246,17,0x4087369d3d5d5d1c36f5a912f0aa1468fd0d57511c251c987a7ccb52a5c958e6a448c2a853b3e6b94714fa9b611c3cd588d0e6a5de9f2aa05187264d9db76f8a99230b8306958a32bcfad3aacd8f172e5d0506199214b4e8f666d18b2622443a6acd8bb52ecad3ac4c8f34ccda3164d81460485303080410),(8201,2147488438,27,0x439b0245360498117264c10a1639a912309a72648d1e51c541b612470ba3449e9c6a50a917264c20202158a3aac78ba1365cfb161e9c33cd0d9585c993159d1eab61a1c29be588a967665d18343851dab66b69962ae12cc0a18c55c5be2cab8581829be388b192ab4e8f665d00820cc933228c593),(8201,529206,31,0x1361c79f1ef5a6c48b7751c5e15428d067e7873f365c5cb9f2ef567448d6f31c3e14c18b0a7e7873f2e6d18b0ef4e3d32f4a9d86bc5af0eb4e8f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(8201,23094,18,0x4087368d17a64ad7a761e9ce51c460d9fa9323893862daa388a17a14dc9bd54c4d8b177a70a393066bd399b447c26de99bed8f062cd4a3d3ed4b9522769d7bb4e85daed0b1c28e4c1b325569d5e7c8a72e3c3c7a156847af6716551b099666cfb62c18a155a74c0f665d18766449889162c5571954ac255e9d38c0a1960469ba36c08b226685303080410),(8201,72246,31,0x4da31ecc7a9e6aa0d84a372c18c33365d187270ea53b8fcf728e2306db972d4f9d544709bd51c45ca078eccba30eccd9322f4e3d32f4a9d871e3372c5ebd9accc93f3c6f11b119ad5aed97860e143ccc93132ccd912b7af7794e3616648d1c7e7999b2f2ad5a7e78d88cae286c22aef7be43612bde588cbb366ad5cf9436114c8d363cccd926e5cb0626bc72d3abc38f),(8201,530998,29,0x4f9f7ef569a35cec2d4a943931d8afcd1b67618194d8991220e8c2a1068d8a6e54b270c5efd7b1cc6f3784c3d3962c201041e9c7460d3d325668db1f0be34983163752a569a35d2c249f1a786081cd668d7c252a56b0804303049e996a4483d38d4a15a963cca68f0984021f1a6c4883e38d8a372a593862e78707b1610082146a73aa88e12846ad49f1ed3f37f7790785f9b34c092010187370efcf162ec08b02840c3d38f4cbd2a7d68f),(8201,2103862,7,0x4d814e9c8a762c3d3865d1a36c0a0a4e198182e4a9c8ad3db9fb14dc9b33a4d88e0e2cc0a0a4e198182ec091121429d1a14dc9b3064b92a162858b77f9cdb4709736f4fbc3c68a1c256e9d3b739386a91c43940a3448b9fe51c46cc50a76efd05d4491c251b163cf4e1a2ef4fb93649c98324501010769dda75efd399b491c2e8d302048f165e393862264daf3eb4ea72e3d193),(8201,4201014,7,0x4d8142858b0f4e19a1aa892385a952868911a56db4b139326edd1e52c444dbd327c94f9d4dd127e5cf1fa36f9bea4709fe6ac46c8b83238d2814604489f61e993f62c3d3864753a74f26d7470b932fcf9b6a54b91a6e8db02248d0aa6c093022610082076bd3bb4e05da17e84cf369614e19d1a24bc71e2870439306d8903244aa72ebcfad3a3d193),(8201,33561142,23,0x43a1367c79f6bbcb11b09a7e79b961c18f9dbb56d48ef2c54c3df196384e0a34c0c372c50fad3a3e7ddad8cea8d84334287169d1edcfb72c5500820cc93336cc8939b029c8a6d958a66d22b0ccde22c39f9f7468d8a60609569edcfc8a7accda385b9f36298181c598146049a9522428d06a50ad0a939b1e991c438b12d51c451a9522808084e18ea3269c787),(8201,67115574,27,0x439b3e9d7bf5e66f1260c59a947a70f15235a66d23b092a7ff3337848ff336961247a66f1164e18b8ea7469d4b8d8f167a7181860509107a54bb922669d3e5b491c24a9b02441c9922f4abf2e7ced7a7769c0a176bb42c70a08726093120648955a7579f4e5c7878f1e857acfcf2f1c7eae4ae26850aad3a8041620cc8861eccba30ecc913),(8201,268442166,27,0x439b469d890e851a60609201042048b14f575b470bf3ed4a9760518123428850a1ceaa2384a506a50a924040440e51c54db612470ba3449e9f6a5ca886040c11a7467c8a759b5d22b0ba347981499b38ac2c8d363cc0a1624287270c804393041e952ee48bd3e64ed7af7e9dda741c986c50931206489e5e38b270c5569d4e5d79f1e1e8478f574c551b0e8ae22d65818aeecf996858a155a7430f665d00820cc933228c393)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(8201,2147490358,27,0x10e6c0a162850e756d1c252835285491a72648d1e5bc5ca38a8352855d123445c993022458b0f4e19a74f9d5b470b52a5dc9922e891a154d8126045c9930804103b4e9c0af59b4b158adebcda584f1c7260cd67478d142b56edd99c448c2da489585d1a14d8f1c7260c94a1336aa385c9931bccda386e363ce4c196870a152c2181024453865e393975a747878f56859ada658ab84b3028631571586871818288043b346483324559915a747b32e8c393),(8201,545334,15,0x176edda142bdfbf0284cf369614e19d1a2420da316783b42cd4b91298b8cab85a1462448407021c103070c9586bc5af0e7d69d),(8201,594486,10,0x1361c78f3ed5aa12180c2d8b1230a8d2e3ca840e0cacd97172e7cfab7ab3a246a650e1f0a60c58a58b0a8d08e51c4608bf2efcf3d32f4e3d2a7c71b462c39d877eeddbb7eeadb2b0ae1ce8d1b3854c9e5e7d3864e5c3ab16b4e8f),(8201,2626102,7,0x12e7cb9b3eb56bcf4e3a344836f3624c18b3f3cf4cbf2e7ce9b1c2afdfbb7654aace893e2c6845d5b6561746851c3278daf3eb4ea72ebc7270c3d18b),(8201,4723254,15,0x176edda14205f877e84cf3696174689270cbc71e0eac59b6a5c414238b8cab85a1462448407021c103070c9586bc5af0e7d69d),(8201,34083382,7,0x13e6cb9f2ef567448d6f31c3e14c18b3f2efcf1b1cf4e3d2a28e9fbb7efdd95756d95845270c725507449010746043a1468d9e4e5caaf1cb4eaf3e3d18b),(8201,67637814,31,0x4da362a55873feef26308e7e6c5bf3cdc3972cc093028610082152c6ac288e13052c2010c0c3028408bd38f4cbd2a761af16bc38f),(8201,268964406,31,0x1361c79f1ed5ab501408604090a31f76b8d86877ae48e123f65888362458d067e7873f365c5cb973eb51511c446b302440a6f31c3e14c18b0e7e7853f2e6d18b0ef4cbd2a761af16bc38f),(8201,2148012598,10,0x10e7cd9762c2020239a1b2b0a81062c58404043d38e4c19815ab272e1b29b1260c59d1220e8c2a10e8f1a3674756ad5ae7922b0ba34c0812287aadd8176850de6711c2d8f12226541810d081c29bab8a050506046fa4cae1204605ca0d891e506043438d08142a593975a753865e387879f1e05ab4c0918566d71e546882a10187230eac78b),(8201,72358,17,0x136eddbb4efd7d1b543c2f8d342858f1bbf6dc6570f0b830f8b1a3ce36b878787170f09a89038d1c0f0880da3988216fdc5c3c3fe8e0784b1e7260db5285ce192b76ed3af569b89221e124e4c3b3450b1ba6ba488785c6510f0b89221e17068c36285893f365ce19a74ef2a9221e1bae2488785d183851d993579c5520f0b42872e6ee221e138e8c3b3268b123772f53712443c2e3290784cb89221e17064c1234fcd9c6a51b962e569bf36fcb9e5e38f8f9f7f55d10f0b52a5ebeaba21e12f5e9f2da21e136f4cbd38d4a166a5ca9e1d4ebd8b9cea88784a1ae51c460b3f3c6edd4b9cea88784c16d51c450d3f3cfcd977a71e997a54fad1e76b56ad02d491943611594918d84d08bf7c918d84fae1e392040c50f5ab56b2a232b0a81028c1ebfdef94784fdfbeb479d7c7cf1a2ccc93336ccb93)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(8201,86694,17,0x439b6e9d3d6f491c37ae92387ed6f47096d51c451e9c7e78d122e7e47352246111ca388c2b146e9d3d57491c37db1e2c48bbd3ee4d99a74ebdf79b491c2e8d1e7a71a942c4958a7264dbd3ed4b953b4edddb722eb838638a99230b83020d2b145569d325d79f566c78b972efddab76b5a7861f1a3df6f93f85f1e2c70a19b7677ca82b0a81060d313254fad3accb8a1eccda316cc913),(8201,594598,27,0x13e6cf9756f567448d58ddb603c263edf20f0ba2468b14b16150835ca388c117e5de957a7050e7e79e993a7eeddbb7f16d70f0b8cae1e17060d62e2a1e16850b17c5b643c38b6a8785e1431c62c8785c183478e5db55b8d878454a91c364078440e6cf283c2b870a3d238adc0f0ba3c2b87315f6a5ca707901e17c39d0a3c802083471c982254cdebb5aec6de4183c219a043850abb326aaddbb2b7aca0f08a7668c9c292b7aca0f08abba38a8785a1438ecc9a2a59f975e39f9e3eb4e8f9b3ef5ae636cec2e4c9839624551b6461107398db630bc38624635464617245e9510f4e393064f48e6a8cec2e8f18a8ec57e35ce1b0e55626c48b170d52a8d4230947c59f1c7460f200821d99343a75ae6f8cec261d991cfcf3b347d58a3aac78b),(8201,2167462,11,0x1369d3a6ba58a7c87462a5f1081cac53b326a7c46c534997130b628107360c59f9f365c95ba74edd86912c8c2a85089d5227178473a1461e9c7e78d122e7e44ee51206c21b9a912308e40104728e230ac51ba74efae9625d244bc2e851a3d7db1e2c48bbd3ee4d9922769d3a76eddf657491c2e8c362c78cad3a6979f2e488ab36bc72b143d193),(8201,4264614,17,0x439b6e9d3d57491c248b9f9169247112e6a448c26900411ca388c2b146e9d3d57491c248bbd3ee4d99a74f96d2470df7478d127264dbd3ed4b953b4eead3b6e9dbbf2195d2230887460f2f1cac51a246569d2a5d79f566c78b976e5dadf2b8ac27978e147e5dfbb57bdf2530f7be4fe17c78e145e38cef9622a7d69d14687b3368c5b32ecc913),(8201,33624742,18,0x439b3eddfa752e91784bbe2ca851e357abfedae9612e7afccda47616c18bd799b48ec2d833d38d8a156c5cf16bf21d18e2a388c2e8c082ee8f1a5628d8ea74df9b2f4ebcebd244ec23958a7669f9e2c6ea54d66444c2d83042daa388a3f3cfcd977a708bd2a7cedba77eedd9152e9118443a3070ab62c7969d2ebc72b146979f566c78b972efd5c55c58aa91587bdf15709a29be388b15664578e3eb4eb32e287b3368c593),(8201,67179174,17,0x439b6e9d3491c5526491130b60c11b1e7a71b142c48b9f91cd4891844728e230ac51ba74f55d2470922ef4fb936669d3e5b491c249c9936f4fb52e54ed3b7769ddbf1121b106d1e5d2c21158a5e38f1c6a52fb63c589155a74c975e7d59b1e2e5cbad95c50d8570e0d7eef7be45615e38cef9622a7d69d2cccb8a1eccda316cc913),(8201,268505766,17,0x10e9d3b76e6bd3a6578f3f7755d24709d9b6efbccae9617461a945e3958a3c647b53a566eaba48e16a54eaf1e7cd44d26444c37da9d6e7ca846c51b066c78b122f3645ae52448c24b8a912309a40104728e2313efd7a7cb69238493e3458f0e6a5de9f2ae4c9d562958f362e5cbbf6ed5aba860ac2638b992b0a83020f312a66b56b86c5592140818f7dbe4fe17c78b1a664978e3eb4eb32e287a316ccd93)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(8201,2147553958,17,0x43a74d74b15b9b69e4b17af2e961387978e56287b53a65a942aba38bb5d2470999b66eb8ba48e17478e18b9db8ba584e76cae9617460f195e3958a1ed4eb52854d449d3958a1f7cc7098578f1c11b066c79b142c5c94d91cb6891879a912309a40104728e23162473522461106a9b6c248e174689187a71a946a5cab9327558a563cd8b972eddaa183cac36aea0f2b09e396971e1ca04186254cd6ad95c78d8432e1c7aed5bbc6f93385c183850cef9622a58d332ecc92d3a287b3368c593),(8201,610854,4,0x4d877eedd9176d5ad1e5d2c24ad362458f3428e0d1c30ac5192a5d59b5e7c5ddbf76b5d6870a6932a2616850b270c64d954e5d79f462c38f873e3c7a962d3625f7793185b1234d8f182cf4e242819e997e6de952e7c5cf972ec50db05613161e9c7460d0a7a65e957e5cd9f462c3ad1e75008),(8201,2691622,10,0x439b3e7cbbd59d1235bcc70f853062cfcbbd38f4cbf3c6c71f3b7efdd5b65617468d9e4e5d3865e3979f5a747879b3e7c08f1ef3d38a8d174c5971e0c115081c7cea30eac78b),(8201,4788774,7,0x1365cb9f3eac0b0a0c2a3422650e1f0a40c10a5cdf5511c25394711822f4abf3c39e9c7e5de993e6c51dbb7efddc55c5be2f2b877c59570bc3070a5d95238cb13a2420d56f3656174685270c71c982264f1b4e5caaf3ebc72d3a3d18b),(8201,269029926,15,0x43bf76fddc59c58bccaf86362caa26168502360c58c46892b4cb1362469008085a77971b0b62c19a94225578e3c64baf3eacdab142eedfbf77157162f36ae1958b2a9185c1810e851a292a446e32c4e8916401041aade6cac2e8d0a72608995e38f1b2abcfa72e9c323161d69d),(8201,2148078118,7,0x4d973e5c0b1336c1584c587a71c983359d127478d4cde2b0f4e39306729b13a2468b260c12c44b4da58a66d23b09624f0f14b4da5889262cb8f066d1c445e953952f62f36a613d8ccda9853062ce48947a55e9c32a0c2008a8d08363851d8d0225dbb56571ba256115c6ee2385f1e3445c183272eef8e29d2b7cb1362468f5ccae78ac3be588d3624794181444cb43854a082d2ab245622556eb4385372b1152d5ab3a247aadd6870a4ca942616850a963429008089cbaf1c9c32d3a3d18b),(8201,7090,2,0x1429d0a742eea8e23ae4cb52a44d982e511124429106464d010),(8201,529330,2,0x12e8509742ece7e7978e3ee4c914418d98288892d3a3d10a462d010),(8201,72370,2,0x53914e9dd9afc79fe51c4d4a9d72648a20c6cc17444910a4021193),(8201,594610,2,0x12e54b9522edd7070cba3c60d1b5e7c72d3a8040f442918b),(8201,596530,2,0x11e3c8ad6a76554c7611c68b5dbb76b4a7c39c1a2cf0a1c3255f9f3c889184428bad3a3d1064021187),(8201,7092,1,0x1429d0a7428cdbdb36ba584f3f3e3da9d2ae8d362c48d982e51091464d010),(8201,529332,1,0x142850bd7a6de5e3879f7874e78c289617870f4b7429d1b7478d4ebdbcc91584fba342afcf5a3ced5a2f4c9dde6c454f8e6c19b176c78b123051091462d010),(8201,72372,1,0x14e9d39b3e8c86d748ac2e8d0a7260cd8e5b612c26243a30e851a7a64a8e7e7ceddbb76436ca45617468562dae961c5b552c2d0a167068c1c325569d7e7c79b2e49091464d008),(8201,594612,31,0x4087360d8a912c8c2a853b366b96112f0f35225e134a05728e23661e9c7a65e95227578f16226cb9f2ec50db05617468c3d38fcf3f2e6de997a5470a3b2acb2562c6864ac260cdeab8d6a9584abf2e71f9e3767bc592b099b2e8c3b326cd0a5e3969d1e848a31680401)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(8201,596532,31,0x4d8776acaef164ac22aef18b8ce17060e3f3c69f9b2e66cddb31db6151b0e58aa3617448d6f8aa3612c19f977e78d9c311e3372c5f11b16f8aa3616e5cb063255091402178e02bc38f871e7c7b17ad3624fcdb6285bb6171b0fdde4c616c48b3f3668c064021f9e1c848970306054b93afa913b08e5028c58e77611c261f0e7e6df1a3cdcb96511c5beaa2384b6a8e22e5041146043bd38f4cbd2ab479d),(8201,536871862,27,0x10e8559f2e6d89eb071c1829d9a3f62bdc98f871e2cecf9aaf59f9e3ed0b1c5a307dac6064ac229d9a32c0c14ad96302b84b62ae2335b18151b0866858a15665c83324cc8939b3a7cea762c52604881ce46c4608bf2f4db176c48b1e7669d993e1ad52a6c08903162d55340961a6c08b62ef8fb028597063c42a612030b0206092c39629dc6051d1e254f9aa06b0ffcd50613cc0a176048890a6e897356222e8f185871d9f7664d0e18ac52326ac78b),(8201,536887990,16,0x489b32443b75552b115665cdb832c0893562c53024e0d302870798872e7cab15552b1156050c3b32ccb8a7668fb324cc89b27229d360488ab362a9b024c0898464c5ad1e31008),(8201,536937142,19,0x4b973265ab76adc0ca45613249f167e5cf9eb767881f730b32e45f1e3fc338b8ca0670b32444c9a38a0c08b77e44cb6e0c9c305d5085c78d2f3e3968c143eb56ad3ebe2a9e3612afcf8f96b852e1e383143d6ad4cca8280c232658a030cd5c3d70c0c39408302a7cacab3cac22a47f94d06110b852e0c3968c1f3df0e7e3cf9e9f3ab3ca030e55c07e1102b29b148aa0688c3ce554184c085c2830e98f8e3e1c7968c76647bb3e68b3324cc8b32e6d18b),(8201,538968758,12,0x40973e7d6acc0914970f79b1332e4cd963eb8f2c38b830e154e453566c530304a453566c53030c0911464c590973a828362a0d8916288082830b0e0616a052c1c2168f),(8201,541065910,8,0x1361d0a12d99b5028c11a12d99b5028c3322489cea690d8a9cea92206c2e8c2f3e7889a24acda3261978e562858f9f3a84eb1e54a0d84d1e28b0e28301940a16b072d1e31010),(8201,570426038,8,0x1361d0a12d99b5028c12a12d99b5028c3324449d3a76e74ce2a448c271d183c6979f244559b464d78e562858fa13ec4ea13b6a941b0866c5891e34a050b583968f28b0e283031010),(8201,603980470,12,0x40973e5c3acccbe53622ccc8b3244cdae0c38548a6c08b024629d3604492b3629193164274ba14121b1506c50b11464c92020a0c0b0cb0728142168f),(8201,805307062,11,0x136048a6c093022629d360488ab3628850a13921b14ea922c6c2e8d9e3541b142c189115061010583940a10326539d6e9ff53cbe16c5891a3c5d79f566d58a10bc72d183d193),(8201,537396022,14,0x4d871e7c7bd69b122ddd4f9785d9b34b85173eb8f06172e7cbbd59d1235bccf8f85b972cb831b3eb8f0a462c3ac38321af16bc38f),(8201,536889910,18,0x10e3c7aea8d8a050a95486c350d88d2814604302050ad06c519102c1999b5a307b32ecc89381229d3915ba9922b09e98ac459d1a149c31b2ec08ad1e31818605084da74ebaf3f5e85c6871b1e29ccd89c99305579f2c9c311369cb8fa142c2c3962a53157bea512c27da972b54d89b062c6561c34a051128a0c2d1e31010108c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(8201,536939062,12,0x4f9f4e9d3bd5e7749143e1152922b10a81e486c2b0e2830a05080c54f4e7429d1e353a73e9140615021d1a141a74c9143e114f8e360ce8d1e2c4889b9d4e724562502054e7428d127e6cf372c9c3173e8c9879f1e1c7bddbe30184d333619b96265cfdfa74e9defa406199f1c0c2983162444d9fbd5af992030923f7ef48ca6580c394ca0184a3a242aa98e030ba1461b95346db9f2c9c317464c3c88f5ab79324061248c997f26500c253c998030be34583ae0c6170a3cb0e2c103968f),(8201,538970678,12,0x4f9f4e9d3816161cb0b0e3b346541810c0811246e7539c9158a9b0224140874685127e6cf372c9c3173e8c9878122c5cad1e9b0228c9872cb8330245171e342a9c79f5a3ae0c79b963e5d18726c08b024c0a18587082c103968f),(8201,541067830,23,0x439b3e7539d029b0244140814dca917e6cf1f8122c5ca6c08b0245171e342a9b024c0898587082c1039386189c787a16ad4c9eb478cb53570f5c30f0e14626c898e0e181f3e7fdde4fe17c7871f5a3c61a402083324ccdb3228c393),(8201,805308982,16,0x1226cc910e3daada6532d858147064b1a5c7999b5e7cbb024c08935c1852f0e387989f1e4438f3eb3028b8f372c7cbb024c089330b85061d4e9c8a761b64c2b0ce7e78f99acb8f51d2664ac265b952c39d1a36c0a0a4e18bb0304a9c8ada4c615875d265b0ae3cdca8e2cc0a0a4e18bb030c0911464c3ad1e31008),(8201,537412150,7,0x4b9f2e6c0b162d62e325616045814255b16522b0b02249f977c59e143c64e56ca830ac25baa0c2b09eada6541584b3c3c7181160518123042056ac9c317df27cac2dcb967449d1e20e8c1a502060a3e6eb56af5adccf36961372dd0a746cd302048a943d2204898ac594d89812346080aa142e5fa164ce23848b42a6ce363c48a4b99bc57bf99e6f09e7070cdccaa996c2e89147071d1e346d40a30808082c9c32d18bcfa72e3d18b),(8201,537461302,14,0x1361c7913e3de7cb180c2ecd9ab5f6550184d3624dcab62858b9f30b8f2e14185cb9f2ef567448d4cf8e0616e5cb2e0c6cfae3c2918b0eb0e2c10321af16bc38f),(8201,539492918,14,0x1360438f227c7ad6bed32ab09a2cc09176050fae3c6170a0c2e5cf977ab3a246b79b1372e59706367d71e148c587587082c10321af16bc38f),(8201,541590070,7,0x4d97027cb9f632a262b098ca6c46ae3030c0a12587171e3e6d7061c41408143264e9d3284cf2456174689283070f2f3e9cb8a404042f1c9c32d183d18b),(8201,570950198,14,0x1360438f227c7ad6aa7da2f0bb3668b30245cfb028b8f185c2830b973eb566048a6f33e3e16e5cb2e0c7d71e148c587587082c10321af16bc38f),(8201,604504630,14,0x4d810e3c89f1eb7d954c61fb2c6ac265b952cc0930225cfae3cc0a185c2830b973eb566048a4cf943e16e5cb2e0c7d71e148c587587082c10321af16bc38f),(8201,805831222,7,0x4d993a850a139e4b13a34d8b1e5e7d39728488a8302901010bc7270c3e5c09f2e7d6acc0a12de67c7c2dcb965c78f9b5c18710502052d1e3118b),(8201,2684879414,14,0x4d86bc5af0e3e0438f22b5a8ff6552f872c6a570957064b9a2cc093022b8f30286170a0c2e5d6acc0914976329b132246a899b2b0ba3460d965c1971e148c587587082d1eb040c),(8201,537477670,31,0x13604bb561d99371e3f75163610c5dd9b348c38b502961c5060447ad51b952f2e5ef3143e1146db972c8c587481961c485100808321af16bc38f),(8201,539558438,12,0x4f9e8c58780b042c083968f),(8201,541655590,12,0x4f9e8c58780b042c083968f),(8201,805896742,12,0x4f9e8c58780b042c083968f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
def b72 : List Entry := [(8201,536873906,2,0x14294e9cb478ca554d88d0e2c4519344490104429106),(8201,537396146,2,0x12e850973a9567478d50e66c4e4c915e7cb0e4418d98288892d183d10a462d010),(8201,537461426,2,0x1225ad1e3118b4429008),(8201,537463346,2,0x47908852d183d1064021187),(8201,536873908,1,0x50a3429d1a14e6fedae9617e7c7f8c28961787063a346cc196c58b942a491934245010),(8201,537396148,11,0x1020d6ad5ad5a566c54f99de460d8463e38ecd9fff25c6c2bcf8f353570c5c3c7062e7ad5ab4ac51b3d738d327309cb93df1f5a3df0e18f8e1e345981260618142241181),(8201,537461428,1,0x4d9922648bd59d12356eb99b2b09bca6c4e891a2cb832f3e60e2e3c2870f9f2e7cbbd59d12356289982b098ca6c4e891a2cb831b3eb0e2e3c2872d1e31091462d008),(8201,537463348,1,0x13644c8f2265eace891ad26717c38cce2b84aeb94cbe16c49a15285971e386179f2eb830e143e3cf8f3e45ea98d4a8d84af9528361286ad6553ed61e72a98c2ecc9b6e55b1434d891630b0e2e3c7cbae143832d1e31008461d091),(8201,37302,31,0x1361cbb37777c9030b120ccb952356855c6064ac396303384d3030dcb1420cc917df17d5c2dcb95a0e4c3324c48332ec4a91322aed0c60549c241992665cab322ecc9b274eed3b74ecd4c22061a92440c2dcb1c6a50c302048d2b145ca91464d59b52645899346a6aa220612966c3b346d8186050811464de9c7a545bd32b449d),(8201,53430,9,0x176eddb30ecb3224d58b3702cc3d31549c24d58b36c0a302241408307ce15810eaddab6b8cb16709a666cbb42cc091c6060a48c4ac5962c9585912766cd0a958958853834e4d982ac489320a45a9106569d),(8201,102582,28,0x1361c8952eebb3e6dc193462cd96644ddac59280c2cc892e31640c3778c9f0309f665d895664889ac6b280c2cc8bb346ccddbbbd048185b973e571a0a030b922e0d393664c0a2722dd3a7769db7d2440c2dcb3a3c7cb952444d2326acda9326158a172e1d9664499b5265418502948b10264c9a36ebeb02e8e12e6de9f22f4aa3262c43d32b449d),(8201,2134198,24,0x40a726ed9ada6589384b332e6ce4bc4ac56b1a262b0ae0c787383429c9b7070cad3a2518b26c093028c08909b2e8d3726cccea1526612470ba34d8b9625e2388a3c387aa9913b08e446c5429b62e529f29223617468db62ed8a122d4aa4912f0f35248e1364aa4711a1c19c99228c98b5028ea020a0488),(8201,4231350,27,0x43a126555c6b54ac25569d1575d9f5a75d99342500820cc8b32ecc9139b228d8a15248918491aa492388950d6a511c251d123462850e58491c2e8d127a70c3528548d17a55c9132808085628ea326ac48b),(8201,33591478,20,0x409b2e843a0cc91322a0c0aa34da972b4e9512470eb4cc8e16c18b12d51c45da95228c98b3b421d06648991506140a522c48891221ddab76d719624e1347d99b6858b9c5a76c5cbbde589384fba3679a1634d0e2d3a5581226ac58a12c0c2010c0890),(8201,67145910,17,0x1026c996e4d99b342a491230925628dd3a9244bc24a873ad48e129cd49238491ba91c43940a3142854c248e124a053d3861a942b4286b4a48e128f4a92726dc98328c98b3b0e5b336a0513522c48891221dd625589926ac58a5a744b03080410),(8201,268472502,24,0x409b2e8dba74f5a912f097246a972c248e1254f9d6a470977448d1ba74db612470ba3449e9f36d4b95234dc91726cca3262d40a3aa0488a726ae98aa4e1958d0a958453834e4d992ac0a2d3a2518b26c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p72 : b72.all test = true := by decide +kernel
def b73 : List Entry := [(8201,39222,9,0x10e3d5bb41c986649890324686302a4e1c55c464850aefaa3018599b3ed8b12c60546c2d0b10294285dacf0f342c70c14664989062648950d42cddabde3033858186e58a1fbf774c60570b42870f372cdcf9532ccd9066499912e4e9d3a775b449030dd551240c292248185a162870f957264db020488ddbb76ad1a6c0910294ea2892206128c0812726c89c32dcb1fbb769d3a18c0e2b8581420e4c123741c986241a942270cb72cdcf954e18ba3261d69d),(8201,561462,25,0x4d970e84bab73181b2b0ba3478be3036561e32c60c2698122828839301dc91375ea6b4aea6129531a605f0eb4c0be12242f5332e7611cd83363c50b17461c5bd3ef4e3d2a761cbbf76ddfbb41d12e31c4c489038e8c1e3454bbe562b55717d52b0957244c0eedf287c3ddcf958434cf9c3e1ad73be1f7309c74609262c1871ab9f287c37158834cf943e15c1877773e5617c38d1ebb5aa5d038561706083e34f871eacfa890185810256b6b922b0927861f1a7c38f1438dcb270cdca973e2a855bb56ef18c0e617e79a163e5ce14b98c0e2b84e5ddf1815c2dcb9f6870a1520e4c39226c3ad3aa4589),(8201,55350,16,0x489336453b5e62f1585e9f3ce4d936049c1a14e0e3028f4a9d6044c989162c53b555997c4ac454d93ab8b8a9584ab0284ad3936c09113866cdda763470a2709c6050db12655812234f2c592b0bb364e9ba36c8992a6e4db126c09113268553ab774c552709cc55c575b9f2ee0e192ac0a230e4d8126044c2d3a25008),(8201,104502,17,0x439b2643930669d7a75ee36c248e17468c6b0288e128f4e3f3c5891f375b581247092d66811c25b5471144e18bd3a703692387481b470b5285893d3e6da972b4f5a6047097726dc987a54c883b76edd7d1240c34d2449030c87428d728920613048db72e7ce15a7229db491280c2dcab72c7eff6fa40616e58fba3c6890a4e18bb936e4c19bb66edda7036923878aa04709a24a05372e7ce1b5060aa9322169d121e3d7ad5e6ddad65e187c38f1c12c4c9f6a74a15b56b2b8a1b0ae1c28f4d93672aa01b0e55621ca0518115de9f6254c9dbf93f89f1e3eb4e89345999b66483332e8c393),(8201,563254,8,0x136850a162c59d6a448c2e851b34735a54470bd3865a9528488d1a142cf8db09617468d927870a15a94124715ae5b491c26de1e2c49c1a39e6aa2385e1c2942a5b6d8491c26ef5f746c73a3c69e9f6a5cb127a71a942a46850f29512c249c1a7070a3d2ae48995028c1da176858b142cdda9c491c2d0b3a3c7cd9234a051c285569d22a4ca83025010),(8201,2136118,24,0x1029c9bb66b699624e12cccbb8346ce2d3a266c8b58958ab658cc5612cb830e3cf4f8a726cedabbde341584f8a726d69d12e0d38386518726c093028c08909b46859666c9230e4e1d2a74f9a9b470bf3e5cd9ab7cb692384dd3b77aa4710e6e59d1e7070f97746cd120f6a8795288e128e0e1a666d99766491872646850b5e2989b163ce4d927068a3838e48995028ea020a0488),(8201,4233270,20,0x40a142c4db0f4e1d5224cc3bbaa892384ed3b175f712470ba3c7ce1b6a5da9d2b369512470b52a75489321cd3326488cda3e6aa23848da726dc1a32a0578a623d46cd06648db52e4da917a64abc38754093022459914f2c592b0d5665cdd86870af7962ce1766f2c7115344d81214658115a744a010c0c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p73 : b73.all test = true := by decide +kernel
def b74 : List Entry := [(8201,33593398,24,0x1026c3a74ebd7a9852a2384a3d387cb54a6db092385d1a36f4f967a71a942a449529c91d887794b09617870f4ea6648ec239d1e344a8eb4cc8e122dca964e18b878f5ebbd3e5685af32aa9c269b1e7870a5a666db1e64689160d419916648ba30e4d40a3aa0488a756ac8b5e62c1585e1c3d51c1cef2c5dc2dcfba3ce0e1634ccd8a5a24e97ada658ab84b56ad88d8a46339236112b850e6e7cf066e58b95461c9b022c0a302480410),(8201,67147830,20,0x409b0e9d7a75e9eada48e1367c916a6e4d996a548d1d51c5ad2a2385e9c7260c916a54b878f5ebbd3e56850c98511c2f0e393261a9522d89160d419926645a952e8c3933b6285dbb421d3a9b491c2a051b0ecc9923ed4bb42c5489c50614995a7448891669ddabc658af878cb1670b3367d1872ed0b1cb977bc713b367cf230ed0b3438549b024658115a744b03080410),(8201,268474422,18,0x409b428596d4491c352889185d0a346f5a5447099664da9522528d9666c9db6d8491c26d9932366dd38751b96c2a511c2503973f4da972acc991746cd51a15d187665de9f28ccd937a55c917068ca81460ed0bb42cd8bb0ea7d11f0a89223616c58354fa27611ce8f076a5cfa81468d942ab4eb3264549950604889122cd5a7a62a9585d1a378ab899972654cad3ac088a12c0c2010c0a10),(8201,2147522614,20,0x1026c3a1423d7b2ccdbd3255b160cf0e18665c9578f435754470bc38e4c980c59992665da95224e8d36a5cad3a6da89238666d11f0b60c5891ba6e4d99d51c5ad2a2385e9c7260c976a548a3261ced8a176c59a10ea6d2470b42cd4b8724cc99b34a0515227169d52654181222448b34eed5ef1657c2ccdb42c5d1873963bc713b3669a1c2a4d81232c088a5a744b03080410),(8201,577590,29,0x1264499102f798bc5616044f383441e9c30f4fab366450b972684b726c8995060558b0f4e19b36aa4912f09223428d0f2a612c2f0e142a4a873ad48e129cd4923849735308e17a71a942a44dd0aa948bc249c91726cc98a14286b5224616a54a112566a47150bee8f3d3ed4b926a50a91a143ce6a4709422e891b7071c19306ac587a70caa34a0c0a461c5a02021689),(8201,626742,25,0x4d87225b93662c5aadc280c26edda48ac449f163f75650184ddc5620c7ad56e14061376eb6ca0309b7c7cf0e3972ef77140617c38f9ebfc3ee0184fdfbbc5c50185f0e4e18abe2c5df1f3c72e715b806138e8f3b3e6cd55bb771a0a030b83470f97c68280c3771a1f0309f7479c1c3455c91726cc0a0ea45a910264c8af22a2ea62298b0b8187bc570309a2ce488a2e8c3b936605cb872ef7f8c0de13d7950e7478d3922283b9306ebd45d4c452f714c0be17060d7f4c0be13c58ba30e2c43d3ef4e3d2ab449d),(8201,2658358,29,0x1264d0b3428289627870a50f18512c2f0e142ce8d12461cda81462cd8b142a491230cea91206c218b548e21ce8f12767ce2a1468ddbb5e3089785e1c3c7dd6d8470dea9844ec238ff9cb08e13d7aa6d13b08e7a7de1e386ef775225e1766cff95225e1746cf548e21ce0e1a5028c230e450101622450a12ec774a88e1342dc9b2251010112e05ea1e634a984a1e706845e915b15f117f34cb1c259814604851e706900820e48a30e2dc9b30f4fbd3865689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p74 : b74.all test = true := by decide +kernel
def b75 : List Entry := [(8201,4755510,24,0x1024499336d79962f617a7cf3838766bd3a5559b322c555d32c55c25569d1326ead3a25c197070d3028c08b024425cda1668518e90d8aa6d21b08e0cd4bbd3e54a1bb2e8d9a25528248e2706891c511c4f0e14a11d84911b0866a5ea4912f0ba366893528f4e15236ad794a45e13ce0e127069c9b327518716a052020a0488),(8201,34115638,24,0x409b2ea54a1423d2c248e1aa9446c355289d8471a6c783352e4493d3e54b794b0a61f2aa54c26a8476c19b17245b5a5447091af7af795527611c68b3d3ed4b95f14c55da977a7cac76c19b172c78a5aa09238af529227611cf4f9622f0a3d2a49c1a7878e230e2cea814a0488ab26ac8ad8ceb8d8435af32c58c2f0e360c7b2c5d5f0f79623ee0e3a3c68b2b36291872e2d6893b5ab56c46c50e4633aa3615a744ae142c7270e5c31ed32c58c3a6388e658e23458ab022c09302880410),(8201,67670070,17,0x409b26cd0d6a448c25158a371ea4e7878e6a8e2285d11b154c22361a152488d8493c3c735a911b0942c1aa4710e5028c230f42854c248e124a053d3861a942a2e850d54491c249e9c28f4ab93064ecbbb42c5d874376d24709268583b52e7ce142ab4e9b5265418502948b1222448875b2b8a1b086c8ac459814ad593970d94d893062cc0a0e0eac58a12c0c2010c0910),(8201,268996662,17,0x1026c996e4d99af5e3da7d244bc34396124709836d8a12faa446c35238871ab4d893e34fcd9e0c7cb50a9427227621cd83363c48b18d51c450bd28964617261c9b335e847a17db612470ba346db1e2418c352859a977a7de992b42c50a54491c251e95324941854685230e2ced9b10e85dbb43751247092a1bcc88f85b062458fb52e54a075028d1b506169d522d4991222448875ab564e18b9eb5a6559584dd5badcf97d32c454d160eac5ad3a284b030c0a302480410),(8201,2148044854,20,0x409b2e4d096e4d917a70ca8302a8d0ee950bc2e4db83860cd78f435754470bc3861b120c5b547117d69448c2e4c192342cc7a1e2890d85b162418db52ef0e187a65a912b62c3d327151a50605230e2ced0976285d5a76c38da48e16859d1e38b4e952468d915265418502948b12224488766ed5ad73cb958719972b08ee32c57c268f270cd0b173962e77962ce1746cf1a6870a995a743ab16284b0308043024c0890),(8201,55590,17,0x408736edda142ebeaa24e1e55449c26db973e48c342870ad0a14f5a92470a456215aa8923878d524709c34d8b352a5dc9b2451c983226854991c498316255e6471240c5b54711729428546111c4c2983167a70c126a5da942b429b937429512470b62c49e9c2e51c987a54cad12743d08e903146649997461c984890e9a72e1ea312b56a577a7ce313275895665cb230e4c33030c09302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p75 : b75.all test = true := by decide +kernel
def b76 : List Entry := [(8201,104742,17,0x439b76edda74db491270be9224e17478d6efa24e17c78b1236dcb9f38569d3b76aeda48ac429f0e38dca9e3f72ef7c248e16e54f9ebfc3ee2584ff0ba48e189038909842352855f1f3c70d5d6e7db952ce4c124e18bb936644d3af5e9d8611c462e6b5223e17429b0628e8c1a24f4e3f3c58f9b89ac08898426a8e2289c317a75e9d86d8c462e3a30e8f1a24f4e352859e9f36d4b95a76e9f1ad28e1726091a7a7cbb936f4a995a24e878f5eb5791f180c27d2046a74a313256d5ab57158970e1461b143d7fbc9f0309fb35fbc910309fc98580c3e64c0184f3d3ef4e352854c7795206132b449dbf940fad84fdfafa6574184a9d7c7cf261c90a043459992666c3332e8c393),(8201,2136358,6,0x408736ed9b376b699624e12c7d99736e0d302860e09b366b658b0b61f32c58c27b4cb15b0bc3c732c5d5b0bb3ee0e3a3c68b332e6d81430b449db56abdacb140ac229b142cccbbb3e78df1962361cb1c458d54b571c9d3796370d86ef99634e15a24ebe3e39b173c598147071c1a3066cd95a24eb336c0c332ec0a313246b59666d818b2ccdb03038f32355b11b15a5c2871e646999b6060cb32ec0a3022c8b12274e9d3604491b4e5d1930e42850a10d247153746d3973498b079ae44b93a6599322609242880804),(8201,4233510,17,0x408736edda14344912709230d0a1c2b429ddbb435992470924818f9c6a54bb93651c983226854a09238adbd3ee8d9a2470c53af635614470987a70f9bd51c45ca50a7cb6c2385e9f36f4e186a5da942b429b937ad2a2385e9c2e51c987a54cad12743c7a0cc9242819997461c984890e9a72e1ed333766cad127599b34c4ca30e4d8120cc0c302880210),(8201,33593638,20,0x1029d78f572c69930ad12d0e1d0c5ad77c658e134ccd978d88d8ab57c64546c2f4e9f3d8cf20d84b8e0cd0b34385518726c093030c0890871e83324cc89727368d36a5caeb4a23e1d51c45da9522768d3a175b9f68709342c5caddaf4b5491270922ed0b1ca492248f849342cd4b9522b4e89464c3a40c80804),(8201,67148070,16,0x1121d6a996338d84ab3225eae4ae2cb1550c3962c2b84c2d12f4cbd3ef4e1d2b56a577a7ce1d62548d5a9656897a6599b6e7db1e3875b956644b96a95317151b0b03072a3d3874ab022ccbb22c489d3a6c08924e5d1930e1a9c6caa906c250d88565548361ca4286c228706461eed9e32c69c2656893ad0e342a589b022c0c302451004),(8201,268474662,20,0x1029d99bc634b386bbb3eccb9be32c69c269e953a66cd5b5c658b384d33365e3718c83610cd0b1532b4e89461c9b024c08b030421c7a0cc933225c9cda34da972baa888f8759911f096d51c5429512470b62c49c98325da9522768d3a146853726cc1924d0b172b76853d54491c2d8b17726c9393066957a692248f85c99367c9342cd4b9522b4e89464c3a40c80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p76 : b76.all test = true := by decide +kernel
def b77 : List Entry := [(8201,577830,25,0x1361c0a141c913176ed6a133e88f85c9b22f0c1ea143599247092726c8cba49158890a7069e1e726cc173e72ed6adbcc90f8491e6e5cfb43856eb438d0a964818a04895715713122553970d76addad6b8c592b0bf3629f1a3cc091f4e19a162e72e5dad8c8a8d8433024dcb9f3cd0b3438558116060a2008403a916265c3a1525dac5e6cac27b8cb12b09a14c0914401083922e4c07375ea5ed69797c278a54a880210bddeb4af85d9b35ad2ba38581022d83363c50b17461c5bd3ef4e3d2ab449d),(8201,626982,25,0x4d970e5d5af8a838187191403086c66807c2903042c52f5cff8d71c250d7f8b65617468f17141dc987244dd7a9ad2ba984a54a605c4c34cf02f84304d71a57c3ad2ba3848b63c50b17461c5bd3ef4e3d2a761d5bb56ec6c54380c2f8f0ee31819c359f9e37c63025849718c0ce1766cd56c607d2c249c1a7879c9b3010e372c513863e5f15715fbbc62a8184e39306f7c550309fc60547c2903042976246e31380c3c625018456296225c6388d5b7069c9b3038a6302a261685021c6e593866e7cb95976ed5a48ac571b147c71b062c7ad5c51244ac2fa450f85a972a51f1c5c19f163c3891fbb73be2e2b0be1c78fdfe32b8ac2e893e1c7bbe1f730be3c7ce1a14e4db930443ad3aa4589),(8201,2658598,18,0x40a141247154ad2ef775248e13f5238870b7429d1b0c71d1e34c238b46124709c973afef53e8e13ed8ba30e1aa4710e16e853a36e8f1a2d35c897274c91317af24762bd5a6a47141e199238ac21d58b125de9d3e2871cb1626c3a16e5fa922561147dc9b221d48b1265e1d39e30a2585e1c307ab5e8cb9d89748e0f0aa162871c8d52e91d85748e0f0aa162871fa1624b89224e15a7449c977387124709c5a744aea248e1e17491c271d9f36648cb7429d1b308c5872f2e3230f52891d85f1c1c2dd0a746dd183c6a3dede6387c23b79921f0cede67c7c361e993ae8c0a35bcd8871f0ed8bb438d8f164818a048966cad1276a718b8961e31c469e9d39738d317309c6c7991a2c65811606032008c0a10),(8201,4755750,11,0x136050a152bae8e22ef4fbc3c723d0612c44a85f7479d1b246833d3ed4bbd38548988f475471116a54ba40c52a47d695d4c25d20628f4e3d2a64244a95d71b1177a7ce5e786c5754f0d84d5c3621479e9f7a70ad4af67f9d71b09bb3fceb8d84db022f0f182ef4f9cb372c65562744950a3478dd9a9b606c39558981234ac51b6044c3d3ef4e151c1acb022c0c14a95f1a57530977a7d8116060a3d38f4a99401081dbb76cd98176868c248e1d2a491c26892b14d0a1c08c08182254fab36a4cad3a25187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p77 : b77.all test = true := by decide +kernel
def b78 : List Entry := [(8201,34115878,7,0x1365cb6cac57af4cd9c5614c18b1cfdb287c3fb788bae0c7875ebcd9c50f853061c59e9c7a55f977e78fd0b97ab3f2e7f2c561f0f1ae58e12fc658c98433022802342a58a56adff193784b94e32c459e9f3841d187449d1e346c51d8142850a9526449130a60c58e309224e1611244c298316612449c2e2489385d1e35322489853062c70a91304aed5bb4285e612389c23bb7d2270ba3669e1e3048f97bafa248f86b248923e124f871eadaa48938494a44ac429f1a7861f0e3c5cf913976b56dd2247c248f372e7da1c2b75a1c6854b240c50244ab8ab8ab6f92a4e12cc09112a9cb86bb56b718ae4e18cf871f3dc6589384d270c5da163972eef8aa4e16e5cf9e6859a1c2ac08b030c0914401082d3a2518b),(8201,67670310,25,0x4d870285072608d6a141c98225eeddad5784911f0b93044f5097dbe9158453936635712470b9304686daa48e122f0c1e2e7ce5dad8aa90f8777d21f0b936e4c113cdcb9f6870a92bad0e342a592062812255c55c4c48954e5c355bb76b467c38f30247da166060e270c5ee5de37c55c2dcb9f3cd0b3030d0e156044a2008403a916265c3a1525f18b6561145100420e4c39221cdd7a97b5a5e5f09e2952a200842f6b4ae7611cd83363c50b17461c5bd3ef4e3d2ab449d),(8201,268996902,17,0x40a142a5d92c238aa6112f0ba14e8d9a16b449d9ae44b93a64b4d612c5a3092384b5d7d8551c2fb092385b962ee8f1f746cd3932264b0962d18491c25aa6112f0ba14e8d9a16b44b93274a98250e3cdbaa4c89d51c5ad2ba385e9f726dc9832b449d6a54b8b932e6b93a6ccddbb2e82892256199244ac25bbe1f470ba3c6890a3ee4db93066b56b6f3690f84deefa43e1491247c2e4c9b3f2dd1b7428d1e24d0b352e5569d128c5874818a048952b4d876559b16258996a753872e56d5ab8ac56959b16b870a3d0ecf1954361caac43958a376569d566c48b93574c95270955a744a316987272e1f8cb119345833030c09302880210),(8201,2148045094,20,0x4087666d78f9634c984316d71a57c25de9c7a54e99b2acda932245c99b2e5daf316cac27b8cb1530f1be58e1e35cb1c25cb3a3c6851b7a71e953a66cddab5b8c595f0f18b6be137c658af84d1e4e19a162e72e56df1915c21a35ac5e64ac35bcd9584d8acb1a8ec3c658b385d1b14687270c5cf342cd0e1532b4e89462c3b030c093022421c79b4686b4ae961246755f111a0d896a8e2d695d1c2648966a54eddbad0e15526569d125c5cd932e83930e489b3276eddab4284b48ac4ba47158470a7879c9b70689182f42d4b48ac53248958470a3ddf092384d393649c982265a163976850bd8bcc2584f4b7428d393648c50b1dee90f84d393649c986a5c8996859a1c2ab4e89462c3a40c80804),(8201,643110,8,0x4d932e1cba97bff1e5309ec5b50ac3c658a985d1234e489628283b9306de9f7a71e95331a247b569418159558950a34d89363c5ca16a951e9c2aa0d8aca236222f4cbc3072bbd3ed4bbd3854a54ab54eb8d85e9f2f5e75d11b0977a7c8bd32732aa41b0b624d8f362e52c54c16361a9b606c26cc3d3ef4e3d32572ab15ca9c206c272a5f7a7cab838e8db83261b176c51b1e246ad5a6c48f2b36a0c2a3428b06461c59dbb76cc3bb66d6eda48e125c6f52384d11fb77dcc2f8f166e5d40a3e1cda83070aad3aa4ca91625004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p78 : b78.all test = true := by decide +kernel
def b79 : List Entry := [(8201,2723878,28,0x4d810eed9b38b6c138657d89c4e11ce853a3c68d98b362456e224e114f8f1a376e5d0fa24e114f8f1a6d8449c32b944e2708e7429d1e346cc113f2312b14ce1c561c6664ac38d731584d9ec52c44b19b1164c187718b8ce1c6e64ac2f873e3e7b8c6b730ba3c6cd0a956fdc682b09f14e0d39366245ab7edc89585f0e3e7aff0fb88e13fc5c89585f0e7c7cf1a726c5393044c879166eda94f871e7d1c5dbeba387eedf470962ef8f1a3e4559b30ac5230ea4c8b09661cbbb6a53e1c79c47170e288e1fb8711c258a3e3c68f9b50283a00845418526548b10264c9b366f635367611ca053c3ce0d1b3166d7eda24613dc5489184d2b146eddea9b44ec23940a36e0d3c3c608bd3e8c3a0082c43d32b449d),(8201,4821030,29,0x499302448af7b17985f09ec97c4e891a7244bbd2af4fbd38acd98148c384322e4c3972ea5ec5e6d4c27b25313a2469c9128f4abd3ef4e1b50605073366cda491c44abae8e22eecf9ab1732a91230ba2479a9434f4e15226ed5ac9e6d8c2fcfbc3878ddbb5e3091784f3d387ef5ea9848ec238ff9d309613d7aa6d23b08e7a7de1e386c946c86c552458d85d1b241b2ab15491c5e17479d1b2439c1c3462cab36a0c0aa95d7531177a7ca3d38f4a99461c5a00821689),(8201,34181158,8,0x1361cb9712f7fe363e1fdbc45cf5ebdc4cd9d84b0e7878e14bd73788f5e4c5971e1c9cb86a97b7c9b530eeda89612459f9e28f4e3d2afcb9fbd72f71be4a617448b3f2ef4a943ea873a3d7b8cb116744950e7479e9f3868da830283c6891a3eb5527616a55b1e2e58a2a143aa547a70ad3228361c46c4d48952952ae34ce3612f5e75d11b0977a7c89cbd8dd48d84f3d3f7aea511b09e7a7da9722f4e15ca9906c2d89363cd8b942d55259186aa4e230d54b64617e7cf1baa938bc3552c1785e1c3d552c1d87caa96309eaa96cec2f4fbc3c70d98e2aa48c355271786aa4e1b0e55627448b3b3e6fbaa92f0ba3679c1c306875ab86c595d48d85b122c7959b54694185438506461c59d872eeda9569b4b13e2c4871e396a55cbb6b76d44b0927c59b972a51f1c1c78fdcbb76e71be4a617449f163cdcb9f2a5224e8cf8b1ee0ec4f8f0e297f8b9b1b0be2cf871ee1cc5c48fb984a3e3c7d3970c70d1b506169d50283a91625004),(8201,67735590,8,0x1365c3932ea718b6a6128f4e3d2ae48bd3e6cca8301c546ad95538d84be55483612890d88965510361caa2c6c3954c0d86ae554e3612ef4abc2870d98c6aa46c2672a911b0e55223617a65a976a50a91a95de9f3979e9f7a70ab63cd8bb62848b06891aa3b1655626c48f16295b2aa71b097caa906c2532ab116a92c553ea923b09ca92388c353091d85e9930f4fbd3855b176c51b1e2c4830e8d678ba91b099566d4180ca870a461c59d872eed9bb778ddb470b72e7ca9138b4ea9326d4180ea05291625004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p79 : b79.all test = true := by decide +kernel
def b80 : List Entry := [(8201,269062182,25,0x1364c0af2245ec5e617c27af2a1ce8f1ac585cac3330b9d8477f8b0be13d8cec2f84377962be17448d167244c2b3628ba30e105cb872eaf18b6a6129ff18b784bb9237b8cb13a2459c915439d1e34a0c0a0e6ebd45d4c45226b4aea61299533af85b126c79b140c58ba30e2d00410f4fbd2a760439721c98376ed50fb0561316922b15d3245612c4aea182b0983d33e7158667ca1f0daa2660ac260b9e7d238ac2fa450f86648a130cca2456128dca973c4a67ce2b0be3c5871fbf76ff1962ce1744ab3a24d4a113cdcb152fdf0f8f86b77c3ea6129df171585f0e3cdcab72c5cfdfee87c7c359d126e58b9f7478c1aab76b635a456124fcf372cecd1f2f8958b1ae62b08ec6b547c359d126e58bba3cecf9a2ae48b9306c555c55c57f7d1f5709f726c89548513974c5830708b4ea916a4409),(8201,39346,2,0x50a14a9ce6c78bd2aa6c46871628451124429106464d010),(8201,561586,2,0x12e850a176ed66a5da163855c9930508a20cb4ea22480809442918b),(8201,626866,2,0x126548972ab222531d88b0e7478d9834885220cb4e89462d008),(8201,563506,2,0x508f4285d9ae4499d51c4e4c9d6a548a21460b944449106461d010),(8201,628786,6,0x10e0429b0af5e7a7ce5c9625c38f5ee2e486c271d1e5438d5caba5ce23848bd2af4c9c6c51b1e4c38b125060ea81229397101d102),(8201,629026,2,0x11a2478d69112a8ec4687363c5ca221459106461d004),(8201,39348,1,0x1368d17a54c9d42451934041089),(8201,561588,16,0x418706cad3aacdb030a4c911625001),(8201,626868,1,0x12518b4021089),(8201,563508,1,0x136850a11fc5121b0b62c1b55d44b0b52ad8b17f12c4e8d362c79e1c2460a212275089461d010),(8201,628788,1,0x1364c8af51753114918b0b9587bcb15f0ba2468516726cbbd3ef4aa122f4e18461cc9d4021089),(8201,629028,21,0x1060c08776ee8aa24e16e5cfb42872e71a382613977bddf1f09f6a5da1c29738d1c570a72e712140ce4db9306438422b4e899b66cb6c62c6a6d8c2e853a3c69e9f36f4e18461d0047a650913a84481),(8201,536875446,11,0x1369dba76e9d54b2061bce0e3a3c61810246978e56288992ebcfab363e9dba76e753b0f8e3a30c08123d7d4f9d85f1e1c6958a2e7c8a932acdab1e25193),(8201,536877238,27,0x40a1428369221e1a54483c34a46878697120f0d2da41e17e7cf0f396297120f09c6c78b29126674ea88183c2196891f5248878694880f0a91266a9b1360c5873a3ce851a28488cda545b4910f091a14db5d20f0bf3e5ca3922668b69221e123429b62e51c913258950e6a443c245c197448d0f502940930224486ca243c34e7d3bd39b062cfcf173f629b89141e1d1c283c258bf4e141e13c718141c49c91334ec72e121e138e8f393245d1234b478a134d8126044c201042856915a458af8c6a9584abb3e65d1a14784b03052c48b5232c632b08a767cf0933572c63570956050c49bf3df0e3cb47bb3e25d993459997402083324cc893),(8201,536891574,11,0x14e9c09b6edd54b2461706150a346579f1ea448860409119aac7ab126d193),(8201,536940726,9,0x43973e5d860a240c26140814ecd3322eccb32e7cd93b722dd3a74f97d1030ba3c488973e60d2932ac52b368c9a9102d68f),(8201,537399478,11,0x136459b766f795468e13ce0e5ef2a8d1c279c1c2a44d18a63648c36ad531bc961707091e7068c195e7d59b404178e10ac50f8122d56a99631ab84a9e9d546d1d8474f7c7df0e3c598147070d3024acdb022a4c9820ac52b1ea4409),(8201,538972342,27,0x43a1265cf9f631a0a270987668f8e153dd9f32b4789402083322cc9139aac7ab128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p80 : b80.all test = true := by decide +kernel
def b81 : List Entry := [(8201,541069494,27,0x10e8499f56c3b34c0c14cb1549c255d993eb4789402083322ccbb3244e6ab1eac48b),(8201,570429622,27,0x43a1265cf9f5717ca270d87c70f303053154a27095665dd9a3e3852d1e2500820cc933224e6ab1eac48b),(8201,603984054,27,0x10e8499f5ab589ef871c3cc0c1497be4513845167664fad1e2500820cc9332ecc8939aac7ab128c98b),(8201,805310646,11,0x53a7026dbb7552c9185c18326979f5e3958a1ea448860409119aac7ab126d193),(8201,2684358838,27,0x10e849973ec56fb7c89c259d1e3543651385d1a3156c5aacb83342c78e14df154ac255d9a7260c8e14b4789402083324cc8b32e4e6ab12ac78b),(8201,536877366,27,0x10e6d1a74e8c0daa4e1605206d5270b02869b9f2a5d81824439449030d3adccd01384b30289c31760488728920616040c11a74e856fe06d2c2e8d3f3e7a7cd0367616c7991a1cdcfb72a5981420e4c124e18bb922644d7a75e9d06d5440c2e4c98bcd0e363c5181022549165e393864e5d79f5a247878f1e859ab8c0a8d872c60570962ac0a18af8d302b84abb3e6483324cc8865a247b32e8c393),(8201,537399606,11,0x1363cf8f3ed5adaa486c249b163ddd4f9d85f1e34a4cab367cbab14383098f1a75aff2a80c3fe55418481a6c48f162f5ef5d3ae3613c5efdacaea86c269b123d6aa9da1b0b62469b1e2e5832f3eacdaf1cac52b123d187),(8201,536893494,17,0x1021cda75e9d7a1336aa385c99317aa9b13a1469a1c6c78a15369c3165e7c9272e3e858a15238a9d8e6a491c2d0b1c36d4b9528a051a24a4ca830b47890f1e8508f4aa1b128146ad655343615028d363c583333650c3324b448f665d1872622448b169c9b330e9d3b1cb851384e39326cb878eccba30e4cd0a60518125a3c4b03080410),(8201,536942646,23,0x10e7c79b3eb547c70f59f35506c2635c541b099d5f506c2f8f1c28384b72c19b953f664634c0ce11123164a030e58b2061342b1a6067088318b38ab46ade6389e1c2838f633b23610c61b966e7ca995a247b336cc933224e6ce9f3a924562254dd1b7448d1e6e59b953e2a9d6994440c2d4a942332470186648a0308a992380c332470185d1e146895399b240c34e63b1247140617469b1414d8f12326f5991030916e7db952c3a7553407611ca0508129c323269c787),(8201,537401398,24,0x409336a559196250784538349c3972c3dc1c9b2312b162a941e15e1c70a70687b83854cc79f1e7d6f09183c2f8e1ec8e243c34144878457d9121e134d8f372a58f971c1aad6ca68c9c2593862f8c6a9384a87a956d5acb1a0ac228f3936e0d172ce0e5ac6854ac229c9b7069c1c2a6568f12c0a3024c08909b1e34ea0d8a3624fcf9e2c5e950a94183c2e0e143490d8aa4860f09a2542d6550c1e134d8f362e5285e712183c272a4460f0d4a8c1e12ae0e1a22d8f362ed8a122c1ad5aa9b483c26c947b7fd548784cff5361e1365d7063cbcfdeaa6383c343ccaa0f094bed8bba3648316b3e54887848ae0ce8d9e5e7dc1c7064d0e9d59e4b1567850e3a344ad7f346de1374268d2470cd1aa9612a45b142595534785d123458f2f3e9cba70cbc70750287a020a0488),(8201,538974262,19,0x1363cf8f3e859c5f246c36970a7c68f302861008b56ad2e1478c778e2348041920cc8b324dcb0e0cccd9f2e26048932312b147b4b8f33365d7061c29c1a6048cb02260850a11e828362b2ccdb83272baf3e39b1628a050630ccb92a11e85aa94446c395488d84b5f5c7979f1ce0c9a666ca281418c332ecc911404042d123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p81 : b81.all test = true := by decide +kernel
def b82 : List Entry := [(8201,541071414,17,0x409b0e847a16b2a941b0b838e0c9a666d40a316999ba1954a0d85c1c666dc19306970a1c1999728cc913a74db4b1533369613339d1e7428d1b5e7c9272ebc7270c8c9871f62850a94491c3528923869f35248e136d4b9c2a51993246940a50614991222448b1a38513874c9c2709a394dc9b624ccad1e284b0308043028c0910),(8201,570431542,19,0x1360489156d6371e5617e7cf5a5c78754cb13cac396332d857061ce8f373e59c1c34ccd976053157156c67546c219b962ec0a1560498113028850a1423d7c69546c255b160cccb94666d40a304a85aa1e7755384a383943ceeaa7094707071a666d40a30cc911404040f8f3e3cfa1de248d85b96402083324dca9f666d9912e3832d1e25187),(8201,603985974,8,0x4d8742847af42bd6eeea86c278fb336c4c942b432a8f1b0e553e3613eccdb63c50b068f5efb336b8f165e7c30e50299973046847af52a90d84ad06c50b068f5e836285979f0c3940a665cc3322489d3af4e9ccda48e1a666d2c26489b2c491934e5d79f5e393860e3e850a1ad492384a50b14ea6d24709b6a5da163850ab3264940a22a4ca83025010),(8201,805312566,7,0x136053a7229d89f39f9e3f32471587a9922b09ed2638ac2d8f372a587197468db028293862ec0c12a722b6ba4c561a733689385c9936dcf8e6e54b3028293862ec0c302444850a16274ea69cbba3678350a91c54f9a913b0ba3c6da972a50728146892932454184040409a75e9d7a70284cdaa8e17264c5e9ce851a6c78a086040895245978e4e18daf3e9cbad123d193),(8201,2684360758,9,0x10e3c79f42cd6b595448d84d2e147ad363df7791385b1e34dca966050c5ab5de341584518ef2c59c2e0c1ab56b1a0a1b08a31de388d372c54ca01041992664599b1c18b93814e9c8a76273cda45616c58f5f3365611c65d1a36293866060b92a7229d8b1cb8d93858143869c9936293866060bb02444850a162753e6a6d1c26d3970d5238a853bea6d1c26da972854728146892932454184040423261d68f),(8201,537415734,7,0x12e5cb9f02c58aae1589f9e2f6b198a1f0e00cd0b3f2e79812287312b1157244cd0d944e17264c10b1f3851384e3a3ce8c3b3268f9b5020509932e5c9ad33cd9585d1a3d4284cda4561746891140414182c64daf3e9cba70c2842d123d18b),(8201,537464886,15,0x43932e5c9bd740d9584f5eadc4d03984b1c7478d283064daf3e9cba70cbc70a101e4478d3ad7f95506134d891e2c5ebcf02e3612f7f2ba01b0b6247ad553c036134d8f172c1979f566d78e10ac5230e2d689),(8201,539496502,7,0x1265cb97268506d244ac2e8d1222a0c1936bcfa72ebc70a4e190101e225c09f2e7d6acc0a12ad5981424fcf17de6c4dcb96ad5981424b8f262c9cb863e6c710502052d1e2518b),(8201,541593654,11,0x4d81227cf8f1ed7795436134c09302818bb0227d59b52647185628829102644e8f6974b112fea5c8c3457471117064c1ab5fbcba58497f52e461b3fd4ba3848b83260d152e7979f566ed59a59206c264d5a486c44aca2362bd53c88d84f3838548b83268c2f3eacd865e3901010ac52b123d187),(8201,570953782,11,0x4d9f1e7c7b56bbd921b0926c58f7753e7617c78d173eacd861cac52910264478d3a83628d891e2c5ebd33ae3612f7e83628d891eb555338d84d363c5cb06404178e10ac52f3eacdab123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p82 : b82.all test = true := by decide +kernel
def b83 : List Entry := [(8201,604508214,11,0x1367c781227c7ef2a86c3954f9d85b1e2cc09173eacdb022a4c98201872b14a4409911e746a0d8a362458f17af54eb8d84bdfcaea86c2d891ecaa9c6c2d89363c5cb065e7d59b404178e10ac52b123d187),(8201,805834806,31,0x10e6c08f3e3c8b553ed1d85f1e34c092b36a4cb02260b8e562831052204af1e2e6cb97027d6ad59f9e2e52b567e78bb0284a67ce1f0be3cdcb96ad598142498b2e3c9cb861c41408146d18b12bc787),(8201,2684882998,9,0x10e04f911e3dacaa5c6c3954d1d85b1e7070b1a566d8110c5d812605149930ac50e20a440b973e5c0b143651384c58c666cac38b8d958571e0c72c38daa5616850e157261c91335ab272e1b29b1260c59d127479d1834414083638523161d68f),(8201,536877478,27,0x40a1428309221e17265d1a30488d2bd59b5d20f0cc91c1e15e3cf971d39b48f0f0bf3e3d22b10a992343c333690786f9920f09f133369078579f1e38f56a0ba488785a9522e8c177478d12a3acc887848b42b4759910f09168547164818a048952a56706c4c0c129ea8d8a9b02445f973f71e30785f9f1e78e15a952b38a8c1e16045818255ff5c60f0977c7d70f3c70a8ea74ee5ae32703c268e3030d8f17234db176045b1e64689160d4d8126044a200842855ad9631ab84b15ad5ad143621594918d84d4919a361aa48c6c2b85095c3c71e0d6ac799631e132d0e1e6856cdf9ef871e767d68f68544bb3268b303051997401083324cc893),(8201,536891814,15,0x43932e5d0af96279584b332f89588aa0084199214ecd3b3ecc89b324e9d3a76edc0aa95d2c354d89b062c118105628d195e7cb9222acda3262d689),(8201,536940966,27,0x10e5cf973eb64f944e12d597067c58f0e14ecd3b327c4c9977b1b8f2b09ead8ccb15857062cb8f0e14ecd3b3e656891ecc93322ccb939aac4ab1e8c98b),(8201,537399718,11,0x4db56ed5a612c5023612130c6c243610c11f0e7850e791b09617c70b302048f1f313a7ceeea8c6c219f163e7afd51be7613f7ea5f154a880210f2a8d7c251f1c2a5df167c7cf0e34ac52b36a4c89b56ed5aa63792c30268d2130b60c11b142cc08123064f5e9d7f2aa36b0b6245c316b3668551b08e17870a3a24c081131dd54c784c9e34bcfab36ac52f1cac48f),(8201,538972582,10,0x43972d6891f424cf9fbe2513859977668f8e5a3c4e25629f6af38386171e1eecf8e7668c906645992364e6ab12ac78b),(8201,541069734,27,0x43a1265d5cb164ac2c0c14cb154ac2545199f2f7c8a2708a7664fad1e25004933dd9f5a3c4bb326883322ccbb3244e6ab1eac48b),(8201,570429862,27,0x43a156b57ad3e5ae1439f8f3cecd1f0d6ad799625613cd0e0a9f2f2c4f2b0e58ccb615c1873a3c296891eecfb43868b303051997c55c55b19151b0866858a332e5500420cc933224e6ab1eac48b),(8201,603984294,11,0x1369dba74d247140a1cb092384c046a50aeafa48e16c79b146e54b302048b9f22a4cab36269dba74eaa574b0ce6c19b1e2cc0812562978e22655892ebcfab363d193),(8201,805310886,27,0x10e849ab2ebf1962ce12cecf8f6060a62ae2e31655c2c0c142a667cb9f6ab2e0cf8b1ee58289c26073b3429d993eb4789665d00420cc933224e6ab1eac48b),(8201,2684359078,19,0x12e5ad1e26855adbab88b15ad3eb5d21e3613c3eb4b5c2970f3c3835ab1e6f96384cb43879a15932e7fdbe44e1747870a5a3da1512ecc9a2cc0c14665d00420cc933226d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p83 : b83.all test = true := by decide +kernel
def b84 : List Entry := [(8201,536942758,27,0x14a9d3b5cb688785c9931fb6887866c8fe96c3c2207b912e4c197e7cf112e5af5e9b7af7d20f0c0bdc483c3324707852062812f7120f0a83020b9c12bc78e3f5e6d36d2443c2e4c9112fc79f6d7483c2fcf973d4db4910f0c8a5b483c221c897260cb69221e1914a440785f48d0f0d29141e15e3878a10e44b93064f9189324207842360cd8a1789324207842360cd8a362e78b12a74eb6aba21e16a54a4ffea5c3c2e850ed57443c35973c60f0ae1c19d186a50a8f7e7cf64da21e191c654878443912e4c19d72443c2dcabb327e7be1dfe478785f0e1ef8f9e2c44bc89d3aa2060f08640116891f52470786a4860f086aa6383c372a7311c6c5031640107087429d18747891aad5ab40923786c324668d86d2814a0c097665f8f3f94918d84d088124668d86a9231b0a814a0c29322442e1e392040c50f5ab57b7ca32b09f81346b158530608394081462c59b4a050911946db1866ff946de11ea05281220c55819634c78548911963347842360c532c63570953336acedf28cac229b06299631ab84a897c39f8f7664f9ebf26ce55467e1caac43940a30216891f667be1cb47897460f3b3eecc9a2ccc93322ccb93),(8201,536957094,9,0x43973e5d8a18289c26140814ecd3322eccb32e7cd93b722dd3a7cdf523848973e60d2932acda326ac529102d68f),(8201,537464998,11,0x13645ab56fca637b0b83864c1e9d7afd51b43616c48b960d6698d923099a9e6554785d122d67caa34709128e0e383260f1a5e7d59b5e3900410ac50f812255ab7e5f1b185f1c3e7874e9f3bb8d81b0be3890a3e2c18f9ebf546f9d84ff9546c617c71f1f3c38d2b36a4c98562822b1ea4409),(8201,539037862,10,0x43972d68f13267ef8944e17668fad1ea04099f26d5cc9e5615c38f2830216891eecfbb3465991665d992364e6ab1eac48b),(8201,541135014,19,0x12e5ad1e264c9972ed7f962ce13cecf8f5060508333e5ef9144e1502053b327d68f13267bb3eb47897664d3324ccbb3226d18b),(8201,570495142,30,0x10e7cb973eb2e0ccc93e2cccb9f7468d8a1d265cbb9b3cac2fcfba346d70e14216891e4e6d3814edca90c2589f1c3038fc87460d362c48217566d58a52204dba7229d54ae9616c589085624b9a5e7d59b562978e1e8c98b),(8201,604049574,8,0x4d872e4cbe32c59c2cc933226cca830289d3a76e9d54ae96188d8a360c58b995e7c892566d78e5629193163e5a814b47a91625004),(8201,805376166,9,0x43973e5d8a18289c26140814ecd3322eccb32e7cd93b722dd3a74f97d8470ba3c488973e60d2932acda326ac529102d68f),(8201,2684424358,9,0x40970e7cbad592140dbe53158729b11a4c18b332ecc933226c713154edc8a7ceaba384bd39d7d489d8473a3c48a985628d11566d499464c58496a0529162168f),(8201,536893734,15,0x10e3d7af0151b16322a36128c48902a7e05aab8d4a8d84ab022c0a18ab6999b60608e4a943612b94850d84a0acaac556cb336c4cb03047254a1b095ca4286c25051a6448816a1419922290a202010350b36b2c696709aa8e0e3028631a593f0b73e54cb3368021066499912e4e9d7a7029b02240953a75e836aa22617264c3428548a02048216368c9a72ebcfa70c1d689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p84 : b84.all test = true := by decide +kernel
def b85 : List Entry := [(8201,536942886,23,0x4d8766d658d2ce1358d2c81871a6067084318b38b1a59030e34c0ce108dcb186e7ca99666d99266449a70e3e1cf8f3ea48a0c0612952b3e3c7121408dcb0e0cccdb72a7d99266449c4a7aa890185b1625aa38a9a89220616c5893936e4c19234e3536d2c58b690184cd491c0617428d1b6e7c7362c49a912a527553407611d3e753d6044ac245f9b3cdcb372a7e9d6d66811c2d4a9423340915869cd02476174788ba36e8c1a254e6809130d36d2284c2e8d39306ccb6284b59a0470916e7db952c385044e191930eb4789),(8201,537401638,18,0x1026c78cba42078755d20f094bdfae90784f54ba41e15d2103c379a1c28b8f0a345579f1d4286a8881e1bcc242078663840f0ba1468768e081e138dcf956c78c116c50b17a142a547113c3c2c2488787e7110f09a3ed8f261c71b172cc248878584910f0b89221e17478d1c615443c2e2a88784e363c987362e58ad29221e1a58483c34aa9078699d20f0973857ba520f09abfdd2f8784fb63cd8ba61c59c9b32608a4281ab56afe46f2585a1c2a78a50a13468898668d5130953046f3438d8f142cbcfa72ebc7270c1c7c79f1ea509f528248921e17264c3e3c70f912a5d31648507069c9158a68d22b0969ce8f1a153469098668d23b0cd1a47619a348ac228f149a348ec334691d85d1e146a8508d1244c2e4c982334670f85b1e6855b172858754a13f78d54b09f22553974c592144c383075a3c48489367c7a98aa30784ab62c5c709b38d2c8784cad123e6d5c63549c38ab88c954e5c4a71e1d8180cc08b02880210),(8201,538974502,23,0x1361d0b2ccde2ce2898d33b38433838c0a18666cca0084199266449a70e3e1cf8f3e859a8fb848d85f1e38c0a186e5ad7789436115de388d372c6500420cc90e0cccd9f66449c0894d8126044a10a1428d0a6e4d9832d8b14253a644e2708e9f49244a270926e58fd2992449c24a6471161c2a850b49158a64912b08e153a64913b08e9d32489d8473a3c28d3936d8b1424e4c1922808044e191930eb4789),(8201,541071654,7,0x1369d3814f9491270b9326c2302044944814d81160488149f3a75348ac480812a6e891a14fcd9e3f4286b3626a54a11992c554d8a850d66c4d4a9422e8c0a34490101c113862e269d3af4e036962a666d2c26673a14e8f1a08c08112a4978e4e1968936bcfa72e3d193),(8201,570431782,23,0x43a15224fb4d8f779633e1343db9f0c5ad71ae58e134c0c1440127c6c699c6c2190045a25b961edcf9520cc93336cc8939b02253604981128428d0a14e7ccda44e11c6db9f24d0b142baa248987547114a0922489849372cd4a1522808044e184a3269c787),(8201,603986214,19,0x479f368d9a8802372cc0a1866488372acc8d08fde588d850040cdcb106649b956644c89666cf978f02b57c64546c2c08952956cb336c0c3132472571312256bd9a64646c2658186871b1e5e38fb022d0a942d5151b154ae25c2873022558146458910a1419912490a202010359a19634b384850cb1a59c240f99664599b6648bad123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p85 : b85.all test = true := by decide +kernel
def b86 : List Entry := [(8201,805312806,27,0x439b469d1a7113862e55814606092008428369224e1e6a449c2e851a25129a72e19814604900421cb0893858103046853894d3970cc0a4e747b8ab10e7428d12401083930e4899135e9d7a7034995130b4281181024bc7164e188955a253975e7c787a11e3d5af5ecb030ecc9f2c52b69962ae12d8ab88ce322a3616858a155a24786665d00420cc933228c393),(8201,2684360998,23,0x1361d9a1de34b3848332465991666c9a70e3e1c79f42d779544e1eeac464d5aef2246c3de588d84cd4fb2c471b146e54b1a5c7852008419926644706666c9c0894d8126044a109d7d531d8474ea491589b162541d187448d1ea57cc91586f9923b0ba3ce8d9a25475be6470916e54b0e14808044e191930eb4789),(8201,537415974,11,0x136ddab56aaa5e4b0c76c19b172cc08182478cd7bf5e3d0caac441b126c5033e3854f16b366a47140a152e92386a991130b60c59d1e2411a942ac081823dd54b386054a155330985b06245bceeaa709470702382060c9734ac52f3eacd8f8f1e7dab553090d85b166040918a86c543ba911b09148510100941b14caac441b122c6958a3eacd865264bab1e25187),(8201,537465126,27,0x10e5cf9f2e25648e280c24a638a030962959f48a030924e5d3160d34071585306095ba48a1f0927e5df165c18f56ac9cb86ca6389c2983167449d187665d1e342871f13265defee6cac27ab7192c5617461d122ce8f1a14bc7270c9cbaf3e656891e1e6ab12ac78b),(8201,539496742,11,0x1367c78f3ed5adaa5d2c249b163ddd4f9d85f1e34a4cab367cb861cac5098f5efdaa0d8a65754361401081a6c48f160d1af5d3ae3613c1a746a0d892020d8a043d6aa9da5f0b62469b1e0c58baf3eacdaf1cac52b123d187),(8201,541593894,27,0x439f2e7cbb161c6ca2709c21cb651384c50b57317122b09c60509107245c9833bcc50f85f97de6287c2fcb845c18f58b994c71387eca427086604500428e8910f9cc5f64e1385d122871d187665d1e34287093f265deb9e6cac27af50744b8cb13a2440e3a30e8f1a149c32f1c9cb995a2579f1e1e6ab12ac78b),(8201,570954022,7,0x12e7cb9f2db38a270bed944e14e5d3160cd9448f85f977c597063d42b564e5c37dc644e12c41d187449d1e346cf8a1c265cb6cac4bcf9b977b26d62b0ba249cb965e7dd1e366852f1c9c32d123d18b),(8201,604508454,11,0x1363cf8f3fba9f3b0d4a880804f3bdaac251f1c3ddd4f9d85b1e2ca4cab367cbab14383098f1a746a0d892020d8a043c58bd7bf5e863754ae12195d52b85b122255b143c5aa9d71b0dea1c553b98486554ee616c48c1c6c51b1e2c5c32b36bcfab14bc72b123d187),(8201,805835046,6,0x439f36d4f8f6ac3096231698182048bbe2c7cf2932acdcfeea7cec2f8f1f526559b34ac5091d6abcef2e3612f69b122c7af5fcaa9dac2d89172d754f0d868362995d50d850046c5083624d8b963c6979f566d58a562578e1e2e7cb9702b566048a2e3c9cba62c405094c10723169c787),(8201,2684883238,6,0x439f36d5ab4c243018584b150a98491c244e242811b16604091e30a4cab371ea5f17752e761a95101009ded52f84a3e3878afddd47616c78b17526559b34ac5091d6ad5ab9e486c2d8b302048c1eb366050a92446c353ba9c4709c6c5cb54922361dea551c2d8b962ae8f1248502302044c77552ce181428554a4361a9bd54ab85b172a59c1c747891148502382060c9a566d58a562578e1e2e7cb9702b566048a272eb8f262c405094c10723169c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p86 : b86.all test = true := by decide +kernel
def b87 : List Entry := [(8201,536959014,17,0x10e6c0a7629c8742891ae51c54d8491270ba3448a987264dd6ad212449130b9326122b10a3d5a43a14e8c1e344b547153d66491c249c9b7260cb52a535991130eb36228dcab73e593862e12d735368e13752388d28156b9a9b4709ba74f9a9b470df53e8e13ee8f1237113866a50b9a5028aa830a4ca008204d3af5e044a77a66d1230d54cc46132e8c3a1469a1c6c7891411a4ca8985a1440202270c58a9b5e7d6894e5c7878f1e049915e457c9f58ac3de4c1585f1c3c7d214155fbcb11f34598953064257adac8a0d86cd6f06c4f0e1e30c4c95287ed5a5028c65562b3952c8d84ca83028d164010433241999b5a247b32e8c393),(8201,537466918,8,0x4d8d1a247caa383c369418159558950a34d892f3ed8f17285875ebd7b87060f0b83070d1fb88183c369b3c60f0bf3e6cc243622575430784d5c362147abaa78c1e12b6af3ee0c1e171b183c26dc193862a5860f0d440c1e1a9f183c2e8db832e0e18246ae5ce0c1e138a0c0a3f94e30785b122f94830785b126c5ca6570c1e16c4b2b860f0b624a0c0a6c5db143c5ad5eb5536c07872a9b0f0d4da41e12472aa5b0f099365979f30b8f579d7183c25f2ab157bf52a40785d183655b146c5c9165e7d71e34b850e0d1a24ebd7acf11b8de137c531b984c9c5060d0ab5e651bd85e1c3195d19584565546461f32ba3c22bccb1187c70d36247979f4e5ca165e393860e3ed5a9f3ec5a6d2c449f16381c71eb56274fb51b690d8493e2c1c33e1c70f1f373a74f9f5248d41b0947c713977c58f870c7aa3b14f8f51c30787ea8e0f0962e7efd51be7613e9cba62c1c34fa9e551a984a3e2cf8e077c7cf0e34a052932a0c2d1e25004),(8201,539039782,23,0x10e6c09d3a7d248ac449b963e7a74fa6e893a36dcb1f3c68552ad4ea9973b0ba146df1f3c6a44c9144e1b0e247158665d22b0be3e7b19922b0b9226ce1915330913869b922e4d993154c91d869cc92276122e8dba302a65d23b0ba14e8dbe3e78d12bf4db123d3378b299b270ccd922616c5091a991c446453c66384c2d8a363c49c9114e4c1936dcf961c12253a73aa6d23b0d47627478d0e246e75aa9244ec24aa4711a1c4549928a05283080208129c3271e1eccf8f667c0ad6970a7c68f2428114081c61b960c7d68f136ad5ac4ac51d7065c3c728106051eef2c57c3de388fe58e22c68cb322cc933368c393),(8201,541136934,23,0x10ed5a816a7c9c6e64ac265689b8ac41879eb51d70f5c18f0e08a0418153e6c79ff7793f85f1e1c19b9513de588c9fb3de58b384cad123cd3336cc8b3244e6c09d12d553247612551d8aa9943b0be3878d283050728142274f9d4df9b48ac44a9ba24e8d9a3cdca9f152263b17931c261f26c453498e130bc2870f18a74f9991270b9326c8cc962bf33e91d84fba36e8c3a3c6890a1c80404129c323269c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p87 : b87.all test = true := by decide +kernel
def b88 : List Entry := [(8201,570497062,18,0x10e6c09d3922b14c9144e12c7a73a3c6854c91c4e1992289c22a648e270cc91c4e1747851a9891c4c331c48985b1e2f31c48f85b1e6c5ca161d5e9d7552449c290a15227d3974c583049d3e9d79cd8f16a739b4911b0b62ce8d1e365489f4e5c35aa9b48ec2da589b48e1f0a60cd8b963d7d4da584f9b8951d8bce2a3b09e295f8bea4b09f4e5d3160dc5588e1a1ca0c281480208134ebaf3f4ebdefdb491c27a73a14e8f1a2cbcf9b2a453975e393865a247878f5e3d7aad8a165e3832d127c7b32e8c3b3371e3e2ae2818d322b84424085033336b448f461d9972acc893),(8201,604051494,18,0x43a75e9d79bcb692385c9912bc79f36548cd811aa4b128143844e48ac42aa9923b0cc914261d6648ac34e66d22b09b6e7da912a5050e40202094e3d3862f4e9b68e26d244dc3cb6923844af1e7e6d75e7c7b91266240bf7978e1fbbe90f8578f3e21b1e6870a4caa4261685024fddf552c2d8f1f4c3938f6c513040c54d919f11b14bf33691d84d846c787373e9c7a70c5cb078f66bf78b2ae12b5e3d56c50316ef1c454f995a247b32e8c3b336cc893),(8201,805378086,23,0x439f363cfa9ac8a0d84a56b4b853e348041e485020e0cdcb096e54fd991c634b384440918b2c1587bcb16709a1412d2814e0d08318b38a048c5960ac3de58b384d0a096940a70684186e59b9f2a656891eccdb324cc8939b02744b4d9d8bfa9b3b09ebea6cec27cdd4762e2a50ec2d8b1e34a4ca83050728142274f9d4922b112a6e891a7e6db963c7c55648ec554c91d84d129133cc1d869ba36e891abe660ec2f8d1f307ab56a54dd1b3478a4c91c56199e48ac37cc91584f9e992384c37e67d23b09f746dd1828e8f1a242b498e130d3d26444c245b123d31d8a9b625acd8888a6c78a372adcf961c804044e184a3269c787),(8201,2684426278,23,0x439b1e7c0b5654185264d281422b5aef2a89c3de58d584c9a5c28f242898b2010107061366d5aef164ac2a0418156b1671778b25615020c0a2bde58b384d195a247b336cc933224e6c09d12d5f5247612551d8bcbea3b0be3878d283050728142274ea54e66ca130b6286cb245626c58953746dd123478553ad7ccba385a952846f9923b0df3245611554c91d86f9923b0ba3c28d12a77cc70985b1e6c5096b7cc8e122dca961c804044e184a3269c787),(8201,537481254,7,0x4b97025cfad59f9e2e9158894c5622d5922b1124c592144e5c31f9f63270a2709c7479d993ee8c3a2468d845020509932e24b935ab3cda4561746891ebd338d9584e7f3365613dc6532d85d1e7448d165060c9b5e7d397289c320082842d123d18b),(8201,539562022,11,0x136446aeb8d88bdfb595d50d84d36247b29d71b0b624d8f172cbcfab361978e401042b143e0479f1e7c8b58b0ba5849778d4be135cb0ba3879a974709a2261499566cfa62c5d2141cac50608ac7a91025187),(8201,541659174,7,0x4b97027cb9f94c71587298a1f0bf2e7a64b112ca6c4e891a3e6d3061c1140814264cb932e25eb9e6cac27af7196238e8f3a2468a272ebcf9b32a0c270cbc70a401042d123d18b),(8201,571019302,7,0x12e5cf9f025ccd944e1ca6389c2e893a3ce8c1a36f9c48f85b977c78b260c114081c7c50993125c6977bfb9b2b09ee326d6c2e8f3a246979f36a0c165e385272e510044e1842d123d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p88 : b88.all test = true := by decide +kernel
def b89 : List Entry := [(8201,604573734,11,0x136446af54eb8d84ba4362257f2baa1b09ecaa9c6c25efb63cd8b922cbcfab361978e401042b143e7c08f227c7ef2a98c3dd4c25849262c5cfab36a4c980c1072b14ac7a91025187),(8201,805900326,9,0x1025a814a4588871e7c8b4c2589316253ea7d83b0be3c7cd2b36a4c98485072b14185cb9f2e7d6ad59f9e2e52648e2b0f53245613ce8d1299f387c2f8f372e58f9b4c1870a462c3a0101168f),(8201,2684948518,7,0x4b972e04fad5ab4cd944e1c666cac2e48997468f142f33691585d1a2594cd958729b11a99b48ac2e8d122c9830e08a040a36264cb9726246df2c59c2db291585d1a25beb92385b4912b0ba34488ef8e2df26cac3be588d6eda456174689343844a9628a0c19369cbaf1c29386401042d123d18b),(8201,536877490,2,0x50a7429d0d51c4e4cb52a44d982e511124429106464d010),(8201,537399730,2,0x4b96b448f442918b),(8201,536942770,2,0x122453a74e74c89c4e11ce4c91365d11230b478944291064021193),(8201,537465010,2,0x1265ad1e88509402118b),(8201,537401650,2,0x11e847a14354715ad6aa51c269c9b32d4a914428c1728b44a2243d106461d010),(8201,537466930,2,0x47908852d123d1064021187),(8201,536943010,2,0x44a74e9ea8e29bad2ba385f9f1ee44996a548a2146cb9444491064011193),(8201,537465250,2,0x4b96b448f442918b),(8201,537467170,2,0x11e3448f6a3655621c691126c78b944428b2d123d1064011187),(8201,536877492,1,0x136853a14e87edae9617e7dd1a6c5891b305ca21223d089464d010),(8201,537399732,1,0x4b97424d0974122b1753245616c18b14ea648ac2b830e36e8d183249091148080f462d089),(8201,536942772,1,0x13645393229d36d23cac2fcf97ea648ac2b830e36e8d183249091148c98f4021089),(8201,537465012,1,0x125008462d089),(8201,537401652,7,0x106041ad5ab270c5cf5ab56a7e4d944e17265f1c3f94cd9585f1f4c1870a367ae64e62393df1f7c39f1c3c68b3024c0c30284482d1e25181),(8201,537466932,26,0x106041873a7cea8a2388a3e38f8b1e3e9cb86a91c43968f0f0e74f9dbd488d85f163c7d3970d54c89d86fd4fa27613f7f9a9b4709b7c7cf262c9cb861cb47872a45499506140a102644893de58b385d12746d09132605201084481),(8201,536943012,1,0x4da74e9debdfd4ba585d0a1c6a2360cd8a16fd2c4e8d362c79f9f246cba1223d004464d089),(8201,537465252,26,0x41873e7409d07ba911b0a93245f160c10f1f566e041a91c554c89d86a6913b0d4922761257ea697470d4ba48e125530ba384c3e385df1f3c98b242818aa9324422b363958f5628589972e4cbe32c59c2e893b3ee8c1b32848a008287a31684481),(8201,537467172,1,0x1363448d1ed59ff26d8c2632c696f099379558aceb936be1379634af84cd9ff2c5bc26f2c71192a28d3624d8f2f3e5cb141d5151b1633aa3612e56be322a3612b22ea0d8719e41b0952e52cd96d83c6c393678d85d12355646d81b0e55483617428d3624537c551b0957e79f973e6cc55c699c6c25f1a641b094c69546c38d320d84a15325ad59b5536c2584918c6aa5bc264dd7c6a546c39558aa571362848b15aa75c6c395589b122c5cd2e3cbcfae143830f461d0914011089),(8201,536908182,23,0x439b469ff4ae2e1767cd99d51140c34ed6b5402e134c0c2b146d81221aa22818581028469d3a1671a60670996060835284958a36d48950b6e9dba7435a9103094e6a440c262a4710eaa5440c255810246958a5a1489f526559b122e5cba156ce3032561cb1819c268cb030531960270e32c0561cb1960c269b9f325483324cc88a5a144b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p89 : b89.all test = true := by decide +kernel
def b90 : List Entry := [(8201,536924310,25,0x4d9322440a6c092326c089030285d0a10e86b4a22e16a54a0b664c911974aa554a89612955332586aa521b0862c491937071c1a16a05184040405810eac8b55599737962c9585d9b34c090a6060a48c4ac58cac9585d9b342a5e344a56114e4d982ac489320b42a916a4409),(8201,536973462,18,0x10e6c893229d3491140c2d4a97a692228185a952e588ba3460cab362a9d3d60445c2d4a912f6af550247611c62bd7a75a04911b0866a508bb3254ffe9627e7cb9eb54f9812470919d31d887360cd8a17a7fd302585d9f2ee4899314e0491170e93409612b34091d847360cd8a116c5cf16b3540891848bb32e8c1a5628d880b6e453a7cae8818797d1030ba3c7cbf32a20612a456853069499562959b522048b972eae32aa0612acc8b32ea040a5a144b3368c593),(8201,539005078,24,0x40a726de58ca4e135ce329384dad0a8c589932b1a252b0ad0a29c1a726c4a316e0e1926c093028c08909b2e8d2c962e1a1429512170b83850938346ccdba912c5c26a9729222e125cd488b84d1ba512c5c2e4d99228c98b50282a020a0488),(8201,541102230,24,0x40a726ae58caae12ab4289462c9b022c0a3024426cba54e8735222e1a0d4a1522e0c9b356e96522f0d34912c5c2d4a9722668a48e2e58491c3ce892384e352ed4a1523468536a5ca157244c9ba3524897848b832e8d9a248c98b50282a020a0488),(8201,570462358,24,0x1029c9aac0a632aa4e16050aad0a2518b26c093022426cba1468536a5ca15254aaa511709aa52445c355288b84d12a14e9612470d2e248e1ea9491c278e52c248e1d29491c270b3a346da9724d4a15228c98b50282a020a0488),(8201,604016790,16,0x49914d8126044c23262e1d5ab664658b25616048519666d8182e52ce32aa4e1665cde32aa4e16050c48c4ac58cac95871ae52b09b1c2b1571658caae16049b962ec0a393660c95aaccbb028c4a91274e9b0244559b464c5ad0a25008),(8201,805343382,24,0x40a726ae98caae12ab4289462c9b024c08b028426cba34e851a14da972854938346ccb08962e1a912c5c26b9611170f35222e1346e853e58491c2e8d1b6a5c935285695ba5f48bc292258b85a952e7c93834e4d99228c98b50282a020a0488),(8201,537432342,17,0x1361c78b1e850491180c2d8b1230d4a172aac50652645d0e51240c2614449030d0491240c32dc449030ba3c2b94490309b3448e728920613052544903095a12e824894061512440c332888185b062dc3888184e3a3c6a548a030dfde57c0c27dd1e34d4b952829c9b24e4c19462c38987418445030d0491140c31dc445030b63c1b5445030972c48e18d51140c252944503099a11e856612180c290d8abbe3e38e1eace8f1a612440c353088185d0a357f7a5f0309f726cce8e22061d29700c264e363c58c066a5c93528545cb932e850491280c2e8d1228e4c1b329cb8a4e19295462c3ad1216e56a95a6c048c1e1ba0786c395d00d84d0b62644cd809183c3632aa01b09a56285b132247270ed42972a1ad58b5372ba02b0e53405615c18705562dc8936c4a99151e3e502e2e16a54b85972ffca68309b5a144dd340561148c587cae806c32e5ff95d061362518b4e143b62f95d885067c7df0e3458f56d3281cc25ab56ba0706c3038b8d85f1f1c9c3970da6503984b1e38c0c3028c0910)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p90 : b90.all test = true := by decide +kernel
def b91 : List Entry := [(8201,536926230,18,0x1026c3a11ebd7b34bec8d84cb3367cab62c1999728cc893af46647153a1ad332384a39306cc912c9cba52a9c323261c2d85266843a91c5429f354a8e136d4b942a1d99322a4c9a506168550284889122c58ab8b8a9584aad0a70cd3746d91334284b030c0a302280410),(8201,536975382,23,0x438b363dbb38923018540830683372d1f11b15acb1180c26bfc460309e1c19b965220c896e7cad9914c0c8b84462c8a061a60645c220c56c67646c219a946e59b9f2a656890accdb324cc8939b469c8a69158a648a0308e992280c259d1a2429c983666422512061b14eda48920616e58f92e51240c26ce1a15ca248184c48a692250186b289220612932250186644e0308e2ce8f1a2429c9b7260c91a74ff9520309b255ab7f2a40613c49a9422dcfb72c56752b4da589f9f364a9ff540de17e7cddba75409238489f746c91ab595534184d362458f553407611ca4ca830a05084e184a3269c287),(8201,539006998,18,0x4087369d3491c533692384b4e747aa4710e7428d50a54491c34cc92384b554a24617428d147260c9b229cba70c16858a154aa23865512470d3e6a951c26db172c70a548e21ca051a52648a830b42890f1e3d0a1e2830b86cb83271b1628a0518664432d1215997666d1872622448871d997274e9d8d2570ac271d1a4e18b9b464c3ad0ac0a3022284a010c0c10),(8201,541104150,20,0x1026c3a1419922342d333646cd2ca89617070cb336ccbb3224bca94170d9a0cc91b6a5da912ae0e38326940a304e8d3a7aa89238491bd69511c2653972294aa3261c2d0b162843a94491c354a92384a87664c9281468e115265685506048891229c5cb1289c361a1c32562c7b2ccde58e2325ca9a461c9b024298115a144b03080410),(8201,805345302,20,0x1026c38f5e850b34b2a0d84cb336609352256850afabea0b84fb33661a9522d89160d419926645a952e4e8d7a74f5994470a70c6f5a544709924588a52a9cba3261c2d0b1421a88e2a75f97d44709f6c78db62e5a9f354a8e15028db52e543b32648d1152654185a14488914e2c7b2ccddae32c59c26999b32d0b172a8c39360498115a144b03080410),(8201,537448470,18,0x409b0e850d52445c35238950a35ad288b84cb52a44a47a97485c341a912aba890b85a95285d21b106a152488b863d4916361a92446c2e4c9b6c783352e548c76c19b17285acd48e2a9244bc37ea7f11f7478b3838d4bb528548ba36e0c9a5028c0b97265d0a1aa489584a252a45d1a3665418148c5870b0ec4ba142c735388e17478e14e6a951c25489b5028d2932a0c2d0a1d48b12224488762ae25622ac0899b95ab270c5ce3a3ce8db22c683ab16298145a144b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p91 : b91.all test = true := by decide +kernel
def b92 : List Entry := [(8201,537497622,9,0x10e3c58f2255a612180c2d8b121d7bb7c60309fcae180c2e891ea8e180c352e30185f1f3c3b4c9a030b63cd8a362458d2b36a4c982e5558a0ca440b952254bca6380c2e894c7622d593974c59d120ce8f1b3460758b16ad5c914061247b1aca030b9226ce1960a240c38d050185c91726cc98ad95c50184f653140612d61c2890309cbddbe50184ff0e140613865d1e746dd18246ab56ade4ca018665d4030be3e73f9a5030b73e54f172932450186648e030ba3c689559911c0c246694703095b76f29b163332061991380c2d8f116c51d182468cff5cc06136dcfb72a5cb0ebd73e50184fdc5623d7eeaca0309bb9f280c27f2b8a030ba2478d56bcfa450184fd6befa890185f7120309c3ee8dba3050d125c793161c9cb86152ed4ab0e3691d85b4b13e3ef8b1e3838955ab3bfca06f0ba24fcf9eaa680ec2393862e531960570e32c0de16e7cb95e72811c33aaa89223616c58a272e1aa8113b08e74789732c08e12a44d1b52654185028423161d685),(8201,539529238,9,0x438f1e440b5962b8d874cb16b0b63ce0e302858d3024c089030acda9325c32b14a440b812254be72949c26dc196048d18b162ce52a24e160488e55ca4e17448d9c358cac95872c65670dcc5cc471d1e6459814246b1ae52b0e58d72e17448d1bb55ab272e1b4ca56b0e574a5617c38f69962385981434c09393644ce344a4e1c6894ac2e0d393665811302884ba162850b1ccae2385d1e385091a2280828306d4995028423161d685),(8201,541626390,24,0x1024c991372c59170a30fa658b384a85707159b142ccd5d32c55c25568512c0a302326ae9962ae12ac0a2d0a25c196044d3024426cba342cc7a090d89d1a254185121b0d491c3617878e12a0e891a1c18db52e50ad4a09238893834735511170948f4121b154922361344a8549223612542a4911b09234383352ed4a15236a839226ed794a45e13d43ca544b0947244db83849c1a328c38b50282a020a0488),(8201,570986518,18,0x40a1412471288e2e14491c270d479d32268f865b69225617468d85502518b15323887076c19b1e6c5cb4d872e56d2470ca9223e1952446c32a489d84706de56d1c3bcafa384fb43859d1e346da9750283a91625a852a44a4b9b7aaa523b08ea952847a52446c219a972254e52c289617870a1eb5429491170c7a52446c34a489d847066a5ca918ed83362e50dc76c19b176c50f16eeaa4bc2e8d9a0a8c38b50294093022448875719552709560458145a143ab16284b03080410),(8201,604540950,18,0x1361c090c0c2b14414881702455c6554ac255814ab8caa9584ab0283853030c0890a12f96d24709b52648a830a0520202118b0e261c090c0c108d5258950a1c90d8aa4b12a1438347a1aa488b85a9522d8a17a1412446170dea9f486c27ea7121b09c2ad8f2489c2e161244ec355291d84cd4e247613855b1e1ca05186c5c8b62818b2020205c997424cba1aa8923875992470962894a9b32454184e18520202118b0eb4485)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p92 : b92.all test = true := by decide +kernel
def b93 : List Entry := [(8201,805867542,24,0x40932644dab6b1657170e58b22e12c78ba30e166e98b2ae1ad8cec8d84317d31c4591870a5559b706850b3356b56d31546c29c3862fa658ab84b43d31955c21d48b325568512c0a3024c08909b2e8d0b31e830a243617469b162418db52e50ad0a91ebbe8e2e5f445c26db1e3e1a7227621cd8f360c5cb12d54445c2523d0612446c352488d84d68c248e1d2a446c3a5489d8471a6c78b120cd4bb528548dab51a948e2f08ea522c6c21a3b62ed83163c4a850512c58d2a2584ac76c5db062c50939226dc1a328c38b50282a020a0488),(8201,2684915734,18,0x409b0e850d51205c2d4a94231923b147a9748ec25cf0e486c552470d86a486170d4f24361a95486c352488d85c1922736a921b0942b3ae90d84b9e1c1a3ceaa648ec239b1e6c50bdaa1cb692385c99226db1e6c51b170c5acf75225e122e0cba3668c58ee9652c26559b5469418142e5c9a12e86ada48e1289cba52ae8d1b2265418148c5870b0ec4ba142c72e368e17478e14e656d1c25489b34a4ca830a05075a1548b122244887571955270e2ae2ad2aa91585d1a3c9c3372c5cc9560503ab16298115a144b03080410),(8201,537513990,4,0x4d871e2c7916ad6cc243613c4b1a951b0f3522361226ad69954d616c78d36245959b5264c172a90a2b14185c8952eb3a3ce891b3462b56ad33ca1586d3cdae5617e7cdbc3072695e2b0b43854b943c91588965314261ca6287c35bcca62b0ff94c5617c7ce3a36e8c1e2e52648a130cc9143e1bd33e91584fcce24561385ca3a3ce8dba3048d0a912b29b14b746c91a313158b29b15899c289c272e5f99fc47db1729c4ce1584e19746dd18747891a145ab55c65552c35a5245621521d187428d1e22549272e98b24281918b0e261c88f224d6add2e91584f3a344b19992b0eb32256123de532d85d1e7448d16566cc982e94aa4282920616b44a50e15008),(8201,539594758,6,0x1022cd892ec5ec6a50ec23bccb1530ba2478d5ac5b512c24b8c5c530e37283617c38f1a392b7cb16b0b63cd891a4c38b288e2e5b511c3cf0a2384d1c9592389b123498716226d499506139728a052316243c3a959c5c617097af5921b1127c68fceb8c2e12e78e48a0c2e1297b77c61709fd1c185c2732b86170b6247b29c6170b624d8f17ca4185c2d89363cd8b942d51640b86a388170daa92205c248f1bc6a2c5c38d470b871a98170e350c2e17c59e143878dd48962e1e6a445c26c8e35522e1aa9445c244c98c6a205c3523888d54902e1338d458b871a8e170ba3c6ea471117064c1a1d6acd2c8c2e1327959b5469418543850b5a253870a226c38f22ddec6a5cec23bfcb15f0ba2478d5ac585d2c24bbc5f5f0e372e3617c38f1a3f2b4cb16b0b63cd891a4c38b2e8e2e585d1c3df2ba384d1f9592389b12349871622acda93260bab142eb4aba548ac22930e249cba62c8c58748504a01090284)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p93 : b93.all test = true := by decide +kernel
def b94 : List Entry := [(8201,541691910,6,0x1022cd8b125da6d2c44b7c9b6b0ffbe4de13dbb690d86a6d23b08e747891ab5ba58896f962ddf486c353e91d8473a3c48d1f36a4ca8309cb942aa052316243c3b56ad5cf30361cae185c3a6570d84abc28732ba91b0993c6cc243622590d8aa4881b0d4916361746dc193048d5a486c44959b506151a1595440d872a8b1b0e551c361caa606c3954d8d85f1f7850e655523613278d98a92206c352458d86a48e1b0f55243613c6eaa521b099304b2ab154910361a922c6c2e8db8326091a542870b5a253870a226c38b1e45a612c44b4c9a630f9a64c613da3090d86a6123b08e747891ab5a2588969962d1c486c353891d8473a3c48d1c566d499305caab142e55ed2e70ac272e2b11eab74aa9584aa72f95d89d123c685261c8c58748504a01090284),(8201,805933062,4,0x1361c78b1e45a612c44b4c58570f3a308e1226959b5264c4ad32c4d891a566db9f6c7930e2c5caa428ac506172a44a9733071385c997478d9a303ac5ab76922b15d3245612c48f9ec6b284c38d650f871ad42b0e35cc5612c5ca625622ae489b32c158b1a182b0b922e4d993166da25123e17d1289c372251384f372c5cfca8944e12a472aca270ba24e8f1bbf7b299a2b0e93142616c509162fdf0f9584ff195c5617448f5ee2b98ac259d9f7478d99ad95131584b3a24e8f3a3660d56ad5a648a130ba3448f17994387c35e650a1f0be347cf5699448ec24bf997530da99850ac26265122b0927c69f9b3e78bcd29c3e1ad34a90f8491ec66949c38cd2958719a53b0ff8cd2e13c6b1ae69709b6e7ccb5225ca94d261c4c3574991130912fa4d88ad5991c532250f8789911f09a726dc983247298e2b0e536234d89373ed8f176854a161c2a556ab74aa9584a9e4e5d31648505261c1918b0e261c88f224c6acc2e91d87a6174b09e24a8d0ed31658c3ae8c23848f7a64b61747950e7448d16566cc982e94aa4282920616b44a50e15008),(8201,536910226,2,0x50a54a750a6d8b943d54d8872214691062c45112464d010),(8201,537432466,2,0x4ba1425d0e51c5cca89384a917264d9828b42a2242510a462d010),(8201,537497746,2,0x126548972ab222531d88b0e7478d9834885220cb4289462d008),(8201,537499666,2,0x47908852d12151064021187),(8201,536910228,1,0x4d4225085),(8201,537432468,1,0x4d4215089),(8201,537497748,1,0x4d4215089),(8201,537499668,1,0x4d4225085),(268435465,17830294,27,0x43a157181543095ad940b2184b3c3c7599720cc933224e6ddbe970dc366fa51370d3eafa4dc249f972a45d9a7c38f1fb97eeca6e2a7d52c9b849352214a977668f3b3e646cebd6afa923b0d3e6fa8ec245f972c49d997a34fdfbd31d8a9f353476122d89062c5dd99767cd0e7878eab14ac4ab1e8c98b),(268435465,17832086,23,0x172eddbb2b2a87869cabaa1e16c5891b814cb8948910c481133769d36d7483c2e8d362c48d996a4428d2b4e053db0483c244453604483e3449f9b7c58f9ebd7af4cd2c1e1a732eb0785a95226e05536254284322048d5ea74db5d10f0b932d4a913669b120c38b53814f5c110f092114d81220f4c917e6de953ef0f1da16718d943099b5946d2184d3c3c7599b402083324cc893),(268435465,17838230,16,0x43972eddbca8689c2f8f1f6448d4bc68949c38d048b8428fc68649c2f4e956244c89155af49c89c425d99345aadd958aa8158453b3464abc3a7a4caa10289c229d9a12ecc9f665d9926644d93a74d81223215895628da3262d008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p94 : b94.all test = true := by decide +kernel
def b95 : List Entry := [(268435465,51384470,27,0x43a156ac9245c426fad1ef4f8d0a8043c3c7644acb1409c2684d6c55c55b15501b0860af0e9edf2c50c258520105483322ccbb3244e44d9b45117111bed4bbd3e542a020f0f1d9d49b8a7526903610c15e1d3d7d549184720203442b12ac7ab148c98b),(268435465,2165313686,27,0x10e855df1550c256b6f92c8612cf0f1d665d00820cc933224e44dbe9348c23675f51c4611cf0f1d563d01010ac52b128c98b),(268435465,18354454,31,0x172946486c41a524562148c58724f8d3e2cf871ea31511710592893884a3161c8bd32f4abd1af0f1db91a1da8efcbab1e6f68121b092ba0286c228586955a5bf369c797ea048ac24ae80a1b086148c5877c69f167c38f4587663bf2eac79bd60445c246d8091708916164d596fcda71e5f981127091b60245c2144a3161de997a55e8d7878e90),(268435465,17840150,23,0x10e85abdde4d2184fe4e34861c9ac593481586fe4d207e11e385372a75b9f2c6acd5c59405c216fe2ca07e11edcb373e54cbc3a7999b402083324cc893bb72adda77ca9238581024fcd9922dcb3e1c78fcebe694ec239e1e3b7afdd9d2bcd9585d1a157cd2b785f1a1c64dbc3a79b966e7caa70a9c7a70c8c987),(268435465,18356246,31,0x102e4a8c50d883569b2c6695846a70afcda71e5fa8d22b092ba3286c21838a7c69f167c38f498a48b882d59d346713847270cfcda71e5f98d127091b63245c2143897a65e957a35e1e3a42e528c90d8834e9b5658d54b09512bc6a70afcda72e3fa8d22b08ada3486c2183927c69f167c38f518a88b882cd9d5a68d64709614bc7270cfcda72e3f98d127089d63445c2143917a65e957a35e1e3a80808),(268435465,19929110,23,0x10e859b31f1b502708f245c4163ad0ab47bd3e34e89666ed5ac4ac51d70f5c19f161c7857796286134ccd99402083324cc8939b3674d2ae761be694ec27efbad9c4e17264db73e5873c3c24ea71f3a53714ea2534ac2a040a12f0e9ebe6957c37cb88fcd2e22c3938f1a9c3270a8c987),(268435465,51386390,23,0x10e85aab6b140a1708a0af0e9eef2c50c26af5fbb1ae40f1b086b4b853e343868f7874f372cdcf95402083336cc8b3244e6cd813ab5ebe6389c27c94c4e22c3884eaa6389c23940a1025e1e3b3aaddbe544dc27eedf2a26e13e408bc3a7af9a5370df34a7617878edf34a6e17a74f8eb97e56f14e7429f0e346db963cf4eb73e546a70c9c2a71e8c987),(268435465,2165315606,23,0x10e85cb3de2ca184c9eb5de4d2184d3c3c7599b402083324cc893b936755be544dc37d329b84c9194dc45455e6e21d3a894d2b0a8102af9a53708e1234f4e9b5af9923b0df54c761344a63b1161379d886cda26389c2a0409be694ec23450e7878ea71e9c3270a8c987),(268435465,17832338,2,0x14294ea4f8d1ea554d88d0e2c451124429106464d010),(268435465,18354578,6,0x4385021599b4b3886df7879e9f3a65811562559b563c910142d102),(268435465,537923990,27,0x10e85cb16b18102b08a767ccd9ca0409c225d9f7665f16347ab65036b61df2816c27dc192cf0f38346199720cc933224e75abd69848e030b02049d993e62e50a91380c245c197449c103068758b5629ff4c0ce12eecfb02264910b166753aa05c6c25c33e2cecfb0244483b32f871a7860f2b14ac4ab1e8c98b),(268435465,537925782,24,0x102f5ab54f28d62b0b32e4cd8a2ce0d3024c0890bd6ad54da41e1664cd92502873834e0ca02021e1e),(268435465,537931926,8,0x142c50b1721d54b246152245ba14e8d9e34cc99232465dabd7d549d8558f1c6de1e70685a814e0ca81261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p95 : b95.all test = true := by decide +kernel
def b96 : List Entry := [(268435465,537940118,25,0x17205891221e2ca0561644989126e8dab162849a216285087552c918548954285ba36cc9922269010107a03820e0418),(268435465,571478166,24,0x102d5eb50f2c562b0b022ccb93562cd9614e0d302442f5ab52ef5f5527613f55271b846ab1e2d409364873834a05202021e1e),(268435465,605032598,27,0x102e488722c658a05616244c8966489ab1628f539359997c89c45ab332fce4b13859972c344a3164d81170658127878c10b9421d8aa9488c26558956285b32648f4ba33958fe6a44ec2ac78e228c98b5025c195029e1e3080808),(268435465,2685407382,25,0x17205891221e58b2861644989126e8dab162849a216285087552c918550a52245ba36cc9922269010107a03820e0418),(268435465,537925910,19,0x478f1ef57b450d8853c30f8d3f367cf5ebd93eb0d85d9b6448d1fb57158853c30f8d3624f8f9e2d72f5ab4ccd922d42bd4f8c0613eccdb22c4ab6552c0612ccc9117065c1034b85185c787060a3e85ab4f0f18b38c0ca184cb8306999b20cc933225d187),(268435465,538448150,24,0x5ebd7a3c7876ad2b146db121618bccfac7616e5d3060f0d78b5e1c79f2c3adcb872ef6ef940612c9cb8a5e3838f3f7e3c78fdbe30186a7ce030aa14383052e7ef4eeea180c218fdfbd66a4714c89c061a9a440c2d89066a14a915e34b175e7c72b14ac48f461c5d097cd4881845ba15ca24818558b1245d1236e0cb82069e1e),(268435465,537933846,30,0x162c202022bd7464c3c69e78d887869d4dd1b7448523269c7a70c1cbbe3ef8b3e1c69e18),(268435465,537942038,8,0x172c50a10ec53daa992c29c3271ef8f97746cc87664c8be2ce8512347ad5eb546a6d247091664cdb8325892814e0d3c3c61010),(268435465,538449942,26,0x172048b123bc8a0f0f79465610e24cba36e890a2142c50eea483c3dd51a58439132e8dba144901010f8fbe2cf871e80e083810f0f18),(268435465,540022806,26,0x1723579d4dd1b74485271e5d1930f3ebdcb9e3612e3eba3269cba71e1c33e3ef8b3e1c7a03820e0418),(268435465,542119958,8,0x58b942858a70e7270c9c7872ef8fba366599322f873a1448f1abd6ad51a9b491c245c19376999b264872814f0f383461010),(268435465,571480086,24,0x17af5e8f1e1dab4ccd925c289861f33eb1d8578f4c183c36e4db872e7cb0e80e08381069e1e),(268435465,605034518,16,0x589172453a70e9bcda45617e7db162e1cd928f1ee2b1061f962815859922f89588aa30e4e9b936c093126463d7a7b4c91584953726d812229c297464c3ae0cf8b3e3eb878e1478499a75af56bd67bc891b0891c1999b3e8c3978f1e3e4b1e3619192c48d844dcb14361147e46552c4e112b850e0a3c35fbd67227147c0b85372a196851a2470f666db9f2e8c39626c093c3ce0cb02261008),(268435465,2685409302,8,0x50b142c5ca7ded52584bbe2ce853a3678d332648c91b57ad51a9b491c2459932438dbc3ce0d3832a05281261010),(268435465,537926022,24,0x17af5e814a65b1372e4e65920f0d1992443c245b952fbcd1ad859972649306096a9ef946b61665c9b022e0c9b604881f2c3a051a17ab771be361eea8dfc2e850e0c7d997645999b244e9d2a7cea88784b96374f5c110f097746c953a54f96d10f0b73e5cb1ba76f04910f0b72c7cbba3648ad6bf946fad84f96665d99b664899108e0cb82069e1e),(268435465,537932166,30,0x162c5aa76e5c6286c419f0e147d997645918b26c0892876a79e5621f597067c5870a665dd9f6649891276a9d2cae9616c58bb0224958a767d193562459b4010c90972e1d0cae3cac241d1226287d3a76e9ed52e96160408997428b92464c5d08d2cf1b10fa7b54b8d84ba3262c32008e85107448dbe3ef8b3e1c69e18)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p96 : b96.all test = true := by decide +kernel
def b97 : List Entry := [(268435465,537940358,27,0x10e85cb56317902b0e58a05612d89588abb3e64556b392048d844bb3eecc867c58d1eb55b26d62b0ef92c5613ee0c9614f0f383461997401083324cc893b16ad58a7fd54b384ba008ecfb0226491e217ad5f530961604093b327de1e3172c59a752f8a2543620cd42952ef8b2008c0911207a8c0a54ea4717354a8e16a14a972c11d1222e083a3c61d9f7664d2b14ac7ab128c98b),(268435465,537989510,27,0x43ad6af6f930b617664f98b97ef5532c761caa580c298206742870f767dc193068b58b53f1b8f2b08facb833e2cb878e14ecf99b32ffc8f2708f7c39d0a12ecfbb32f8b1a7860f3324cc8b32e4e75abd7d4c1d85d993e62e5fbd51d8b2a8e030a60819d122c5dd9f7064c1a1d627daaf552ba584bbe2c4875aa52c539b067c38b121aecf999f66aa51370911aecfbb32f871a7860f2b14ac4ab1e8c98b),(268435465,538448262,31,0x17205ebd6a65b15a996283c2ac59b2e2a63b14c91c1e15e2c7cc9141e19a348ec2ac78b14493062c3a5cba1ca2487848ba24284d9eea8d1c3dc6fa38558f5439d1215deb1a3842f72c68e1de37d1c2d4ba51a14a919cac7d51be761563c72b14245cba0e89728921e12225d0a762cdb8326825eb56b26ca0f0ab16298117064d966049c1a4010818b11ac5a9450d8853b166f6c521b0b02248c867c59f0e401083e34f0c1e),(268435465,540021126,16,0x172c53a70e9e34b2be12eecfab14ac48b364ad4b978958a5ae1e38509256b12b156665df165c1870a6648da3164e9c3b4ac50b36c09312644cc6a6b8d88bcfcae3c6c23d18b275d71b117644c93e3e19f167c38d1ebd6af53b5962b15859977064da3164d8111c28b3024e0d3c3c61004),(268435465,542118278,24,0x17af5ab50e9e17be96122ac78b976e5da9144e15e3449966447a3164d810242a1d0b5577c8a1708540132c552b095665c510664999176649dabea48ec24aaa4e3708d5625d99464d58a563c59b3e3a043b72e5cba1ce5693879c8a270af1c348ba242848f3e4e8d3b785492385d0a3e488a3262e843bdcd489d8550a1cac7bb3e2d99322e891b08e0cb82069e1e),(268435465,571478406,4,0x58b9425d3daa5d2c2f8f97464c5ba36e853e1cf8b123c6af5ebd4a65b1372e4e1ccc247615e3c5ef330b61665c9923e983161d42953a70ef4cb227614c1872b1eecf8b365cb4b977eb6f93eb612c7d9971e2918b666c991973af5ea739b062e58f8fa74ea4716154a8e16a14a97223919316e853a3648d3c3c61010),(268435465,605032838,27,0x43a15ab4bcae406c23ca1b10a96b852e1ef8f8e7860f06665f25b14fc9640fc23df0e7861f1f3d5721714b9794850b8450f9794850b8452d1e24685df2c55c2543332e5900420cc8b3244e74eb1669bcdae3617e7cbd36c5cb302480211213e93715321a361481028d767ccbc3018f2b1f36a17140a766aa591709960609536a5d81260618992240ad4762af54cb9d84bbe2cf8f9e4818205beaa4dc23558f1cac4ab148c98b),(268435465,2685407622,27,0x43a172c5aab8a050b842e25622b597067c5870a335a5e481236112e853e1c19d997c58d1eadbe4dad85c192cf0f383461997401083324cc8938162c3b326a752bea48ec24a85f52276122e0cba246873c3c6025cb5626d3a595c5c25f1a59170950b7d2c9b846b022649538d4f6a971b0970cf8b117665d127c38d1eb4c093c3ce0d18401082b1eac52b128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p97 : b97.all test = true := by decide +kernel
def b98 : List Entry := [(268435465,537934086,7,0x53a74e0586d8491c2e4c98b8e8f3a306821b60409118947595113091404294a962bdb4a90984f373e6892020dcb15089c2a70c5d193),(268435465,537942278,7,0x14e9d38161b612470b93262e3a3ce8c3a146821b6040911894ac5e7878c55324261992284c22938f3449010a3acc889848a020dca96089c3270a5d193),(268435465,537991430,23,0x10ed5cbd5af77954d618fdeb93f842ae1e29b951c18fb83262e5fbd9558a3d9d72589c2242ae0c29b951c3db9f7064c16356acf1962ce132f8b1a7860f3324cc8b3364e24e9a0384c23a758a49158894d0142612c669ba24e8dbe3ef8b1a154a6812130927c69f1f7c5873c307938f089c3270a8c987),(268435465,538450182,14,0x1720478f1ef5ead52470785d0a2468fdeaa6383c394cb0785d12146ad9850f0b72abc69f2c5c7858f7a3de8b67ba910f091a89c425c197e6caaf1a7cbae14693161e90286bd5a68d23b0ba1448d5ebe68cec2bc79faa6c594d1ad85d121468b260c1c25eb56af64dac561c9b283c2983863e6d811706451660490047068818b162344ad7f18db4b0b0226c9272e9c7850f6ad6d536961364970a5c3c33e3e65f16401083e34f0c1e),(268435465,540023046,19,0x478f1e0636c82e1b2ccdb132c0c30244485a2e2123e3c0c69905c36599b60608e34e26244c905a2478d4810305a166d3c3ce0d18666ed658b286134ccdb8306500420cc933225d187),(268435465,542120198,7,0x53a74ec36c248e17264c5c7479d1834c0812364624eb142a992130ba1449f1f34f0c20207a8cd2aa2612bacc889866cd2922611334b886b73e548a020382270c9c7a70a5d193),(268435465,571480326,23,0x43a1175c69170922e213ae348b875c49170891a150048d7b6c501b0bc3079b9f0cdcb20085483324ccdb3224e24da32aa48984aa24e2951244c254889a4dc529a4898448d404138f089c3270a8c987),(268435465,605034758,23,0x43a11af6d9203617860f5eef2a86c27f6caa1b09ebdde450d84fae3c2999b1c190048b90b8a3c6d72585c2f8f0e1fae520b8430d0a8023336dcfb72a5883324cc893893a750b14122b1362c48c917860f0aa532470986648a1308a2546644e130916e55b9f7c78b0e404138f089c3270a8c987),(268435465,2685409542,23,0x43a16ace58b2861326ad3c3ce0d18666d00420cc933224e25cb14273a1449f0e347a75f31c2611cf0f184e3d010089c3270a8c987),(268435465,538456326,24,0x17af5e8f0d78b1f33eb1d85b975e3c3c0b50ed2b142cdb024413044c1c31f2c3a04bb72e1cbbcfac513853972c2978e4e1838f3e263c79d7a3d54cc7615624b965e7c72b14147c7bd7a3f7954d616c48b963f793165e7c72b143d2050c8c38ba12f9aa94708be51c4265f35528e117c938958b1255d0a22e891b08e0cb82069e1e),(268435465,538464518,7,0x4b972ec58b916ac44e18b8dc5e6cac38ccd9584b56eb148ac249f163e9c3272e1712b1154011c913c40cf2d944e17264c5c7479d18342849b895ac50aa6484c2e853a3649f1f34f0c20207a6716130d87c68f4cb62996484c354cb0985d0a746cd127878c2020582270c9cba70a3d18b),(268435465,540545286,15,0x10ed5cb37a04eeea446c31f2a9a470b6245d78d4814b06087c8b83366a4711170647382060d5ab3dd54b384cbe1c69e183cac52b12acd8b8972c509523c4c249f1f7c59f0e347ab4d2ac2612cf0f184e5ef58a12dd0a746c93e2c69e183cbcfaf1c35010089c2a70c8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p98 : b98.all test = true := by decide +kernel
def b99 : List Entry := [(268435465,542642438,15,0x10ed5a7878c5cb3dd54b384cbe3e7acce817bba911b09f0819e1e22e0cb82062e5fb2ba38a02e89c261a9a5d1c352e9238492f1a19a8508548b8325dc1030f8f2f3e38d2b14ac4ab362e25cb16285096e8dba14488be3e68c9e9d7af6f3142613e6853c3c62e587c68f5fbd266271097064d1b7878c2f1abcf8e40402272e9c3270a8c587),(268435465,572002566,16,0x1721c78f1e7da7e6f61b1127c68fed22e3617c7c7362c5c305b51b8baa1b0867c38d2b36ac50f172e5b65628d73650d8433e2cfcb9f895ba6d22b0924e5df160ab833e3e39d1a362a2270c9c28f462c39ebd7ad5eb50db58e2b0a60cbc787562cd9f1438b3024e0d3c3c61004),(268435465,605556998,7,0x12e5cb9f3e75eddf34ac29cba608593850d4122b1128d71a50d853850c802107861f167e5cf0d3f7396ca270b93262c446c9c55d2951a9cb85401084fa1c62d95848392234cbc30f8b2e0cf8f9e1c28d898972c50a12e5b9362522b10a992444c32aa90984aaf3e3a5ccda4261373245098453e3ef87162444c9ead3a658a1308abf336b0984daf1abcf8e2cf0f184e5d010089c3270a3d18b),(268435465,2685931782,15,0x438162c77552ce1326ad4ebd662d54a26e11b1f2a9a470b6245ca912c902b8321acd48e28f1fba97470974c583776d48e10a548af1ae0c8e34f0f18096acf1552ce1326ad3024e0d18401082b36ac52b122e25cb1425ba36e85127c59f0e347ab6f32c2612cf0f184e5d010089c3270a8c587),(268435465,537926034,2,0x142752aa658ec25873c3c611124429106464d010),(268435465,538448274,6,0x43810a15cb92286c2d8b2e1ce8d1e606090a202d102),(268435465,538450194,10,0x43810a15cb92286c2d8b2e1ce8d1e6060906201d102),(268435465,537991554,2,0x14e9c4a7aa38ad6b5222e134e4c196a548a21414d9744491064011193),(268435465,538515714,4,0x42850a1a4562bce8f1a4c5930e48143862429002),(268435465,537926036,1,0x142851a77a9dea2dca9f2e58db8346493c3c610914041193),(268435465,538448276,1,0x12e5cba142f5eea648ac2b830e2ce8d127878c212228d8f4225085404118b),(268435465,538450196,1,0x11e3c7a142f597065d1b34d8b127878c2122844862e3d0854041187),(268435465,537991556,4,0x4383060d6b592d88d5a7861f1a3c59992129033336ccb910a4d001),(268435465,538515716,1,0x1162e34aa6e12a3518742150914225004),(268435465,1610617238,17,0x43a74ea54a16edb83465b9f3058aa89220616c59a95285c958a0c2488185d1a24f0a18b0ecd39306558a562558f362e8507860a33244ee3030c0a10),(268435465,1610619030,8,0x50a162858a6a2488785b166a54bd54901e17429c8936699932464894a152854b6da488784db8345999324a04b832548bc2861010),(268435465,1610625174,8,0x142858a10ec52d324615429d9b34a448b664c9192252854a10ea5beb9491c26dc192a2d993225893834a053c2861010),(268435465,1610682518,10,0x10e45cb1625dac92061b5a240c2cc9332e46d94903095b49140c2171959030e52b40616649997238cb898912ab428d1eecd9a32504cb96c1448186da09030e5412061744869aba8280c38d050185c911ce0d191e26b64b140612cccbb324e8d1b7850c4bb92ecff8c0ce1767dd9aff1819c2ecfbb3454cb322ccb8f286d4095060413a74e9c8612440c36fa7d20309f32e8d18b34c0ca58551a32a0c082444bab1eac4ab368c98b),(268435465,1611141270,8,0x142850a9525cb1a48e1de3491c2d4b8516a053834a04b83258a922262850b1625cb746c54b726d40a135531918550a522459a32488bc3051010),(268435465,1612714134,8,0x50a1421dbeb9491c26d40a16a04b8344a833244dc192262858a1621d54a24615429489166999324648bc3051010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p99 : b99.all test = true := by decide +kernel
def b100 : List Entry := [(268435465,1644171414,11,0x53a74ea2ea248e16c58a54a102db73ee0d083059a942ac08112e4a44da288b888d2e102e1a1d5290b84938346283522f0c142a15010a4dc562aa4d2309aa5d5291b8493834602a0203442b12ac7ab146d193),(268435465,3758100630,8,0x142858a10ec52d324615429d9b34a448b664c91922528549742df2da48e136e0d12464c5a814548b832a04bc2861010),(268435465,1611141398,20,0x50a162c43ee9640c3dd4d018558a13dd2c8187ba9a030ab1424fbb362e5cb746c54b9769448186d9890308eba5280c2bc70d4e5d3864e1478a726c4a3161cd1924461d78fb40b8d8436b02e2e10b1f68171b086d605c5c214f9717565cb973e680e2708e96034ac32c071b8470d36284a71e9c317ac9cba70c1518b0ed0b342ac09302241e18),(268435465,1610627094,18,0x102858a1621d3d69651c2d4a979d4a440d85b160d552791847bb3f5538873a146c3c3a7ad4d2385a952e1d40a726c499664c89a295285ba5b491c26d99322e0ca812a05383459e143022e3030c0a10),(268435465,1610684438,6,0x438f1ebd7ab95ab0b8599223232b60170887861b122968b884963f69e30b8645b5402e110b850eb4f185c369228186daa0170885c287092b5ebc8ba9806c222e1b10a2a7e45d4c03611171430186ea601b088145abd791a554c18442e14d0a162abcf8e5a2468f0b527e371e3611edcf95b3b62c8d84cbc3052a59b796230185c08346317191b0dac4a180c2a040a7068c196e7cad9db1646c265e18283aadab796228185c083263271a170d9c89140c225c087064c1a6e7c2b72ad8a16666d9926644b93a74e9d7af3d30ed2554dc235a142c56bd56c50b4d95f449c2e4c89be57cdc234a9f36488a72e8c9a71e9c287),(268435465,1611143190,22,0x5c8142854b7bbe92385b973fcb692384d9522e0ca812a05383448448b3d64d9584d8ab5ce4d9384de54144e1156b9c9b2709bca8289c2286897065811706981240208188142c508f62a9a3470d33468e1502454d1a276154287190ed8bb42a45b06344843c30d0814),(268435465,1612716054,8,0x50a162c50874f6512470b62c5eaa51230ba14e449b0ecc9913268914a15285be5b491c26d99322a04b832a0538345893c2861010),(268435465,1644173334,16,0x172c48a75fbcb16b0b3365d18726c08b42a28d342cc0914a756a55b596250b845333614b17ad962b2b84b56b450d8a3cfa4d286c341448d8448d0adcfae1e385333619b962e5518726c08b834c09302861008),(268435465,3758102550,8,0x50a142df2da48e136cc9b83449c1922628508762c575d4491c25e9d33224617429c8936d8bb60c5a9d32a44617429c8936d4bb50ad0b1534643b326488bc3051010),(268435465,1611149334,8,0x50a142a54974ca92386949117085461c5a814e0d162a49c1922a0498a142c58874b4c9185d9b5429489172e5ba362a5b936a0509462c39a32488bc3051010),(268435465,1611206678,11,0x478f1e7cf91224f6f8a061566cc981554070b8550a116be70b8559b562849f1d2241a30a061c8d140c2d892b3659e14302a980d1708890b8c281872605030e4d0a06134d896a88a0612259e14566d49930ac52910246dc9f3f17cd1b0c8a60346c22158a378be3018559b5629408127c6c8b2acd8ac4e180c2ac509aa0386c2a0528122074f9f6f4cb16f09bcb1a8ec2a851a6c4870d6e7cb48c59180c3a62c8184b2b362b1b45030a91aacdab1425c1a7020cb52261a942a182979166981923099b7662a22e20b6a3243620da4092384b122a45e145e3978d3ee0d38326159b10ac52b123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p100 : b100.all test = true := by decide +kernel
def b101 : List Entry := [(268435465,1613238294,16,0x172c48b1221e58b4ce1ad3e7e32e24e1468e4e3c37f962be12eecf9b0eac58a34d0b302424cb022524c8b2acd8a172b1a0a2708ab4acdab142c4b834c093832c08b02861008),(268435465,1644695574,10,0x102e58910eacfc66389c2393864e3cbe36922e10b96329386b270c9cb851a1d58b12d0ab022d0b302468a54ab561c7b8a185c33f2c5f1709f566c706563f2c691708d56245a70e14b96878958a5e34144e1138caa95853851e383c78f1f11b14fc5f185c27f1a4d1b08d1d3f2c693708d6e7cb062e1558f461d59b5624595604581270698143042858a12dd1b24a04aa1668a2020a0c08),(268435465,3758624790,8,0x142c50b1425cb746c552d324615429d9b172dc9b502948b1248d1132528549742a478f1ed491170ef4a48e11a182ab363e3b60cd4297461cb1270685a814548b832a04bc2861010),(268435465,1610684550,17,0x40b912a44a94e9b69221e1364b7ca35b0b3244dc1a6a5cb2814e0ca81218a8531122d8a51343c352230786a4710e502849aa51343c2a44991b4f64860f0926a5da162a1b54450f0b52a16d65546d61ad946d0d843651b48e1a63699c2654096854b0a34ccdb32ecc9137860a08b956a4c8881e1a722e44a0f08ae51c424da61cd8906914d244a0f092726dc1a14e44992c5e4c89b29e5078652840f0ae0c39c1a1e28cca8921e172644c894dc529a5078653440f0ae0c3878a951243c2e4c891a56a48991283c22a64490f0899132250784539126664714c89c1e1991283c2e0d0a7224c8e2d5b49960f0966a5d28d2a90305ad94d1ad86acb1acae12a902862cccbb3244cc48b122c53a6ba488784b92ef28dac2cc913726cd342c28c894819a154815e182880404),(268435465,1610690694,8,0x5ca912a44976e9f34a22e1234db126a44bab1e6d19316a04b83218b052ae0d2814621cb96a048aab5a450617086b5631a59170a812645642e234582d8b3962d138540a126ad56c69646c21940914ecd196858ab324cc8b32e6c9d3a766c6b5348e134a0509d69651c2a44996a54897b166aa5123091356a94b157767da156c5cb127668cab12ac51b464c5bc3051004),(268435465,1611206790,9,0x102e55955243c25794490f091ab2aa48784ab92266aca8921e172648e32aa1e1951243c2e4c912a367cc7121e11d6938b1b490f0b922647cba944c50786898e0f08e2c94a8a5a3c6a40c1674a9fdc6f9384fb8326834d19c261a92c6a9d86344e270b93244aa62c1874eb668cec2392060b5658d13709196354dc32c689b848959d7cd19d847240c154991aacdab1eac50b3162458ab962b878715d20f092c595c3c2ecd9f2f2ed4490f0ca8941e19a5443c23868f726c89a562c5196859a1548192057860a04b92e5c48b69e307871b460f0a248c1e1726488e6858a86b45c58da28785a912a16c44b9a183c37243078495cd0c1e16c48b7f5361e15e7c70634a4cad0a34d8fb13aa8da1b0ab361aa3b1551b4761566c30e34a4cab1ea468b5028a2008a0c08),(268435465,1612779654,8,0x5c872e5a81426cd8cb1694c3be58b584b2814684da97fe2ca9877cb1670961eecfa81229d9a32cc8b32ecc91b274e9ecba89616c58b92b3627548903610d5238871a2336d529102e12416d5291a4612435d9a32ac7ab14ac49b464c594976e9d4894db170c58954891111715289a2e11a14316563c89b706919316a053832a04bc2861004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p101 : b101.all test = true := by decide +kernel
def b102 : List Entry := [(268435465,1644236934,19,0x4b972e05ca18289c395b41385d123462c656b44e1aacc892cad689c2cc9174819a1634f0c342a52d271050902ad56644bd8ca5689c3559912594ad13859922e903342c69e1829728955270d12aa4e1665c8986850aad0a106a8102478aab56056914185c21ad4bcb1b45c23d4091590b88d16ad22830b8435acb1a45c2a048ae32c45c268b0d78604240814a56cb1595c25ab40c46c56b1a9a1b09a96a04ae1ea8d0a1cf0c080cd02342c50ab322cc9332e6d18b),(268435465,3758166150,27,0x43ab56049972ed64f1708f14ecd1996a055a2e21e26ce34b22e133625ad1ea051a526448d10902057860a56adbe2d8d877cb11b09a786205adf1646c2a048a10ecd3c306433408532c56570b42858ab32ecc933224e45c8952254a6da430b8493688c2e12353670b8475f4b66e11a583150ae0d383262c4eb352240d84886bea388c238d4db54a440b84905be9348c235d9a32f0c14401042b14ac4ab1e8c98b),(268435465,1611214854,15,0x10e459b71aa44ba9185c214b3c28190045e38fb83462d52d3246134e0c1910ac4ab36ac50b8956bcab122e94a2708934f0c0a402178e3ed0b14ad2aca8984b3428542270a9cba70c8c587),(268435465,1613303814,4,0x5c9162443b12e7bb3e6f1b652708f976ca893847b9364719714bba544ac2bc70f726c88d4814d07562c51912d0b240c521c78e9028690ac52b123c5cb972db60a270ba34e4c9b14264db292261132ae94a1308a5e386a70a9c30f462c3bc2861008),(268435465,3758690310,7,0x12e5cb81739a1b270b93262c58ab962b938719573708d7449a162ee48b42a903240a68cbc3050228102849b89577955130959122c55b15ad491270f72a48e11a48d393644c8a12f0c342cd0a9440202270c9c2a72e3d18b),(268435465,1610619282,2,0x50a0f0c144449010),(268435465,1611141522,16,0x42b8c0c302849002),(268435465,1610684562,2,0x48a74e453e51c55a6591270966a50a9172644a20c6cb9844290084449193),(268435465,1611206802,18,0x1021c285736b921b0b62ca871450605061621102),(268435465,1611208722,2,0x11e3c79122d2715a7069c9b328892d1a25e1430885052e3d1064021187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p102 : b102.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71) p72) p73) p74) p75) p76) p77) p78) p79) p80) p81) p82) p83) p84) p85) p86) p87) p88) p89) p90) p91) p92) p93) p94) p95) p96) p97) p98) p99) p100) p101) p102)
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
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo
set_option maxRecDepth 30000 in
theorem validate : ValidRows labels26 := by
  intro p hp S U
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,sideCount,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 3 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top eq (by unfold takeH; rw [show side false = [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] from by decide +kernel]; exact sideCount)
  rw [eq] at hl
  have pick : ∃ ids ts refs, Solo.certified D 3 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · refine ⟨_,_,_,Solo.work22,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Solo.work8201,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Solo.work268435465,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
  obtain ⟨ids,ts,refs,cert,sub⟩ := pick
  obtain ⟨H,hh,F,adj,fix,hit⟩ := Solo.resolve _ _ _ _ _ cert l hl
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
