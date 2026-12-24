import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
  ids105.map (fun h => (105,h)) ++ ids278.map (fun h => (278,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(105,38806,18,0x43a3429b52e5128d2b16a556c5cb289220616c58a54aad8b96512440c2d8b143236b50a7cb0881879d110309c6a75c99366130e2cd4bb52894695222e846ab42cdfc5f640c27ccb53accd984a34ab32e39b1628cc8a3164eac3a71a9d9c60652c2ecd196a74d8e6c58b8bacccbb22c4d8184a34ab028c0890),(105,104086,23,0x10e2d3a3569ae96276689536c48b3b3e74c9bb74d74912f0b62c48fddaaba889b85b16287ffe57470bf3e74dd35d244bc2d8b12aaba889b84a556c50b3b3ee4e9b32446d3a75bfe974b0bf3e7ab3a3c69a946c589353a9469b6a44a8b8b56ad6ffc5d4c2fcf9eacf0f1c6c58a1d1b59a946e58ab324cc8b3368c593),(105,33592982,17,0x408716950a6d8b942d52baea248e12e52ab62ed8a1624345d0ad429f4c248e1eb4491c271d1a36987363c60b352e49a942b42856b5934a2385c1c34ccda61cd8f16665da9528619922622b53b573271a4709c34d8f352a5eab32ec4a934c390086060b3028c0910),(105,137110,22,0x13a1c5bf7f7b6b3f09d36dcb958b6df6933f0b2246b77d93f099b9cef69f84c3d38d4a3d3276d73bd67e130ecd3324eccbf3a6cab72e7ead56c50bad3a94a8d274e9b62e4959b464c58fa14eaefa650612a4db1720d8a36247930e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(105,138902,30,0x468b36b352ed4a1d2b5ef5cd0f0d2bd7483c24ab6b7ae1e12952f5d20f0be34c0c1c60509201040ed6be35cdc3adf1af84eb33651992265ea5ea62b0804303040a3e38f8d1f4a546ae1e3a853abbe994784a936c5d00820d8a362498716),(105,153238,15,0x10e2dfb75b7b663f0966a50c9dadbd731f84b33246edd66a519926e58cb53accd97ad5ab40dd23c6c3ba878d85f1c3420f353ac0814666c95bca64cfc2c891ade664fc2677b663f09ddeb98fc26cb372e7cad5ab59e5cf1b0aea1e361b6cae78d84c9c34fcf9e6c58a3324ccd975a752951a4e9d35cf185c36eaaea243616040a195a746db6573c6c265a9d4a34ac5acfcf3528d4e955e34fb62c5c92b368c98b),(105,202390,30,0x11a9d59fa6571f847a51a8c59526d8bb628d8916872eb332ecc91b27166d66a51a973a56bd6bd750bc34975313e3868d945d2c57ae91785d1b344a9deba45e124fcd9f2e94a8d464c5ae1e98b0e),(105,661142,23,0x46ad7af565d4485c2ba8901857512230b830206b02048d1c8b7ae70786f8d73b08b5e3c69f6a54a45ab76fdd65750dc2cae6878636573708b40218122064dbe34f0c1c2952a56b08043d3249f1a786081cf355d4c2f0e143a366a51ad4e959b56f5d4370be38512951afce9f5c3cf0e9d42f5a7e6cfdcc9c690c272f5c7e74fb838610083441b126c507a61cd8f16),(105,4331158,23,0x438b7edd3b77d95cb1b0cccae5e11ce8c3d3878d123276ed5bb7d95cd1b0cccae6e11cf0c3b3478e14333bfe571b0fef2e3617668c9ee6f997c37ccb9d86f99e5f09e7a71c987668c8e3a6eddfb995c6c278caf1cb4eab363e75eb963617e6cf5f32e5e1be65cdc2fce9b1cbc79f1b369dbb77747195f0b83070d19b9a3890d874731303040e3f3cbc71f6a5092b363da9d4a34a8b976e840b6e0c88316f26b134c9e3615c38f383065008206a2daa1934a0d84a55c9ac4c0c142069f9e5e3969d1adca9f1ecc933368c593),(105,33691286,30,0x11a853ab3f4cae3f08f4a3518b2a4db17402083628d8916872eb332ecc91b27166d66a51a973a56bdeb9a5e1a77ae91786f7572f0be386891dab7aea1b86f6d7370be3470a52a55bfd6f5f094206bfcef5f0923a6ef5cd2f0bf3afcd9f2e94a8d464c5ae1e98b0e),(105,67245718,22,0x13a1c5bf7f7b6b3f09d36dcb958b93e99f8777d53f0b628c8812b9cef69f84c3d38d4a3d32777cab3f0b324fce9b2adcb9fab55b142eb4ea52a349d3a6d8b92566d193163e8536c5eaefa64f61df2c47f4cb11c2ad8b9320d8a36247930e),(105,2147620502,30,0x46a755b149fb9f887a51a8c59526d89362e5a1cbaccc9332e6c9c59b59a946a5ce95464ebdebe22e94aa326345ae1e98b0e),(105,8394646,27,0x43a11634fc6b80fc23cb56b2d4eb030513161d3f1ae03f08f767dd9a3256ad58d39b1e2d5bff20530bf3ef0e1e4c5872d1e758182894a8d20cc933224e2cda74234e6c78b56ffa812c2fcfba34793161cc0c106a509352274ac69d4e855ff9811c2fcfb9327581820d8a116c48f16a34af49103092234eab0284ab3028c09112146f4715660518122045d993e98b0e4a546ab1e8c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(105,8396438,28,0x102ad58b5a7587c68f261c598127a7d68f7a6469d235ab46b1a62907874c63670b3364ccbe3438f30224b47314dd2e70fc23cf5871a590c2c893e3c69e996a44ea61c946962b4ead67878e936049a166045a152956b30254f2c688f0936048b15604581430428508b4124480f0b62ccc9921ad4a9129428d0b2f0e94666c992a542d3c3c5199b276db4910f09b664c9117069c193080808),(105,8459926,29,0x1161cbab1ab7fe3aa61ffcc54c267c531187e7de1c3c3a7363c9871628cc933226c9c69d4e9ffcb68e1ff9c91c26b9471186c51c9922fcf9b6c48f16bf6e9dba77a48978491a2264f5ead46f4913b091766491aa3ff37a3848d2ffabd2c249d9a7244c9e3746f471117a64fa62c3919316b478d874e9c6adff4da587feb14b099e92c461f9f7468f0e9cd8f261c5892b1e6c5c6ad2eb33246d70f3c3a7e98da7e11e987169f89f8ab2e3c98b0e1ef4fbd386518b26d4a352294695),(105,8918678,25,0x40a1422d0512448c2d8b121ad4a942352928962257930e6c78b149b76f5e4c58746a0d8936285970e3c7c7d06a45a943a946957071c1a30222d5aac0a11b13af262c3a34fca368bc2ecd8b6c519122d53ccb1530b024c08944c5871e34f4fad1ef4e1d1b371671635b21e1562cd8fb96234fc6364bc2ecd8b5c3c7658e26448b3d3e68f3d38d4a1d4a358912b55814ada658d184b3024e0d3838c0a251a558113080410),(105,41948822,17,0x10e0458d3a83628d891e2d4aa5ea248e128493161d4e3555a75b142c4959b5e3878d1116b53ab39e75b470ffa368e139fe4ea385f1c34fcf9e3aac79b606130e2cc0a30243500821369c0a11ae68e248e17068e363c5ab2e3c98b0e30d4a08604092b363da9d4a34a8b971683528c4815ab02846b5934a2385c1c34d8f16acb8f262c38c086040a2d3a94a8d66487b3368c593),(105,2155878038,15,0x10e2c6a1a6589f85a142141b1464409506a5189066488962b16b56b342062ca47e1706841832d4eb336c0814664492e3c98b151d56ac0a16eeb8386a95a6c78b383464c086040a3324ccd915a752951a4e9d3811685bbae0e1aa8e0e5c6c79c1c2ce0d1930d4eb528563555a75b142c94aaf1c3443020488ab368c98b),(105,16783254,27,0x43a156b6f9630612c94695665c83324cc8938b369b52ed489d2b1a7536c49b173c5abd1bd7440c2469d56050956605181222428f37ae8e122ecc9f2e98b0e4a546ab1e8c98b),(105,16785046,21,0x4dbb763387e2d2e70fc279a142c70cc6a74ee68e1e1e138d8f3528c0812237283624d48b4205378dc3f09cdee8cfc2789b72e58fd6acd4b945c793161c3e853ada6344784b136a5d00820d4a35227528d),(105,16848534,15,0x10e9d38b1a9b6245978e1ad4a912eacd8b8b56ad56644b945a746c6ad5999724b8f0ede83c0c3bc0791844372fbd078187780f230886e5cfa61c5928d2a8c593),(105,17307286,20,0x116340ab55751123097237af50e230ad1e7fc5311e3b56aaea224612e46b2ea1c4615a3cbbd3ef0f1d3822ad6abe2f89f9f2ef0e1e604968f3ac08901d3aab62eb4e8f6c7930e2c366c6acb8f0ea0d89342059a976a447b53a94695),(105,50337430,17,0x10e2c0a551449123094253a83628d891ea74db1724acd8f4c38b081b16b539d4d59b1ed8f261c5cb3028c090d214e6b53aac79b6a5d28d2a2e5d68b5569d1b41a946240aa61c5999766487b3368c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(105,2164266646,15,0x438b1b73f1372e58ad6accc9174c5971e1d56ab3225d2955a74693a74e2c6a6d89165e386b52a44ba326acd8b),(105,134223766,29,0x11634eaad8bb62878b43af5aad6664889e3f42ad6f205d4c2f0e3f3e78a1066499912e4ebdeb9c5e1fef5cbc27af5ce2f0bf3c7cba3262d3161cb478da15a9efa630612659a9720d4a352294695),(105,134225558,22,0x13af5e8b42fd06a44eb62e4b43f1106850a9c35169eef9e1e16a748ef1be7e1ded8cfc2749b72e54fd5aad8b945a752951a3e853abbe994784a936c5d00820d8a36247930e),(105,134231702,14,0x15ab40acba890b85a95664cb886040a12875a856aaeaea0b85f9f7870eb030804352a50833225ead68143a9544b0bc38e8d1810c08142acc8b32e489d7bd72c5c37cab9784a97464e9757a45e1248c9be347c5ae1e79316),(105,134289046,23,0x458d0ef5cd2f0deb9c5e1fef5cbc278edeb9a5e1bd738bc2fcf1d3ebc78bab5aaffe2ea617870a3f3e799925a3ceb3228c5931d3aab628b4e8f6c7930e2c366c6acb8f0ea6d89372659a946a447b53a94695),(105,134747798,26,0x40a142350512448c2d4a911cd8b142576ea51a568d06a50af28e26a5489d7065c1c3022b568d5b2697530b52a5df1f5c3df1c1c50f64d62b9577d326b0956c5df1f3a9873e38d8a1e2d5a354b959a973a55f1c1c7981464589566052ae99634612ac08a61ce0e3028598123080410),(105,136320662,23,0x11a1d6bd7ab2ea240615d4488c2e0c086040a1c344a6feb962e13b7cab97846ae1e7af5cb170df2ae5e11abc79f175a856b161f1a398b38bcc59530bc3874cb0305100820cc8ae1e8c59e664898e9d42f5c7e74fc3a76b46b11a606088bbda6588d373e4d0083841b146c487b63c98716),(105,167777942,29,0x11634eaad8bb62878b43af5ab55664491e3f5ab78eaea617870a3f3e799922e4ebdeb9c5e1fef5cbc27af5ce2f0bf3c7cba3262d3161cb478dad429e99629e164489906a4530e2cd4bb52894695),(105,402658966,29,0x11634eaad8a362e78b43af5aad6664889e3f42ad6fdd5d4c38b2ba984cb0308043f3e78a1066499912e4ebdeb9c5e1fef5cbc27af5ce2f0bf3c7cba3262d3161cb478da742b699629e16448b106a5118b26d4bb52294695),(105,2281707158,13,0x55ab5692ea248e124cc9b62c5d810284634eaad8bb62878b43ab599922342ad6f2f5d4c2f0e1e28419926644b934c5abdebe22e8c9a62c2c72d1e75295),(105,395158,23,0x1166cd8d0efb73ed8f2b362db932cb870c1ed4eb5285634e9cb460f6c78b43977d79f5c7969d1eccd93a97aea0184a5dbd7d902f8568c3c76c5f12c187082f1f52f5d403094a97c0ba984a5f6625830e105e3cfa3262d3161c94a8d),(105,403094,24,0x102ad5a97930e6c78b5b706bae5d170b8346dc19395a73f1e987167e79f9b3e74bd68d5ae75a592e17068e2e18d4e975c3c71e99a512998465bb68c98beb9d25c26dc1a7064e261c58ab028427469d561ef2a67e1deb94fc26c9d3566d1931771f1c7e74f956c507b62e58f54c2c505c38592a984a94b76d193175bae70b3094eacc478db834e0c9c4c587281880808),(105,33949334,30,0x11aac0a1326bc3a7140c3022643a7367bf3e7558f362e7e971e6611e8c593d1540cc2f0ebc3070620104128d2ad8bb6285a6c09152abc3a718143042a439756bbf3e75997364ebdf62ea612e8c98bb14348c2f0ebc3070a2020212951ab87ae1898b0e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(105,268830358,13,0x55ab1a058a62583040e8d22fcb86cc99b7d750bc39deba984da3262cfae3cb478c40218181c41b16285e7488156b43bec5cbc39df62f84d8b968c5b3364df9f3c5d8142061316a962988a202098b081cb462d1e75295),(105,1181590,14,0x10e5d6665d992375ab332e4971e1e4e6c59b5971e6a5ce95195efeb7ae5e13b7efb17370ae187b5bec5f0ad1874dd35d22c0c37c0b9784812ad9deba585d9a24eccbf3cfce9b3e5d2951b169cd6a74bab365570c5e347a3262d316),(105,1183382,12,0x459b7635dbf7ef34c9e1e17060d36246db932f732a9f85e186c5cf192c7236ea9e1e1de354fc24db972c7d70e1f3e35ebd7ed6cf0f0ef6c67e126f4c9b34f0c1cbad3ccc2f0e1e2c3efae3cb878eb16101011e734198540830f4cbd387da973a56add9d19b163cb071c9d19b163d72f5680c0812346160858713165c7871f5a3cba52ab4e8d),(105,1189526,27,0x10e7469d4db176c486163d5eb52a57ae80b85d183440f677ae2e1257e95290e8c1a40208677cabe124b861e6a74a97a57a58ac2010c0c1024eccbb347d3161cac78bad3e7557e7676f2aa6617c7063b34fce953c7ef655ac7e1354207559e2e1deb94fc255d1a5030418cab40fc3d6559f84c201191f88d103dbd6b1f85f9e3e3d30e2cccbb3248c593),(105,1197718,29,0x1169d7a70efab1e2db1e2458dcfb76efbcc9e361de664fc259e4cf1b0e53267e12ce89187a70f1a335b7ae63f0966648d8f462c9d8b080808a75bce771b09e97cef31f847a316589d6a7d73bcd85d1a25cef889967e78d987a65e9c3ed4b95af7ebdf9164cf1184479d4cf6131228202021e1839424201041d187c70d1e6648b23166c9c3d6f5c6c22e9c3d6f997c22cdb6245a5a316ccd932f2e1d6def996c2cc9167e79997266e9dce75bcbc261f9e2f61d9ae6fc461f9736f4ca3262de9c3eb47ad1894a8d),(105,34735766,23,0x438d16fdfd6f5cec2b461d3702452a6e8d9a6048c10a57d8ba584920202170c3d5a058ba47615830448b8b4eac38318184020812bd734bc2b863f3afcd9e3ebc78d9b3570c1ed4ea51a5474ea6acdb6243db1e4c38b0b971ab2e3c3a2b72b3968c6c786b73e9871666487b3368c593),(105,68290198,15,0x116343bfbd6a9f84ddfdf24cfc2d891edf2acfc2cc91b3b37754f330d0b3bb388cb33649418404040c9dbda79985e9c18fcf3f3674fb72e4e9d36c48bab368c98b2d36b2e3cd4b9d5c313161c56ac69cd8f1686bc5df5c7999b462c9af3e98b0e2eb462d3a94a8d),(105,2148664982,14,0x56ad161debe25e3c58d9b3570f18d4ea51a559932e4a6c397599976648d93af7af88ba52a8c98b1ab87ae1879316),(105,16910230,14,0x15ab565d4480c2d4ab3265d810284a6d4b14340c3e58a0184ed6b2050dc3ad902984e9760488144a56bd8be2968c5b3364cba52af8f9c1ab862e1e79316),(105,16912022,22,0x13a75e8b4347153f0ded2d3c3c2c899a3ad8b92d0fc441a142a722d3a7baa78785f9d36d8a12de33ccc31b8a9f85a1439bdb19f84e936e5ca9f5a3478ca14eae99468612a4db1720d8a36247930e),(105,16918166,14,0x15ab565d4485c2d4ab3265d810284abdfaccc91b270ef5cb170d2ad7aea0b85f1c286b3bd717092362eb5cb25717c271a9d24d4a15968c5b3364cbcb8759992665c99ba5d5e91787abf11b24f8d23262df1c3eb87ae1879316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(105,16926358,20,0x116055bb75953132ba8361664cd993e5ec5081b0ad1876c5081b0ac1870456ad4e1def2e361e6f5c6c2ecc9a563c59ba6fcd9f976d95cf1b0995a75f9f1eccda3164cf20105d8122036b409b5b050c1b0bc387860860409352ed4ea51a569c5ab7e5f3bdf3617664d9f5a3ce8dbf3604dde63ccc23040f6870fb53a946b42055b1e462c9b62ed8916),(105,16975510,15,0x46ad5a1c5acd4a155e345b32648bae3cb860e874e9b6245d59b17167556c50f2d18b4e8d9941e6018465dbdbe501f85b123c7743f13428704372f3283cc0308c99bc07998466fa626850e086e5cfa51a5518b2698716),(105,17434262,14,0x56ad5b05d44b0b52ac08142e4a6c0a956ad6eac5d2c2f8d122ef4f9d395aef9aaea613b7fab173709b7c69e1d397aea1b85f9d7c70f976048a10a962869187cb142309d4040a57b17c45df1f38212951ab87ae1879316),(105,19007126,30,0x11a6c397599976648d93af7cab9786052be55d0c37caba984a3e386b3be55f0922164ab918441b2f4babe54b0927c69f1c3e8c98b1ab87ae183a84cd2840cc231008a7be9921849b62ef8fbe348041c20d8a362498716),(105,21104278,11,0x459b36dd3b777ed1c6b0b52870d3f3c5cfd3a772e64c1b09ed19486c3a338881c6a50bae1c48cab363c615ab76add657c57fa657370bc1879d9a563cd992872ace9d7ae58d85f9b3c32f997370df44cbe1582171e183978f287cba52a362d39b4e7ce7e78fdfe77be6c27d71e1c4862b1f3e6df5c7860e563dd9f326da976a50aceaf7ccb978795f15f32e761be6797c279e9c7668c9b2fcdf317879bf11b7a65e9c3e3968c4a5568f1a75193),(105,50464406,30,0x469b0e5d66649997364ebdeb9a5e1a77ae91786f7572f0be386891dbb7d8b9b84e7f7babe1fefb17c270e9bbd734bc2fcebf367cba3262d2951ab87ae183a853abbe992184a936c5d00820d8a362498716),(105,84018838,30,0x11a6c39759992665cd93af7ae69786f797370df62e6e1386e9deba45e125caf8bfbde5f0bd3864d9dbd734bc2fcdbf3a7cba3262d2951ab87ae183aad3a1be9921848136c4928d2ad8bb62898716),(105,285345430,30,0x11a6c0872eb332ecc91b275efb172f0df62e861bec5d4c2533bec5f092377d8b9785f9b3e5d1931641295a962988a202094a881ab862e1e3a9d5a1be9921848156c5118b26d8bb62498716),(105,2164393622,14,0x15ab56c17512c2d4ab3265d810284a6c397599976648d93af7af88ba52a8c98b1ab87ae1879316),(105,537003926,14,0x15ab565d4480c2cc9b52a5d810284a6d4b14340c3640a1b848144a56bd8be296ccda3164cba52af8f9c1ab87ae1879316),(105,537011862,14,0x15ab40acba890b859936a54b886040a128122b3028c09182152c508170f96282e1315ac9544b0cb666d18b2649a972a51010a56258afb336ccb9324f8d2020f8f9c10b87ae1879316),(105,537020054,24,0x40a942e363c48b45a55b5b141b09727858a0d8490dad5bcc141b09e24d4b95a76af73bccc617664f9bca6693c37f2ae63f08f767cdb8326918b26d8bb63cd891629362dbb68c98be6cacfc2ac59b7064a8f706addb462c9f366236e0ca52ae0d0d38a0608ad4e9c3e666d8c3ce933784e45e6fc435b953f732a263308c7071d9f34ac7b63d79d9f6c79c1c7068c8b365ed5bdf2993c27db173d574ca657095665cda3176f9ca66b0be3c7f9cb11b706518b7070d132cc0a302480410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(105,537069206,14,0x56ad5b55d44b0b326d4a97284a6c8a9e2868184a55b17340c2f8f977850e18a9640a1b84a57b205cdc25df1f38212951ab87ae1879316),(105,539100822,30,0x46a14e66fa64661193f7d323f08f7c7ce4cdf4c8cc231f1c348c5a0104c83624d8bb6285a6c091598126050c10a964aa1b84a20214ac952370927c690107c7ce081ab87ae1898b0e),(105,541197974,24,0x1022d5874f95f1737ae361e6fc439d9a3eac7deffa797c279c1c706958f767cc9b176e5dbb4fcf1f1e6599b976e63838b462f1c7c7b832ccd9a462c9971b334a0c1b0e944c6611c329db462c9f3a6236e0cb8347128d2ac0a3024422cd993a875a2436124e0d3c2878e43b9bcca1f87799f530ef5cca61367da97296f9b2b9b09b7065c1a384e9dbb6e0c9a2eacda326bcf8b5c7870f2b3a743a9e3ca0d87cc941b09af30506c248a50aaccb927850e13af6e9ba246959b2e8c9af3e2cf0fa90ec994370dee6c994c2e0c9a5e7d71e1e4ec994370af1e2ca5bb68c98be6cc46dc1a7064e0e4a546a81880808),(105,570558102,14,0x15ab40adaaea25859936a54b886040a129b0245660498143042a58a1a461f2c50dc261010295ec5f14b666d18b265df1f38212951ab87ae1879316),(105,604112534,14,0x15ab56d57512c2d4a97acccb936040a129b0245660498143042a58a1a461f2c50dc261010295ec5f14b666d18b265df1f38212951ab87ae1879316),(105,805439126,14,0x56ad0eb6aba89616a55810282d9932e4a6c091598146048c10a962988a252a808081ab862e1e79316),(105,1073874838,13,0x55ab1afc3bb62f8960c382cddf666c9cb86cc99bbdf5cbc376c5ce370ac1871d99368c98b3f0d78bbb6ec6715b7068c195830e33248c5b3364d79f1e39b162e52754b14380c3640a1d848144c5abd8be2968c5b3364cba62cf4f9c1cb462d1e75295),(105,1073882774,24,0x408d3a1dbb6e0d19a157facf1709ddeb94fc254a332ecc91bab57750f170bc3875b1229bca99f87ade53f0b234d8a12deb94fc26cab72e7c9d3a6d8b92566d193163cb54a562890b84956a5634a0b84d33365f0b1417092462c9d6c2c954c249a972a52958962b68c5b3364c93834e0c9c4c587281822b43a74e755f28305c2774a2533095d28305c3a5129984a9c18ac797362eadb6e7d99b2fa652ad85b972b3323310c7070d23164d30e2cc0a302480410),(105,1073890966,27,0x439b166d3ad02c3234c0c73a4c6617a65818384282830808082c49a9718d4a153b5e956a57b4b8d84d2010c0c14219deb8d84955fef997c275b146c48b17b161008214bae6f9b096eafc448c3b34ecc9f4a546ab1e2eb5081426c5deb98fc2547d5f2c994c276abc3a712951a5140c1062ae994cb612b61a1c6060a5daa94a8de7299ac3ce588c1d767dd9934804102cccbb3248c593),(105,1073940118,13,0x55ab7634b86cc99bbd4c42d78f1c7e34850e340c362ea018579f1e62050e370d902ea615e7c788583071c6c58a179d5ebd49759992368c5947a7099f877ae71787fbd73b09b172d18b666c9d4d6f50ec251e9c3e5d3161cb47ad1875295)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(105,1075971734,27,0x10e6cd9fcba60b85d993f02c587668cf94182e13098b101d42878a242e16c58a1250610101142b56d335c5c25c94fdf4305c2fcb9f4c390082c41e147860e1d191a740a7a4a819874a2533098d25710c3ce944b85c193071b142f63ad257309c606191a6050910a141b142480828302169d185abdf2ae7618176f9595f0df44abe130ecd195a7561c20b040c2f4babe54b0927669d993e98b0e1aac78bad3f7acf170ef5ca7e11a3ec504040475cee2e1eb9de5c2379df11d30ecd3b327d30e2cccbb3248c593),(105,1078068886,13,0x102850b161953134ca84615a30ec3664dd8b3668cd8a10361b26508c23960c3848a089156ac396ccd93a776c605838e3b3464ddefae5e1b0ecd3b3361d9a766471b3e8c98b6048a175a7568f1880410813aad5baba830786ee0706999232ccd935e2cf97ab62ea0d86daf16fcd9f7065c1a2e70a2d3a3ea59328761babcfad3a3ca5bb68c593eb9b26c26dc1a7064e0e5030455ab3a1cb666c9df32e761464c58e2eb462d1e7581460490082061295),(105,1107429014,29,0x45ad0285099361f5be87e1646999b274d59b464c5bd3e3ce281860908994ec3234c0c12d3258cc2c89139f75a799847bd3ef0c1c18804104c38b352ed4a159d0245660498143042a4397599976648d93bec50ec22ec50e230bc3070a2020213161cb47ad1894a8d),(105,1140983446,29,0x45ad0284c9b0e873be87e1706599b244e9ab368c98b7a7c79c5030c08994e1d39f61d993eac79b16c0c12c8cc4c89139f75a799847bd3ef0c1c18804104c38b352ed4a159d0245660498143042a439759992665cd93bec50ec22ec50e230bc3070a2020213161cb47ad1894a8d),(105,1342310038,29,0x116b40a1426c3eb7d0fc2c8d73be87e17a64f93a6acda3262c7a818609261c2266866218987201040b352ed4a159d0245660493166050c10a962988a262c808081cb47ad1894a8d),(105,9439126,19,0x459756750adfd903b87fc6c830997e7cf56fec810c2f0c1e7a7de9938419924c5872d1875991375634eb76eebe3869890336e81810283060205030637c70c312065f1a3e78b565c793161ccc92d18ccd915a7478d9f365d65c799926644da62c30746b742db2344b13f1106244cd0c6b80fc2419926644dcdbacaa7998589132faa79985f3cc030b120c4c917c78e0c9d67cb4f330987a65a917a7063f3c766dd7666b54f330b3227063f3cfce9b3e5a6d6b779e9c336e82820183050106030637a70c322069e993eccd925c79a913a98b2e18387a51a5518b),(105,9447062,30,0x4681229cbabcbac0b85e1c7264ef58cac61eb1b25c273ac65570b93ae0e192ae8d1b462c9b022c0918210e5d06645992364e96d7d8961248c9d2dafb12c2491933e2d010a56258a5b3368c59324f8d2020f8f9c10b87ae183a050a13a1dbb6e0c9a666ed8602840481850084e37275c1c6254cb336f8d1f274d59b464c58f5030c11113a648876facab3f09b60449d3604519316f8fb83460e0f874ec53b0ecc9b34c0c111763cca833098c8cc46918b2762d4fbab3ccc23e98286008485018404e362548a326ac78b36f8fbc3a65f1a7860e0c40208362498716)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(105,42993302,13,0x40ab22753975bceb1630bc38e8d1e368c59360493161cb47985a30ec88d3ac5d7c7cd4fa7404180c0a08060c18cda3262df1f7c68e1e2d5971e4c5873024b47ad3a3181822428d0a12eaad3a3d99b5030c12462c9c39d1a9ce6c7892b36587d2bec491c2493165e3c746a139b1e24a0c165a3d60e182e84b8d3ad9810283060205030637c70fdd7c7dc1c3478b565c793161cb4e8f666d40c30cc923164c8a02021295),(105,17827734,27,0x10e855ad96302184b15665c83324cc8938b366d36a5da913a30ac69d567363c5d69d185abd1bd7440c246fb205f0dd5a7561c18428f37ae8e122ecc9f2e98b0e4a546ab1e8c98b),(105,17829526,29,0x1169c6ad3570f5c30f0e9f3b7b633f08ca18c681f8483624787ccf378ccc231e9c7a64fa61c589b52ed48959d5ef5ce0f0c0bd7403c3b5eb878496b7ae1e12242c5c80f0883d42f8d7430906649991265eb5ebdac4d2e707859932469f9b2f5eaf9cdf1e1224df973cf4cbd387d3161cb47ad1894a8d),(105,17835670,27,0x10e855ad9632a184b15665d00820cc933224e7469d4db176c48f16195e8deba02e1ab7bab8b86f5d2170bb3464e92217ae88b86b52bd7445c2ecc9a3cc0910234efed7cabe13cd4e926a44a97a57a58a9deba42e1eaf952c254bb0224093b34ecc9f4c5872b1e8c98b),(105,17893014,15,0x43a74e2c6a6d89165e386b52a44bab362e2d5aacc8975a7568c1b1a6d66a5ceae18b8f0e9941e6018465bdeb80fc26f13f13122644372f3283cc0308cb7bd701f84def9626448d6f8e26244c886e5cfa61c5928d2a8c593),(105,18351766,29,0x45ad1a6ae1eb860e3d3e74cdcf203c220f6f69e1e1197e8631a07e120d891e566c58f993bcded3308ff37c47863d387d30e2cd4bb5225674baf79c5ce0f09ce5b5c3c3ff8b8785e9c3278bd67e5df9e3e6ebdf1ae76181e5f1af86fb235f09c21646b918441e2f46adf1ae5e17e6cba010439be3470917a71e993e2d3161cb47ad1894a8d),(105,19924630,19,0x4bb76e364d1e2e16448b1a331a7507982e1dd63c5c36f164f17099664591a2480808196f764f170997e75b127c68f372e58fd6accc9175c793165c307469d7e650de5448c3bcac9184c914041b127c6843e387db173c5afae3cbcf8e5a7568c1a3e856df2c50c25883324ccbb3226d18b),(105,51381910,27,0x438b369b522d4b9d2b1a7536c49b173c5abdfbdd5cec3638b9d84e2d1876ed8e2e6e139029eb7ae8e123fed7af84910bec5c8c220eae187ab757ae961766893f3afcf1f2e98b0e4a546ab1e2eb55a1be58a184815664530e2cccbb3248c593),(105,286262934,27,0x10e855adbe58a184b15665d00820cc933224e2cda6d4bb52274aceab5634e6c78b1722b4e8caf7efb17370ae187a05f63abe1bec5d0c37d8ba585d9a24675bec5f0912162f8842d18768f37ae8e122eccbf3cfce9f2e98b0e4a546ab1e8c98b),(105,2165311126,13,0x156ac6877af8978f163a74e5a3c6363c9873624599932e4674397559976644d93af7af88ba62c8c98b1cb47ad1875295),(105,135268246,23,0x1166cd8d4db126e4cb2e1c307b53ad48958d3a72d183db1e6c48b43a2ba38a92e92206124648deb960615e3cf8ba0cc933228c593877c0b978578fbe05cbc2bc79f1756b7f640be17e7cf3324b47d6fec817c279e996649e9f38b461d664518b26413161c94a8d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(105,135270038,30,0x46a7028509d166b53a56aad3a94a8d1e4540c3022ad86265818239631a7858912b332331555a752951a31f1c7c7cd2010409b62ed89169b5ef5cd0f0ff7ae1e13b7c6b9b87fbe35f09d6644997ab7295560448757e22460bd7ad55991244df973af8d3e387d2951ab87ae1898b0e),(105,135276182,19,0x11a75e9d7b2ada3f0b2246861cdeb3c5c3bd729f84ab72e7c7d0a102755feb3c5c2777ae53f095deb3c5c3bd729f84a9f1ea06083046c489f756799847be3e30e55cb1953c255811308044fc8fc43df1f3441b176c48f16ad59997255a848abe3ab8b85f9f7870eddeb1b25c2e0d1cc65799c2e0d383865a9d6e7ca984020833225eac0a1d592a585d1a302243030804102acc8b32e4970c5c3cf262c3918b),(105,135333526,23,0x438b1afdeb9a5e15c30f5eb9c5e1fef5cbc27968c3b56f5d12f091bd738bc2b463f3c74faf1e3a74e5a307b63c987161b366c6a6d89165c38635223da9d4a34a8b8b5675691ff8b8185e1c31fd902f8443f3e793161cb462d1e746c69b3570c1ed4e8e4a35b962acc933228c593),(105,135792278,23,0x458d76048aac08982162f8841cbd024566048c10b17c420e4881ff8b8786f8d72f08b78718126044818fec5c8c3ff962f84c202162f88e083cb479dbab0e2d3a32f5cd0f0deb9c1e17e78edefae1e15c7969d197c6b97845af1e7c74e9cb478c4c39b1e2c366cd8d76836258b38af3834608196c79b9f2cb8735223c6251ad4e95),(105,137365142,30,0x11a9cfdeb3c5c3bd729f8468f462ec50404044c993badeb9708f404040deb7a0cc2a0479be23a30c3e348c5be387c9b62ed89169b22056a78cab9b871be53709ff39c65c2771b25370bc3a731959370f9d632e13ae0d38386518b265d8126044818a542950e6c951c245c19348c59827d592a586c952230ba306a87564a9617468c33228c593254bab254b0927c7df1a38808081ab87ae1898b0e),(105,168822422,14,0x15ab438b7ef5ce2f0ad18746df6a74acd8b35a9d2a32f7d72f0deb9c5e15a30ea52a34fc59ad4e955c3178d5e7c78b664cb929b5ead7ad55991244de9c3a7e1deb9a5e1fef5cbc2745d0ab23cc5d5f0bc38610083a4199166489c3aacc893bd734bc28c98b7c71f9d3e5d2951ab87ae1879316),(105,403703446,13,0x55ab0e35fb1734bc2b861e1d7db1e2d1a7363c5af7d72f0d8b9a5e15c30f262c38fc69cb46363c5978e5e7c78b664cb919d02453ab5b9b1d5f0ff8d8be1328c5bf3e78ba62c4d8126044c10a146ab32e4c952acccb93af62e92384bb326488a62c808081cb462d1e75295),(105,2282751638,23,0x1166cd8d4db126e4cb2e1c3c6353ad48958d3a72d1e31b1e6c48b43bd7c4bc78ba156b48e6f757c3e637af84cbc38b47985a30f1d402083324cc8a3164d3161c94a8d),(105,537921430,27,0x438d3a9b62ed891e2d166d6a77a8bb327e83a306af5f024661be0712c271d993f7b881c5f09c7665d9f34c0c1024d48975c78615af5af51cef5d1c245d997460d12bec5cdc2b861ead7a58af8174b090766893f3c7cba52a353161cac78ba15aae58c0ae12a5999720cc933228c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(105,537923222,30,0x11a9d0813a845e778cfc2c4ccc7c70f95e6344fc3cef1a384ff39468e135e46f1f87cef78f09f7071c1a3294a8d666c88f50304189132aa52a3581131572c6357095b0c4cb0304464cf328ccc231f1f7c70d2010409b62ed89169b5ef5cd0f0df1ae6e1265ec484020840f2fb0dc2229797c66e126c091030f8e3e347d2951ab87ae1898b0e),(105,537929366,27,0x10e7469d4db176c486163d5e8d3a37b2b8b84ca010c0c1221adeb8b848d3be55d2c37af95c5f09c7461d1e3449a912a5e95e962b080430304093b32ecd1f4c5872b1e2e856ab9632ab84acfc8fc43dd9f349871640208332ecc933228c593),(105,537937558,21,0x43a74da9723369d3a0918301854083141d183562c3b326ac3291836132e2e60d85d9f7478d1c606100820d8b122f4e057bd2446c2ecc9face8f1abfbdf33f84fb63c5941810c08126a5c88c563cd8b976edb27e280e04382061891326ab6ea9e361664496f32a7e1a1cef31f84c3132cc9312044b372e7c7d0ad96332b84b1066499976644da3164d28d),(105,537986710,27,0x438d3a9b624d8b9e2d362d6a77af5ee24061a18480c26160838ecc9fbce2e9018560838e8c3b32ecf9a24d48972ab8f0caf7ab515d1c445d99746091afef5cdc2b861ea57a58893b34fcf1f2e94a8d4c5872b1e2ead6df2c55c2599929f8d6a9f847bb3e6528d2acc8b32e8c593),(105,538445462,30,0x11a0509d422ccb75b678784db8347266f1a27e1706559b7068e0b98f8e1f2b6f9c910f09ab7ce51a384d2f3e2f94711b7913c3c3e6e88784ff91bc8e15e7c5b936e0e3834652951a447a81860448b16ac4fadb3c3c23e7e31b286180a0c06050403060c6452951aac78b326df1f3832aef962ae12ac0898999198a7f994666116b478df32c46063e38f8f9a40208362ed89169b0245597fae68784ddf1ae6e1177ae68786f8d73708b3e5d8126044c10b142c48d2309235e5868786fb233708b315ec5f1177c7ce2020212951ab87ae1898b0e),(105,540018326,31,0x10e9d38d7ae58b86f9572f08d5e3c7362c48bd8b080410a34d81221ca3898102261d99766958f362e5c69d6be78b8568d196adcc9940301420240c2804271911a80808f37c431f1c3261f1a6c48f372e5ab566648ba62cb8f0e1f59992a1be58a1879df2c70984021d9920cc8a61cecd332459997368c593),(105,542115478,27,0x10ead0df2c55c240ab322ccbb3244e2cd9f3a9d3e77486c249d9a76648bf2e78fc0a74ec633329613363e99c5f09c7665d9f34c0c17254da976048890a162c3b34648a8308082c382171e1c30ace9d029d1e99486c2658187468953ff55c6c2fcf976048890a362c3b3465418228082c3820f0caf02f997370deb17d132f84c3b326961c5c78610b265cdc2b06082f479be6470917664f8e4a546ab1e8c98b),(105,571475606,19,0x4b8d3afc56e54bef6be7e16e5cfad1a32dd08131c1ca1e6489f8529522e0e0d5030418c8fc531f1c402168c1a40d45ab6bcdd8470b02061f1c22b460db532eb4f3308c7c70c251a55f1a3ed8bb62478b56acccb924c5971e1c3eb50abbe58ab84a90664530e2cccbb3246d18b),(105,605030038,27,0x10e34ea6d89362e78b4d8b5a9c0a0a0c08bce36ba585c6574b0993963ebdc4b09c7664fb0308041024d48975c78a8caf5974b12e91c6e1bcb0e0c60610086044812fef5cdc2b861ead7a58a8bb32c089024fcf1f2e94a8d4c5872b1e2ead0adbe58ab84b10664928d2accbb3228c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(105,806356630,27,0x438d3a9b62ed891e2d166d6a7028283022f587664f8185008486028404e37665d9f34c0c201040935225d71e1856bd6bd473bd7470917665d18344afb17370ae187ab5e962a2eccb02241d9a24fcf1f2e94a8d4c5872b1e2e856abbe58ab84a96665d00820cc933228c593),(105,2685404822,30,0x46a716acb812181821439dd13f0f9bbc7e17071c1a326101010b460f666c88d462e7ee7e21e946a316549b62ed89169b0e5d566459973694a93af7af88ba52a8c98b1ab87ae1898b0e),(105,150996886,22,0x13a75e8b4ee3528d4e91dccc44db972a7e2d0d1c300c2d4e91d2070cc3a5b01984e906850a9c5a3460fa1569efa650612655b1720d8a36247930e),(105,151004822,30,0x46810eb56aaeaea0b85f9f7870eb52a5d811295999760518116468913af7ae58b86f9572f0952f4babf1127c69f1c3e8c98b2152c508170d92a84612a5297566224f8d3e3e7101010b87ae183a855a7be994b849956c5d00820d8a362498716),(105,151062166,23,0x459b36343a6d893522d8f0b6e4cb2e1c3c6353a5634e9cb478c6c78b43bd72c0c37c0b978442f1f7ae58186f8172f0885e3cf8bab5aaffe2ea617e7de1c28799925a3d68c3acc8a3164d3161c94a8d),(105,153093782,14,0x15ab56e97512c2d2ea2584d3326c08122e526c0875ab632a86e1e71954c2771b25370bc3a731671632b2a617870e992ec0894acccbb028c08b234489d7be55cbc25d193eaf94bc2f8d3e387c590a964aa1184a2021d5929185f1a7c7ce081ab87ae1879316),(105,184551062,21,0x4d9b1ae5da0d48b624d08352e7ca50bfbe8fb984fb62e4b4a1c330a01041a1439434ba8330a0114f4cae3f0937c7ce106c49b176c50f165c3878cad429e58a686164489906a4530e2cd4bb5287528d),(105,419432086,13,0x156ad5a4ba89238493020d8b14664cb919d02ad660488d3ab5bfb17530bf3e78b9360498112841316a962988a202098b081cb462d1e75295),(105,553650070,14,0x56ad597512030b52acc9976040a129b53cb14370944a56bd8be2968c5b3364cba52af8f9c1ab862e1e79316),(105,553651862,14,0x56ad5975120f0b52acc9976040a129b5ef5cd0f0df1ae6e1265d295a9e5ea1b84a252af8e1f1ab87ae1879316),(105,553658006,30,0x46872eb332ecc91b275ef5cb170ff7ae2e1377cab9787fbe55f09b6a44a97a5d5e91787abf11b24f8d3e387d19316b87ae183a853abbe994b84a936c5d00820d8a362498716),(105,553666198,30,0x43a74e9ae9223616a55810225c9578bfdeb8d846d3797486c2e8d126a44a97a7d5e90d85d1a24fcb9f563cd8b976e2db64fc4c48992a6add7fd73c6c25d2953436b55adba478d87750f1b0be386b164f1b0994a35810285599124fcb9f1f599976648da3164e853abbe994d84a936c5c83628d8916),(105,553715350,30,0x11a6c39755991665cd93af7ae69787fbd73709bbd734bc2fcd9f2e8c98b4a546ae1eb860ea7567efa647e11e946956c527e47e2aad8a252a347be3e6918b26d89362e98716),(105,554174102,30,0x11a6cbaffae68784bd5bd4343c2f8e147e5cf9baf7c6b9b84bd4be350dc251f1c3e2d2951ab87ae183a85599a65419846251a55b1799e654198463e386900820d89362898716),(105,555746966,30,0x11a6c397599976648d93af7cab9b84bd2be548dc249f1a7c70fa3262c6ae1eb860ea133cd283308ca76fadf4cb09b462c9b62ef8fbe347100820d8a362498716)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(105,557844118,27,0x10e74ea54fae681b0d3ea85c6c25d895324500821d258baa121b0a0104094faf4f95f13b3245d122e94a8d767cd1e19166dfa7434a265f0a01041a9424d4897a3cdf44d8500821bdf33f85a9722ecc9f5c78615af7ccb9b86fa265f0ac1030bd1e6fc445d997668fa52a3472b1e2e8559f96359f847f3be58e17665d9a3e9469540208332ecc933228c593),(105,587204246,30,0x11a6c39755991665cd93af7ae69787fbd73709bbd734bc2fcd9f2e8c98b4a546ae1eb860ea14eae58aa8616244a936c5d00820d8a362498716),(105,620758678,30,0x11a6c39755991665cd93af7ae69787fbd73709bbd734bc2fcd9f2e8c98b4a546ae1eb860eab4e8658aa86162448136c4928d2ad8bb62898716),(105,822085270,14,0x56ad0eb515d4491c245a956040a0b664cb929b02ad660488d3ab2d99b462cb9360498112894a90a962988a252a808081ab862e1e79316),(105,2701133462,14,0x56ad5a8aea248e122d4ab3265d810284a6c397599976648d93af7af88ba52a8c98b1ab87ae1879316),(105,1610614678,11,0x14e9d35d2440c2d8b352a5d81024462cd9f1a9d3ddf300c2c081222dcb963f5e9d66a5089fa742c6903896139fc0b9987481c5f09c767cd630329617668cb03041a9424d48974c5870c2b469d56050910a1628289220616c58a1a25ca388c50e92440c2ecd127260cd6a73ac690388e139940d2384d7f02e661d20717c271d9f7668cb0303130e2e5981460488114a546ab1e6d193),(105,1610622614,11,0x14e9d35d2445c2d8b352a5d810244634ea74e858b0ecd19d1c305c271818402083628d4a912f4eac0a0a0c082ad8a302045b172430b57fef5c5c3fdf2af84a974c5a95e962b080430304093b34ecca62c7c72b1e6d193),(105,1610679958,23,0x10e2c6a77ae897848ff7ae061fef817c220ddefae5e1a37a3888bb326cfaf1e3a9cea76326910309ab1940d2384d2c3823947118fd7440c3fc0ba38443930ecd3b3e65b14223158f36d89261c586d39b4e358c59480c266c6303296132b0e08e92c463f5d2030ff02e96110e8c3b32ecf9a6a507362c4862b1e6da914a34a8b9716ac6b78b2ba984caf3e39b1628b460dacd4a372c5599266447b3368c593),(105,1612711574,28,0x1028508d638a118560c1cd8b12296eda3164e852664c8d1e51c445993246dc1a706540c3022446d1c305c2d0a16ad5b4717170b3265d811254e5d6665cda3164d8116048a262cb878e8d0e9d3a7a4ae2387495c5f0bb3eecd192e44d8bd3295cc24e1d36c5d81116c89926850b2d1eb070d1959812a76f9d32c709b462dc1926c08a61ce0d3024598143080410),(105,1644168854,13,0x102ac8a7565b3365d18b26c092d1e318182922b55874ec38dae8e1d2f711c27ce64d2e8e1767cd1b16cc9974c38b3024b478c60618142242851a155997248c593290e7538d4db172c4959b1f62271b8578f1d428289223616c58a12506168f583860ba15a84eb6fb0a23877b1f4709c3f934a2385c1c34ccd8f5030c261c5999728cc923164c8a02021295),(105,1879049878,20,0x408b1ac5312c18386c5a14e5d0e6c511c36f7b1f5309f7068c985a307b3368c5936c5c8b6249870d2d426d08d4ec6144b0dbdec7d4c27cd63632a6132ccda3164da971cd8b121ea06186a4528d2a229c88b2eab32e6d68f1b59a976858a8c462c9b024c08b03080410),(105,151126934,14,0x56ad5b3c12030b3265d810284a5cdbeca8bc2345ae1eb862e1479316),(105,151134870,14,0x56ad02b2ea242e16a559932e21810284a44bb2a2c8c22c42e14b87ae1879316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(105,151143062,30,0x459b36eddacfcb9f7850e32798361655306c3e3260d84a3f2e7eb7ec9e3617e7cbbc2870c8f1959a976a50e95ab56eddbec346c2fc7df61a3617e3c43c187ce32ba8361bd9506c2fc79f654180c322c6571b0fb6323613e29812216338843c1870c972953ce541b094abcd8b8d84bbd3ef0a1ca9e32a0d84a3d386568f5a30ea52a36855a794c9a1849956c5c83628d8916),(105,184681110,14,0x56ad5b05d44b0b326d4a976040a1291365d9516461163570f10b862e1479316),(105,218235542,14,0x56ad16b60ba8961664d8102435a952e526c897654591845885c292951ab87ae1879316),(105,419562134,14,0x15ab43ad82ea25858106a54a0b664cb929736459516461103570c16b87ae1479316),(105,1090651030,27,0x43ad16ace5a3168f3a367cd3ccc4b2a79985a143833fdd63f0b528766caacf30ac229d9a18fce9f1e946954c38b332ecc9139d4baa92030f5540961204abd4be29ad4ea51a54bbb3e693161cac52b1e8c98b),(105,1090652822,21,0x1366dd8d4347153f0b62e4b43f1106850b1c8d4f754f0f0b6284a35953f0ef19e6616871a1029bc6a9f85b14244db972c7d70e1e32b4c9b32750e7470fc2f4c9240405081ef4f9c81a2c81987cd0c0f0b2264884ef2d3ccc23d40a113e840e74b4fc2f4ca814209687e2203de9f383130e2cd4bb5287528d),(105,1090667158,16,0x43976e5db64ac4c9e50b85e955a34e991e7f268a1b0e53345612cc891a155a57594c56115579df29b095e72c475d99767cd16665d992364e9d3ab16a58e2e36138b462d1e34ed58b51e9c5a3c69d3f36eb266233a3860d84e0c4a35a9d2ad8b1760509489b16b79a4c6612cd4bd6e74c459a977a7de9938d4a153b56ad2a9a5c6c2698126c58a174a5569dab5693b34c09362c50ba52ab4e9f1aac78c5628da3262d008),(105,1124205206,27,0x10eb45ab5672d18b479d28367d0bad0e353a5325903f0b428426cabab3cac229d9a18fce9f1e946954c38b332ecc9139d166cdacd4a352e74615af22eac38b4e8ca97388c2b0608ab4b3bd74b0927668a3f3a7cba52a353161cac7ab148c98b),(105,1157759638,18,0x10e340a92c4a85081d5a3558b22a58e2e96138acd8aa8f4e1f5a3d68c1a766cd5c3c6251ad4e95402071760508539cac52b1e9871b6c5cb0b972e3406442acd99a3879584e1d7d53cac331e9c3a7d28d2ad8a2020a06082cb870a665c7b3368c593),(105,3238134422,11,0x53a71635ebe25e3c70d9b1a6ae18387b53a946b52855b162e4a74d8b36b352898b352e74a8caf7af88ba62c94a8d1cac7ab146d193),(105,151258006,13,0x156ad5cf0440c2cc9976040a119d52f5f6280613fe58a0184f55b205d4c32ec817530df640a613eb8f0a462c99760448144c5a8d5abcd902f84ba62cf0f1421cd9888bd32f4f9c1cb47ad1875295),(105,151265942,30,0x46912eca8b2308b10b852e1eb860eab028439d3a544f330cac9e66133d6f29985f1a3fd6929f85f1a7c7ce0f193958f503151a142eff3bca7e1626518b1f739de5330b13231f1c3e4da9d2222653e7494cc2c4c91df494cc24c64aeb4c429f1a38804102ad8bb62898716),(105,151274134,13,0x55ab5575111b0b326d8b176040a11a956e363c5cb40ab62ea0d865d1b19506c264523164cbe16283612222ac8bcf2ea0d84f5ea14361bd7506c28c98b7e78f8a4020bb02242fc3def99fc24e9df33e8e17a648a3262cfb63cd8b962922055abcd8b8d84bb42c52ae762e8e1664cbb02845e99202a8f366222f4ca02021e9f38b47ad1875295)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(105,184812182,30,0x11aac0a1366c3bb29f1a3929f1a3e4eef5ba26617c68ff5a227e17c69f1f388c98b1ea050c6a74888994eecd8729f1a562858f3ed4e91c4cc4c48939ba1f8a53e34ac50b1ef8fbc3a70620104128d2ad8bb6285a44d976545918458d5c3d01010b862e1498b0e),(105,419693206,29,0x459d22056ab0ec5d42b0d8d2ea6135cdf62985e993e4efb17530a3262cbb0225171e2029316a962988a202098b081cb462d1e369d6a1a629a1848166a5118b26d4bb52294695),(105,553911190,30,0x11a6cbbeca8dc22c6ae1eb862e143aad0874e72b14ac79b173f9dcf030b132ccda3163e66e66218f8e1f2646679a40661193f43f153566d193163df1f384128d2ad8bb62898716),(105,553912982,22,0x4e9d3a83cc2b0ad1aa040c1e2aacf993b7a0c2b08a9ca050818f8e1fa10264ed1c3cac2f8d0a39e5a799874b4f0f0e96c67e126f8d1c502860823334b4f3308cd0fc47084cded3ccc231f1c3e3d28d2ad8bb6287930e),(105,553919126,22,0x4e9d3a83cc2b0ab16a040a1e32ad0810e9ce563d58a362eda316c4cb3376d18b7c69899666df1c3e4c41199e6929984620112bad252b08a7c690087c7ce102ad8bb6287930e),(105,553927318,21,0x10e5cbb76d93f1312264d0aadba678d85a91292f79933f0c0e7798fc2c4ca818218906a5088a2cdcb9f1f5ab4f81d3c78d87fa8f1b09afeb3c6c22847f89e361203e5f5b9436114ecd3f1e7cf149fbcca9f86f73bcc7e17664d3438d8f3420507f3bccfe1e7798fc23fae779b09e7669d993e599976644d93a74da972336053ade2060d84f693206612cd4a17e4cc4c4c91ada2060d85a912fa4c819879d31313244b342870850a6d4b94adcd532386fd533c661eb4aa6c270f3b3e64b352ed4a1140428f356222ecca020ecf9a103158a563cda3262d28d),(105,553976470,14,0x15ab5e8b2e1b3266ef5310b5e3c69f8b638a0186c81c53088583069c6a54a17912e6d501a4611a2d70f10b862e1479316),(105,554435222,14,0x56ad7a2c8b1c5cdc2b878ab17c42160c1a722cbbd7343c2b860a8d738dc37c6ba98561c582065f1ae6e15c3050b5e3c69f6a54b94912e6d519a4611a2d70f10b862e1479316),(105,556008086,30,0x11a44db25348c23570f404042e18b850e81429f28e2370e9ce563d58a362cccbb76e5eec9e2e1de564fc234799342999b462e5cbe7744ac3d6ec9584c8f7c6852316ccd9f264444cf34305c3e692998468c4022568562a6acda3262c53e348041c20d8bb62898716),(105,558105238,27,0x10eacf9dbda78d8466f59e3611523798f230885c3170a1c3d28d9f2fae779b08a1dcee78d86473bcc46110b862e1439f9e1eecd251aecc9f2accbb3224e75f8b79c5ce370ac1872a99a5f09a1b3686932e86120d4a0c4a35a912a5e44daa6348c23442e187a6c5a7474be6430b528804102fbdf33f85a9722ecc95766971e19479bf1117665295766869f1cac7ab148c98b),(105,587465366,30,0x46ab0e9ce562958f362e7d0812fadcf2b0cc7c70d281828433364713f13122425f5b9e5617c6853f367c7a3164d28d2ad8bb6285a44b9b6546918468b5c3d01010b862e1498b0e),(105,621019798,30,0x11aac3a74e72b14ac79b222e7d0b6c4cb3364715503f0b122425ee56298f8e28182053f367c7a3164d28d2ad8bb6285a6cb916546918440b5c292951ab87ae1898b0e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(105,822346390,30,0x46ab02843a73958f5628d8b9fcefa1f85899666e5efa1e5617c6940c14ccd9f1e8c593229468899a19886251a804102ad8a362e5a5c89b654691846885c3119316b87ae1498b0e),(105,2701394582,14,0x56ad0e2debe25e3c68b972d70f14ccda316cc8936a54b94912e6d951a4611a2d70f10b862e1479316),(105,1610875798,27,0x43ab5a34f973570c147e87fc9e061ff13c0c264c7f8c07e121439dd803098b0d0e303041d9a7664fae18b850f1c527ceded3ccc2337acf2b08a4c387cadcac42930e7669d993e5928d2accbb3224e74d8b5e9d66a5089fa1fd502f86faa0430f37d506130ecc9f20d4a35225ca8caffdf52f84bd7a37d4ba3848974a55d993e35316af52f8a6d1fea817c241d996a446251a54ba62cecf9a1cac7ab148c98b),(105,1610883734,14,0x1024485c30510a142c54d282e15428d58e282e15830e352a44a202022056ab4e1ff7cabe1eb9be5c2ecd3b327d58f562859b972d70f148c5b3364ca9760518112153cb14170f964aa612a52dcb462c9d1eb9b25c2579b311136e0d38327140c404140a1061316),(105,1610891926,21,0x409122c326141e164cc4acd8bc4cc44d89133a3860d87499c330966850e0a18428506a508a02022053874e479c98361f31306c267cd2633096563f9d0c1b0b833fe931985b9f2c7062b145c59bad8ccb2b84b5b6e7d99b2f2b12b10a7068ca3164d814604484d970e87fc9e361ff13c6c267fde63f09629439dcf1b0bb325265953f0f3bcc7e17664a163ecc8b32e4cdd3a6d4b91464d59b163d40c5029010106128d),(105,1644429974,10,0x408756ac690c0c2e1839b162e5264d5c3c74fb4f30ac23d70e1894695aaccbb028c4a91274e446a716c68e2256138d2e89985f6913309fd1c691c270d0d6a54bb0285970e18c0c11566d193563c590a1422c39cac7aa1c2e5c6b163889584e34a227e17da511c27ec71a4709c345970e1eccdb32e8c5931ad4a9422a0c2020a0608),(105,1879310998,24,0x102ad68d226ae1e2a5d3e7460cc3ce951984d75a626617068c9b464c5ae1eb850c1c5d28d99a19886261c946962ac08b0284274d8b42b352e469cbe6c614c3cd952984d758d8a617068c9b462c9b52ed48942a98b0fa962988a252a98b0d1ca05281880808),(105,687866774,14,0x15ab565d4480c2d4ab3265d810284a5cdb2a34bc2345ae1eb862e1479316),(105,687882902,20,0x102956a159997228c59e270e8b296232a2488d85a952346a67119c2a486c24550a342ead69fceef8d84fffc9e361e773c6c27c7cfc5f646c27f164f1b08f329469e2accbb3228c5932422b53ad1657393436135d7250d879c8a1b09a152b16991b09ac59286c228c8d462cf352a4cbb0248043022429c0a1179b26470f33288e15870659332a61b26719c273c999530ac3830c8d6a54888aad0ab0224118b26d8f362ed8916),(105,687932054,30,0x46a7567efa647e11e946956c5118b26d89362e5a44baa02c8c22d70f10b862e1498b0e),(105,692060822,10,0x10264e9d33aaca1b0e55943617448d2b167079e4a546c39dd5050d84f574143611f95050d85912344e775414361a74f2a171b0b52a5d81422e891a3cac7a3262c6109d3a1f5594361a1432ad41b0b52accb9422e891a26ac59e1ea062020226dc8164ca1b8445599750dc394ca1b8499760498114020814b2670dc2712951ab8f2e1eb860e),(105,721420950,14,0x15ab56a2ba8923848b52acc9976040a12912e6d46964611a2d70f10b862e1479316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(105,754975382,14,0x56ad16b515d4491c245993604090d6a54b949b22ca8d230885c292951ab87ae1879316),(105,1224737686,13,0x55ab557511030b62ccc9976040a119d53cb14030f9640a612051316a3568d5ff9b20c25c99421cd9888bd32f4f9c1cb47ad1875295),(105,1224745622,18,0x1021c6eaa485c3d552a584ad4d242e1aa5692c254d2a143a8559d3a544f330cac9e66133bcaf9984fe92b87e1d257dcc27ce0f193958f503151a14d4e956c5c8b6289871617423559764aa1186c95c2309c5c307f564a961503151a152ec959230ae183f19594b0aa3428cb53a559971cd8b14664518b2622ac3a71a45f2ae5e1be57cbc27d70f1972c95c4b09c5c3151a1522f9592f0ae1e3319594b0aa3428cb53a39b162e2eb332ec8b132ac0a302280410),(105,1224753814,29,0x116048875aaf4a14361eac286c270bb02253aca62b096e8ac44b268a1b0e53345612cc891a275ffbd71b0ff7ccbe12c5e8f37e222f4c9f464c58a2153cb141b0f964ca612c528f366222f4c9c404042d1eb460da14eb6fa633612c8c59340208352ed4a352294695),(105,1224802966,13,0x55ab5795d4470b2ba88e132d8b33265ca119d221d7ab59992227eaf8ba8061f2f500c27ec5d4030bd3e70a3324cc897275ffbd703097a97a988a3d387c58aa9e5902984a57fec817c25de9f38213161cb47ad1875295),(105,1226834582,14,0x102b5687226feb962e13b7cab97846ae1e33a5f12a342a6deb962e15c2865f2ae5e1be55d2c2a8d0a1abc79f16cc9976044953ad2a44b5c3c61a9bd63295872c656b09a1ab87ae182b16714ac5ac46a6e32b2a617a706ae1eb860a3a6518b2e4d8116048a10a142b66ba48e12ecc99125366f8a102e13ab850fb25508c30fab25530aa344d70f542c50d9be2988eae1ea052c1a326d8a102e15c287d92a846187d592a98551a26b87aa16286ac1870a202021316),(105,1228931734,29,0x459d02443ab57aca62b0e5334a61cac99ac270d176048a55665d8146049899224e9d3eaf997c25c8f57cc96124a8d23262c510a9e5932984a51e6cc445e9938808081cb47ad183685399be98998464fdf4c4fc23de9f388c59340208352ed4a352294695),(105,1258291862,17,0x45810e7595224611d3968f583864e563d50e503050b1142b559cb47a61cb461d2cccb9466489d5913ab302498b0e5a3c52010b461d605080d9b36350810eeeefa26613fa3889f8747dc4709f382d40a10cc992a6c09312641a972cd4a2e1c3c6353a94695),(105,1291846294,18,0x408d0ea4b12a142c750ab366c3a923ccc353e91984fe9538961382d40a1e9870c4a35a9d2ad8b916c50b50ab3634d5c3c70c4a35a9d2accbb62c519912622ad39b1a6ae1e386353ad8b17acccbb22c4d0084a34ab028c0890),(105,1493172886,29,0x45a159a97a7cefa63874c711926d4b9620d48b52856748810ead660488d5fec5d4c3cdf62985e993e5d8126044a13a48c9d5604581424a8d0b4c5880aa962988a262c808081cb47ad1894a8d),(105,1761608086,23,0x10e2d1e69440c3cd302384811a59c5fd2caf86fa5f6709ffe9c4bcf8f22668f28e2ad3958a4c38b3028c091022a4cab1e246d3a11a6f5540961aa068ec3540d1386a81a67099186958a133570c562579f1e3883528d8b124a35a912a2e8558b1a5cbf2c814c3640e1386c81c6709938b460a132d70a5a2579f1e386b62c52b3528dcb1520cc933228c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(105,1795162262,13,0x102448971a9d56050953ea944ac3952d2384d176051812225919316b47ae1c286489d0ead5eb1289c3962d1384d176048a5660518122298b131cb47ab162968c12425cb871a8506c50950ea944ac3952d2384d332e5199222589ae1c3d40c1546947111464c5cb5a3d40a522c4a02021295),(105,169622,31,0x46ad5ab2ea247616a5581028cc9922f62c201042ddb462c9d2a9832a2584a54c19512c250992acc0a302440cd67e5fc531352ac08143b59f97e92c4cc9b02049f9d3661f1c7c68f0ea74e1d5bda3ee2b85e9d3855b1476685923756ac5bd93ed2785d9b34f4e0d6c48a1dddfc579f6964f0b22469e9c6a50edabcfb8b2b85a147a74e18766999236946a316549d3aad8a3f3adca9b6c49b932f4eab629437d32bb0906c50a936c49b173c98716),(105,16815766,17,0x438b4e9ae9225e16041b16245ead55d444dc2c08362c50bf28e2ad4ffe57470bf3e5cb3028c09107264e9b1b4e9d6b97f7d1f7309f38d8f166a5181024946b53a6da972a2eb55b57f7c9f6b09f34d8f30205283528c48154c38b332ecc92316ccd93),(105,398998,23,0x458d0ef5cd2f0deb9c5e1b752f5d42f0947a70c9e3b9deb9b873bd73b0ff9debe13c74ddeb9a5e1bd738bc2fcf1dcef5cdc2fce9b3ebc78b977d71e5a7579f1eccda3164c74eaad8a2d3a3db1e4c38b0d9b1ab2e3c3a1b7277d59b16d8f261cdcf966a507b53a94695),(105,8525462,30,0x46a10e9c59f35f9d3e56ad8f3aa1ec262c3d32f0c1cb0eccba30f8e1a7e7cea52a3558f362e2d59f2df9b3eb479d1b3f4cae3f08f4a34acfc8fc55569d4a5468f7c7df1c348c593402083628d8916872eb52a0e8c1ab116c02a200a0a808a020e332f0ebe3e35a153961d997c70d30308041028cc91b27166d6a941e183962c08a800a0a202a020e332e8dbe3e6ac3d32f8d1c60610082049a943a56fdba76ea6b7a85e128f4e1a2464eddab769677a46e124ecd1c2866056a5e6b7a985e1c3453acef4b0ba34c0a12214bfcef4b092404041d374af4b1547c718142049f1a3e94a8d464c5ae1e98b0e),(105,16914070,22,0x4e8779a3f1655b47e136c891a8b6f77da3f09add9c4679ded3f0bd32779deb3f0bb32fce9b2adcb9fab55b142eb4ea52a349d3a6d8b92566d193163e853aba6542184a936c5d00820d8a36247930e),(105,134354582,14,0x56ad5b35d44b0b326d4a976040a12af7eb352874ac5877ae69787fbd72f09d175aed2ba0a880282a02280838d00832c0c107c68e79aaea617870ea3165199226366a51ad4e952f62c2010429566050854eb0512c2518102461f1a7c70fae1e79316),(105,1073878678,23,0x438b1af5ce2f0deb9c6e1fef5cec274ddeb9c5e1bd738dc2fce9b3ebc78ea742affcae861b0f4e3b3467fe685f0b932610087e7ce906c5130e563cdb624586cda71addbb8e3388e5d7070c1a32d4a2f3e39b1624acd8f6a7528d2a2e5c6ad16ddb699c4d32ba985c1c3068cad3abcf8d6a54a0e8b55b145a75b9f1adca9666487b3368c593),(105,25171606,27,0x10e6c5a74234e6c78b56ffaa12c2fcfba34793161c8041024d48b52854ed1ab469d5605093b3e64e90ab779bd13709f29ca388ed5bf4b0491370927668f3b3e51c9d3356b4eff9a11c2fcfa0107930e2ce4c9d605181220452951aac78ba1562d58d39b1e2d5bff28530bf3ef0e1e4c587145a3c69d9bce342185a943b8d742186eb438d4e941f3f1ae83f08f767cca51a5500820cc933228c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(105,142612118,26,0x40a1428289224616c59a9528cc9912576ea51a568d06a50ad4e75511c251a952275c197070c08ad4ee64e34b6138c0a11c9ac44d30e2d5a353b18b4ca784c936045f1f5c3df1c1c529d8ab161ff9345e116f4fad1e34eb12a648dcb0d329a18589132749a61cf8e362858f568d52e5887fe2c97845bd3eb87a51a659136044e957c7071e6051916254eb3029572c684f0956050b1360458123080410),(105,151000726,29,0x458d3aab62ed8a1e2d0ebd6ab599922278fd0ab5bff17530bf3ef0e1e28419926644b93af7ae71787fbd72f09ebd738bc2fcf1f2e8c98b4c5872d1e36856a7be98d1849966a5d00820d4a352294695),(105,671094422,14,0x56ad5a8aea248e122d4ab3265d810284abd6af5a7a51a8c5b020519912a489c38b7ae6978468ba7421d8b0f8e1ac595cbc265008606128d1641a9424d48959f42ad8c9a5cdc26b165737099402181828419914a546a316cc9132f62c201042b526040a54f3ac4518102461f1c7c68fae1e79316),(105,17172118,13,0x156ac6bf76fd95b8be136bc5ac18707cb86cc99bbdf5cbc3ce77af85d99368c98b5e3cfecba86e1dac5cdc2736bd4370be387d70f5c30f0e6c58b949d5ab6aba8761d6c5cec2735bd43b0bd387cb94af0f9bd72f0decae5e133fe77af84d8b968c5b3364cbd496fcdd7464c5947a71f973e793161cb47ad1875295),(105,537265814,30,0x11aac0a1326c3df454fc24e9ab368c98b7c7c79c5030c0899a2a819874a1533098d1540cc2f0c1c18804104a34ab62ed8a169b02454ab0efb173708b96ccda3164df1f2e718143042a58a1a461c2c50dc262c50d230bc3070a2020212951ab87ae1898b0e),(105,17958550,30,0x11a9c5ab3968c5a3ce8d9fbaa99f86de4d267e134777ad53f0ffbd67e13a6f75533f0bf3afcd9f1e94695462c9b62ed89169b0e5d66649997364ebdeb9a5e1d6f5cbc276ed8e2e6e139feb7af84e9bbd734bc2fcebf367cba3262d2951ab87ae1898b0e),(105,135399062,23,0x468716fdeb9a5e15c30f6b7ae5e13b7beb9786f5cd2f0ae187b5bd72f09d3ebc78d9b3570c1ed4ea51a545d69b0245de6f60dc3d5ec9b84cbe347fff355f0bf3e779b17370b832f8fbc3a70c10a14aef9ad8be13af8f9aa4e0d1c30808084a546ae18b87a31679992263a74e8b761debad3388cdd7064c1a6c4859c6a75b9f6e4caad1a3c6363c98716),(105,1074923158,11,0x45a7366c6a6d89165c3860f6a74bcd9b4e34fb0f4e75ce230ecd3b327cb57eb9bd2c2ecd3b327d3161c486352e7558f36569d38db5eb978578f1cd8b122f3a355bb4aeb8cae8617060e201041d9a334ac75cdf46130804107669d993ed89172cb4e8caf769677ae96124ecd19ff5bd7c2769677ae96124ecd3b32fce9f2e98b0e563cda52a35193),(105,151127702,14,0x56ad5b05d44b0b326d4a976040a129b56adde6c5cdc2f8f9c65750dc37b2a1b84fd8cae6e17c7ce192e52a72a62ade73aa984bb02440a55ff9b17c25de9f7850e54afab2ba984bbd3e51e9c32752951ab87ae1879316),(105,553780886,30,0x469b0e5d66649997364ebdeb9a5e1fef5cdc26ef5cd2f0bf367cba3262d2951ab87ae183a853aba64aa184a936c5d00820d8a362498716),(105,1090651798,29,0x116b43a73e6f9cee6617a7063b327d58f362e7db996b27998463d3867fdeb3f09b9975a7998463d38fcd9f1e8c5934c38b352ed4a159d0e5d66649997364ebdeb9c5e1fef5cec26ef5ce2f0bf367cba3262d3161cb47ad1894a8d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(105,1610745494,22,0x10264e9132ad3e74c9cc24fae747309b7064bb834c09252ac0a1c303c6c5b161a650330b22468cf9a50661313e7bee2a6616e5cf8bbad70cc23f9d28330b832e0d302460e342856ac3a76347174309cffaa17c263fe725f0bb326ac75cdf46130eccbb347cd8b96ccda3164db122f63cc9a3309a60498186870a252ab478d18427459942875a38ae16c5dc1a2461a143856a50a155b172460e53a16f77d44f09ff3aad4c26fce72530b8326adf5cd95e136e0cb83470c23164db176c48a252a347d0a0d8a125060620202130e),(105,26216086,19,0x4b8b36ff971e6618d6df1a2c70f46bafb279984cbee2a7e17dc58fc2cc9313244e7971e6617c70f163eb870cb74235b6468b12c4fc442f262cf4e2e18b8f0e336e862d26861211a028201830501060306310f4e2e1839916644091a7e79e993ed489d2b5634eb76f26993f09a6240cdb806040a0c1808140c18c43e38c48197c68f9e2d7d71e5e7c73324b46114a5569d1a3e8558b3ab75cb6861ff9c90c26bfeb1430bb3465f9f3c98b0e5a3d68c1a766e342a86119326f38d68611e3b9c684308c3a946cfc6b40fc23dd9f4a35d9a325500820cc933226d18b),(105,152045206,13,0x55ab0efc6bd734bc2b860e3d7db1e2d3a3362c7af7d72f0deb9a5e15c30f262c38fce8cd8b1e5a3178e5e7c78b664cb919d5ab5eb1c5cec2721deb9c5e1167d993245ebc3fef5cbc22e87fe2e861fec5d0c27118b402083324cc8932f5ead666488937a71f973e793161cb47ad1875295),(105,554698390,19,0x469716fdbdf268fc269b123d3b7b5f3f08cb6caa99f8589132f8d362478fb72e56755816f268f2309ae77448c3e6ec9185f1c32f8d1f116d89998f8e1a40208116c5d2956c48f2d18347d0ab962aa184a9066459976648d96975ab332e4971e1f599976648da62c3918b),(105,672138902,30,0x46a73e7ceb14101010f8d79d6efe17c68c3e3830fa52a36840a1179deb3f095eb9ad1c3ce55a384d252a362f55bc7e1f3adebc27dc1c70686b12a648a81820c48eb2ad3c2c0898b6b3ccc2b468cff2acfc2f8f9a402080f462c9b62ed89169b5ebd5accc9113e8c593877ae697845d091d3cb9b87ceaf3709feac5cdc2f8f9cf325cdc2f8fb83868c201041992664518b265d2951ab87ae1898b0e),(105,1611662998,31,0x43a74e9eaba48e16c5981024d4a912f62c2010429d16040952e70491c2498102261d9a766558f362e5c5acfaa78d86050ddf552c3e6efab85c1c358becab84c9811be2fab8482e1839991253266efb87e13880808bad7cfc23130e2c56ac6814377d6470f9bbeb617071c1a326046f93eb6120cc9162294aad18bc70d8b19b965e386b322dca971f56b3325432c56570906648b156645997368c593),(105,687867542,14,0x56ad5a8aea248e122d4ab3265d810284a6d4a956b30244481c8162869184453abe72a1b87165437099462d0082e4d8126044857fec5cdc25df1f38512951ab87ae1879316),(105,1627391638,20,0x408b1bcb14230d8e2846138b060ea14e5dbddf448c3bbec9184c9fc9a3c8c393ed1184f9a5a307b3368c5936c5c8b624987161b42353976f77d2230eefb4461347f164f230e2fb24613e6570c1eccda3164da971cd8b126a4528d2a229c5ab1a5dbff1657c26579f1eccd8e6c58b8dacd4bb42c5518b26c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(105,687997590,14,0x15ab56e73c12c2cc9976040a12912f9a8b2308b5c3c42e18b851e4c5ab56ad9e0ca5859932ec081425225d4c9646116b87885c3170a3c98b19),(105,1224868502,28,0x1166cd8d02873a38ae1d1c655c265b1724a0508e7470cc3a3388ca01041a142cb870f195a0509fff3a1f847bd3e484261dce9888166a5da947a64e95ab5634091cd8e1b86c71937099604970f14439b1c530d8ce2328080858307362c5ca4e9102bffcd8be12ef4f901498b73662103968f5a31e993a94a8d),(105,688128662,22,0x13a74ea0f30ac2b46ab163d408182aacc9bfe8e1f85f1f1e7204ef34b4cc23fcd283308a213a879cda661f2d64cc2648a0203d40a114204eff4b4fc2f8f8f50284119fa5a799847be3e80410383128d2ad8bb6287930e),(105,1627652758,27,0x43ab3e7cb9ab860a3e98b0e8d3bfded3f08cff7acfc22a56f59e56114ecd1f2d5a47fc9e461c593c8c267ae77230bb34ecc9f40404145c3170a4c5870f4a34ab32ecc8939d5ebcda759a942230fa51a562deb9c6e181ff97af8561c20b040ca39deba3848bb327c6cda1ff2ba187165743099eb9bd0c2ecd3b327d00820d4a35223128d2a5d3161cac7ab148c98b),(105,1761608342,14,0x489702953acc0a1135569f5ca45e1e6a68bc26b16522f0d4d325e1346528d2e55814604492326405ae1e32952a159997224cd43eaa488c353491184d0ba1565f5ca4461e6a688c26b1652230d4d32461346528d1e8c595665ca33224c94ba5d5491786a6922f09a248c98b5c3d60d18808089b02a55acc0911394eaf5c9a561e7268dc26b164d2b0e2d326e1346518b2e4d8126044a10a9e58a1b86c7143709c288082a16212951ab87ae1829316),(278,31913,6,0x52a5068d6a566cd4ac00000000f95000018d03f10f3c70eb73e6cd172aa4ca8302589126413164851112),(278,81065,6,0x56a552451b35a8d9000000007ca80000c771f887a61c74a97767cd93526509112e0c1c34793164851112),(278,539817,6,0x52ad4a454a366b59fdb5d0c26cbbd3e74a9c526509112e0c1a3c413164449214),(278,4209833,17,0x1224d2896e35ea24761c1448ec3d60a2584f0f1c7dc9d7071c9b70698952888312624d8903261089),(278,33569961,6,0x14ab529152954e31b90c25499c42444b83068f261c412144c59112),(278,67124393,17,0x4893769548d1beef03b08e6c78b220c50939367dc9d7071895624d8903261089),(278,2147499177,6,0x52a5068d6a566a56b200000000f95000018d03f10f4c38e9e386cd172aa4ca8302589126413164851112),(278,597161,22,0x112158837a4c98d79d8978f1c6469f22a0498687191a6855b1e2451306),(278,2170025,22,0x10a258837a4c98d79d8978f1c6469f22a0498687191a644db1e2849306),(278,4267177,9,0x59a36224f7a7f4bad3f08f4c383342870a9d5061499424548d),(278,268508329,6,0x52a95ab4f82c48a91236e3f14162454891a3d30e3cdcf972a4d2144449316),(278,2147556521,6,0x52ad520d2b352cd6000000007ca80000c769f887a61ca469e3a70d9a526541812c48952e4d3164851112),(278,2628777,6,0x14ab56a522a2e8627c7ce212225c18347930e2e413164851112),(278,4725929,9,0x51b346258b1a656a18548d34711120cd0a153a414994245418),(278,268967081,6,0x14ab5291668d679b5d0c2fcf972a6d49942444b83068f261c413164851112),(278,2148015273,13,0x419322a428ddef81b85c9b6c7991a6c5cb38384920628c4ab93ac48183245489),(278,6298793,9,0x51b362251b1a656a184d1344483342870ea91a414185265091),(278,35658921,6,0x52ad4a454a5c637218530e267109112e0c1a3c413164851112),(278,69213353,6,0x14ab549146b5979b5d0c2fcf9b2e4d49942444b83070f261c413164851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(278,270539945,17,0x48936e4fa6e28d491120cbc70f1ae4e9f726dc1a624d8903261089),(278,2149588137,13,0x1064c8a90a37bbe06e16c5d8932c4920628e0e3120e4e983245489),(278,37756073,13,0x41910a246c2f38dc35efe78366e136d4e95c17c4d4a97bf83ac2985e1c3ac8d3336c4ab32e4d79f1e39810284a95462549d27069893209872428889063045489),(278,272637097,9,0x51b346251b1a656a184d1344483342854ea91a410915265418),(278,2151685289,13,0x106449a90b0512370b834c49b8384920628c4ab93ac48193045489),(278,2415926441,13,0x106449a90a346f7038dc239b1e726d91a6c5d8932c4920628c4ab93ac48193045489),(278,611497,9,0x59b33e8d87a70a9f3b66daf11d1e6d4995061091523548b),(278,4281513,9,0x166ccfa361d9a267edaf10f5234ea9166d4184245499),(278,33641641,6,0x52a906b569f8db59f847b73e5d48d522cf2830258912a4d3164851112),(278,2147570857,6,0x52ad520d2b352cd6000000007ca80000c759f887a91aa459e3a70d9a526541812c48952e4d3164851112),(278,2643113,6,0x52a552b5690ba18909112e0c177c7cf1c34412144449316),(278,4740265,9,0x51b346c58d32b50c26a2220c4948d38d0a153a410915265418),(278,34100393,6,0x52a94aa56adc62ba185c186244bbe3e78e1a2a413164449214),(278,67654825,9,0x146cd99f46c3d3854f9bb36d788d8f522d48d3a414184245499),(278,268981417,9,0x146cd8855a8d679b5d0c2fcf972a7931648503322468da916414995061091),(278,2148029609,6,0x14ab54834acd6dae861522cd9a526541812c48952e412144c59112),(278,37770409,11,0x419126144c2f34bc35efe0da46e17468db53a5705f1352a5efbac285e17870eb234ccdb12accb935e7c7b02050952a8c4a93a4e0d312641214444830d3045489),(278,2151699625,11,0x106449a51305122f0b838c4ab8345110624c49b936c48193045489),(278,2181059753,6,0x14a954ad4aa56838b49a1878c6b4309b40fc43d48d522c4b830c489e3868b9526413164851112),(278,2692265,18,0x11a246bd6373b1495e2d4091e60fb438c8d363c39b172859106),(278,4789417,9,0x166ccfa361e9c2afcb9f3b66daf11d1e6d4995061091523548b),(278,34149545,6,0x15a9549152b718dcbe17c7cb95424530e12e0c1c34791124c59214),(278,67703977,9,0x59b33e8d87a70a9f3b66daf11d1ea469b522d4995061091),(278,269030569,9,0x599f0a2588cc8b1a28493061d66daf11d1e6d499523548b5061091),(278,2148078761,9,0x59b33edadb3b0a60c38edb5b67e11e6d4995061091523548b),(278,37819561,11,0x4191261448d79c6978578f1c50952a97ae78d2f0d3b9e5cbc25dd1b1e78ab8386aa5eb9e34bc356e79737097787479e7068e312a4cd2f1547a71e953b49d9a764e93b34ec9bf3cfcb9d36bc79f4c39214444830d3045489),(278,71373993,11,0x1260c8926978afdcf1a5e13cbc72f3e3c6b93ae4d982265489),(278,2151748777,9,0x1668d8853d30e0cc891a2766daf11d1e6d4185265091523548b),(278,100734121,6,0x14ab548352b718dcf614c39b9f3c7141812c48952e4d1124c59214),(278,2181108905,6,0x52a9067dd6d67e11ea46a916a0c096244a934c5930e4851112),(278,335615145,6,0x14aa56ad3e0b122a448bb9ec43d30e3cdcf972a4d2144449316),(278,2214663337,6,0x52a9067dd6d67e11ea46a916a0c096244a934c5930e4449214),(278,6821033,9,0x146cd885634cab4309c48503322468da916414185265091),(278,36181161,18,0x46891ac6f8307616870c3234d8f0e6c5d9102859106),(278,69735593,6,0x1529489f6d681f847a932a46a91684889706081c4c5930e4449214),(278,2150110377,6,0x15a95290ba18909112e0c1a205d3164851112),(278,38278313,9,0x4685128d86870ad8687191a6854814243a7dd6d67e11e987065061091523548b),(278,71832745,9,0x146cd189634cad430a91a711120cd0a153a414995061091),(278,273159337,9,0x146cd885474cab4309548503322468da916414995061091),(278,2152207529,9,0x51b3632adb430b22468da916414185265091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(278,101192873,6,0x14aa41a95b8c6e430a61c78e2830258912a411124c59214),(278,302519465,6,0x14aa41a55b8c6e430a61c78d2830258912a413164851112),(278,2181567657,6,0x14ab54834aa718ae861386941812c48952e412144c59112),(278,336073897,6,0x1529419f6d681f847a932a46a916a0c0962448154c5930e4449214),(278,2215122089,11,0x419126a42ef0c44920628c4ab120e4d993045489),(278,2416448681,9,0x59b36d6eb784edb5b67e11e6d499523548b5061091),(278,104862889,9,0x4685128d1b0d0e152745a15644c814243a7dd6d67e11e987064245418523548b),(278,2185237673,9,0x11a144a36191a2745a15644c814243a7dd6d67e11e987065061091523548b),(278,339743913,9,0x146cd185474cab430954850332244cda916410915265418),(278,2218792105,9,0x51b3472adb430b2244cda916410915265418),(278,369104041,9,0x46851a8b226c8816243a7dd6d67e11e98706424548d522d418),(278,2248152233,6,0x52ad538b9e430b83070f261c412144c59112),(278,2483033257,14,0x42891a8c8fb0c46108922c89b220d8f162849306),(278,6886441,11,0x1064c8926978afceb9a5e15e1cbaf3e3dc9d726cc981a45489),(278,36246569,6,0x56ad3e9547c70d1f3d5ae9f11e1e987174c1d3164851112),(278,69801001,7,0x10a2468c70f8a4ef59c3e112bc58f6871b1e6c5cb0e2849306),(278,2150175785,9,0x166cdb5bade13a6d499523548b5061091),(278,38343721,6,0x1220c9933cd2f13089a5e1f5134bc273d60d2f0fa6e23855d9a3751e9c7a54e9fbd79c1c355ee7b16974ef613995d3bd85c1c3456e9f1173cbcf8f1a2c8989f6d739f8548d1ea45a122a0c094c393074449214),(278,273224745,11,0x49832249a5e28d7e75cd2f0970cbc3af3e3dc9d726cc982235489),(278,2152272937,9,0x166ccfb6b6c7c2983073b66daf11d1e6d4995061091523548b),(278,2416514089,6,0x15ab5d3bcbe13c5d3164c393074851112),(278,2185303081,6,0x106449934aa539d734bc25ee3a3ca1398128000000a98dd1e6a5ce9ba774ea9b8400000c08b48aa40b19d7478ddd3ae6e16a74b8f2ae0e1aa86978ad3c3c76aa25a604a0000002a637878eb32e6eadd3a65e100000302390aa902c66de1e3b74eb978599b2e3dc1a38c4a931a2cc119f6d739f847a91aa45a830848894c393074851112),(278,40375337,9,0x468d0a258b13fe3b11ffadacec23df1e386ac3438c8d1028487079f6d739f847a61c98386506148d522d091),(278,73929769,11,0x4191264d4c1434bc251c1c72746b120e4d993045489),(278,2154304553,9,0x166cdb5bade13a6d499523548b5061091),(278,2183664681,6,0x56a5524505d0c44109112e0c1c345d3164c393074851112),(278,338170921,6,0x15ab5d3bcbe13c5d3164c393074851112),(278,2217219113,6,0x15ab5d3bcbe13c5d3164c393074851112),(278,306713641,6,0x106449933e95ab9e34bc2788765e2354aaceb9a5e12e89698128000000a98df9e7e5ceb12a41d9a367ebd2ba768bc374ea9b8400000c08b48aa40b19d3774ef1785d1b3c698902b3af8ae9d7370b53ac48152ebcf8f1a2cc11a13eeae74308f522d41820848894c393074851112),(278,2185761833,6,0x1220c99352a3820729547070d31205468b226284f40fc43d48d522c82122a0c094c393074449214),(278,2420642857,9,0x166cdb5bade13a6d499523548b5061091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 4 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top
  rw [eq] at hl
  have pick : ∃ ids ts refs, Pair26.certified D 4 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · refine ⟨_,_,_,Pair26.work278,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work105,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
  obtain ⟨ids,ts,refs,cert,sub⟩ := pick
  simp only [extra,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,List.append_nil] at hl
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
