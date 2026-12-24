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
open Area
def labels26 : List (Nat × Nat) :=
  ids32790.map (fun h => (32790,h)) ++ ids16777238.map (fun h => (16777238,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(32790,27113,22,0x428942954625499183468aa9a04e16e5ca93a56ad20798561e103cac271c9d767cf1b27c2c81986a70aa0661e103ccc2f4f9d2a7b84311c34668d1553409c2dcb952749340c2b0b9364dc1c7068c98134aa7dc2c8617c79c183869895624c890194a951b1675c1d6309d746cc31328449168549b4389061a6840a0aa352c5bcf06d8c26cc313256c34398318ad393665a1c6c78c362ed0a9442248b226c88323488512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(32790,76265,29,0x4f8512f5f6c5cb57af7e0bceb64e1726449b64689b522575757530b52a5db163d7b8b2a3b0bc3069a167878e14bd7991634b8f2c383095eb511e14308891c546971e5c3050e9d3ab5aa7be4b278499a7e6df972c90a22243053f3cbc71f),(32790,535017,30,0x4f890afd7a306fb93624cb522d08153bb2f8a8dc837dc9b1260cb53ad48b438d08152ed8b1228b862e143acd942248caa5569342053def72b0952c8890aa93120c28f8b3e3868cbf36fcbbf3abc71f),(32790,4205033,23,0x4f85120d1a346fb53accd992a4e8b42ac899013ae782f85a95664d8102252f546440d2e3cb0e242830944bd49a1038b8f2a34511125c3050e9d3ad5ca74aca112c4cb12a408d5a8c48116e5499c7e74d3f3690a22243053f3cbc71f),(32790,33565161,29,0x13efdfbd12f342c5160c390b3a9b5f0b22cc89925428d1b2f0a257d9dc45e8d8c1e758c26191a26d48b420d4b956c59e1c284970c5c28f0e9d3ab5aa7dad8899a7e6df972c90a22243052f1cfcf1f),(32790,67119593,31,0x4e9d5aa54dd630ac254850a5f6eb1584991f9640ac3569bf3675895624c890394a8d4b2844bf36c4cbf3a708b72a41b932e59112485050cb365089234ead7a6d891628c4a91abdeeaa784ab1224ccbf36fcebf2e7978e),(32790,2147494377,18,0x4e953aa322090a322c78d0c897ad617d876130728e17d476122c899ab185ef3184c51db0becc245a157860e51db0beac2459137461f1c35630bde63098dafb17c2d0abc30736bea5f0b226e8c3e3868b9eb185ec1d84c3438c8d363c5a8b42ac89b022c8b102952a322059214587171e183910a),(32790,2147551721,12,0x4f8552d5cb4db1899133769c9b3274c3234b8f16587092e143a0d4b372cb6c62624cdd9746cd1e30c4cad3a5561c22b072d1235214),(32790,2148010473,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2149583337,28,0x44a53a6d19b46d32344de1e7260e9942444af1a3910a24d0b3420527ac1cb068c),(32790,2181040617,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2415921641,12,0x4f856ad4982e4899a34591320848b93224d98a8c88322c6971e24b850e8366cca84e891aa549893208893a3428d98a8c48312a6569d22b44ac1c35214),(32790,92393,19,0x1061449946957ed3c47f85d33f0f7c5e9e13e5dd9b7060d196859a153852a55a352ad0b267e17879b9f726ce9c325cb56a552b50aa67e17875b9f746cf1c345e85954f0b72e58ad4ab46ab93a64b96ad4ab3a3c68bd0b2a9e16e5cb153090a0c8966c516854e1b54694995060a28182054aa312c5ed9e60fc3b5ef3184fecf626e7cb9e30d0e14a8b0e242830aa9322191a645910a24264c2af66d3f3cc8d1d666cfb22cccb92a512c5dd5d60fc3adeeb184feaee26e7cb9d30d0e14a8b0e242830b2a348890a10c4cb12a84491),(32790,551145,28,0x1128d291858791870bec2309fc2c448c2e0c981088512685908922d0ab420520c9a8c4ab120648c295519166440d12a15685d03f097a1540fc342e81f874a103f0962e56ad57e74bdf42a8617a74a9fa342a81385e1d2ae0c98208890a42444ac1090a0c),(32790,33581289,26,0x4289329342cd081c2906854a5518952670c54a5f70b2185f1e2ce0c1c625589320468508184e1e28409c272840c270b83860821222521418a840aa3524615524611090614645908922c89b22088512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(32790,600297,31,0x4e9d5aa55b5f6f92d84d3c30b041d39bad88ad4ab26d7bde4b6134fcd9942248ac10fce9c6e54b964449214182acd942444caa533bdee5b0a42831f1c2c8890a9951f16485063e3868cbf36fcbbf3a7978e),(32790,4270313,23,0x13e144832a8cc6870ab2266a8d1b6c8d3336549a932204c8d735c8c2210896a55993225255cbee8d98485161c5c78d2c103094c896afbc3a60a1c5c7951a44495085c3050e9d3ad5c93c38d3385c1833f50e3586ca122e0c981271f9d5420d3f3690a22243053f3cbc71f),(32790,33630441,27,0x4f85125487460d57cdb5d2c25ebb42ad8b96e2a6c8c2e8c322c6abc1bf8bad9d87179d6f09e3ad0e092accbb322c8d322c4c414a97991a2cb8f2428b0e0c257a2526858a1c5c791125c3151a143a74ead57ddd6570957e74b3f2e90a22243052f1cfcf1f),(32790,67184873,30,0x13e242af5efcc83b54f3b854991220eb122d0e152732a7974b0c1a9e5d4c375a9d2aa4c896644988d97c57d99b26f0eb42a70bb62c48a2e14b860eb365089234ead7a6d891628c4a91abbe2aa784ab1224ccbf36fcebf2ebc71f),(32790,2147559657,18,0x13a54aa8c8b2c3820d2428322419532451644dc193070d51a362f6d7bcc613cc8b186870ab2344d4991026459cef6c8c2cc99bb57d2d9184ddf55246134c4ab12666f60e230def304616c58f5f61c4617878e5f51c4617479c1c357d2711869792230b62c79c9b624dc1c7068c981084491292aa322c696085871214183910a),(32790,2631913,26,0x42a93afdf746cf6cba8761bf22a5ce230887460d9cd97c478baf3e3920c28c8b32204a64fadbad8ae7def6b6138fcebf365cb567e5df163c7d21418a842224a870a),(32790,4729065,28,0x1128c2a5315085438d0a9d22feb8584613ab9188baf3f85889185c193020722144908922d0ab420527ca8326a312ac48192342d7d9508613575081585f1a3d42051385c197069e1e3041091128890a5820fa428b070c),(32790,34089193,20,0x132642bd79916355efc1bef3ada585d1a3625a916840e95d97c571e6174b0ba3461a106a74a976c58f12542842f3e3a8d29185289185089108854eaf82f88baf3e39e1e3049a1622d0ab4207120c),(32790,67643625,12,0x152a54b9727ae1cfcf9e3b061508185615c385281024c3224598912a427caadf6eb1586a7d92c56120fceb72a5cb567e5df163c8890a5820fac1c71214),(32790,268970217,10,0x52a5127daa1630ac2a0418aafceefa5cb612afcb9e3eb870c6850b109f32b7dbac661a9f64b19848372a5cb567e5df163c90a0c5420faa1c69112),(32790,2148018409,28,0x11254193518956240c91a142079386840f2b0f14207e13466840f270b83260821222511214b042c1c328d29d230bec230881c88512685908922d0ab42090614),(32790,37759209,26,0x10a8ce955161c1090a0c89230aa923088295161c485062f3e3908922c89b2204a7ccb9520d462548d08184e1424449031420f14204e1134eabf3a6fee174309762558934224890a14aa312a4d08922e08183971f9d7461f1c3c90a0c5420fa224a870a),(32790,71313641,25,0x1066449945a156840e145e7c74a9f42840c2b0f14205613942061585c1c30411123e2ae5f726cc2e3cb0e2f3eb850e485062910269549d22aa52230881c90614625510a24c49b12084491),(32790,2151688425,26,0x42a33a55458704242832248c2fa88c220a545871214183908922c89b2204a64193498936240c91a142079386840f330f14207e13866840f270b83260821222521418a842224a870a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(32790,100673769,28,0x44a34a471852461113afaf3e39e1e7874c12685908922d0ab4205254fad06850c2c56131569bf3675895624c811a16289c227ef562b0bf3a5cb567e5df163c7d11214b042428b070c),(32790,2181048553,16,0x428906840f270a81026954a5c2c81f85f1e2ce0c1c62550895420d31264570e193262a1039a1c4830a0a952a25adaf788c2c8b1e68718186044a2c18207323488512),(32790,335554793,30,0x4f8512bd7bf47dd9e570c17224e9936c489564409c891b60f31858103084889daca9ec220bb62c5092e18b850eb365089234e9d7aad8a1624c4a91abdeeaa784ab1224ccbf3afcdbf2ebc71f),(32790,2214602985,28,0x11254193498936240c91a142079584821222511214b042c1c328d29d22fb2a230881c88512685908922d0ab42090614),(32790,2148075753,12,0x13e4c29551916344909112b042c38b850e95064d46254c9114b042c38b072d1235214),(32790,2149648617,12,0x13e14995519163425608587092e143a541937295c7478d31266169d324511214b042c38b072d1235214),(32790,2181105897,12,0x13e14995519163425608587092e143a541a94ae5c7460f1a624d69d2a4511214b042c38b44ac1c35214),(32790,2415986921,12,0x4f8526551a35bbe1a5f0fdc66be137f7742f85c9b305d71e6458a99644cd21222560824b850e832a4d2a557be195f0fbc66be137ef742f85c9b305cb2d3ac4a9a624cca2242960822b072d1235214),(32790,2150107369,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2181564649,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2416445673,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,2153777385,12,0x4f852aa322069608587092e143a0c9a8c4819582161c22b072d1235214),(32790,2183137513,12,0x54a90a7c1a572e3a3c6169d34c49915a256081ab870a6448b109eb072c1a71214),(32790,2216691945,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2418018537,13,0x13a641a54989320a8d115224422242a0ca9349893624169d328890a58208ad123178e),(32790,2248149225,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2449475817,12,0x13e14aa8c88322cb8f1a582092e143a0caa952ad2f785d0c3ed0bad85d1e3068bb12640b52624d8902ab4ea2242960822b44ac1c35214),(32790,92521,30,0x13efdfaf5e22ca983e16d5307c2a9838385c893249d6cc1f0b13245e1c18d0a162b068a648e1614ca247c2e8d0a79b247c2c8d322c48ab93226bd484eb650f85d1a14906147561c4c2f06342870b3324844b132c4a912674dd2a50aa5fd5e754c2f0e1d28dcaba30e8d8a344ea54897e8fbb66ae1339b789d1a626489b787461c6e4caecf62b4f36ba58599336f0eb42af0c1cb7c6d53d878db11c32e8c3a36c899a483110a284a8d2a8f8e1a22dcab628dc9b62458b87a75eca112c4c952356cf78aa9e13256ca112c4cb12a449bf3afcdbf2ebc39f),(32790,551273,31,0x112a54a8b2a8198591262448162b56ad4a96b8c964309a78799122cf0c107a6489da366b6fa2cae12cf0f1821eab88cd4f77595c2f8f16624189922f4e953832bd1a572e7dae0b613a61f1e357306315c7274cb23461b1e24844916840b52a372e7bb60ae13c61e9d337306315c7478d313261a9d22885126841a162b5da166854e241852cd942248dab488512b972e241850c7def73e13868cbf36fcf3f3a5d787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(32790,33581417,19,0x10614fed3289c3da788d52a49a051385a142c41d9a37dce99385f9b2e7efdfbe99448f85d1a3c74dd1a94aeded5e749c278eb4386920c28dcb106e54baf3e1c551a962f60f304e13c61a1c4830a322c5591a644110a2426a42a54ae5f746df1f6c5cf77852c61746dd1e30d0e1a2c2abd75e7c3b32ec8b22144920c28c4ab12084491),(32790,2147510633,19,0x106151a366cc46d0289c2ea061387ee102709c7478d0c3a6e2524d0289c2dcb964d0309c2e8db838686186850a90a54ad5ab9ef081584e393a78df69a0561726cc3428588769e2a1428d26858a9431df09a185c18205dd9b3464551a352f58db0798c260f3438519162a8853234659102426a52bb635c1d63098d5dc45ceb4385ac32358318acbc3accd9c6468c332ec8b124830a312ac482112c4c91),(32790,2147559785,10,0x14a94fdd3287c3bac50f866343890614422589923ba650f858912adcb87896ad5c758c4d0a9db8e4e993661a1c28b862e3c38b139f3ab54dd6307c2569d3fb8587c2e8c1b23be4b0f8499ca947ee16470d97875d1b31f714ad85c18328449138dcab7265cb242832cd942248ccef8b8cc23293e2ddf18899c32e8dba30783aa1c69112),(32790,2148018537,20,0x4cb9728e0eb08e160408d16841a912b05c897244c9d310abd8c1e612c262e518222062024446004258c4ba3665a913ae8c1a6840aecbe2a3eed3af84cb53ad48b42054bb62c4970a3cbc38ea34a757c2c9d7c25d7871c8854eaf64eb9d84baf0ef0ea21439e1e3049a1622d0ab4207120c),(32790,2151688553,14,0x428906c58c2ca8ec2f8f1c355f0a675f0976255893338318b0b183b0bc3c73ec2a3b0ba3cc89ba366abe0be22ec4ab936c499930c0811a3468d8f7bc18c2e4eb93661a1c6468c952745a15644c8212224a54b5068da726ccb2262581130c8d105c7961c4850612894ad41a56a8b42ae4c9b262581130d0e105c7951a288892e1829787),(32790,2181048681,16,0x42893e9524d0287c2dcbb1224cb54a8aa060f85b976244a96e10c54bee16430be3c59895624c8b83070d075c3865298d0e2418a871a6858a0a956a25a6060a2e18c8b1eaf9cedaf84baf0ec8b1b644c72214c8d12),(32790,2214603113,7,0x13a24c9d49a104449a163c70a0aa952a2a8183e16e5d9122cc4895213ab7cb143e1a54785902b0d97874c66dac56136844b13245b9520dc9972c8890ab36508923528312256afbc622ac489032f0ebc3078e24283178e),(32790,616553,29,0x13e254a97efc175b547c2e4c89ddd6c7c2c4c913679b972c56fdf93628d6c050801030a09090c6885126e58aa122684c17245c89326de185820bbc3c7064c83aba88f87577117d69747c3ad2e9185c982e65a952346f5f79d6c7c26cf342cd4b9542454991222fd1837dc9b1265a16bd235b17230887860d2112d0b112ef0f342a7120c281eb5afbbc96c26ad2214c8d122d32e41d5d511c3abac2387bd5d4709a2cd4a91b546128604848501840086364589154244d2814260b922a44993022bb42cd0a9c4830a3f36fcf3f2ebc39f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(32790,33646697,29,0x4fbf7e93cda43e1af2a23ceb63e158706084428ab6285895284f3ad8f85b587130bc18d0a1c1459e75b1f0bcd8e2617831e1438c8b122709d0a7448d1b3d528ded5e754c279b9627abb888a41852a44a37f375b4709b22dc9bc30b043c3c30b51bf4a141e35749c225d18542051a6648d93bd21089e35c421e18344520c7879a162872a44ad7afc1e336c9c225d18582110a36d48b2266893c3c30e372cd4a152e1ed5a4428953aec8b12adde4b2784b32244cd3f36fcf2f0efcb9f),(32790,2147575913,8,0x418512beb9ae4612f69b1e6468b596a758996858ad7d735c8c25ebdabdb207c26db1e0ed8bb438c8d16af66f6c81f09b6a743b52ed0e3132d0b153052a54b76336d83f0dedb03e10e6336f11736c8d166264aa428b0e0caf66cdeeb03e1a8f0a1c3a6199b64698990eccbb22cc4a93254a944bb6357583f0deeb03e10e635771173ad0e14a8b0e2428318996254996444951a14468d185129342ca8d145030544bd6367983f0def303e10e6367b1173cd0e14a8b0e24283191a645910a24549a122a4c89),(32790,2648169,16,0x428906840a270d08184e1b35a8590270967478d9c358d0815871a10330f18d08613868cd08144e1a10309c2e0e1ac6840ac2e0d1930a0409936161c546941810c4ca1124464ca4d0b2a3421a1c4830a0a9512a2c38320b0236149912d0e2418c0c1464584323488512),(32790,34105449,28,0x11214aa8c8b322068941a14aa52fbba16c2e8dfcb626e5cfba3c58a9a3152d5a6d640ac2ba07958680c20041430242431872ef0e9b7c7cf7192c8617c78d557876ffb42c5613ef0e977879c1a305989520468508144e1e28409c26a840a270b83460821222511214b040ca34a4594a24611088512685908922d0ab42090614),(32790,268986473,25,0x10614aa35245f7277def1393a7dc9b30906146458ab22068944a14a8d26858a9a314abceba07e1ef85d0c37dd1e7274d872f5f89d7430975e1dd9b3ee0c1a6859a152052850818561e2840cc26a840c2b0b83460824283111214a4409a90a948a57dc9dfbbc4e8f1f726cb185420d0a9185949184422144920c28c4ab12084491),(32790,2148034665,28,0x44a34a461622461c2ca48c2670b11230b832604221449a1642248b42ad08148326a312ac4819230a5546459910344a8508144e1b343681384d9ab543681584df6862f78a10c2e4e9b3466840a270b834e0c98208890a42444ac1090a0c),(32790,100690025,16,0x10612051226198d0e14a10289c290a0c89728dce1e750c27b8753430bf367c99d6855a1c28a0c28182055189538550270df787b86d02709b7a7cefb42a4e17874c2c107191618d0a15644d10a2426152895385902b0df787786d02b09b7c7cf7d42c5617878c2c10706342858554645981424c4ab12684491),(32790,2181064809,26,0x4289329342cd081c2906854a5518952670c54a5f70b2185f1e2ce0c1c625589320468508184e1e28409c272840c270b83860821222521418a840aa3524615524611090614645908922c89b22088512),(32790,2148083817,12,0x54a93e76eb62444854a84c891adee587c28890a3cdcb87950991234b042e14b8f0e2c5654fa56a86162b0c1b4e4d913342d8aabc3a848b72a5c498b156e58a1f0daf6e6cac26cba11247dd2e2b0957874cbc3078b56df2587c327ee325b099fb2a16c225b952e5ab54b2e8dfbde2746ccbc3a54bbe2c7ab7d950b612ce8f18341d11214b042c1c71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(32790,2151753833,25,0x1061529f32a53aae4e9bef8657c3df1aaf84efbc66be17274d977060e2428315080ea871a1512a4a582160e3832748af4ceb9184baf0e20724185110a24c4ab12646542954624c6870a5cb8e4e98587171e4850615644cd125e1c74c896ad39366171e5468a2f0e3a7d8b5750f1584f1cb9750f1984f77c50d61a747ee34a30952eec99bef8ba8c2e8d9e386a9f7426561ee8c4689b936612140eb870c44485291084889),(32790,2181113961,8,0x429512f5aaed0ab226d8b982d5ebc1db1788c3b62f3184c096244a93da7788c3b4ef3184c176c58f57dac9d7c25da156858e2f0e5160c1d3a257daa9d7c25d787283a754485161c3cb070c6459913344a9529f126343852a2c3890a0c89bad8b7b961f09e18d0a156e5c396268892a34a870a),(32790,2214668393,28,0x449d3a651b284491e29788c2a44997875e18444840a3d5e8d2ce75d2c2488d1830bbda75f092ee75d3c28890a85ef13af85c9d7260533246d488126617dacebe15c7853324449975e1c7342cd0a94953eb5cf143e1a551b95265cf7cb143e1a327ee162b0fd42c561306508922dcab7265e4dd4144e113ef171584cbc3af0c1e2c1d11214b042428b070c),(32790,2150115433,8,0x13e152a5120d8506161c62648a81231a142c4151a153a554644161c3490a0c442890785120d1b0c0c3438c8d1052644dac2a388c26b6c11230ed85246132b9188bb62c79810c11388c385271184ced8244617469b163cc08184224894583092a14bc38e),(32790,2152212585,28,0x1128c2a5315085438d0a9d230b11230e165246132b9188baf0f85889185c193020722144908922d0ab420527ca8326a312ac48192342840a270e54204e1356a87902b09ee32a10c268cd08144e17069c193041091128890a58203a428b070c),(32790,2181572713,28,0x449f2a0d0a54beee85b0967479d1b3462a5a6d640ac373681584f1be32590c2f8f1ab5436b1584dbc3ce0d182cc4a902342840a270f14204e13542051385c1a3041091128890a58203ac1c328d29d22ca51230881c88512685908922d0ab42090614),(32790,2215127145,28,0x1127ca8326a312ac48192342840a270f14205613342051385c193041091128890a58203ac1c328d29d22ca92230881c88512685908922d0ab42090614),(32790,2416453737,26,0x10aa4e834647dde07617479c9b30a441913230b2a2308842248af0e3920c28c8b32204a7cc8326a312ac48192342840c270f14206613342061385c1930410911290a0c54203a224a870a),(32790,2185242729,26,0x10a8ce955161c1090a0c89230aa923088295161c485062f0e3908922c89b2204a7cc8342a52a8c4a937478e18a94f86d01f09bfb85d0c3c5cba184f177060e312ac49902342840c270f14204e13942061385c1c30410911290a0c54203a224a870a),(32790,2218797161,28,0x44a30a9499d65e1d7860f2a1c21899262a748c2ca88c220722144908922d0ab420527ca832693126c48192342840a270f14205613284890a1f508158482122f0f18128890a58203a428b070c),(32790,2248157289,7,0x4e991264ea4d082224d0b1e385040aa952a2caa03e16e5d9122cc4895212a850a5518952644c41a10289c226977c20561e1b40ac26d0892cc4ab12646b7d42c5612cf0f18208890a5820e24283178e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(32790,2483038313,16,0x41853e250818561502064ca2d0aa9322120c281e251a35fb9d74f0f13ae8617260d975e1da162665a155420a2e18385519546257f675d5c3c4eba185c983a5d91618d0a155e1c729106591344289099366144503053028c0918b30a22818298146048c3ade23ac4a9b624c4313284491),(32790,11241,27,0x4fbf7ef44bcd0b145830e42cea5c1c39d50af848b22cc89925428d1d2f0a257a3630798070986870ab220cc893db36d7c2cc9976c58a3a344970c5c28f0e9d3ab5cabeeeb2b84a9c7e75f972c90a22243052f1cfcf1f),(32790,19433,30,0x4fbf7e952aad8a372acc896279bcdaf85b16664c9427429d12346cbc4a35f5797070976858857a54afc27428d9a26d0836245b585e5f0b62c5c8d17a65a106a44abc385168c3a366d5a7baa983849bf3752a3e2c718902255f97485062f1afce9f),(32790,2147486697,28,0x44a34a74dd7084ec2f0f1d5e347221449a1622d0ab420527ac1cb068c),(32790,2147501033,26,0x42a352e6d842f613d5f3c215f0976854e24192f0aa12f08b746dd1e305191622c89b2204a7c4a54a8d8c2160dc3842eb184eba366189922d0a936870b52a2ca680385d9b7060cb42ac48936871a162052e5c7460f2428b0e2d3a306a224a858a),(32790,27369,26,0x10a8d4918550918445f99f617c384e5f542461107dd1e746cc24185191622c89b2204a24ca4d0b342070a50a103c1c37d080384fd2a2140cc3442b2185f1e38c4c9662558932242fd6fafa16c258fba3ce8d98485062a108890a),(32790,76521,29,0x4fbf7ef44bcd0b145830e42bd136cd73b0945830e322cc89925428d1b2f0a257afb3c9838656cf100e1106d91a26d4895d5d5d4c2d4a976c59e1c284970c5c28f0e9d3ab5aa7be4b278499a7e6df972c90a22243052f1cfcf1f),(32790,535273,28,0x449f2a8508140e1ad42c80384b3e3c6aa510ac8617c78b312a44856a16c556a510ac56170688116e54bbc3a59e1e308890a5820fac1c328d29d5f5c215f0975e7c7221449a1622d0ab42090614),(32790,4205289,23,0x4f85128d1bed4eb336c8d152745a15644c867842be1664d8102252f546440d2e3cb0e242830944bd49a1038b8f2a34511125c3050e9d3ad5ca1f50d218481cb94297ddd10e12645c1038fce985420d3f3690a22243053f3cbc71f),(32790,33565417,26,0x10a8d49d5f3c215f0975e7c724185191622c89b2204a7cca1dd0803869bf2eec99ba5442b2185f1e2cc4ab12644853a551c1c6254811ee8c44dd1b3090a0c5420fa224a870a),(32790,67119849,28,0x449f2a8508140e1a2140ac244856fa858ac259e1e308890a5820fac1c328d29d5f5c215f0975e7c7221449a1622d0ab42090614),(32790,2147494633,26,0x10a650a103c1c344281f84890ad42d8a858f330fd42c7e138e8d972ce8f18485062a10a870aa352748bea848c2230be13b0ba3c60724185191622c89b22088512),(32790,84713,29,0x4f9912b57b488532344c9342cd0a94395a9ef6ac9e1276910a6469913245921418fcf3f36fcb9f8932e42788c5b54f1184d362c48f42bde6cf1185b163d799167478d12317a952beeb698385e4c8070b93066179d6f0b13244d936c5da152c7951a4448508af45e99d57c57d99b2644bb42cf0f342a70a2f3eb460d),(32790,543465,28,0x1128d291375c212309dc2c848c23444dbebcf8d7875e1e308851268588b42ad08149f0a55464419167c78d12a142050387ea10070be3c6aa510ac8617c78b312a44856fa858ac3f5188d167879e1d308890a5820fa428b068c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(32790,2116329,26,0x42a352461542461117e64c7020e2f1a7dd1e746cc24185191622c89b2204a6449949a166840e141b42840f070d08180e1fa8401c2f8f1c3f7169d58706d2b1a510a184e3132598932242fd6fa858cc3f5188e165e34fba3ce8d98485062a108890a),(32790,4213481,30,0x13e24c84f118b0788070e0f6222c0818254a95da2f2040385c183275a1562449904448542a9e348c362a794230bd2ae8d993ac883a304950a3422fd1d615cdc245a102ed0abc3a70a54bf725427448d50f6274685185820b955a75214587060d9b569ddb2f0c1c62648eeae26244995485063f3afcdbf2ebc69f),(32790,33573609,28,0x449f5a5546440d22144a57d42c561444857cb62a54feee15b09120dc9bf365d912345ac5294885127c59f9720f0c3e34f0e9e5820fac1a329519184289186d3336c8d13117e6af1a7de1e7874c1144289342cd0ab42090614),(32790,67128041,22,0x44a952e5a81e0e1b56401c2fcf1f5a34ec2a10281c2a040a30c4895644884ff96c556a5d62648116e54bd4fb7595c2dcb956440955fad856c245f977a54eac10f8f1f5834e0c99768dfa5ac2f3b8589926d891ea57d99b6c789b6245c89d6855a105e7c6a418d0e14),(32790,268454633,27,0x4fbf7e966f36be1664c952aad8a372acc8936c48b427429d123478bc4a3468d26859d9a644899033ceb0bb85c992345a107a65a912a5168c3a366d5adbaca8384b3f3d4aa6f9c2ae12c498906265893225521418bc6bf3afcb9f),(32790,2147502825,28,0x44852aa322cc881a2542840f070d10a07e12242b7d42c7e12cf0f3c3a6111214b042c1a328d2916b085e2309ec2a848c26842215370be13708d787510a3049a1622d0ab42090614),(32790,2147551977,12,0x152a4fb972550f30561746852c1060f2d3a3614a582191a24b852e3c38b159eb06ac1c71214),(32790,2148010729,28,0x1128d29d375c213b0bc3c7578d1c8851268588b42ad08149eb06ac1c90a0c),(32790,2149583593,12,0x54a90a7dc5a76e5d43c5617468f2d3a616081ab870a6448b109eb06ac1c71214),(32790,2151680745,12,0x13e14aa8c882c38b8f1a24b042e143ae54957287b13a346052c1054f2d3ab0e2c1c35214),(32790,2181040873,28,0x44a34a74dd7085dc27578d1c8851268588b42ad08149eb06ac1c90a0c),(32790,2214595305,28,0x1128d29d330aa1230885e347221449a1622d0ab420527ac1cb068c),(32790,2415921897,26,0x42a35274cc2a848c22178d1c9061464588b226c88129f32855a15401c25569dab442ba184bad3ac4ab12644856a16c5f50b0387ea215b0915a75d1b2e59d1e3090a0c54211121aa870a),(32790,2147566313,11,0x42991264db5f7151184d3c3c766bc3a61a16385044aa952b53b2f0eb13245d1b7460f51fb85c1c2e0c19fb3857c246ceccae5e132f0eba36e8c1e2e5591338c8b1aa952d5ab8eb6c2d85c993a6cc6ef2a0e1de1788c3bc2f3184c313244f5ab546e393a66e353a44d986c78b95644d91a2cb0e084850612996959ba56a8798330bc38789ab366151a444862a102978d),(32790,2148025065,11,0x10a64d99128eb84246122d0ab420f0c14387444aa8c8b32206aa54645882c3821214184a65aa54ad54790301c2c48957870f164850818444951a566c62a102978d),(32790,2151695081,10,0x4f8932951b185109b85e1d30c4c9168549b42072952a29a040386b4080709b7060cb42ac489320a8d082952e2d3b52e50f627468f155a74c105871214582060d994ad2b374ad50f627870f13566cc10546921418bc6aa102d112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(32790,2181055209,10,0x13e24ca4d0b342072952685882a3420a5ca9528550070b122548185a7561c4851608183694cb54bba13070b12240c0c54209ab36a8d2f1a2d112),(32790,2214609641,28,0x1128d291f6109187085e2309e108854dfb084dc235e1d7878c1268588b42ad08149f0aa51a9630a21630986264a91644ea50b0c4c912af0ebc3078b54a2caa80385e9d7060cb122559136458812a14e84d007093b36d10a184eb132c4991208892b3759112fa8c459e1e7874c0a16b042428b068c),(32790,27497,21,0x449f52a2a8180e16448b10a3668aa9a00e1644899821eab88c9ca951540c070b2245883d38768d2b4fcf3234fcda21449b9620dc9973f7efdf54c1c1c2f0e1e36768d2b77b379b0709e36c8d221449b9620dc9975e7c38ca34ac5ec1e601c278c32348851268589b438d08241852944a962de10b6c61366191a2c32bd75e7c3b52ed0b241851899442893126c4811),(32790,2147494761,14,0x10a251a346c60c1c0e1c1e601c278c3438c8d196458a93a2d0ab22642be13c2be12f5da166a5cad7645999762549d7c27857c25ebb42cd4b95aec8b332ec4a9330c08112952a322c4161c4850612894a9342c4151a288892e1829787),(32790,2147502953,12,0x152a54b96a06038568d3b0a9268140e16e5c9fcb200e17478d0a30c89166244a909f56a5d6264811a14775470709324aa0383868faa8e0e132c8b322648851a5459550070b830649372c41b932f4aa6f0aa3e16e5cb12624d8996240895b56910a255aa32204a8716ac86120c891634f0f3c30743ac1a71214),(32790,92777,30,0x4fbf7ebd788b2a38385b547070b6a8e0e16468c9285d6c7c2c4c9178706342858ad1ab5dd4c7070b438ecd322458a194c7081c2da638385d1a14f363838591a6458962f0e0e17a71c987668c95e61747c2c4cb12a4499d374a942a932fbc3a7120c28dcaba30a843a3628d13a95225fdb3541c3b670b785899226de1d1871b932bb3d8a56d63c461107246c46210e8c3a36c899a483110a284a8d2a8f8e1a22dcab628dc9b62458b87a75e9d7b6c8d1624c4c952356cb2aa60e13256ad7bad0e1628c4cb12a449bf3afcdbf2ebc39f),(32790,551529,20,0x13215cb8f118b6a9e2309a7e7db163c74942a3470488070b83465a162b0a891186f5cd70848c274fb62ed8f16c21488c2d0b15c2a848c2688b02048c52a4d0b10546911214228d29185909184422157ebe13c2be12ebc39f7879e1d3049a1622d0ab4207120c),(32790,4221545,26,0x42a352254b16fdc288709f7875d1b30c4cac10706159185509184424197e66154246111f6188e1f747920c746cc1422c89b2204a24ca546c5def0a21c27de1d746cc313245a1526d081c2942840c070fd4200e1bef0eba36f8f9e3944281986cd10ba861a6fcb9f3bf510a185d1e36c4c9c62558932241214bf52e54a10301c2c48953ae0c90fa8c470fba3690a3a3c6062a108890a),(32790,33581673,28,0x44a34a461642461117ebeb84f0e12ebc39f7879e1d308851268588b42ad0814852aa322cc881a2542840a070f14200e135442815878a214309a624c890444afd6fbda16c258fbc3cf0ea2246052c1090a0c),(32790,67136105,20,0x132e42daa788c2d8b123d0b0a88070e154246122c0812314a951b177085d6309d30c4c916854996a5478408070b83065a1562449b42c4111214228d29165509184422157ebeb84f0e12ebc39f7875e1e3049a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(32790,2147510889,26,0x10a8d4918550918444cc2a848c223ec21470b42af0eb832e041c7479d1b309061464588b226c881289329342cd081c2942840c070d081e0e1be8401c21ce510a0661a5442b2185f1e2c71895624c8904852b7d42c661fa8c470b3a3ce8da4286062a108890a),(32790,2147560041,22,0x429f1263438529d2a21587c2a841a23537a161f0ac107375b1152772c38386e8561f091dee587c24cf52a947ea215b0be3c468d10ac8e174788bc3ae8db83260e372aa841a6e4cba428303c498a843438a8d2e3c5170c1c2a54a895da156c5ca2c18bc388644c72214c8d12),(32790,2148018793,28,0x1128d29d5f09e15f0975e1c7221449a1622d0ab420527caa142050386b50b200e12d75080384f1aa9442815872a214309a6264b312a44856a16c551640a070d10ac56122f0eb83441b952e59e1e308890a58203a428b070c),(32790,2151688809,10,0x13e24ca53150834d081c294295ab573c80384f1b2742060387ea10070dd4200e13c715083542050386840c070b838694083042950a94aa312a4dd1e38a0418354aa510a03e1a215d0c25d8995421c1838c4a9a624c8114850607894a62a10d0e105468a2e1839112),(32790,2181048937,20,0x4c9972157b0c8832344d787d88c45db16247a151c18201c2c8d13c21608c385509184d2f0e45810246150a103a8d2913b0b212308e108854ef7084ec2f0ea21439e1e3049a1622d0ab4207120c),(32790,2214603369,28,0x1128d29d5f09e15f0975e1c7221449a1622d0ab420527caa14205038688502b0912088956fa858ac2591127878c0a58203a428b070c),(32790,2147568233,28,0x449b3e642b5f7151184d12a4a8d222429e1810f0f073b5e8eb3c2be1234675cd070bd3a6759e15f091265d7871ad0b342a527c29552b53746ecba36c4c917875d183d478655070bd3ae0c19b3f6744385d1e30c4cfd9c2e617461d1e36d4e912e559136458d12b54ac5aa543250385891266ccbc3a58f56f96c547ea215b0916e55b932e5ab52a8dca932ef8b1e3488956fa858ac3f5188d1678791127874c0a58203a428b068c),(32790,2148026985,28,0x1127c295519166440d12a142050386adb4200e13b42a80386da100709d2a6aa5da21750c2758992cc4a91215bea162b0fd4623459e1e7874c2224296080eb068ca34a4610a4461c2a848c2684221536bcf0ae6e12ebc38d787510a3049a1622d0ab42090614),(32790,2149599849,26,0x42a3524615424611132a8542308899f610a385c191ae041c7479d1b309061464588b226c881299126526859a1038517871b42840f070d08180e1b343280384cdb4200e13a703dc5a7561c1b4ac6944286138c4c96624c890ad52e7d43ab613ae0c90fa8c470b3a3ce8d98485062a108890a),(32790,2151697001,21,0x1127eea8e0e1a3469c2a5f5080385d1e5421c183428dca650201c2da040384db8302191a442891920dc997a94a558fb0a21c261899b0c4cba3078d2214498935820e3120443dcb92a13a246a87b13a3428c2c107961c5a757871a3264ca3459348070dcf5e341c278c3d3a649dca4c49e109a46144289313261a9d22d08085e1c6b43890614),(32790,2181057129,28,0x449f0a5546459910344a8508140e1e28401c26a88502b0f144286134c4991215bea162b0fd4623459e1e7874c2224296080eb068ca34a45ac21788c27b0aa12309a1137dc213708d7874c221449a1622d0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(32790,2214611561,28,0x1128d2918550918444dfb084dc235e1d7878c221449a1622d0ab420527c2a946a6f0ac3e16e5ca91644e854b0c4c956c5d91322f0c1e2d528b2aa00e17a75c1832c4895644d916204a8508140e1a2140ac244822255bea311678791127874c0a58203a428b068c),(32790,2415938153,26,0x42a3524615424611132be13c2be12ebc38dc2a848c221d1b7478c24185191622c89b2204a644a54a8d8c28858c26189922d0a93a14ac31324c8ba3078b52af4675d3070bb3664bb42ac489368588145e1c6d0a10301c3568550070955a757871b4a8856430d10ac861b3442ea184eb1325dd1b3c59895624c8904852b7d4622ce8f24286062a108890a),(32790,141801,27,0x13efdfbd12f342cd0a945830e42bd654b9d8560c38c8b32264950a3474bc2895ec576854e6d83cc617870c32204f6cf133265db1628e8d125c3170a3c3a74ead556571157e75f972c90a22243052f1cfcf1f),(32790,149993,23,0x13efdfa54aa445830e372ad8a132d9bcdaf85b16664c9427429d123478dc4bdabcb8384f5eb97e13a146da103069b126c78b6b62e0e16858e352a5168c5a24e8d9b36e54ad52d2214c8d106e4c915bb6ad22144beee15b0b22468cb72a58e3f3cfcda428304af1afce9f),(32790,2147617257,28,0x44a53a6cdd7084ec2f0f1d12bc68e44289342cd0ab420527ac1cb068c),(32790,2147631593,11,0x4d9336154a8f4e15a951e9c2ac8b322640952a5da680384990546959b444851d3290a0c85126ccd7085dc2d0ab42070e94a952db234c89962b6d91a644c824283159b526492b142578d),(32790,157929,26,0x10aa48c2a201c385509184488bf22fa880708899f617c384e617d50e11024fba3ce8d984830a322cc89b2204a4c49131c1c30528507980e17070c3281e0e1a4b2078385d1e2cec99b7060852eef401c243bbd307093766cfa42830cc49949a166840e14a144281f86fa214309f217eb5f442b612c7dd1e746cc2428304aa108890a),(32790,207081,29,0x4f85126487860e5faf7ebecf3ade1a5e201c2a44b93065a1c646899b2a7b6d573b0edae23cd4a97aec89b62ed0ab43858414bd5191634b8f2428b0e0c254a25e6870a165c79112546970c143a74ead4d64f1137e6cb3f2e90a22243052f1cfcf1f),(32790,665833,10,0x14a95a9f69f9b3eb871e894205038688502b0895c394081861a14205a7ccad52ad0590c441e183a7375b115a953ec96430907e74e372a5cb547c59f1c3c90a0c5420faa1c69112),(32790,4335849,16,0x429f126343852d5a7e6cf5cb8fce9e93f7080384cfd44286112f8f1c5420d49a10281c2e0d19a2140ac344281985c1c34254083090a0c3f12f3438b8f2a34bcf945c3070a952a25ab14bc40384cd8526449e687181828b06085e7c7323488512),(32790,33695977,12,0x152a5c9f71f9d3eb871e8542060386140c270895c394081461912205a7caad6a86162b0d0b20561206282c862214b7a164f0937040c1aa54beed6430907e6cd37265cb527c59f1a3c8890a5820fac1c71214),(32790,67250409,12,0x54a9727dc7e74fae1c7a1508185615c394081461912205a7caad41643110fa858ac262a7cb2056120dcabf3a5cb567e5df163c8890a5820fac1c71214),(32790,2147625193,26,0x10a649a081e60387840f0709c2141e60385c1c30668510a07e1215a88563f0967478c09485062a10a870aa93a4617d446111330bea3b088fb0bcec271d1b644dd1e303920c28c88322c88512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(32790,215273,29,0x4fa76abd698906343850ab22c6910a255ad6f92c9e1345ad2214c8d322c489bf3cfcdbf2e7e24cb90b6788070b62c48f42b6db040384ddb644dd1b356a97880709e726dc1a3248c5ea54b5793070936c5da152c7951a4448508aed0b49d6c5c1c221e997879a162ed0a9c28bcfad18b448d),(32790,674025,28,0x1129489b858403846cdd70848c27548d12226df5e7c6bc3af0f1844289342cd0ab420524cf852aa322cc881a2542b567e5cf510ac8617c78b10adf510ad84b3c3cf0e98444851f12b042428b068c),(32790,2246889,28,0x1129489b858403846cf9b630aa12309a5264e9f5234488442afcd5e34fbc3af0f22146093420d0b149f2614aa8c88322cf8f1a254288502b0fd4428617c78d10adf510ad84b3c3cf0e9844485095820fa428b068c),(32790,4344041,12,0x4f9b264d47a54cac3820ec2a1442815868850330fc8627c78e1a214a88502b090fa884cc3f5188e3a3ce8d9a30a040a9552a7cae2fb3855c25de9d2ac89be3c719103572e3f3c754185870422144849fb926fd4b92a878a0708a3ce0d103664c2c10b4eac38bcfad1235214),(32790,33704169,28,0x44a5226d94900e11b375c212309d52344889b7de1e5e7c6bc3a6110a24d0b342ad0814933e14aa8c8b322068950a21409c241112ad442b1384b2224f0f3c3a6051f12b042428b068c),(32790,67258601,21,0x44a952e4fb8fcf1f5a34ec2a10281c3442815844a81028c322440b4f9b5ab54855409c30b2aa184cbf36c8990786091ede1595c2f8f16ad53ece1570b2264093f3cdcb1758204bd3a7d60d383264cbd4b6c1e070926840f342ca44885e7c6a418d0e14),(32790,268585193,26,0x10aa48c2a201c385509184488bf326fd8550e1122178d3ee8dba3c6120c28c8b3226c8812991245f746dd1e317efba367969d12bcf941b26fdf746cf2d3abcf8da14428198485109e661fa884cc2e8f1f30b4689485062a108890a),(32790,2147633385,28,0x44930a5546441916344a8510a07e1215a88563f0967879e1d308890a12b042c1a329489b7d8403846e109e4615234488442a6cab0d201c2a448891f617c3844b81069a151af0ebc3c8851824d08342c90614),(32790,2147682537,20,0x4d993264dd61748c2a4cbc30d0a9d38a850e102674c993a92a34889342c78e29122052f1c3520c),(32790,2148141289,28,0x11294e9b375c213b0897878eaf1a3910adb5c17c25c9342cd0ab420527ac1cb068c),(32790,2149714153,28,0x44a53a6ccb185509184d293335e1d30204af1a3910a24d08342c527ac1cb068c),(32790,2151811305,12,0x4f852aa322069608587092e143a4dca973d7950709e2a6169d32b042c38b072d1235214),(32790,2181171433,28,0x11294e9b326e109c4617878ecd7874c0812bc68e442893420d0b149eb072c1a90a0c),(32790,2214725865,28,0x11294e9bf6b81d85e1e3abc68e44289342cd0ab420527ac1cb068c),(32790,2416052457,12,0x13e14995519166440d2e3c2560824b850e9526a7aca00e1f68401c26087aae2a549b9627eaa803848172a6569d444852c10b072d1235214),(32790,2147696873,9,0x13e24a994a959fab85cc2e8f1bace8f510ae9e12ee8d9826d0aa932b4e9a6858e22242948828b460d8532554a967eb616b0bc3c76b3a3d442bab84bbc3a60ab226a4cab36719163490a0c52209291aac50b),(32790,2148155625,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,2151825641,11,0x4d93266d48569e4080709e706191a24a85103ab0e083290a0c852a654b1f6144385d1e307121418c882b3669488526492b142578d),(32790,2181185769,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(32790,2214740201,11,0x1364c2a95191620b0e24284950a1032642b18510b184c54a967eb61430bc3c76b3c3d442bab84bbc3a60a9c645991320a4cab3690a1218a442b142578d),(32790,158057,19,0x10a7d2ad5a957685482418f8e143c6ad5259340ac2d0a103df76b2785f1e345a95259340ac2429342051f9e2cecd1ba54aa77ace9e12841f9e34dcb372afcd973f7efdf793287c349340a1f0b42840b3a3478e9ba552eb4397b6d5e7709e4831a1c3a508372cdca975e7c38aa962d57db0b07c21f6d70b30976854f1c646af6d83cc613d7ad576855787665cd9f7878e32346120c28c8b322088512),(32790,2147625321,19,0x429f126526841a16385292c9943e16e5cb54593307c2dcb96adbac98f85b972d5aa372a5df163c70d2428303c4a549a102ca8d145c3070a9552c5aaed0aed8593e12e78e5edb0798c27ad57685599736f0f1c309061464419165e1c7323488512),(32790,2147633513,21,0x1127cd9352a2a60e0e16e5cb107a70c9d855307c35ab54855407c2f0c32264091ede1547c258e5b0aa3e13b52a52b5b670bd84f66de2ce16d0c2e0c1936c8d221449b932071b962e243d4b9516550070b22440f16a972a4eaa00e120d891e2c5d787587169d5a2468c994ae587a64ed7bd83d88f32344ee6d8623cd4e974428c126859a105e1c6b43890614),(32790,223337,29,0x13efdfa551e6d21f0bcea83e195b3c40f87ad9e1f098109062214549942549e4c70b0bcb263e179d4c7c2d0a94144f379b1f0b226d8a122d11e0c7850e427429d123478dd4a912fd2fb5cd6c26a52214c8d126e4cdbc30b043c3c30b1c99abb8b5a5d070a9126445ebf4a148d61749c22550814ecc93d73c4c899236f0c1a7879a163890614a912b5ebf23385b27089644cdbd328852c10f0c1a24f0f0c38dcb352854b87b56910a254eb7792c9e12c4ebb226c8b12aef4ad3ef2593c24d9122c70d3f3cfcdaf0efcb9f),(32790,682089,20,0x4c8572e6cf100e17e7db163c74942c12201c37ad5c7e74d9f6c78b615100e134c0812314a9342c4151a4448558b95da16d5dc45ee3f3c7da153a4215a85e612c2d8b1ec216d8c26ef778550e13ee8f322ce8d9a604092814614991222948c2c201c385909184488442afd7d709d7c25d7873ef0f3c3a609342cd0ab4207120c),(32790,4352105,18,0x4ab512d3c462b1e201c271f9f3650f44bd6ae3f3a6cfe0f100e13d85840384e302050c54a969e4080709eb79b6a838736f13f3e5cdb83260ab2264161c4850658b56b385e6f09eb4fcf1f644cd90896b9c216309bc21798c27ad738590e136f0f1c6040a2818614991222254a922c5ff55c47fdce1570977a74c89bff7b82b85e1d3ee8dba3c60aac1070648c2a201c3855091844884832fccb9854ea9870a88070f38550e112557877e5ceb83223ec311c3ee8f2418e8d9828c89b2206910a),(32790,33712233,18,0x12ad5aaf5222c18719106c50b66de22f61910b1e6c8c2b061c645999726fcf9b3d12f6d83cc613d7ad67836c6136c89b62e7db1e2d7ad575e1da157e5cd9f7879a1638c0814a9519162090a2c3830c08a922aa48070e1542461122120cbf5f6cf09f0975e1cfba36c89a418e8f1828c88322c6910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(32790,67266665,16,0x112154b9727d4595407c2dcb950efcf9d3c5a4f08140e133442815844ac1072840a070d10a056112a04181552a57aebc39fbf6de993bee73ab857877a74fcedae7e1cdbc5c66da185c18321df9f365cab226b042214719162432642a55ebaf0e7eedc7e78fded5ec479f9f3a5c98ab9ad440384edcaa1748c27549912885303049a1568584343890614),(32790,2147641449,16,0x428959640f070969d03c1c25ef407070d9bd9401c266e49bd9401c265608395af59007096bdb401c37bc80385b9626e8d1e3a6cb87a2140fc37d10a1843a810264d08140e17068cd10a07e1be8850c21c4a8106064ca4d0b2a3421a1c4830a0a9512a2c3832f57d73797c25da153cd0e24185191310c8d322c88512),(32790,2147690601,22,0x10a7c498d0e14a5bac98f85b972726e5cc980e1746cf7dc2c0e17c78e50b180e17479c1c30668856330dd4426613df510ad85f1e3942d8a8856330fd442b6138dcab7265dd1e30255083490a0c0f1262a10d0e2e3ca8d145c3070a952a25aaed0ab226d8b986871b1e28b06085e1c7323488512),(32790,2148149353,28,0x11294eafae13af84baf0e3910a24d0b342ad08149f2a4d0b572050384f70ca00e1ad92c80384b3a3c6cd10a4e0d382060cd0a2140ac35a885643096ba8850c278d10ad42d8aa510ac86120dca972cf0f18128890a58203a428b070c),(32790,2151819369,16,0x429f126343852d3c862b9e40ac2b041c3d72e7903309e93f70803878b900709e33f510a186ea214309e12715083526840a070b8346688502b0d10a06617070d095020c2428303c498a843438a8d145c3070a952a25ab14bc40384c9eb0a4c89687181828b06085e1c7323488512),(32790,2181179497,26,0x429f32a54590301c372060384f508180e13040b50adc2c80384b717200e13c42b7d42c0e12ce8f183942885027090ad442b1384b3a3c604a428315080ea870aa93a4554900e1c2a848c224457c275cec25d9135e1dd1e303920c28c88322c88512),(32790,2214733929,28,0x44a53abeb84ebe12ebc38e44289342cd0ab420527ca9343840a07090f68281c2f0eb82060cd0a2140ac242b510ac5612cf0f18128890a58203a428b070c),(32790,2147698793,13,0x11265c85736788070b62c78958a56a97880709e2c88919546851dbb71e60d070d9746cd1e6858ac2bcf3040384f3ac100e16855b176c78b579d7201c25d913746dd1e6458d12a5abac0385a152c8892a3428edca5e341c27b5a54070d7d694c1c24dc9b2dad338384bbd2a75c1a3260457d675c1c25da156858e14b926a54b8f30a8387d595070b22468f16f67541c25ca9930b4ea428b0e2c1032644afacf0af84bb42cd0aa932b4e9438a442d1825787),(32790,2148157545,28,0x449f26542a8c88322c48d50a2140ac35aa510aa8617874a9e35442815872a214309a2c42b7d442b612cf0f3c3a6111214243ac10b068ca5226e16100e11b375c212309d5234488442a6d7c17c45d7871af0ea214609342ad08342c90614),(32790,2149730409,28,0x44a5226e16100e11b3e6e10ba4615264e8752344889bee06838657dee10e134a4409f70c4657871af0ebc3c6110a24d0b3420527c9852aa322cc881a254288502b0d10a04e1e28850c266da214309d3441112adf510ad84b3c3c8893c3a6050958203a428b068c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(32790,2151827561,26,0x10a4c99131c1c3172a38206169d587121418657871b3224cb1f6144385d1e30d082f0ea4cad3a70a0da144281f868850330fc862a21409c3442ca184cba36f0e9e381c84ffa884cc3f5188e3a3ce8d873090a2d1a304aa102a254933ea58f61715c2f4e99fb0a21c260ad8a9dc2cab84aba36f0e997460f0712b042c1a70648c2a201c38550918448899330a88070a912206fd86238e8f3a366120c28c89b22088512),(32790,2181187689,28,0x1127c9852aa3220c8b322668950a21409c242b510ac4e12cf0f1844485090eb042c1a329489b652403846cdc21748c27548d12226d7d709d7c25d7871af0e98685510a24d08342c90614),(32790,2214742121,16,0x112a5cb9527acaa03e16e5c3955a34e9ea90a840a070d10a056112a040a2a619122d267c2a2140ac22aa42aa03e1ce1409c3c670a184ce70b6861365cab226885322c4aed10aa4e12af0eb83260389582160d383264cb972b529dd5c1c2bc3932ed0a9d7065812315e7797070975e1da153cd0b2912206a418d0e14),(32790,2416068713,8,0x10a24dc2c201c369e2311e645991a218584038581030bc38d9f37585d1f0eaee22f842e91879c21770986840aa932743a91a24a4f9b26a54dd51c1c2dcb962bc2040385c182064ed8a8c8b1ab59c2da18591336c8d1052654181290a075834612a54a944b4f20783853407070b72e1cf2c1aa04a83031a142c4c82a348890a),(32790,8399337,28,0x44a34a76dae16611c8852112488b420d0b342a527ce94f8d1ead4ad5aa4b2681585891266cc108342cbc3ae8db83263ee16430b830408d0590c4e0c10424449a2d49f1a7c58f222428fa428b070c),(32790,2155874793,12,0x4f8552a322c4161c24b850e8352a312a4161c22b44ac1c35214),(32790,8415465,25,0x106954919e149184424185110a24c48312ac4991852a8b220c899a25126516855a103852851a542caa184b154d0c542681585d9a364d214214e84f113726cc0c44485291084889),(32790,8464617,10,0x4f991275298d0e163ca8d14115a9547c70d1e8326954ef8696c2e0c1c6255d9b34c4999236ae51d28595c2572a164f093386a85b11842444da506151a5024452a972caa784ad462548bf364df1c7c68f16485061f894a634385951a28a842e1839112),(32790,8923369,28,0x1128d291b6b8118442215236d70230884428ea112488b420d0b342a5254f8326a312ac48192342a2c8627c78b2a8627a74ad1a15409c255c193041091127d11214b042428b070c),(32790,12593385,16,0x10a54a89068b226a4c896044a2c182179f1cc8d12893262a1039a1c293e0d34d0c44eaaa8622afce9b50229d09e227568571157e74da810604c9a4c49aa3421899422489f5c39214188890a),(32790,41953513,19,0x10a7c4993a93420f8d1e3852841a13409c2a0409215189562408a42830fc4bd49a1038bcfae3ca8d145c3070a952a25e8346c6d83cc6130d0e1513b1189089db0c46089e645991028b06085e7c7323488512),(32790,75507945,28,0x1129519d230b2a230881c88521124493420d0b342a527ca832693126c48192342b2c8622d75081584f212242b50b622cf0f18128890a5820fa428b070c),(32790,2155882729,25,0x41a55276b9e17e11c90622145093120c4ab126465429545910644cd121d32252a4d0b105468a0ea14685503f095a1340fc24e840f2b0b8346082428b870c44485291084889),(32790,2155940073,12,0x4f852aa322c69608587092e143a0c9a8c4a99582161c22b072d1235214),(32790,2156398825,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(32790,2157971689,28,0x44a53a6cca2a4c8842444af1a3910a24d0b3420527ac1cb068c),(32790,2189428969,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2424309993,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,8415593,16,0x4185469d2bee8f393aecfb83068d99b34554d0270b42854c5aa4b2681585a142c63be13430b83068cd1553409c2d0a15b4f268158564d02b0b42858f393aecfb930ecd19364c551a353de15430b83072a3d38759166850ab23488519644c909854a954fb8590c2e0c1ca8f8e1e6850b1a155191660509312ac49b13284491),(32790,2155882857,18,0x4e953aa322090a322c78d0c897b6b273b09cdaa9cec26ac613bcc613145a15644d8116060851d70b27c245a157861a1039473c2a9f091644dd186441f1c347ac613b076130d0e3234d8f322058a54a8c8816485161c5c7862f0e3910a),(32790,8480873,26,0x4283468c498d0e14a97efba3c6fd5711f3951e9c3a90a0c5220c9513224d46254ca4283226d9d4461295161c4850608919918aa2c3890a0c10e8c3a3c6d08922c8b32264a0c9a5126343852a5fbee4e9bf96c47ce547c70f242830b312ac49992312651a37efbc3c77b4f11f3345d99364da1538528d2a16549c34d65713a3ce4e9b3258ad9a274cfc3dd098f843f69e23e668d0aa64e12aecc9b2690a53a13c44dd1b4850c0c42444aa108890a),(32790,8939625,28,0x1128d291ae161184422148449222d08342cd0a948326a3120c4a99230a5546459910344a854a16409c35564313c3c74c96550c542a81385e993a568d0aa04e12ae0c98208890a42444ac1090a0c),(32790,41969769,16,0x428906840a270d08184e1e28409c270d508144e1a10309c2e0e1a30a0409a55297dc2c8617c78b3830718955420d31268449119329342ca8d08687120c282a544a8b0e0ca2d0ab02251916644c4323488512),(32790,2155898985,8,0x41a346144a2d0a945030532244c8293226152a4c49905468544a95189520b0e0cc273c8c385e40f843b02184e791870bc81f0876040c24185110a2484491),(32790,2155948137,10,0x52a53e75eb542c50f84c2c107121419322342872e7961f0dcb143e15820e242830f079911a1438a842e18b8f0e2c4e64fa972858c1f098b96307c278b5693f70b0f84cfd42c3e1125a9777263e1746c9be2c7ab7d42c3e12ce8f18381d21418a842a1c69112),(32790,2156406889,28,0x13e251a5b6b84f849116841a166854a2c183a744a4d08342c51112152a0c9a8c4ab120648d0a942c80f84b50aa03e12b42048f85c193041091128890a582121418bc707),(32790,2160076905,10,0x4f8932652684151a1070a508342048f86840a1f0d08183e1e28407c270d19a10247c342050f85c1a326140812424d2624d890334a931264151a10844914850607893293420715085468a2e1839112),(32790,2189437033,16,0x10a24f8342048f85408134aa52e16407c259c1838c4aaa106989342248875c3864c98a840e687120c282a54a896b69de230b22c79a1c606181128b06085e1c7323488512),(32790,2222991465,10,0x4f89326526859a101070a508342050f8540812424d2624d8903352a312a4161c1084491485060789329342cd081c5420a2e1839112),(32790,16787945,10,0x4f9d3293e2cf8d1c3d0695462549d2a54eabf3a6ecbf3afcd977c78d313259895624c811a1469d26e58b95ab51b962fbaa9a185b972a4c8212225214187e944a4d08142cbcfae3ca8d2e1839112),(32790,2164263401,28,0x1128d2685a6ce442978e1a8449222d0ab420527ac1cb068c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(32790,16804073,9,0x12a151644d910246a644a2d0ab42050e50a10c441214444860aa346144a2d0a945030532244c8293221091),(32790,16853225,10,0x13e24e9949f1a6858e1e2906b50b62a2dcab7265cb56a7750b27849967e5cf2810264d2a54dd9bee8696c2ecd977c78d166255893334aa2c38c4a9354684211245214187e252bcd0e16546971e28bcfae1839112),(32790,17311977,28,0x1128d2685a460462108852112d0b1222d0ab4205254193518956240c91a142188822248488914b042428b070c),(32790,20981993,8,0x10674289811898102848742955161c4851910344960e194a931264151a444950e14468d185128b42a5150e5030532244c8293284889),(32790,50342121,26,0x10a8d4645a46046210906322c8449422c89b2204a7cc834aa312a4e950d2c861aafce9ba1a590c2fcd977c78b312ac499048508d0a10c441214424448c5420fa224a870a),(32790,83896553,28,0x449f2a0c9a4c49b120651122342843110444909112296083eb070ca34a460462108852112488b420d0b342a90614),(32790,2164271337,26,0x10a64193498936240ca428468508622090a21222462a10a870aa35246046210844a418508b220c8b322688512),(32790,2164328681,12,0x4f855252c10c8d2e3c5961c24b850e83524ac10c4cad3a5561c22b072d1235214),(32790,2164787433,12,0x4f8552a32205961c24b850e8352a31205561c22b072d1235214),(32790,2166360297,12,0x13e154a8c8816587092e143a0caa925899208890a582161c22b072d1235214),(32790,2197817577,28,0x1128d2685a6ce442978e1a8449222d0ab420527ac1cb068c),(32790,2432698601,12,0x4f852aa3220c8b1a582171e24b850e8326a3120c4a99582169d22b072d1235214),(32790,16804201,16,0x106144a34e94f6e1db9f2c5cad5a93db876e7cb17acb2a9a184b4f6e1db9f6e58b952630551a34abf69e23fdb29a187bd534309ded94d0c2fce9f2eecd9a32d0b136854a51a352bfaae23f6f36d54309bf59550c2fcd9f2ef4e9c442991a6459a142a6591324269528552bfcb623f6f36d64309bf9a590c2fcd9f2ef8f1c1469a142d51916605092112c4cb12ac4991),(32790,2164271465,10,0x4f893293420d0b1c29420d1a749b962e56ad46e58baa9a03e16e5ca93124295462549d2a553e5901f0fcd2c861cdb590c26cbbe3c70d313259895624c8211245214181e252a4d08165468a2e1839112),(32790,16869481,8,0x418512bedae64612f5ebaf3e1db172d5ebaf3e1da976858ad7aebcf87665d9166254994250aa54b73f36c81f087cdb548c2fceaf0e7f36f1373e5cdb234c4c96624caac3890a12194a944bb3f57481f087d5d4c8c2fcdaf0e7f5771373e5ceb43852a2c3890a0c2cc4ab1324d51a4448511a346144bd3f67881f087d9e4c8c2fcdaf0e7f67b1373e5cf343852a2c3890a0c645991a251292a34d0b14444940c14549a93284889),(32790,17328233,12,0x152a54830a84312810284b224c48902c560c9a8c48312a648c295519166440d124246850862208892122284ac1071214),(32790,50358377,8,0x10a241c08c4c081129128d1bdb60f1184f3438c8d322c549d1685591320848941352a32205961c4850612a54a94482a048c6245a1420589aa348890a),(32790,2164287593,8,0x4185130231302050954a8c4a90485161c194a93126411125468511a346144a2d0a945030532244c82122a4c89),(32790,2164336745,10,0x4f893275298a841a3cd0b1c29068d3a4dcb172b56a372c5e85531f0b72e549a810264d2a553ea161f0f7434b61fb3a16c26cbbe3c70d166255893334aa2c38c4a9354684211245214181e25298a843438b8f165468a2e1839112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(32790,2164795497,28,0x11254193518906254c91a142188822248488914b042c1c328d29d23023108422472214488b420d0b342a90614),(32790,2168465513,26,0x10a8d4895252c10b071c1856748c08c4210891c9061422c8832264a6419349890624cc91a142188824288488918a842224a870a),(32790,2197825641,26,0x42a351916918118842418c8b2112508b226c88129f320d2a8c4a93a553ea16430be3c70b312ac499048508d0a10c441214424448c54203a224a870a),(32790,2231380073,28,0x4495064d4624189532468508622088921222452c10b070ca34a460462108852112488b420d0b342a90614),(32790,134228457,26,0x10a7cead51a590330d459540cc2c48953042850a9498932a44c70d2c861706081ca956a38d2c86170608117e74e372a5cb242832b4c4831f1c28fcbbe2c78faa1c2aa4ea35f3c2a5f09722c89af3e3920c28c8b322088512),(32790,2281703913,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,134242793,9,0x4f950a8b220c899235469d1a4dcb152e428d2dd3c458ad5a356b3f3c74cb42c52b553430b42854851a946956ca68617060d3f3a64a372c41b952e4d112147e8c2a2c881226a4cab142d091),(32790,2281710057,26,0x10a8cb9d51916485062f1c2d08922c8832264a7aa1ca858a),(32790,134244585,25,0x41a5524678524611090614625510a24c4831264614aa2c883226689449945a156840e14a1420615869509a05612672a32aa0661a103ccc2f4f9d2b468655430bd3a578a134309338692142142840c2b0b838e0d104850c0c44485291084889),(32790,134293737,28,0x449d3a7d27c68f9e4448557a34b35f11223068c294c8d12a4a8d2224294883226152546853324449975e7c7342cd0a949f2ab419355e9d6254c91a6b27889a12226ac9a5f7b9ad84d31266508922fceb72a5cb567e5df163c8890a5820fa428b070c),(32790,134752489,14,0x17efdebd099125428d168945a10d57c445a166854a2c1870b9d890abdf99460a91265a91684041d6870aecbe29973ad9e5f0ba34604353ad0e152ed8b1228b862e147979f),(32790,136325353,26,0x10a7ccad4e9496264821124775b113a573ef745b09c7e74837265cb547c59f1c3c90a0c5420faa1c2aa4eaf4735f1112ec89af3e3920c28c8b322088512),(32790,138422505,23,0x13e14483328b42ad081ca34591320a4c88139af89a95664c894bd5191034b8f2c3890a0c2512652684151a5c78e2a10511125c3050e9d3ae4193518906254c91ab434a15430902a848895820e3f3a90a22243053f3cbc71f),(32790,167782633,26,0x42993eb5ca1858cc3537a16330952062870d2c8612142a7dbd0b612a45c103072a5471a590c2e0c107e74e372a5cb547c59f1c3c7d21418a842a1c2aa4ea35f6cf05f09722c89af3e3920c28c8b322088512),(32790,201337065,28,0x1127ca832693126c48192342840a270f14205613342051385c193041091128890a5820fac1c328d29d230b2a230881c88512685908922d0ab42090614),(32790,402663657,26,0x10a7cc832693126c48192342840c270f14206613342061385c1930410911290a0c5420faa1c2aa4ea35f6cf05f09722c89af3e3920c28c8b322088512),(32790,2281711849,28,0x11254193498936240c91a142079386840f2b0f14207e13466840f270b83260821222511214b042c1c328d29d230bec230881c88512685908922d0ab42090614),(32790,2281769193,12,0x4f8552a4a6468b2c105561c24b850e8352a496264aac105961c22b072d1235214),(32790,2282227945,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,2283800809,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(32790,2315258089,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2550139113,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,134308073,19,0x41853eaef5aa9e12b32ad17a64eb42cd0a9ca34951a6858aa9322120c29528cca5f7b5a784d3f3c71f9d5220ca41851b966e54b9f562c54a94a440b646910a24264c9855d916625599724a85085e7c5b13284491),(32790,134766825,25,0x41a90a94ca4a8d086870b0a97230a4b2308816885124830a312ac48119f2a24ca2d0ab42070a50ae840cc35d0ca185e9d395d081985c1c3041214188890a5220fa91684889),(32790,136339689,26,0x429f2624ca4d0b342070a50ae840cc35d0d2185f1e395d081985c1c304121418848895420faa162aa5197230a8b230881684491644d20c28c8b322088512),(32790,167796969,26,0x429f2624ca2d0ab42070a50ae8409c24121418848895420faa162aa519722aa4b230881684491644d20c28c8b322088512),(32790,402677993,16,0x41853e2574206615020651a5478ad3430937060d2418a44196859a15287d58b152a529102d91a44289099326144a8c8b312a3191a606181424a85085e7c5b13284491),(32790,2281726185,25,0x4195126516855a1038528574207e12090a0c444852910a4589a94a5e785e5e11688512624d20c28c4ab12084491),(32790,2281775337,10,0x4f832693126a8d312a6550822ac48b894a62a10d0e16546971e28a85ae1839112),(32790,2282234089,26,0x42a93a5caa2a4c8842444af163920c28c8b32204a7aa16a870a),(32790,2283806953,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,2285904105,26,0x42a32e74aa8b0e08485062f1c2d08922c89b2204a7aa16a870a),(32790,2315264233,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,2348818665,10,0x4f832693126c48312a6550822ac48b893293420d0b2e3c7150828a85ae1839112),(32790,2550145257,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,134244713,19,0x41853efdfab5e8b42058a565954c7c25a93420d0b142a78e87a156b2caa68612c54851a4d0b15aed0b342a4120c28bc39f9f46a51a5c329a18757534309d6871c183464a372c41b950f46a51b89063f3cd0e3f3a64a372c41b955e1cf9715468d4b1736c1e6309e7274c3438906146458ab234885196440909a94ac5dd70758c274c34385abd75e1cfb22cccb924830a312ac48313284491),(32790,2281711977,10,0x4f894a9342c4151a28b860e83126526859a10385295462549d2a552cbad2c8617878eb83070d313259895624c82428308c49945a156840e14a146951a749b962e54d194d0c551b966e54b93a349c1a335554d01f095a8dcb372a5c9982090a0c42444af1c1d112),(32790,2281726313,21,0x419f2a1516441913246a9d26e58bef5a63e16e5c9a224283d18545910244d787526558a16264d2af633c182f0986469a142c88554b39e139784c353a885166a50b9262418935e1c5b13284491),(32790,134309993,8,0x106144af5da162b5ebb42c5579f0f99188bd7aebcf87665d916625591a62649d7aed0b15af5da162abcf87db5cc8c2d8b352a5ebd75e7c3b32ec8b312ac8d31324cc14a952c4f7d8595c3d66c2b84f739b0b617e78e9fcd8547c39bac0f84eaf3e1cc3234c4ccf6e7db872e598932ab0e242830952a512c5de75758c274c343852a2c3890a0c2cc4ab1324d51a4448511a346144b17bad9e6309e30d0e14a8b0e2428319166468944a4a8d342d3db9f6e1cb94444940c14549a93284889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(32790,134768745,20,0x4c830ac58c2aa48c268cb0204a160c22461c18488c2d0b353a56e738544613ae8f322c6ae758524613ce4eb12ae0d1924c0818a549a1620a8d2224288d1a2d0a90526509112228d291858891870b2923099442845fafae13af84baf0e7de1e7874c12685908922d0ab4207120c),(32790,136341609,18,0x4a8312c58c2ca48c270cb02052260c22461c18508c2c8b13bdee161184fbc3cd0b3c3a733c29230b126e0e1928c0818a95191620b0e2428308d1a2c8813526509112228d4af5d79f0fb67835873c3118db3c478b94645908922c8832266910a),(32790,167798889,28,0x44852aa322cc881a2506852a9498932a68c54a5c34b2185f1e7060d31265989520468508144e1e28409c26a840a270b83460821222511214b040ca34a4616524611088512685908922d0ab42090614),(32790,402679913,8,0x418512c616544613585949184ce1630461c2ca88c26b0b292309930c0814a952c4fcf0607c21f3c18570f39e0c613abc39f9edc3b73e5d89330c8d313258ad464598952090a0c254a931264151a4448511a346242a2c8992502863428548293284889),(32790,2281728105,8,0x106144cf03c8c385e40f843e64622f6191a62649e781e461c2f207c21f3c3117af85e40f843b32ec8b312ac8d31324cc302052a54625482c3890a0c254a931204d1125468511a346144a2d0a945469418503053224409a122a4c89),(32790,2281777257,22,0x10a7c498d0e148326954fb8696c2f8f383070d312ac4999234e8b72a5e85931f0b72e4e9d16e54bd09e26e5c99842444d283bac98f85b97224d51a502442428303c498a843438a8d2e3c5170c1c2a54a895da156c5ca2c18217871cc8d2214c8992),(32790,2282236009,28,0x1127ca8326a312ac48192342840a270d1a15409c343481385e1e3a54d5aba840ac27b8a1a430f17508613c68cd08144e17069c193041091128890a58203ac1c328d29d22bae4622ebc3e16224617064c081c88512685908922d0ab42090614),(32790,2283808873,26,0x10a7cc832693126c48192342840c270d0d20661ba840cc278cd1a13409c24f8a19430f14348617878e993942061385c197070c1042444a428315080ea870aa93abed9cebe12ec89af0e3920c28c8b322088512),(32790,2285906025,25,0x10654295459136440d121d3224ca2d0ab42070a0ea13e840c2b0d0d20661a1e40cc278d5aa1e40ac27b8a1a430f17508613c68e07a1030ac2e0d38386082428b870c44485291026a529d233c29230881c88512624d20c28c4ab12084491),(32790,2315266153,19,0x429f1264ca4d0b342020e14a15554d01f095a8dcb372a5c85462558902290a0c0f126526859a1038a84145c3070a952a241a362f6d83cc613c61a1c2a26bb12accb91645991028b06085e1c7323488512),(32790,2348820585,28,0x1127ca832693126c48192342840a270f14205613342051385c193041091128890a58203ac1c328d29d230b2a230881c88512685908922d0ab42090614),(32790,2550147177,26,0x10a7cc832693126c48192342840c270f14206613342061385c1930410911290a0c54203aa1c2aa4ea35f3c275f09722c89af0e3920c28c8b322088512),(32790,2281791593,7,0x12e4c1934951a624d112324440a950a8ca64689925264453a349b962a5e24cab59e1e3ad0b342a70a574263e119477ad31f095526540c11528d299c56ca7878d6b4f09d7060e1a5220ca41851b966e54b934448521222578b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(32790,2282250345,25,0x41a90a94ca4a8d086870b0a97230a4b2308816885124830a312ac48119f2a24ca2d0ab42070a50ae840cc35d0815878ae84309a395d081985c1c3041214188890a52203a91684889),(32790,2283823209,26,0x10a8cbaec8b673ae5e12ebc38b42248b220c89929f2624ca4d0b342070a50ae8409c35d0819878ae84309c335d081385c193041214188488954203a224a858a),(32790,2315280489,26,0x429f2624ca2d0ab42070a50ae8409c241214188488954203aa162aa519722aa4b230881684491644d20c28c8b322088512),(32790,2550161513,9,0x4f852a8d1644c8293220950895d08198540818428d26858ad1a5478ad3430937060d196859a1521468b42a414991090614444850785468b22641499522092b142d091),(32790,15785,6,0x13eb567e5cf1f4c59214444930e),(32790,23977,18,0x112351b18318aecd5e34fb93a64c3020d0e32348449168559132c51106),(32790,2147491241,14,0x10a246b1459139335c9d328449130d0e3234d8f3220bc6962849306),(32790,2147505577,18,0x448d46c60c629735c9d5e345b93664c3020d0e32348449168559132c51106),(32790,31913,6,0x14a941a95ab52a8d2681f86840f270bb326f840f230887060e1a3cdcf972a2589126413164851112),(32790,81065,6,0x13eb567e5cf262c90a22247d30e),(32790,539817,6,0x13eb567e5cf262c8891f485130e),(32790,4209833,23,0x4685128eb9e0be16a548d1bed4eb3365599127458116855913205092f3e3a7dab8e358a97ddb8d6126e081838fce9a7e6d2144449f9e3e98706),(32790,33569961,6,0x13eb567e5cf1f4c59214444930e),(32790,67124393,6,0x13eb567e5cf262c8891f485130e),(32790,2147499177,14,0x10a246a362fa183b0e179c4611061a1c6469b1e685508922c89b62ec88162849306),(32790,89257,6,0x52ad520cfb34ab597460f1a36a4cad3a344b73ec48952e4d3164851112),(32790,548009,18,0x448d46c5e9335c9d32bc69f6c79b174224c116441a1c6469a152c51106),(32790,2120873,6,0x52a552941ad5a7d95a754991af8f9e2e25c18624481c344d3164851112),(32790,4218025,29,0x13e0c4a95e95492b9189c181070d17624d8992088906855efb3364c9240daaf8a1240ccc93132c48132e52252624d890444833132d4a1522b448d93069c989ae0a1184a3d3821c98441989562409312644cd3a3561240c5086e9e22b45910a2c883d325491342444bf3cfcbbf36bc69f),(32790,33578153,18,0x112351af375c1d470b4387578d3ed8bb42a84491644d9102c51106),(32790,67132585,6,0x52a506a569f66cd0daa8615220c1b526569d1adcf972a2589126413164449214),(32790,268459177,18,0x112351af36d497264c3f36750895e34fb62ed0a91644d91a6c799102c51106),(32790,2147507369,18,0x112358a36f06f11b9b7d0c1b86fa4d230881ae4db93a650892261b1e687191a6c5da15644d9102c51106),(32790,2147556521,6,0x13eb52a95a9548366cba306d49912f4eb122549973868f262c90a22243530e),(32790,2148015273,6,0x4fa94aa52836569d52644b830c48903868aa62c3530e4449214),(32790,2149588137,6,0x4fa54aa52836569d52644b830c489038689a62c3530e4851112),(32790,2151685289,6,0x4f83429546254998a5569d493c3681185c181070d9da9257231383020e176254d3126c4c9023468eeae2b366850daa861ca8550c26881b5220c175a74a9352650911235214444930e),(32790,2181045417,6,0x14ab52a94aa718dc8612a4e9312645c183868f104851316444930e),(32790,2214599849,6,0x4fad4ab5283750f218548812c48932e40f262c90a22243530e),(32790,2415926441,6,0x4fad4ab5283750f218548812c48932e40f262c88924283530e),(32790,2147570857,6,0x52ad520d2ad527d9b2e8c1b526569d1b66cbc3075499566d48d1670f1a12c48952e4d3164851112),(32790,2148029609,18,0x112351b1264cb726cc8d9335c9d32bc68b6c79b174224c116441a1c6469a152c51106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(32790,2151699625,11,0x499b260d485ae059185c9b624c9240c518956241c982264e88b3468c2a342a9a186da134309d2a90a06644899030848a932acda9102578d),(32790,2181059753,6,0x52a906954a1c6342187843108706081c34258912a4d3164851112),(32790,2214614185,9,0x51a30a8d6a9667d9566c5ad1a74e54ad43caa185e1d3ce041c305caa62c90a0664489909ea46a91665091),(32790,32041,6,0x13eb567e78b9f4c592144449307),(32790,2147499305,6,0x4f4c39307),(32790,2147507497,7,0x10a246a326c4d7274c3020d0e32346508922d0ab2265978d2849306),(32790,97321,6,0x13eb567e78ba62c90a22247d307),(32790,556073,6,0x13eb567e78ba62c8891f4851307),(32790,4226089,7,0x42897efd8e9ec462fbc3a71d1a367a8eb9e0be16a548d16e55991265e8b42ac89b0224179f2849306),(32790,33586217,6,0x13eb567e78b9f4c592144449307),(32790,67140649,6,0x13eb567e78ba62c8891f4851307),(32790,2147515433,7,0x10a246a362fa181f0e17903e11061a1c6469b1e685508922c89b62ec88162849306),(32790,2147564585,6,0x4f4c39307),(32790,2148023337,6,0x4f4c39307),(32790,2151693353,6,0x4f4c39307),(32790,2181053481,6,0x4f4c39307),(32790,2214607913,6,0x4f4c39307),(32790,2147572777,6,0x4fad4aa41b34ab597460f1a36a4cad3a258912a4cba62c90a222435307),(32790,2148031529,6,0x13eb52a90675d5430ad3a258912a40ba42898b222435307),(32790,2149604393,6,0x13eb52a50689d7430a910258912640ba62c889242835307),(32790,2151701545,6,0x4f834aa312a4ebc95c8c549c1a30218992ec4ab126408d9a1468571513aa8612e5481842454995a754881290a222435307),(32790,2181061673,6,0x4fa55a941a98ceaa18569d2a25891265c80d4c592144449307),(32790,2214616105,6,0x4fad4ab528344ef218548812c48932e40f262c90a222435307),(32790,2415942697,6,0x4fa55a95483eceaa18569d1255891265c8222498b242835307),(32790,1060265,6,0x4ea5327be3e70d1e4449316483130e),(32790,1068457,6,0x14a952833fb693430bb367ecad3aa4c8d997579f5a746b838e0c9812c4890344d3164831112),(32790,2148535721,6,0x4c994a952836569d52644b830c4890344d316383530e4831112),(32790,1074601,12,0x428d46c58976d79f175f3c1c5b0be3ce4eaf167f5cf05f0bf3e5cdb12a70cdbeb3c18c26e5db5e7c5b93664c21124591064699132c49206),(32790,2148541865,12,0x428d1a8d8932dc9b328449822c883234c8996587178b1c49206),(32790,2148550057,17,0x1264af1636946b1126da7879c9b3ab068c38c8d16441a5cd727578d16e4d9824c48312665089),(32790,1076393,12,0x428d46c58b0b041c336facf06f09bb785efad87ceb0bf09ec2f7d6c2f0f1cd73c2fc25d8957274fb93665089304591064699132c49206),(32790,1125545,18,0x46891af2f3eb0e3234b8f161839106),(32790,1584297,6,0x4f9d4a63e38693163c8891f483130e),(32790,3157161,6,0x4f9d4a63e38693163c7d112483130e),(32790,5254313,6,0x13264e9f6a9382061f9b7c68f9e3888908483130e),(32790,34614441,18,0x46891af2f3eb0e3234b8f161839106),(32790,68168873,22,0x11a242bf7e8b2219b78afb93a6489b2ec89af3eb8f121839306),(32790,269495465,12,0x428d1a8d8936dc9b328449822c883234c8996582179f1c49206),(32790,2148543657,6,0x132652a54b840f230b830c4890344d316107130e4831112),(32790,1133737,6,0x14a94d9f32b4c7c70f4d7e74bbb3620fa122260d7bf2752316aeae4617070c086264eb3365d8952346fd9b37dd1e306cbad3a55499522109112bcf8d344d316444920c),(32790,1592489,6,0x52a506ccfb2fcd9f5a34ecc522148d3226459af2578d3fa9188bb12a75899108449198e043838e0c982069316444920c),(32790,3165353,12,0x10a351b162c2c3820cc99ae4e99936d79f726ccac1034c21124591064699132c49206),(32790,5262505,12,0x10a7c193364d8ef0688c2fcf1a624043930f4e3936c499d32468d164409d8b0c8d10a36191a2747da154309564699132072c5b42066120f4e1da3468571607e78b95707191a2147bc2857095644191a26e4db93a6148832848893f06edd6254cac38b4eaf3e456891a49206)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(32790,34622633,12,0x428d46c5858704499f37cc185b0bf2efcf1d5870f88c18c4b0e2c1034c21124591064699132c49206),(32790,68177065,31,0x44851a8c99337bd70230b12afcbb93674cc99ae4e99302108922c89b2205890c9b326d67e5df9e3a98b2224204a4181978d),(32790,269503657,12,0x10a351b1627cdb4fcf393674fac1a20cc99ae4e99936d79f726ccac1034c21124591064699132c49206),(32790,2148551849,6,0x14a952833664ce103c8c220e1db2a4cad3a368cc7021c1c2ae0c9812c4890344d3164831112),(32790,2148601001,12,0x428d26358a34318a9e05c79c9d2ee4d992ac89986468b212225608587160d1c49206),(32790,2149059753,12,0x46851a4d8a18c5470a18570957274cb2208489812b042c38c8d2e3c5892c1a39206),(32790,2150632617,6,0x4c9906952624c8262c45489108890d483130e),(32790,2152729769,6,0x13264c833acd9a5480c174859f02a815b19a27ab68118589321a9188b9b7a54ed2624d89032788c1a4e0d3820e0c9130a4488388890d483130e),(32790,2182089897,6,0x4c9906952624c8262c45489108890d483130e),(32790,2215644329,6,0x4c9906952624c8262c45489108890d483130e),(32790,2416970921,6,0x4c9906952624c8262c45489108890d483130e),(32790,1139881,6,0x14a94fbf7efc1db55cbc2c4a91b2f3ac2785e1c30a4ca910848893c5cebb362e5d6aaaa788abf3a7accc71a653c2e0c372a7148832fce9742444bb36bc59f344d3164831112),(32790,1598633,12,0x428d62c2c10728c19f47dc28570957274fa916e4da81024cc9936fac1b6309b5e7c5ac38225df727579f16e4d994224898644191a2c49206),(32790,3171497,6,0x14a95283667bb3eac59bc5a4d0c2ecd9998e0e3810e0c9812c4890344d3164831112),(32790,5268649,21,0x1067d3a34fddeb5709b324b757113a712dd16440d0c441893726fcd97a3ba78a8b22049b9726fcdbd3274fd1b37ecccbef0f1c8545910249030c5220c173a4d4995e7d59b16264c9a511106b0b0e0c896eff99e0f613d9e188b9b58706220c6093120218935e7c5a112c4c91),(32790,34628777,6,0x14a952833fb693430bb367fb693430ab362e63838e041812c4890344d3164831112),(32790,68183209,12,0x10a351b326c2c3820dcb9f73dcf07309c7e79c9d3e6ebeb9e0be12ebcf8b6254cc99377cc1d6309d5e7d61c102efcb5e2cfb936e4e99308449164419132c49206),(32790,269509801,12,0x10a351b1625e1496461175fdcf0230b93abc59fd73c08c25cdb12a20cdbeb3c18c26e5db5e7c5b93664c21124591064699132c49206),(32790,2148557993,12,0x10a351b162c2c3820cc9b79e17b784d8b97430617870be92f088f70bcbc271c9d62545b93664c21124591064699132c49206),(32790,2148607145,6,0x1327c1a53a95998e0e186265d9b34789a62c889115224588483130e),(32790,2149065897,12,0x11a1469362863151c28615c255c9d726ccb2208489812b042c38c8d2e3c5978b2439206),(32790,2150638761,6,0x4f9906952624c8262c454891088924182d30e),(32790,2152735913,6,0x13e6419d32952eda2c8c2ecd9335675750230b12a758992149c1a7040c1c3c45489108890b483130e),(32790,2182096041,6,0x4f9906952624c8262c454891088924182d30e),(32790,2215650473,6,0x4f9906952624c8262c454891088924182d30e),(32790,2416977065,6,0x4f9906952624c8262c45489108890b4c3920c),(32790,2148615337,6,0x14a94d9f3148816265c97664dd9b333eae8730ba3c70c1b5a75499522109112bc58d344d316444920c),(32790,2149074089,6,0x14a94d9f3148816260c962648d95a7549998e0e18522109112bc58d3441316444920c),(32790,2150646953,6,0x14a952833e629102ecad3aa4c8d98e0e3810e0c9812c4890344d3164831112),(32790,2152744105,6,0x4d9f3148816260c9a4c483126648d1b366651ae86d0c2e0d10386148836b4e93526509112bc58d444920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(32790,2182104233,6,0x52a54a0cfb9ef0e2184e2d3a37b4312b362e63810e0e1812c4890344d3164831112),(32790,2215658665,11,0x44851a8c99337bc0b230b9367561c33266b93a64c0842248b226c881624326cc52204a4181978d),(32790,2416985257,11,0x112146a3264cdd70748c2c4a9d33266b93a64c0842248b226c881624326cc52204a4181978d),(32790,1076521,31,0x11a952834bb693430bb366a9769a04e1766dc1934604b1224c8222498b241819787),(32790,2148543785,6,0x4f4c1d30e),(32790,2148551977,6,0x13e952a506cad3b66e3a3c6d69d7070c29322589120689a62c9060d4449307),(32790,2148558121,6,0x4fa54a0d7a5daa9a184d2932569773a686134a4c97566c4b1224c8222498b0b4831307),(32790,1141801,29,0x4f851add1cdb587c3d66d8f84f66de22e460b912e489936c8d3226589260c1e3567e791124c5832f0efcb9f),(32790,1600553,6,0x4fa54ab5c98e04187e75f1c3ddced218663810e0e187e6df9e2e4120c3498b22247d307),(32790,3173417,6,0x52a50694feda4d0c2ecd9f98e0e381060d09624499044493164831307),(32790,5270569,29,0x46890afdff3a787c26efba3669e1c3d468b2204f5cdd5f0eb9e0be1624108933ae788db326468d1836d91a726c49920d48b72654b9218bcf879f4ed7ddb49e1344df9b4449f9e4831f973e98386),(32790,34630697,6,0x13e952a5da78bb9d343097624483b36689a62c9061f4449307),(32790,68185129,27,0x11a2428d473c1b1f0eb9e0de16e54b9164419132c4862f3e1e7d64449f9e4c59f973e98386),(32790,269511721,6,0x13e952834bb693430bb366a977426861766dc0834604b1224c81f4c591124831307),(32790,2148559913,7,0x10a344a362c585820e19b783788dd0c183e1c2fa47c223dc2f1f09cd73c2fc25dc9d6255c9b328449822c880c64699132c49306),(32790,2148609065,6,0x4f4c1d30e),(32790,2149067817,6,0x4f4c1d30e),(32790,2150640681,6,0x4f4c1d30e),(32790,2152737833,6,0x4f4c1d30e),(32790,2182097961,6,0x4f4c1d30e),(32790,2215652393,6,0x4f4c1d30e),(32790,2416978985,6,0x4f4c1d30e),(32790,2148617257,7,0x44851a0c9933757481f0ac38e4c393769b1e7261c9b2e7589532208d1a7bb6a8f84db72e5509112c8d32265892f1a31306),(32790,2149076009,6,0x4fa54a0d95a754991322bae4622ec4ab132210892331c087071c193040d262c8890d4831307),(32790,2150648873,6,0x13e95283666527068e18526569d52204b1224c8222498b0d4831307),(32790,2152746025,7,0x4485064cd93635c1d230b12ae4d9a624161c726041d624cc91a3459102746c32344ec51f68550c2f4e9538c8d3226428d1a15c58287b11e2e55c1c6468851ef0a15c25591064689b936e4e985220ca1222492f1a31306),(32790,2182106153,6,0x13e952a506e7bc3886138b4ecc5221c1c302589120689a62c353074831112),(32790,2215660585,6,0x4fa54a0d95a76651f68550c25569d38a441852644b122409a62c8890d4831307),(32790,2416987177,6,0x4fa54a941a36569df68550c2b4e985220aa9322589120689a62c353074831112),(32790,2148623401,7,0x10a246b7268a122260c9cdb207c3ae6d9184bac3821c9d72618952347dadb570b93ae4c15424449936c8d32265862f1649306),(32790,2149082153,7,0x428d12c585820e5183470a151f0b72e55c9b5020499932dc9b328449130c880c5e2d91a2c49306),(32790,2150655017,6,0x4fa54a941b2acda933314887071499302589120689a62c2d3074831112),(32790,2152752169,6,0x4f8326cd9a54b5750230b12a40d526241d9a2674dd2a5de059185d9b344e93834c4990302293120c49992346cd19946855343095a274d0c25dc1a3840c2910acd935265091129060b4449307),(32790,2182112297,6,0x14a94fa5da78bb9d343097624482418ecd8b344d3164449307),(32790,2215666729,6,0x4fa54a0d7ed54d0c257b9d343097566c4b1224c8262c88924182d307),(32790,2416993321,6,0x4fa54a941a36559bee84d0c2acd985220aa9322589120689a62c9060b4c1d112),(32790,1321385,6,0x13920c442930e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(32790,1329577,29,0x10a24f8d260eb82c6616241895624c8bd38669ac9e226848897e6df9e7e5cb1f5a3460a9b3e6517a550917a65f9e38fcb9f1306beabe2bfb6b88f3336c4c932f5d8936a5ca915e7d6891a98b241888506),(32790,2148796841,6,0x13910a483130e),(32790,2148811177,9,0x1468d1b33ecad3a3558b373ecc49571d1e7070d22141968c36b4e8db30a65a7879c1a38906065628ea91aacd8b3040a939ea46a91665091),(32790,1337513,30,0x468512ff4b1e5617468dbc798561b17ec7481e561206ccbc3a73aa0f2b098b17ec7881e6612074cba36f8e3a3068bd883852f1f8589022654095871418546840c145afd7bf5f65533f0b12254e93372a44cbef0eba3670c1ad9ec5b58f1f84e6d51e461daa78fc2e0e18342120c4428ba62c1acd942248d3aaaa788a93af0a2617b2b61eb0bd6c2618901829f1c7c693062c844b12ac499132fcebf36fcb9f),(32790,1386665,6,0x13920c442930e),(32790,1845417,6,0x13920c442930e),(32790,5515433,6,0x13920c442930e),(32790,34875561,6,0x13920c442930e),(32790,68429993,6,0x13910a483130e),(32790,2148804777,6,0x13920c442930e),(32790,1394857,21,0x1067cd98f4e1d851b7a16570b72fbd0b2b85b9730a0416149030c3f66ec4912afba3c68c2214a4406386d4995a3179f5a746899326259aed4b9db75f36d7230973661316442832c18c49885e7c6a112c4c91),(32790,1853609,23,0x13efdfbb1366f1262c1960c3966ca12225d183506eeae2e6e1726160c38c4a915224c9b3d12f41d57c445e9539b2f8a0b52254f262c1968c5a24e8d9b3635dbb0bea1c5b0d17040c0a52210913271b957e78b240c304af1afce9f),(32790,3426473,13,0x44851a4c1b0b0e5f726cc312044cad3a5852c10b448cbf5efdf8323079b230ed85446134c4cf3b604616264c3120208ad1274d933d7af5f91654b918442d1274e1ad97c52254cbf21d1836b4e9c348488983b60b918589022a44882678ba62c88524181979f),(32790,5523625,9,0x44853e8d1de8553c2dcb9527668f742686127432aa185e9d2a66aaa8622afcbbf3a6c859a7427889d1ef0a13c24e840c2b0b838e0d107e78b99a7427889bf2e76ad0ae22afcbbf3a6cc28107d68d14327d1a32254ca2e081c34614882a4d4991b326d39945e9552644137e5df9b3a7178d3e885241819091),(32790,34883753,28,0x10a24f931bea16270be3c5909112b041f583460a9b06461652461b29408c2430b29230b8206042f3e446cf99368d1e13408c24df97706083d2a7441fbf7e44abee8d9a305cf2d3aa442f3e350911298b241888506),(32790,68438185,28,0x42893e4c6fa858ac2f8f1642444ac107d60d182a6cf99368a932f4abf3c7441f42444c19185951186ca9023090c2ca88c2e08181046451bf7e8ecf2a8612a5cf2d3a4149930a4421222579f1a98b241888506),(32790,269764777,31,0x112146f9630ac326d4d7e74d99506140911f2d88d4da2848897e75b956e4cbcda1630ac2a04097e75f9b7c69f973c5850c9b326d1b2fcdd1a3baa9a1849bf2e54c1042454993a98b2214204a4181978d),(32790,2148812969,26,0x10a24693064d85873bc2fa30b9366189032446d1a2b2a99f85b972a4e85903f0d081e6617c70f10fa858fc2e8f18424568d1259508182a6cca352079185c1820a4c8842444c19185f51186fa9023090c2fa88c2e0818104645198e0e105264c2910848891a98b241888506),(32790,2148862121,6,0x13910a483130e),(32790,2149320873,6,0x13910a483130e),(32790,2150893737,6,0x13910a483130e),(32790,2152990889,6,0x13910a483130e),(32790,2182351017,6,0x13910a483130e),(32790,2215905449,6,0x13910a483130e),(32790,2417232041,6,0x13920c442930e),(32790,2148876457,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2149335209,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2153005225,6,0x12e7ca52206899b3148812bc68b483110a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(32790,2182365353,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2215919785,11,0x112149542158914326cc52204a4181978d),(32790,1337641,6,0x13ebd7553c5068aa9a04e12025e993b068aa9a04e12025d997e74db122549dadaa9dac269f9b7e78b9f4c5920c4429307),(32790,2148804905,6,0x4f4c1d30e),(32790,2148813097,7,0x42891a6c983ae0b0f85890d73c0ac3deb9e184d3930e4db120c499762548993b4775951f095dd64c7c24e8eeb2a3e12bbac98f8499ea2dcab7265d091125978d1829306),(32790,1402921,6,0x13ebd7553c56bb6954f09a7e79e9c7a64edcf5c553c271f9e7669d997e74db122549da9154ed118445cda771ac271f9d3069f9b7e78ba62c90622147d307),(32790,1861673,29,0x46851235fbef36b0f85d1a36f0e1e8346feb43a6617870f3936654081326ff9aba6617870f39366757716b852ee1624141832b0e0842248b72a5cb0c14bcf879f5e65eb9de153585c107065f9b306843f3cf4e154c59f97483110a3e98386),(32790,5531689,30,0x13e144b143c61584c58bfd3c50f86c74f20561205cdbc3a65e18397efd8b1e3c819848197870b9d746dd1835620d862408995025418587151a10305260c1e359b284491a75554f115275d895624d089226520c4429f9d7e6c32f0efcb9f),(32790,34891817,6,0x13ebd7b5decaa784f769e23573d5711c7e79d9a7e74db122549daef69dac269f9b7e78ba62c90622147d307),(32790,68446249,6,0x4faf5e0aa9e2b9eb8aa784e3f3cecc9b99dd4aa78443d38f4cbf36744b122549dcfb69dcc271f9d7e78ba62c88524187d307),(32790,2148821033,7,0x42891a0c9c2f587c2c4819237d0b0f844deb143e1bd6307c2f8e1a3d464eb9e17e16240ca11245b956e4cbc1b16189032b0e2a34a0c1150244161829306),(32790,2148870185,6,0x4f4c1d30e),(32790,2149328937,6,0x4f4c1d30e),(32790,2152998953,6,0x4f4c1d30e),(32790,2182359081,6,0x4f4c1d30e),(32790,2215913513,6,0x4f4c1d30e),(32790,2148878377,7,0x42891a0c9933757561f0ac38a8d3937ae6ead875cde7709e587151a726cb9d625589332a0c08234685951f0b72e5685931f0b72e4e8d0b2a3e16e5cad0b263e16e5c9985021091125978d1829306),(32790,2149337129,9,0x11a2428d468d0b2a3e16e5ca99a16407c346ed0e2c861a1940ac343681584dbe3478e6b6d08613a65b952e437a161f0d1bb45c1038e4e996e54b982ca040a18bc6879f228d19929c1a393aeaa184bad3a548185265316442948848306a60e19091),(32790,2150909993,9,0x11a2428d468d0b263e16e5c999a16407c34685902b0bc818561a1940ac2f0e9c3d434b2187ba10330be3878d50da0561ce8590c2e8f1a7274d996e4cb90de8587c3468d08185617071c9b70688196e4cb982ca040a18bc6879f3245194e0d1030714995a75316442948848306a60e19091),(32790,2153007145,26,0x11a14493468d0aa63e16e5ca93fa840cc3f2188e59a7468790330f7c508613854bf68622665d1b3c43ec28330fd42066120e8dfd46238e8f1842444aa10bc68c141e7c191854d11870a9e230e1654461387abae4622ec4ab12643ec2a230e153c4613ce0e3832e0818104645198e0e105264c2910848891a906221498386),(32790,2182367273,6,0x4f9106bd762549ed4ce4612f5ebb12a4f0a6723097bdb52f1184f3838e0d10304444895328b821eab8bdda7570972ab4e9c346109152204a62c8850d4831307),(32790,2215921705,7,0x11234293468f7426561a2aa650f85b972a6c999590287c345b956e4cb90a16287c345b956e4cb9842444c1933757561f0eb9e0ee16240bac3875895624cca830454091028b2f1a31306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(32790,2417248297,7,0x10a24693468ac9983e16e5c999590307c345b956e4cb904246858c1f0d16e55b932e8489813364c1d5d587c3ae783b85890624cbb12a44ca83075409105978d1829306),(16777238,33622505,26,0x5cb890a0c84e853a2479c1c),(16777238,268503529,27,0x5884e893a146a0b922e4499),(16777238,100665833,28,0x112850a9526df6cfc46f75953f0b72e7c7a214b073c3c844ac1af0e96624ca9222328cda53aaa4e3708e4429e1e24d0b0d4225e1d22d0aa41851c10),(16777238,301992425,10,0x52a56a95a8905e6d02b0ac9a05616e5cf896d03cac2fcf8f5c3861e6850b1b6244990a14a852bf7e64eef574fc23c69d2fdeeb2785b973ee8da418a873a3c59895284c8b82069112),(16777238,100729321,28,0x112edee2c38dc37ebb6be22f5f8b1b5f097266d78b1e386cc9b36ad1fbbe09c2fcd932e848af163c48e9d3ab52f7be0ac2fcd932e8892f163c57def16611c34fbc3cf0eb42cd0a94bb7b8d16570df9ed9f887cfe346cfc23c59b6e4cb962b52acdab27eef8470bf362db932e3d089225ab4ead2bdef84b0bf362db932e3d10a25f7bc6984b153ef0f3c3ab072c1a90a0c),(16777238,2181104105,30,0x5888f0a3c187213a24e851a),(16777238,101188073,20,0x58b9320dc990abeaf3abe12e01cc000dc000cc0d8df9b7e5cf8a522d68f1c79a16604848d3ad0ab022428d29b82489b846a112f0f126859e1d22d0ab4207120c),(16777238,302514665,18,0x162a4ebf2efa8e2f08b3f7f65d43b0df6a74a9797f767138578d12bc59f1e3920c28e8f3a36c8b1a950625a9552d62f36ae1c5e6d7c25f7c6f570bf2e7cd95645970f1c786291a245b022c8d30284110a),(16777238,369099241,21,0x41a5126e0c246e11ad4eb42c52a4bbf7da973b9b6c1784d8b972652c1c34db07985e16d83ccc26f360f33097faa616c3f6753184bae3c3bda58570fb9d2c612eb4eac1c3458f97deec17877cd82f09b172652c1c37760c2f0ef9b066136bc72f1a2c7b72e7cb24283110a24c4991a1428cebf7d99737b3cc1d84f0e94c2679385b60f2709bd983c9c25fdb18570fbb58c612eb4e8d1d33ba984f0f7b54c612eacd8e523458f9df6ec1d877d983b09e1d2b7613270ef5b04e136bc68eef7613c2acd8b1edcb9f64589a4185110a2484889831215797c66daf84dcfe2a5cbc39d4daf84d8e52345f16aeae1e2d757c27568d1e5e54be1b549c3c66d9384b9b583474ee1e54cc3c6cf1984b9ee2fa95c3c5f517878cefab09b2e3948d17ef16ab869bf2efcd9d5a3479f6459913254a9f1a36861365ab718bc8613da658a184b13ad03c9c2b46ab163e9536e5cb62aa68616e5c9db5a04e15a3558b1e7d1121431a1412c4890),(16777238,2248147433,12,0x54a972a5c8309e750330ae1c2968d12799122c758912a42850a9524cddd654fc3f7b99f84b8f168852c1cf0f2112b06bc3a598932a488b82071214),(16777238,369101033,14,0x44b10614ca35ef5ce370def2e6e13dadeeaf84e97eefc556b3f3c77dbce370bf3cfce97367eadfe06600060000e606c66cbae3cb4eaf3e3da1626d0a8d1425812604484283468cdbf53ce9d84f1da953cec353ca9f84f5b53a7e13a3fbdea4f0ef7d4761f77a95c2fce8f367e6ed51e761daa78fc2787b53adcf972ac8b1352344cd9b854e9185a951e76caa92308d42248925429c101052c49855a8590270965c3d71e1546bd6f6f549c2b879ebed549c34df9b1e74fdfb5d5c9c276d5cf2708fcdb5c9c26fdbd5270df69c4e17e78efb6aa4e17e7479f2ec8b15644d10a2484889485082c1ab040c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(16777238,2516582633,8,0x106144979e0d918599337de0591873c1b230b3266c5949352a4def774bc2d4b9ddf36cbc335a9d2e6fbdcf2f0ef9b67e137de679787dcdb3f0b53a6cb8f2cc499558385ac1a90a0c25124d2a52fdddb370eaeb66e13accb9bef74cfc3bd6d9f84df7a9e6e1ef574fc27599b2e3cb312a4d50e1aa8594444940c144614495468cb9bbbad9d84eb32e6fbdd33f0ef5b67e137ef7b1f85a9d666cb8f6458a931ca46a9165092122a06281425c10),(16777238,33630569,26,0x5cb89061484e853a2479c1c),(16777238,67185001,29,0x5888f0a3c18720b922e4499),(16777238,100673897,16,0x44a972a5c857206158570e14799122c758912a328dc9972bedabcee12fda789f977e6cf9d1c7920c68589b42ac09302251c1c),(16777238,335554921,16,0x41a3668d9851154d0270bada04e16e7cb8c1475a142a6d9122626959b2eb78be75b5b0bf3cfcb9f3a6d0892cc4ab028c49b02445c19),(16777238,34146665,26,0x5cb890a0c84e893a1479c1c),(16777238,269027689,27,0x5884e893a146a0b922e4499),(16777238,35719529,26,0x5cb890a0c84e853a2479c1c),(16777238,69273961,29,0x5888f063c28720b922e4499),(16777238,100731241,12,0x54b952e3ceb06619f53ac0f8570a0eb878e9f4bcc0f856890eb47ac1c367eec183e10efc7be1cf469fa7fcedb185b87fdbc43cdb624dc9b522dcf973c58e959f76fde9cfc4dc3962e547cd9d57854a270954244509ab53ee273f0b70e58bd6e34595c25bde273f0b70e5ca8f3ef0f2c1cf0eac1a71214),(16777238,302057833,26,0x42bf7afce7e2bf1359dd3f0b42a5168c3a369dfe35751c275b9522dc9872e587d3a54feef8470b72a44b17adc64b2784b569ddcf89b871e906372a51b962e4cfba36e8f2a1c2abd3af5bdef87f0b53a50a913f7aff154ebe1bfc54eaf862716d4ee118d4a352254eaf1a1c78e9d3aa7bdf13e17e75b872a90a0c1ff77c558471f2ee8f322ce8db22688512),(16777238,2181106025,30,0x5888f0a3c187213a24e851a),(16777238,2415987049,27,0x5884e893a146a0b922e4499),(16777238,101189993,20,0x58b932e4c830abeaf3abe12f5ef1f1077e5df9b3e2968f1238f342cc090d3ad0ab022428d29b4a489b846a112f0f126859e1d22d0ab4207120c),(16777238,302516585,16,0x10a0da892ad54c5e6c9c38b6a9385f9d3e54f322cb068e186c4b028c0892b54a25ab9e6cac2b875cdac5615c39f973e786342858da22429c1a),(16777238,102762857,20,0x16294ebff7b51d84fdfaa75cec3376a8e270895e34397fbda8ec27c78e442893c3cf0eb42c72641990a95cb98bcea7876c5e77097ef1bd3c2fcd9f3ab879e26d0b0a1c246b022d0e30244120c),(16777238,304089449,16,0x1129342cc0914854a0dac6e40ac2b871e12c48931506d4ab53de6c91f087af7b648f843bf2e7cdb22cb06ae1e399133c2581144289242831c1a),(16777238,337643881,17,0x588926942b367475b2b0e8dac5617e5d68f3e74dac1c28b31263463028c0910a512a4dbf7db1e2fdbeb1987deee3309ef7bcccc25fef7bab0ae3c38f8fbf7db1e2fef749b87dee99f0af0e3d60e3e34b0c9bee149b846a41851c9d726d10a24c49b12065089)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(16777238,369101161,12,0x50a152a4d6153ccc3eb0a9984fd4c2cae15c7870f9d6b0b19847bceb06619fbb060f843bf1e7cf7d530b619f53ac0f843ae1ef8f9e1c77da58570cfbed8f88d877a7d68f3ab070dbf7db1e1ed4eb73f9cedb184db70e5d10a4224b3126549118309030a270d6e16409c25971e5c3c70aa35fde152709fe2d549c277854c270f152a4e11dc5a613878b6a2708ee2d749c2fcf8f3a5d10a6458ab2264aadff78795c27bd5717bc4eae16e1cb9f5a3d60e2ab4e8d134a157a7c36b0f84d87bb3673cc2b0ae1cdc38f3fc6aead85e74c2b0ae1c79d6f11bef8d5dc2fcd9f3bc52b15878ba92b09ee35a4ac27560e1a5c5211259895624d8122241214),(16777238,2248149353,12,0x152a41b952d750270b2245968d3a258912a42850a9526fdece7e15953c7c2dcb871ef0f2c1c8853c3ab06a112598932a488b82071214),(16777238,2449475945,30,0x58854a25ab9e6cac26d70e18d0a16150624ab545e6d5270e6f364e12e54db226b87ac1a386096459814604510a244213a24e851a),(16777238,2248212841,12,0x54b952e4179d60cc30ad758570b62ec89925c2873ceb06615c387ad1a2615cf30b615c3854979d60cc353ac178570f1c2e552f305e15a3c5ac1c3510a24c49b52e844913c58e959b260c2a957ee3347097644cb56f78cd2c25fef78d3096624ca92adf7172d84b22242888b1f56b71a2cae12d2a77bc5aae11e2eb71a2cae12c8890a2e5509112f0f2c1cf0eac1a71214),(16777238,103285097,12,0x152850933aa5f9d744fc37f80019818231a221b19b0e5fded12f0fbbac8e17e5cd9f7874b0f5839e1e44285a112b06912472a5cb90b2b9e770ef95cb617e5cfe573cee17e7c7ae1c299123c74b383841214),(16777238,338166121,17,0x58a10a6d2bf7db1e2e5a5fbd9a5615e387fbde2167c6a41828a4bbf7de5d22f0b62c78bcd9bef66178578e1e90a0cf7bc434f8b44289393ae4d998526cc49366b5cf3ade17e7cf6993ade1fb4c96c2fcf1f2c7558f1aa870c362c53132c0a302441089),(16777238,369623401,21,0x44a142a4994b070d9b3e7ef5305e11c7f760b1f0876a5ceb0b2a66179854cc27ad7583309dde760cc2bc39f9d83ccc2dcfb70e5feaa7630af0ebcfae3c387cea5e60bc3bd2c1784fd2c163e10ed8b9ef699d8c2bc3af3eb4e8f583868b44290892c488c185c62813878c50330aa1cac78b152a7cbe316c9c26cff18da4e11e3a7718bc6613dc6352b867f18d43e10fc6354f85b873e5c7718daae1ef8c6dc2acd9d1e2d10a645897bc62ae15a74689624480ca50654b6d848ec26f66123b09e6123c9c2c2448f843cec244e15e1cfecc244e12fed8c258569d1a3c74ca9848ec3dd4c258559b5e7c78e52345899b83091b846b53a844b52e4520c44289342cd0814),(16777238,2248671593,20,0x1620c2997265caf7bce8f843eaf3abe12f5bceb784db42c7968f1ca45b42a7468a12c093022428cda582489b849342cf0f0d42248b42af0eb4207120c),(16777238,2449998185,20,0x162842932e97bda26e1ef5751c275a152ce8f0f54386ba36a85a112288ce972e8fdd9c4e1fbbb0ec234a8f42444fddd476116e8d8e7479916442891aa4d0b3834c0930224120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(16777238,2516582761,11,0x418513bc182f0e7836c61664cd94a9526f6eb05e13bdd2c17846e73b05e12fdb058f843f73b05e1dd82c7c2dcb871f9b6c2b87375b630e74b6c611a7736d81f087ce76d8c2dc39736598932a90a0c6040944994a9774b06e1d69758c274b312bed2c1b869758370b12a7558f364c6b02052852a7f77c2d87be2e7b09e2ff70dad878b9e6f09e563cd9662558932090a0c5439112144614499468fbdd4c61eea758c2759162b36a7583b09d563cd931cc0814a1469fbdf0ae1ef8b5dc274bfbc36ae1e2d75bc27558f36c8b15644c8242830950a733be133308c543958f26acd9044485291a84889),(16777238,369109097,10,0x162441a55e9d7aaeb6b0f84e9f361efbab185613adac61584dfcb185613f73c61586e9cc2b0b70e7de3cc2b0bf3e3cf5f5c3fecdb5b09bfaf9d6c2dc3ae1e7d71e1c5cb312ac49a428446449946b57ed3c555f9d367cf5fbedae793878198001822231a1b1871e6f5753270eaeb64e13677eed3270fb79c4e17e3df9d367f6793270ecf364e137abce9384eed7a64e17e6cfae1e78bb42c4da151c51030a270d6a16409c25971e5c3c724283109112420c4a54a75fa5d58fc277ba564f0fded2b617e74d9f1fdd2f2786fd2f367e11e6f5a5e7709df7ba53c3ad2ea784e90506949642d000963defa47c21df8f7e74d9f3d7f57711d666db9f6c78b9662549aa1c508b820a06281221112),(16777238,369625193,8,0x10614499366d4ea24616a54e8f1d3a752f244616c58f0fb2aa48c238694a9527cfdc7c47db970fdcea9f86d9dd3f09d6cfc46fbde73f0ef3b67e1367fbdcf1f0eed9e3e137def8b76d51f0bf3a6cf879cfc4dcfb70e5c7962ab072c1a90a0c2512652ee944dc3ad2ea384ef74a26e1ef5a51c274fd2da26e1a5d6d1c27696d1370eb4b68e13a7cdb42a586aa1c5140c44485118512651eea48ec3b54f2584f7753a9613bef752587ba923b0f7b549613cd4b9d3f53691d86a6d23b0d4f369613c3ea75b4b09df6a6d2c353691d85f9e3a7cdb42c547291a5140c24848a81425c10),(16777238,371198057,12,0x162441934a9e8dac561377f36d62b09bfb458ac27f4b962b08f2fa5cb15874b9e2b0e971a5617e74f97f74b8ac2b4e8f3c5989358386a22444542955afb6b9c4e1373ae71386f3891f0873f6ceb9386fdaee23b6b6b9384daf3e1c797af5e9ded923e1367c3ecf2e4e1f7bd89c2fcebf367cbae1e79916644d60d1c49030a270d6a16409c25971e5c3c77b4205615a7568f58386a2242909112420c2a93afb6b227e1373ac89f8775911f0873f9ce89f86fdaea27e13b9b788db73e1cb8f9f3e6eeea23e13a7c3dcf227e1f7bb91c2fcebf367c7b62e799132cb072c1a488b820a05281221214),(16777238,2516584553,8,0x10614499366e153a4613a3c74e9d852f1184f0fb2aa48c238694a9526fbdaa7e11ff76ead867eef3a3e10f6bce9f8479e3bf7bde785b1e6a74bfb9b6ae1cdd6d6c39bceb784f1dcdbc45cd96624caac1cb06a42830944994a9774a66e1d69753c277bd69370f7ae23a5fda5b370eb4bade13accb9b2cc4a931aa8714444940c144614499468f752a9e1eea753c277def6ab0b53a5fda9b570d4eb6761a9e75bc278eb32e6d9162a4c7291a5092122a06281425c10),(16777238,33620969,26,0x5cb890a0c84e893a1479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(16777238,67175401,12,0x54a972c5c9f3e15f6c5c939362d70a1d6bc7998570e1ef4fbd1a74c9e2c56cddbb6674a859db0ab85f97242c7d2fb4856c25911214c499b3e548bc3ae0cbc3cb072c1a71214),(16777238,100664297,20,0x5885328dcb931e74d070de99a0e17e5cfaa16b878d3a79a1626d0a8e14c093022428d29d34e3710daf842b9d84bfd8427613e3c73c3c885126859e1d22d0ab4207120c),(16777238,335545321,27,0x1628d1b30a22a9a00e1adfbc80384f372c5d54d0070b72e7c60a3ad0a1564489d28512bd5fb9856c2fcf1d3f9c2daf86ee70ac6e17e79f8f58386bf3a7cb8c145989560518936048890a146851bfb3ca8384f393aecfb32ec8b15284c93820e4899),(16777238,100729577,12,0x588552e54b93e577bda5e17e6c59fb5e74fc2fcf8f5834e956c5d9133c5892c1ca0508955afd5d28595c254fbc3b3eda163f08fabf510ad848b72a7d60d7874b96787911214b072c1071214),(16777238,335610601,21,0x428922cd9a33afee7100e13fb1c40384f0e9db3c40384f56d900e1a9d201c2bc68b1cfcf8f26d4b9d376738522309b6a7589322d0b383220a589546cde9f6bc7838479e767cdb22c4e7ddb6174fc2747d9b6148bc27738522f09bb6148bc39db0a584dd67e79a973a3f7d212f0efa5b0e11edcb963ec499116b072c1a2254aaeba458386d5d20708f2f4f438b070b63c5f454b070b93a6f4b55070e96960e1726ce8f2dde258385d9b64589f77960e15e3dd9b3eb068e16e04312265214184a252b132cd6d9a0e1b2f4e9fb35b678385e9f3a3cd8d543950b113267b89a0e17a7550b1c35c0832c48936858a58a54f4a15070b93a6cb56c68781c27b2c6807096275aea1607096ba8781c27970e1fed0a8385e9d3ec48995021214188890a),(16777238,369099497,22,0x42a142c52993fdde1370b72e7e7efac26e13f39b1e2e76b8533f0ef5c29e13fad709f85b9f2f5c2d9f877ae1370bf3a7d997363c6aa16c4a93543920c1044a44a3a5080384ae54200e12742c8038571e1d5e9d5fa8856c2fcf1d367e88575b0fd442b613f442f2f86ea212b0dd4425e116fcebf367e885e5f0bf3e3cf7d442b615c7871762558932231c08685080ab146254953fbde12f0b72e7e7ef9c25e13f39b1e2e6ed8553f0ef6c2ae13f9db09f85b9f2f6c2e9f877b612f0bf367da973a3d60d165560e1984289185a154830a11644c42214c8812),(16777238,33622889,26,0x5cb890a0c84e853a2479c1c),(16777238,67177321,29,0x5889328dc99da668386baf0e3f5794070b62c5c71e26f4fbd2a34a54b952fcf6e1cbbc7980e15c387bd1a58f3d3e5521418e4db9226623c28f061c),(16777238,268503913,10,0x14ad58a56aae2aa60e12b55b146e54bb93aecf9e2cc4899364ecd9b74a9fdac28e16a54b963f7ef6b942ee12c5eb650ac9e12d53bd61530946e58b9f625499d22e8db832e8f2a1c69112),(16777238,100666217,12,0x152a5ca97215c8140e15c3851e6448b1d6244a90a142a549d6c2b2b86d9e13f0b70e5c7ac1a8852c1cf0f3c3a598932a488b82071214),(16777238,301992809,10,0x50a14a652a57fbd617709d9df773c3857871e7dd1e2cc4aba364c6aa1c9061a2846d52a512d5c8140e15c38f0c6850b31224cdb83441112),(16777238,335547241,29,0x1628d1b31212a9a00e1acf3680384f372cdcf971430db2244da142b4a242af4f985b5b09b3f6f385d6f09bfb5856c2fcf3f367cb8a185989560518936048890a146851bfb3c98384f3936f4fb22cd4b95284c93820e4899),(16777238,33637225,30,0x5888f0a3c187213a24e851a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(16777238,67191657,12,0x5ca952e58b5e301c2f4fbd1ac48993a54b1eb376ed6adf670a585893245f4856570b72e58fbc3c548b832f0eac1a71214),(16777238,100680553,12,0x152a5ca97212caa00e1a6f3680384db726dcf9714799122c758912a42850a953e856570dffb385bc26cbfb0acae16e5cfbc3cb06bc3a598932a488b82071214),(16777238,335561577,16,0x146cc2a36622a9a00e1adfbc80384f372cdcf971875a142a28db2244e942894ebd5f96c4fcf1d3e6edd9fb5856c2fcf1d3f77385d6f09dfb3856c2fcf1f365c60a2cc4ab126c0a302445c19),(16777238,34145129,26,0x5cb890a0c84e893a1479c1c),(16777238,67699561,29,0x5888f0a3c187224c997213ca240e16c5895f9d7341c3a9a38384397542d70f14f4f9e1cf4a8d2952a5c9f8da583845daf180e15c387bd3e78b3d1a5521418e4db838e4899),(16777238,269026153,10,0x162d52b5574c5507095aad8bb42a51c9d3c59c913666cdbb33a644d6b851c2d4a941a3eb7d942b612c90a0c3a7dd1e543950b22e8db83269112),(16777238,37815145,30,0x5888f063c287213a14e891a),(16777238,71369577,12,0x5ca972c5af180e19f53c583845ae14b878e7a7de8d6244c9d2a7acddbb67ed21570fda670e12ec499b3eb073c3c548b832f0eac1a71214),(16777238,100729705,28,0x44af56bd6ef885fc2ccd922644fdebf76c9d7370af0e3478e9d33de27370af0e347cde2c38dc237ee273b0fdc573e114fcdaf16bc6af0e3c71f2ef0f342cf0eb42a527ce9f5bee1f5b0cf6e1cb96444858a3f76fded2d9cfc2dc3962e56ad4fb8b67c2dc3962fef16ab87de2d9f0b70e5ca9f1eb06bc3af0f2c1c90a0c),(16777238,2181104489,30,0x5888f0a3c187213a24e851a),(16777238,335610729,25,0x51a74e257e34541c25bde150709f1888570aa40e16858a127274dd3b7c32583867f15160e11cf469de272c1c3c2458385b965e3838f17ef0c8385e9d3e88512a5c68a8385a142dc66903874cd5070b4285910a253db87f78341c235d8b7e3cfb93a6cb9585c3298386fdfb9e4c1c2b871e1e77be130709f150b8653070d4d544c1c2538c93070963bc6298384af7c260e13e28bd7e314c1c257be130709fa9c6ca0384a718ce0e16e1cad4e36501c251b953e5d10a645895f9f3f8b0d0708e9eb070c1a5e542ab8d6a8384ab32e487715a60e1ae7c5538ad4070946e59b950e5d112143dd8b7275d9f364ebd3af57ee217f0b63c50b123f7eddde27857c2bc38d163e9429fc4f0bf85f1e1dc4f097845fdc4f0e17e787b70e28b719c2961fb8ce1c2d8f36285910a247cbb93ac4ab936c4991),(16777238,2214658921,29,0x588932651b9dbca0387bc93070b224d8b963d79a5838578f164de951a38a54a9729d36c48bf78da0e12678b54b96bc6038570e3c587bd1a5521418e4db9226623c28f061c),(16777238,101188457,12,0x1428549552a4eb61595c36cf09f85b9f6e1cb8f7878b3c3a545ac1cb06a21470911a972a658a00e16448b1d6244ab83841214),(16777238,302515049,18,0x162a4e96717885dfda75cec37f6b5d3b0af1a7578b0e5feee73b0af0ebc59f1e3920c28e8f3a36c8b1a9512554b569e6cb070e2a960e17e5cf9b5c3cf15645960d163073022c8d30284110a),(16777238,336069481,17,0x162a5fbb7e7857370caae134ac22978b5e3838f1a5e6fbdc26e11b32bf73c2fe17c78b77acf0e12ebc38ef7b84dc2347cdecdc43662f1cbc68f167dc9b4831c9d28c4a99a90a255ca1756c3f650ad84fe5742b613c76eddb3942b1b85f9e7e3cd8d3fae50bb875ca15b0bf3c7ce97fb2856c2b8f0e1828b3024c4cb12ac0a10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(16777238,104858473,20,0x5885328dc9971e74d070e499a0e17e5cfaa16b879e1a749b42a3853024c0890a30a94c9d7efb3365fef613709f1e36fdf666cbcdb2138dc237eeeb870fd5e236bc68f542cf8e262a77d8427611c885127879e1d22d0ab4207120c),(16777238,339739497,16,0x51b3474c90070b42854db2244e144a75ead7fb9847c2fcf077e3ce9f376ecdbfb584bc2fcf0b7e3ce9fce16d7c377ece1370bf3c35f8f7e74f9b2f6e7ac1bf570b78571e3e6d50b5c3c70c14c4ab028c49b02445c19),(16777238,369099625,22,0x10a850a55fb8584f0cfae160dc236b9e16308f762cd9f993617581f09d1d0b068f846d70b03e198bc6aa1c2c787d67858c2dc39726906342a44a44a3c6880384af19200e1275f88561f0879f3e7f13c25e1e339e1c26cf8d17c5d3c3847dfd61756c277385b5b09be2e85ec279b9f0e5d895624c8cff96c53db872e7d70f583550b5c7870c685080aa312a57f61615c33ed8582f08bb67858c23de8d3a7e54b85b607c26c742c163e1176c2c0f8652f16b070d1e1f39e1630b70e5ca8cc21611c2d0a9422c89a214c8812),(16777238,2248147817,12,0x152a5ca90ae5cf200e15c38f0a6448b1d6244a90a142a549df7b6c3847ac1af0ebc3c598932ab072214488b82071214),(16777238,2483028841,16,0x1668c2b346256da00e1750301c35ae7900709ed32401c2586ab1ea870b18d0a153a29912266e144a54eb85b5b0d585d6d6c27459bb7675b61770eb0ba5e15a3d50e1a745e75c2de19e16d7c39c2d8f843ab1ea870b365cb312ac498c14c0a302445c19),(16777238,100731497,20,0x12264c997fdbce3709f6856b5f9db5cdc26d79f6854baf0e3de1d7879a161c34e22242a65c990ae6d5100e1daa848c2475a94230b52a5db163c4950a1c746b8382120c),(16777238,302058089,8,0x10ad4a896b66d2230eca100e1db1201c255991279b6911859932ed8b1e28b060e364a252b532d52aaeb698385f9f3b5e179b1f08720a0d092c85a0012c668f883bf1efce9f22d0ab62e4cd8d3c58a2a1c889281829c1a),(16777238,335612521,19,0x42b13224ced3341c37d71e1fda788ff699a0e1ee74c1c2bc38fbd3341c2bc79f2f7efecf1a0e16c58b9e767efaea1a0e1ca7341c25b19cd070955e1cbae3cbcf8f7274d8d283bba13070d5c68541c255c9d3690a0c6244cc499668d9acf3698384f3d3ed4bb42c74a9bb376bc2fac6e1c078b1a3e20eccb9fbb3c2a1b8729e1370965e1d9973e3cdd6d61794c27b5ca14f0f3ae50e1365b585d530f7ac2a613fae50bb85b9f2cccd973ac4a911ae0c94543940c102a44ab152b62f2a0e1f71541c27d70f3d8b2a838599b2fde368385c9b3ab06956244c8e4850659a3655204070d6b5e541c27960e58346576c81c1c21e6547100e11cfcf3d1a7d20c2874ab32e6ea59d61508c27520c28c4ab32eccd9170644322c88512),(16777238,369101417,12,0x58852a8d7af7aa38384fdaa8e0e11e1e7fb3aa0e1b67381c2fcf1d3f6cea8386d9f11d1f7ed7470709dbeb8f642d000910506849635c78e8fcdb1c1c39dad838479b6e7c3976458ab226b068e60449508140e1a5442b158689e12b0d10ac561a2178ac27a885b2b09b6e7c3976254b312646b5fb68756c277e5b17d44eb616e1cb9f2cb8f2e1eb068e4448510a10aa549f3e76f0aa3e1ded847c274f1f6e5c3db0aa7e1f6d855c27ed9e13f0b70e5ed85d3f0fd6c2b617e78fb52e74796624caac1cb069222e08281421214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(16777238,100745833,22,0x44b10ae54b93e7f76d45e17e6c59fb5e747c32cb1f10b7e6cf879de74fc36bce8f843bf3e3d60d3a559136c5cf12502845fbb7f4b673f0b70e3caac1a5de1dabee8b2b84ad5fa7851c2dc3b72645b952eb06bc3a7de1e5820e0c997215c995ebe4f3a3e10e4e9f79266e126fcdbf1e7d50b1a75a156c5c536247842418d0e14),(16777238,335626857,8,0x10a251a366cd7bed9038386a2070708b1e1f67880709e9fb90383843bf1ef46bb16fcf1f3accb9b2ac8b13512448c35e14481f0876c5cb57852207c21da976858ad7854207c21d99764598952644a51b346cd6b5e541c27999736c8b133a56dd9b6a84bc2745e70a48e1af9c288f84396af9c290f843e99c2ae1d33b61c274b15ce1491c376d85d4709d2d77ece14b0bf3cdcb1f6a74a9737519166254991485160d184a251b346cd6ade4c1c279a973ad0b15364edd9d61753c3ac2a27875ca14f0963f6fed61530bf3cdcb1f2e749cf9b5c2e8f84e87b2b84dc236b85b470d70b6a61acfcf1fbb65709b846eb9570e13a59997263cdd268598932a44a2224a85a81829c19),(16777238,369115753,10,0x5889328d74cd1c1c35d79f1e1e75cd070fb39a0e13face68384ed73940e1ee74c1c2acd8b1f7eb34a070af163dd347070d6e940e15e2c79dd9e341c3abce8384e9e6e7c39768589b42a3581129469694200e12c56a654200e12d8d080384a93a55e88561f087a2784ac344f0998689e12f0e744f0e136345d13c2561a2784cc344f0af8579f1aacd8b1f6e884b1f0db4426615e3478bce885bc26db9f0e5d8952cc49914850610a112952afdc2b2787eae15b09b9f64299b846d73c29e11f3ecae13708d7e3cd9e3f37585d1f09db21347c236b8531f0d70b63e1deb847c27cd8f0f3db9fd6b9e1c23db872e5989526a859422e08281821112),(16777238,101253737,20,0x13265c990ae6ca24461c52201c2d4895d54488c2d4a976c58f12542871d1a2244c997fef4e3709fbf5b788daf3e3de1d1aa85bc3cd0b0e4448538107120c),(16777238,302580329,10,0x162656bfde542d84fe542c0e1ca8856c244b96747921418a873a36a859a896a64fadb347c21e95aadbc4fcf9e2c3c6aa1c6d50b5468a281821112),(16777238,336134761,14,0x42912ac5feed2c1c2e489decbc47eae2a960e12ae4eb9226efd5c6d541c255c9136b8f2f3fdda58385c9b7244e8f3290a2c1a2c644a366cb69100e148e201c2fcf1f36d4b9d6858aa8922461851388c2d8f16b30b691186148e230ed0a44613c7cdb53ad4bb42c548b8325160c104ac4c8955750d070faa1a0e13f91c68385b1e2c5fdc4d07095bfef709b84fb936c4a91bf7d750d070b62c5cf3d3ee4dbd2ae489dbf7eb9d7070af0e5de957244eae3cbcfd6d9a0e15e7dc9d7244d8f28367d6ca8587c25971e48503ac1ab878c32a85a224a840a),(16777238,104923753,8,0x42897264cb871a403867788070af0ebcfaf163dd508070b52afcf97d61508c2d4a913c3471d295255c9f3f7b4b1f0b72e1cfdcb5ec4fcf9e1e745ac1cb0695485061298a87281829c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(16777238,339804777,17,0x1621449d2a63c6964619e1788c2bc3af3e3c68b3ca2489186ce70a446136d4eb52e56ceb0a84613accdb32ec4a931c5254f9d0bc58f84f07bba5b0a5858932b6bb8ad85d2f0bf367f4b614b0b12654e8f16b072c1a90a0c251264f9d0bc68f84f07b79570a985895275b78ab85b370bf3a7f2ae1530b12a4cd8f1aa872a16511125030508854e25fa21797c27a89e15f0d10be3e1faea21c23c3dd442f613c7edfd442fe15c3d71e3ea858e193358543708d4830a17152a455ce148bc25d214182d10a24e4eb12ae4db126e0419),(16777238,369164905,8,0x10a24e9532771b3c4616c58f2f3e3458fa3c2440385a162bc28403878c4807095e36201c25d91627c42891878852230b42cd4b95e21508c2c8b332ec4a932238a4a9f3a7f7c163e10e7bb2f1139d3eaf0a963e12afce877e5cf3b266cfdde2d541c3c5b0ab878ced87097624c895abc5b3ab84af16ce5e17e6cbaf0e7ed771716ba0e1e2d85dc244af7c5a5e17e6cf9d1eb068b485160e184a24c9f3a7fbc1a3e10e7bd371159d3e9f099a3e126fcd877e5cf3d2a74fdbe2b4c1c3c570a7878d6b870976254893a7c573a7849f15ce6e17e74baf0e7eb6f1715b60e1e2b85bc2449fbc566e17e74f9b1e3550b288892a1ca060a),(16777238,2248213097,12,0x58955aae942cae12b57ea215b091f74a16c254b96444852c1cf0f3c3ab069cb97255af3a5e11775af3b8479e5838eac1ab0e281421214),(16777238,2483094121,17,0x1621449db42f1185b163d6ea84b2308bce16c8c26ebc2a103e10eccbb22cc4a931c5254fb30ba58f84ec2d963e1664cd87bb673b616f09b624cadaee2b6174bc36c2eb784db52ec49953a3d21416b072c1a3094c893ecc2d9a3e1370ba68f85a953a1edd9d6b85dc275895275b78ab85b370d70bade13accbb12a4cd8f288890d543950b5030508854e944fa8856c37510bd84f7d442b615c7870c99eeb09b846a41850b17152a455ef384bc25d214182d10a24c4ab93ac49b936e0419),(16777238,369623657,22,0x42b1132a10070e5442b61caea21c27b2a215b0ae3c398952231a14214224c9f0a268f843d73c28e1ae1447c3ad70a384baf3e1eb85b4709b1e3550e542da152845c10503040ab1428b42a5224aa93f784b1f0b72e1ed856570db0bcae13dbdb0ab84fdb3c27e16e7db872f6c2ead86d85e7709eded84bc2fcd9f6a5ce8f2a2d60e58346610a2461685520c284510a10c8812),(16777238,373293673,12,0x162151d28401c2572a1007093fa8401c2b8f0eaf5e9d5fa8847c2fcf1d367eea211f08f0f44f0af86884a1f0d10983e1a212c7c39d108f84d8d177510af87eba88709fba885ec2787872f3e7fd4423e10e7d60d5c3d50b5c787312ac4991152a8caa7a2a58386d74b0709def42c1c27cbe8a960e1d2d2c1c274de96aa0e1d2d741c2bcf9d1eb068b2ac898e604510a2442150a92a7f70a45e13f9c291784ddb0a45e1ced852c26ed85d4b0db0a45e17e6cfb52e747ac1a2d8932ab071124e08281421214),(16777238,2516583017,14,0x58910a551a73ae58386f2c7070872fdda583847fadaa0e1b5d6c1c274db22c5591358345a428c08921912651abdba98384ef699a0e1d5d4c1c274bd6d9a0e1fab6c1c2b8f0f36d0b1368546b02252b4ffa8587c21d70f5834b2e3c90a0c542d1121442144a347e388070ecf100e13cc8b152784271187085e230b62c7889424e082c18a8508),(16777238,33653225,26,0x5cb890a0c84e893a1479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(16777238,100696553,12,0x54a906e548572eb712e1c78532245968d3a258912a42850a9524dff7b7cbc27f35952f0f000330300730003636e7cb9b16b073c3cb06bc3a598932a8852112488b82071214),(16777238,100761833,12,0x58932aadd6d0ae12a8890a583909112b06bc3cf0e9ca90615ca92ae5af3a5e1deeb4bc27f3bad2f09b5834e8b5839b172c789312644aac38a05281221214),(16777238,369131753,8,0x4185124cab0e348c2386cca8e2c8c23a934b2308def02c8c24f3c0b230b3266c5949352a5fddf54bc27ed7562f0daf3a5e13ddef69784f9dbed8f373ed4e972d5336d52f0ef9aa5e13f6bad97877ced2f09f3bc000cc0c01cc000d8db1e6e7da9d2e58db1265560e16b06a42830944934a95fddf4cdc27eb6d6370d6f366e13deef59b84f9bbed8f373eccd972d4b5753370efaa66e13f5bad9b877d6b3709f379000b42401b400258db1e6e7d99b2e58eb12a4d50e1aa8594444940c144614495468dfddf4cec27eb6d53b0d6eb67613bf6f59d84f9bbed4eb73eccd97d9e4cec3bec99d84fd6f36761df6acec27cdd4001e0a005e000a636a75b9f666cb9e6458a931ca46a9165092122a06281425c10),(16777238,33655145,26,0x5cb890a0c84e853a2479c1c),(16777238,268536169,27,0x5884e893a146a0b922e4499),(16777238,100698473,28,0x44a142a54bfebeb2b84fdf9dbc46db9f6e1cbac1c8852c1a844bc3cf0e96624ca9222328cda538e3710e4429e1e24d0b0d4225e1d22d0aa41851c10),(16777238,302025065,27,0x58a50a95a890564d02b0dd3e26e1cb895c3861e6850b0a62449d1b55f6cde6f097aea8f89f9d0efcb9f3c885322c55814644d811244213a14e891a),(16777238,34177385,26,0x5cb890a0c84e893a1479c1c),(16777238,269058409,27,0x5884e853a246a0b912e4899),(16777238,100761961,12,0x54b952e57c67615c2c4893b6760cc2f875b3b06617c384bd1a7ed7581f0dcf303e158396891bbdac0f85e8d3e1e9ff3e236d893726d48b73edc3973c58e95a956ed5fb89d1c2dc9916e1cf972d5af56f789d2c2dc9926e1cf97e34595c37f8d276f09b6e4db9f6e1cb962ab073c3cb06bc3a71214),(16777238,2181136745,30,0x5888f0a3c187213a24e851a),(16777238,101220713,16,0x44a906e54cb1b50c2c89165a34e896244a8c830ae4cb932bd6f3abe12f5c0398001b8001981b1877e5cfd6de27e7cda91638f0d3ad0b342a284b024c08a41851c1c),(16777238,302547305,10,0x142852934aff6fa26e13faac89b8759f16a89a3e10e5ceb42ae8f1654386a418e8daa168449a2846d52896aeadb2b0c1b9e6d6c3fdcf3784bd57e75f973ec4a9156245ae1c786342858db83441112),(16777238,369131881,12,0x50a152a57979cedb184df73b05e1ce760bc26c59f932960e1a58f8b360b1f09b161e5ce5e2179cf88db70e5d10a4224b31265491183578b67570aa3e20fc5b3ab878b551f0872e568f16ba86164489c2b6b409c375a8198550e162abda3e20f6cf8b8b5d1f0b73e1cba214c8b322648a9d95c5d5958452c1ca458d134a157a75eaac3e27e78e9f361e4f174e56158386f174eb61ba7c47950e176f3adb1f09be2e587c3c5cf0f84f2a1c2db9f0e5c5211259895624d8122241214),(16777238,2248180073,20,0x1620c2a332e4cb95bcea786b79d6f09b3c3948b3a35a1626d0a8a12c093022428cda538e3710e787910a24d0b0d787508922d0ab4207120c),(16777238,100763753,12,0x58932ada0a2708a58384ac1a72e5c8352154b6779dc3ddd6cf85f9b3f6bce8f877bad1f09f0ed4bb12658915227960e3ab06ac38a05281221214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(16777238,302090345,26,0x122148955aa5aa9c4e1b67c569c48f8439d746d0912ac8997485160d6459d1e1c2490c995a9e572c9e126e8dd39374eb23874ba75b0951a84491cae9d6c24e8dcb223e122dcab73edc987746cb96485062a1ce8f222429c08),(16777238,369133673,8,0x106144998547118476149a4611a52a54af3beb2b87dba75709efad9d6c3ddd6cf85f9b3c74fdfb5d587c36bce8f84f1dddf547c3def68f84e9f6c7c5be6d8f84f9b0f7db1e6e7da9dce7c46db872e598932ab072c1a90a0c2512652a55fda673709f347c41e7371370e5cb52d699cdc3ad268f843eb3e26e1cb963ac4a931aa8714444940c144614499468d7faa9cec27ce1f1079cec4dc3972b476aa73b0ed51c3e10fb4f89b872e54f322c4c7291a5092122a06281425c10),(16777238,101285993,8,0x449906e4c44e348c2a850e6a54e9152246949306154b952e5d6ce5e1bad2c7c21da973c58e95244560e16b06a428a05281231c1c),(16777238,302612585,10,0x589332b5d5d0b612ce8f24283150e746d09112a859a936ad5d5b66e13ca871b1aa85aa34a06281221112),(16777238,369197161,11,0x4191224d6ba7616c2b0f883dd3b0b61b98587c21cb96a5518952774ec2d86e9f117b87c573088f85b956e4cb872c7921444486aa1c305428932a38b2308ea4d2c8c234a57afc6939784b159cbc45cb1f1719963e12e1d214583960d195cb1f107665d91662549f19ce5e1e332c7c21f39f1719963e10e5d993364950a1046655b67615c2a8f883db3b0ae1b58547c21cb95950a8d464589db3b0ae1b67c45ed1f15ac243e16e59b932e1ca921d6d0c198550e147521442446291aa4409),(16777238,2248245353,8,0x4499720cc74e348c2a850e6a5489d52246949372e5af3a5e13c7560e16b06a428a05281231c1c),(16777238,369655913,12,0x1620d5c6d9d5c2a8f883e36ceae1c6d547c21cb95855d081386da10330aa1c2c54a95531b67570db3e22f68f8b1b5d1f0b73e5c395645870b442891d957574158560e14a458d130a4c9a995d3ad8561f107cae9d6c395cb0f84397cae9d6c374f88bdc3e2cae787c2dcf970e78b312a3550e16290896048890830a4d4a97fbb9e2f09eeed74bc277b2f11f2c56a549db54bc3bcea9784fceeb65e1ded9cbc27ceeed963e1dc7c47c3f000330300730003636c79a9d6e7db872e58a9b58385ac1a488b820a05281221214),(16777238,2516615273,8,0x41852e4e6d9a46158306b3266e2778164612952a773aa5e1b6774bc274b1f1079cbc4dc3972c55214583960d19d97889e73b65e1cdb2c7c21f39f166d963e10e5d993362c949a5129773a66e1ae76cdc26cd1f1079cdc4dc3972d4b59dd370eae9a3e10facf89b872e58eb12a509a224a870d503150b1446542a3128f73a6761ae76cec26ce1f1079cec4dc397da778ec3b3c70f843ed3e26e1cb9e6458a9426490911ca46a818a45a81425c10),(16777238,167838185,26,0x5cb890a0c84e893a1479c1c),(16777238,402719209,30,0x1620d2955eab6285b6cd74b0b62c5c72214498937275895232a7cd5c3075d59e5615c3878a522dc9d5235091126613a24e851a),(16777238,234881513,12,0x152a5ca9720c2bad40cc2b870abad40cc2b870f5a3449e6448b1d6244a90a142a549b2735952f0f000330300730003636e7cbb1262d10a1e844ac1cf0f2c1af0e962a488b82071214),(16777238,436208105,10,0x14a941a555655343095b557f7534309d6e7cf372a5da142c258912642852a14a4cead64cfc3bd6b2784feb59e6e1d6b74fc275b9f2e3c6aa16844a418a873a3c59895284c8b82069112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(16777238,503316713,8,0x4185125cda4d2c8c2345cd9d61c6918476d81a4616c58f0d9dae07118476b8284616c58f352a773c11230b52acc9971e52a54933e6ce0000e606e0660006c678eb72ec499fcd53cbc36ba79784eef9aa5e1df3b4bc274ff000330300730003636c79a9d6e7cbb1263c5962ab072c1a90a0c2512652a53eb4cf370d6ea67e13bad679b875add3f09d2e3f77d3370efaa66e13bbd699b877d6b4f09d1edcb9f26a85b42a586aa1c5111250305118512651a33eb5533f0d6ea67e13bb5679d876ade3f09e6a74b8f7d54cec3bbe99d877d933b09e3bbd6aa7877b6b4f09d1edcb9f26a45b42c547291a5092122a06281425c10),(16777238,167840105,26,0x5cb890a0c84e853a2479c1c),(16777238,402721129,26,0x419366157aef4f95a9ae788a352a5d916644c94e895b5756470fdaac8e13fae4b2784996d67c57b5cdd470b7265979f0e5da95283eb4faf93eb27849bd2a7d61f107d73591c3ae4ead85b9f26d4a972c90a2d1e31d1e54391121474691a30a8d6593c4d0a16bcdcfb72c5caba3ca870a64489a12225c19),(16777238,234883433,12,0x54a972a5c8309030a270ae1c2ad40c270ae1c3d68d12799122c758912a42850a952fe6facae13f3e73f1370e3db9f2ec49ac1cf0f2c1af0e962a488b82071214),(16777238,436210025,16,0x41a4c49b024461449546d57db39c9c25d51f15aa923e13bb6648f84b875c3cf322c5560d1cc898c6050952a512d5c9a05615c38f0c6850b1344485212225c1a),(16777238,167846249,26,0x5cb89061484e893a1479c1c),(16777238,201400681,29,0x5882e44b9226623c18f0a1c),(16777238,402727273,30,0x1620d2952ab963e20f99788bb12ae4ee76525e15c3078e1688512624c8caa54aae35aa9e12ae4ed57275b956c50b96268890a522d091126613a24e851a),(16777238,234889577,20,0x588532e41a35d31f107dab4c9c25c9ae1ea85893cd0b342a3853024c0890a34a74b38bc42ebeb8587612fee161d84f8f1cf0f221449a16787508922d0ab4207120c),(16777238,436216169,10,0x52a506944b57268198570e3c31a142c258912642850a54a756b267e1fab593c27f5ae73f0b70e5c7ba3c5989554389a418a85a112508b82069112),(16777238,469770601,9,0x1468c2b346b2caa68612d59e7534309e6e7db962ed0a153a299122642851a14657b62a9e1f76b0ec3eed63d84f17f6c553c2dcb9f1ca45a214906322ce4e95284c9382065091),(16777238,234946921,21,0x44b952e4f758307c33dd60b1f08b5c28707fed758c23e7cf7982c7c22d6890eb072d1e367eec183e10ef873f1ef469f9f056891adc3ff3e26e1c7b726d893522dcf973c58ecff787d5c33db872e7efdee349cfc2dc3962fef0fab86b4ae339d2c2dc98b44289372cdc3973e3de1e583960d7874e0cb9320ccb95ebbcc263e126a45876859a977a7cf0e5a3c4b52234ea418d0e14),(16777238,436273513,12,0x42956a5419b51d2f13e3e5b36122f0e99b05e12c58f883b52ec49953a46a3cc2a5e17d854bc27ed6152f09dd9e60bc39b091785b933e5cacfaac2a58f84a876c5df1f2c8488916b06ae1e78756a906f4eced9ccc2b46b70e3cfcfcea38bc22fee333b09fe33b55c3c676bb85f9f3a3d60d1c264cdce7c5c666178578e0e3c5def73c47d60e1ad4ea112459132a5dd1e6458d12a56a95cc2c9e1ba7798c2dc3b73e5c9d2b98593c374f89b872e4c7ae1c78b569eb0f883f1756b611ea85cf9edc39fe2ead6c23d50b2e59d1e5438d222429214),(16777238,2315321705,30,0x5884e893a146a23c28f061c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(16777238,2550202729,30,0x1620d2955eab6285b37974b0b62c5c72214498937275895232a7cd5c30756f1e5615c3878a522dc9d5235091126613a24e851a),(16777238,235405673,12,0x152a5c83532c6d430b2245968d12758912a42850a9524cdbfc000cc0c01cc000d8db872efaca9785b973e3c5a214b073c3c844ac1af0e962a488b82071214),(16777238,436732265,10,0x14a95a893e7cfb96307c2dcb87167e7dd4bc5e152245cfba958bc2a448bdee587c21eafb74e6e16e1d08922fceb72a5cf8db9e58cc3fdcf1984bd5b9654cc255f9d7e5cfc1ab74f8aeade2b0af161df9f2eb4eb12a456891a3d70e1879a142c42852a13a656b226e1add591c277ead64709fd6b44dc3ad6ea385f9f3a5d50b422468f68548a418a873a3c58a382069112),(16777238,236978537,28,0x112850a93a4e6b225e1ce7c5c000cc0c018d110d8d79f0ef0e97644c58f7878b2c1cb06a21484491243294e9bed871b846bc3b368dfda75cec3b567138578b0e5fdace270af167c9a12226ffbb587612ebcf8d787478e787910a24d0b241851c10),(16777238,438305129,10,0x14a941a5a629a185a142c258912642850a52694eae7593c35ce79b86b9dd3f09d6e7cbd6b263e16e5c38f7478b2a1c349aa169062112508b82069112),(16777238,471859561,25,0x41a5126fb9e06e11a52a4bbfee6f9784f8bbfee6fad84fcacee9cbc39dc58f8438b5c38f0f2c90a0c727624df73c0dc234a5497997885e73e2932960e1b8178e5e345b73e1c7b63c5921418e4e974428931264685099466d6a26761dab513c27b6ad43b0ed3e2dab794c2bcf873c5c7b93ac8b13522c7291a9061444289212225c10),(16777238,503316841,9,0x1428d0a32afbec267613f5b099d847ecc264e1dac613c234f0e98c2671786a9d84f0af0e3c7291a2efceda760ec2387ed3bcc613cdcfb53adc397483110a6458a94264a151a5c695a184b3428567cfe2cad3c2b060e1a98f883f15ce9e1e2b4c7c21cb93a34b8d2b430966850ad69e2ae7c5538ad3270f15a65615e3969d1a906373e51b966e54397263e64fe10307c21d21418a872b1ea468b1546257afef0a8f84ff16aa3e15a34e87953f8cc91f087cedac9c23d60d1dc66a99878cea5708ee33b4bc3c676bb85f9f1e7548d165c62214c8b1560519132441091),(16777238,2382365033,12,0x152e548372a4279d40cc2b870a6448b1e5a344b12254e90a1424d49b53ef732f09678787ac1cc499578745ac1a8852112488b82071214),(16777238,2583691625,10,0x14a941b54a25cf268615c386342858f096244990a1429499d4bef6b370fdad6ee13ac4a961ee8f2a1c349aa169061442248b82069112),(16777238,503318633,12,0x1620c240c289c35a8590270965c7970f1d5685502b0955a7568f583868a9552bd6f5f549c2b879e3f5ed5491f087acb8f0f3b3f35491f0dae923e13a1f39d5270e76ce4e13adc39fced549c39dae9385f9f3a3cbb22655916583472214484c29352ad7756287c37ac50f84f875a3cecfccd287c39ba50f84e87ce734ac3ae739584eb70e7f3b962b0e773c5617e7cf2d3a3cbb12659895583868a42258122242850a9527cf9b380003981b8198001b19e3a7c3d7cd53c7c36ba78f84e87cdf595c3ee772b84f7d9dab617e78e9f1f3739f1370e3da9d2ec49962ab072c1a8852112488b82021214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(16777238,503324777,9,0x1624449946ba63e20f5ce99386b4c91f0872ed0b1368568d69e2ae7c5c0cc000c01118d0d8d71eaddc47579f0e5da1626d0a8f542c71444485429546557bd52c7c21f39d52f0ceeae5e1cef9cbc27cee77963e10e5ebe73aeae1ce7757c27571e5e7cbaf0e3d9161c55913164aba10270d1a5a5081984b15a1340cc24d58f54385a22429214184214495468d7f6c553c363e99d876b133b09eb2b9d3c23ce9fb13387c365698f84787dac9cec3b595cf847b70e5cab22c4c729165093820a05281821091),(16777238,2650800233,8,0x1061449736934b2308d1737dc0d2308dd70748c2d4a9dcf0448c2d4ab3265c794a9524cf2c7c4dcb87ce73cbc3be658f843e73e26e1cbb1263c5962ab072c1a90a0c2512652a53eb9d33f0eb5ce7e12e3f74cd1f0ef5a63e11edcb8726a85b42a586aa1c5111250305118512651a33eb9d33f0ed5ce7e12e3f74ce1f0ef5a63e11edcb8726a45b42c547291a5092122a06281425c10),(16777238,33625513,6,0x14aa3838693164851112),(16777238,67179945,6,0x152b59b2848897874f38328891c4c59214),(16777238,100668841,6,0x54a8e0e104c59214),(16777238,335549865,18,0x448d5e37c762a32508922bc6af163c7363c7db1768559132c51106),(16777238,100734121,14,0x112146b146bfc89c4616c78fb62e84491685591310d0e162451306),(16777238,335615145,6,0x52ad520d69f3d48d1773d887a61c79b9f12c48952e4d2144c59112),(16777238,369104041,18,0x11a251af1bec113b08e6c78fb62ed0a91644ca322059106),(16777238,33627433,6,0x14aa3838693164851112),(16777238,67181865,6,0x152b59b2844917874f38328891c4c59214),(16777238,268508457,6,0x14ab59b284491746cf383290a1a4c59112),(16777238,100670761,6,0x54a8e0e104c59214),(16777238,301997353,6,0x52a4e0d104c59112),(16777238,335551785,18,0x448d1a31c3e26c787578cbc71f68559131e1db172c51106),(16777238,33641769,6,0x14aa3838693164851112),(16777238,67196201,6,0x152b59b2848897874f38328891c4c59214),(16777238,100685097,6,0x54a8e0e104c59214),(16777238,335566121,18,0x448d62351aff60f8f85c9d726cfb12a459136c5c3b63c64b302051106),(16777238,34149673,6,0x152938348891c4c59214),(16777238,67704105,6,0x152b59b2848897874f38328891c4c59214),(16777238,269030697,6,0x14ab59b284889746cf383290a1a4c59112),(16777238,37819689,30,0x11a342b111e1438e8d120e3a7cf9f752697854891a2cfa60f5ebdd3aa9e16244a93b54f2ba74f09334fcd9f4851112ba7c45d3071e98706),(16777238,71374121,27,0x162cd942444c49f5ebe995d3e12a4ee9db5f0ff95d3e1265c7cf7a35f8f3e8893c3c987260e19e143a720b922e4499),(16777238,100734249,6,0x152b52a93d30e6e7ca93ad74f88f261c3d3072e8891c4851316),(16777238,2181109033,6,0x14aa3838693164851112),(16777238,335615273,6,0x56a5527a61cdcf95275ae9f11e4c387a60e5d2144449316),(16777238,2214663465,6,0x152b59b2848897874f38328891c4c59214),(16777238,101193001,6,0x54a8e0e104c59214),(16777238,302519593,6,0x52a4e0d104449316),(16777238,336074025,7,0x46851a251fb0387c245a156c5db1e28c88162439306),(16777238,104863017,6,0x50b9527dc9ef469d3e56e7b15c7e74f8f3ce0e10444930e4c1d214),(16777238,339744041,6,0x1420d9b3264d7d739d7c25d895624c68b3a6c8d9b3468cf9eec59fcae9d0c23ca933a6d09112987260ee0c904851112),(16777238,369104169,22,0x42891a37cc1c3e16c787362e1ca322049306),(16777238,2248152361,6,0x54a8e0e104c59214),(16777238,2483033385,18,0x11a2468df1d8a8fd81c3e122c89b62e3c38e6c78a322059106),(16777238,100736041,6,0x152b52a93d30e6e7ca93ad74f88f261c3d3072e8891c4851316),(16777238,302062633,6,0x14ab52a93d30e6e7ca93ad74f88f261c3d3072e90a1a4449316),(16777238,335617065,6,0x56a5527a61cdcf95275ae9f11e4c387a60e5d2144449316),(16777238,369105961,6,0x142b5283531a27430a60e544b1224cbb81098b104851112),(16777238,100750377,6,0x54ad5a954c67795c2983bc3adcfb122549973c8891c4851316),(16777238,335631401,6,0x56a5520d69f3d48d173bd8879e6e7d30712c4895265d2144c59112),(16777238,369120297,6,0x142b5283531a27430a60e544b1224cbb81098b104851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(16777238,101258281,7,0x428d1231c3e2b96ba70f8578d3abcf8f6c79a1c6c5cb141c49306),(16777238,302584873,7,0x46851231c3e2b55b670f8578b36bcf8f6c7991a6c5cb142439306),(16777238,336139305,7,0x10a3448c70f8afd6d9c3e136bc5af3e3db176c78b141c49306),(16777238,104928297,6,0x5cb13ee78b230a9122c45cf62b8fce9f1e7a4c9833eafb39a5e12fe9b88a9f9ef4f9daf5d89526bcfcebe2d2e9d7c2572ba72f0b3364d79f2f74ef1b8579f7874f0f22345d1a73e7a91a2f4ba89f08f2e56acf9ea468bcaea27c23cbe99634612a4d09112e041c485130e4c1d112),(16777238,339809321,8,0x106cc9b32631a5903e10f3d30e4c1c3226964617a55d933f1abd762549cedae461664cb865e1d79f1e34e8b36468d99f668cfdedac7c21db972a74fa91b66daf11d52347a9166c9a12225c19),(16777238,369169449,18,0x46891a8c6f91387c2d8f0e22d0ab226d8b872859106),(16777238,2248217641,7,0x11a242a31be44e1f08e6c788b42ac89b62e49a1c2859306),(16777238,2483098665,6,0x569f3ee78d2f0a912345dcf621e793164c393074851112),(16777238,369628201,6,0x50ad520e344e86112c48952e983b81098b104851112),(16777238,373298217,6,0x50835e7c9ee75cbc39ceb9784d8b3f3af8a4c95e3459f1e5d895624c8cf9ea468bba89d0c23d09112987260ee04104851112),(16777238,2516587561,6,0x142b5283750f21844b1224cf262c987260ee04104851112),(16777238,34669993,6,0x4ca498b38347130e444920c),(16777238,68224425,25,0x17235cbb19f163e7960d1c9030c82e48b91275c1c),(16777238,101713321,6,0x4ca498b38207130e444920c),(16777238,303039913,6,0x52a4e081a4c59112),(16777238,336594345,6,0x52994a0d9b33e8bd2a7d48b5a3ce9b12c48931ae0c904c5930e4831112),(16777238,370148521,6,0x4ca498b38202130e444920c),(16777238,34671913,6,0x4ca498b38347130e444920c),(16777238,68226345,29,0x5882e48b9126624c9d793167a7c7bc3c3530e0cf061c),(16777238,269552937,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101715241,6,0x4ca498b38207130e444920c),(16777238,303041833,6,0x52a4e081a4c59112),(16777238,336596265,6,0x14a65283667d17a54fa60eb479d12c48931ae0c904c5930e4831112),(16777238,34678057,6,0x4ca498b38347130e4831112),(16777238,68232489,29,0x5882e48b9126625e9d59f971e7dc194449316787930e0cf061c),(16777238,269559081,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101721385,6,0x4ca498b38207130e4831112),(16777238,303047977,6,0x52a4e081a4c59112),(16777238,336602409,6,0x14a941a366ccf9d03c9c23e7bb3eac78b3674a8962449b832413164c39307444920c),(16777238,34686249,6,0x14ae4cb94abd77a54fcfda778bc22ffda77b08f7e7cba60ee8d933a34f3838693164831112),(16777238,68240681,27,0x162cd942444c4a55a8c19ffdb39f847a60ef46892acc8bf3e5de1e26889262c19e0c3a720b922e4499),(16777238,269567273,27,0x162152933eb573e22e3c4bb16e8f3b3e4d3164c1c33a246a0b922e4499),(16777238,101729577,6,0x14a65283727d7b8fcf177a54fad1e7548b12c48931ae0e104c593074831112),(16777238,303056169,6,0x52a4e081a4c59112),(16777238,336610601,6,0x52a506cd9a33e7a91a2e7bd1aec59f9db40fc2fcfab163ca9b3a2589126e0c904c593074831112),(16777238,101778729,6,0x4c994a0d7e359cdc33b59f10f7878e9762548cfe2b9d3c3c573a786b9f11b2e3d48b42444931a9839c4c3920c4c59112),(16777238,2182153513,6,0x4ca498b38347130e444920c),(16777238,336659753,6,0x132941b35d895665cdb13246cd99ea45ad1e74da122a4c894c1c98d4c591124c3920c),(16777238,2215707945,6,0x5299320d9af6599b2ec4a9d23668bd2a750911235c1938987260e4d1124c5920c),(16777238,102237481,6,0x4ca498b2224e081c4c3920c),(16777238,303564073,18,0x46b0c88323459106),(16777238,337118505,6,0x529906cd7d675cdc3acf887976254e91b33d48b5a3cea122253071ae0c904c591124c3920c),(16777238,103810345,6,0x4ca498b38207130e444920c),(16777238,305136937,6,0x52a4e081a4c59112),(16777238,338691369,6,0x52994a0d99ea45ad1e744b1224c6a60ee0c904c591124c3920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(16777238,105907497,6,0x4ca13294fafaceb9b8759f11d666cb8f9fed2697845f73a66e1f6b9cdc26fdd67370975e2c7bd3a7d895263508922e081c4c39307444920c),(16777238,307234089,6,0x4c8342d4fab5ab88aad3b5cf88b8f522cdb834404d2a4c4990a53ebeb3ae6e1d67c47599b2e3e5f73a66e1ef59d3c277bd67370bf3a5c7f65e25e3c5bb367d89526e081a422488d4c393074831112),(16777238,340788521,6,0x132858a4c499942248c19366beb9cebe12ec4a9b624c5919f66cad3a6c7a91684889706480d4c39307444920c),(16777238,370148649,6,0x52994a0cfe2b9d0c23d48b4c1c4b1224c6904c5930e4831112),(16777238,2249196841,6,0x4ca498b38207130e444920c),(16777238,2450523433,6,0x52a4e081a4c59112),(16777238,2484077865,6,0x4ca54a0d19f5ce81f84795522c4b1224dc192098b0d4c393074831112),(16777238,370150441,6,0x4ca498b38202130e444920c),(16777238,370156585,6,0x4ca498b38202130e4831112),(16777238,370164777,6,0x14a44ca55f1553430959fdce9a186b9d0370bf3a6db953f5ce9a186b9f11b1e5d48b4c1c98d42444b810413164831112),(16777238,2517632041,6,0x4ca498b38202130e444920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
    · refine ⟨_,_,_,Pair26.work32790,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work16777238,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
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
