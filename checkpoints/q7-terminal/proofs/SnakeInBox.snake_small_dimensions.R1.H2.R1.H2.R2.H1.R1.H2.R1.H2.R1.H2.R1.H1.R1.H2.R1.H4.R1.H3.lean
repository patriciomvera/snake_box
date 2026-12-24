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
def ids134217750 : List Nat := [34081257, 2148010473, 100665833, 2181040617, 101188073, 2181562857, 2248147433, 34089193, 67643625, 2148018409, 100673769, 2181048553, 2214602985, 101189865, 302516457, 2181564649, 2416445673, 102762729, 2183137513, 2216691945, 369101033, 2248149225, 2449475817, 2248155369, 2516582633, 34089321, 67643753, 2148018537, 100673897, 2181048681, 2214603113, 34146665, 2148075881, 100731241, 2181106025, 36178281, 69732713, 2150107497, 101189993, 302516585, 2181564777, 2416445801, 102762857, 2183137641, 2216692073, 369101161, 2248149353, 2449475945, 101196137, 2181570921, 2215125353, 2248155497, 2248212841, 103285097, 2183659881, 2217214313, 369623401, 2248671593, 2449998185, 2250244457, 2516582761, 34105449, 2148034665, 100690025, 2181064809, 36186217, 69740649, 2150115433, 38283369, 2152212585, 101197929, 302524521, 2181572713, 336078953, 2215127145, 2416453737, 102770793, 2183145577, 2216700009, 104867945, 2185242729, 2218797161, 369109097, 2248157289, 2449483881, 2483038313, 369625193, 2449999977, 106956905, 2187331689, 371198057, 2250246249, 2451572841, 2485127273, 2516584553, 2248171625, 2250252393, 2252349545, 2516590697, 34081513, 67635945, 2148010729, 100666089, 2181040873, 2214595305, 101188329, 2181563113, 2215117545, 2248147689, 34081641, 67636073, 2148010857, 100666217, 2181041001, 2214595433, 101188457, 2181563241, 2215117673, 2248147817, 34089577, 67644009, 2148018793, 100674153, 2181048937, 2214603369, 34097769, 67652201, 2148026985, 100682345, 2181057129, 2214611561, 34146921, 67701353, 2148076137, 100731497, 2181106281, 2214660713, 36178537, 69732969, 2150107753, 38275689, 71830121, 2152204905, 101190249, 302516841, 2181565033, 336071273, 2215119465, 2416446057, 102763113, 2183137897, 2216692329, 104860265, 2185235049, 2218789481, 369101417, 2248149609, 2449476201, 2483030633, 101196393, 2181571177, 2215125609, 2248155753, 101204585, 2181579369, 2215133801, 2248163945, 101253737, 2181628521, 2215182953, 2248213097, 103285353, 2183660137, 2217214569, 105382505, 2185757289, 2219311721, 369623657, 2248671849, 2449998441, 2483552873, 2250244713, 2252341865, 2516583017, 34085097, 2148014313, 100669673, 2181044457, 101191913, 2181566697, 2248151273, 34085225, 2148014441, 100669801, 2181044585, 101192041, 2181566825, 2248151401, 34093161, 67647593, 2148022377, 100677737, 2181052521, 2214606953, 34150505, 2148079721, 100735081, 2181109865, 36182121, 69736553, 2150111337, 101193833, 302520425, 2181568617, 2416449641, 102766697, 2183141481, 2216695913, 369105001, 2248153193, 2449479785, 101199977, 2181574761, 2215129193, 2248159337, 101257321, 2181632105, 2248216681, 103288937, 2183663721, 2217218153, 369627241, 2248675433, 2450002025, 2250248297, 2516586601, 34113769, 2148042985, 100698345, 2181073129, 101220585, 2181595369, 2248179945, 34113897, 2148043113, 100698473, 2181073257, 101220713, 2181595497, 2248180073, 34121833, 67676265, 2148051049, 100706409, 2181081193, 2214635625, 34179177, 2148108393, 100763753, 2181138537, 36210793, 69765225, 2150140009, 101222505, 302549097, 2181597289, 2416478313, 102795369, 2183170153, 2216724585, 369133673, 2248181865, 2449508457, 101228649, 2181603433, 2215157865, 2248188009, 101285993, 2181660777, 2248245353, 103317609, 2183692393, 2217246825, 369655913, 2248704105, 2450030697, 2250276969, 2516615273, 50858217, 2164787433, 117442793, 2197817577, 2264924393, 50858345, 2164787561, 117442921, 2197817705, 117965161, 2198339945, 2264924521, 50866281, 84420713, 2164795497, 117450857, 2197825641, 2231380073, 117966953, 319293545, 2198341737, 2433222761, 119539817, 2199914601, 2233469033, 385878121, 2264926313, 2466252905, 2264932457, 2533359721, 570951913, 604506345, 2684881129, 637536489, 2717911273, 2751465705, 2785018089, 570952041, 604506473, 2684881257, 637536617, 2717911401, 2751465833, 638058857, 2718433641, 2751988073, 2785018217, 570959977, 604514409, 2684889193, 637544553, 2717919337, 2751473769, 570968169, 604522601, 2684897385, 637552745, 2717927529, 2751481961, 638060649, 839387241, 2718435433, 872941673, 2751989865, 2953316457, 639633513, 2720008297, 2753562729, 641730665, 2722105449, 2755659881, 905971817, 2785020009, 2986346601, 3019901033, 2785026153, 2785034345, 3053453417, 34086057, 67640489, 2148015273, 100670633, 2181045417, 2214599849, 101192873, 2181567657, 2215122089, 2248152233, 34086185, 67640617, 2148015401, 100670761, 2181045545, 2214599977, 101193001, 2181567785, 2215122217, 2248152361, 34094121, 67648553, 2148023337, 100678697, 2181053481, 2214607913, 34102313, 67656745, 2148031529, 100686889, 2181061673, 2214616105, 34151465, 67705897, 2148080681, 100736041, 2181110825, 2214665257, 36183081, 69737513, 2150112297, 38280233, 71834665, 2152209449, 101194793, 302521385, 2181569577, 336075817, 2215124009, 2416450601, 102767657, 2183142441, 2216696873, 104864809, 2185239593, 2218794025, 369105961, 2248154153, 2449480745, 2483035177, 101200937, 2181575721, 2215130153, 2248160297, 101209129, 2181583913, 2215138345, 2248168489, 101258281, 2181633065, 2215187497, 2248217641, 103289897, 2183664681, 2217219113, 105387049, 2185761833, 2219316265, 369628201, 2248676393, 2450002985, 2483557417, 2250249257, 2252346409, 2516587561, 35130537, 68684969, 2149059753, 101715113, 2182089897, 2215644329, 102237353, 2182612137, 2216166569, 2249196713, 35130665, 68685097, 2149059881, 101715241, 2182090025, 2215644457, 102237481, 2182612265, 2216166697, 2249196841, 35138601, 68693033, 2149067817, 101723177, 2182097961, 2215652393, 35146793, 68701225, 2149076009, 101731369, 2182106153, 2215660585, 35195945, 68750377, 2149125161, 101780521, 2182155305, 2215709737, 37227561, 70781993, 2151156777, 39324713, 72879145, 2153253929, 102239273, 303565865, 2182614057, 337120297, 2216168489, 2417495081, 103812137, 2184186921, 2217741353, 105909289, 2186284073, 2219838505, 370150441, 2249198633, 2450525225, 2484079657, 102245417, 2182620201, 2216174633, 2249204777, 102253609, 2182628393, 2216182825, 2249212969, 102302761, 2182677545, 2216231977, 2249262121, 104334377, 2184709161, 2218263593, 106431529, 2186806313, 2220360745, 370672681, 2249720873, 2451047465, 2484601897, 2251293737, 2253390889, 2517632041, 34082529, 2148011745, 100667105, 2181041889, 101189345, 2181564129, 2248148705, 34082657, 2148011873, 100667233, 2181042017, 101189473, 2181564257, 2248148833, 34090593, 67645025, 2148019809, 100675169, 2181049953, 2214604385, 34147937, 2148077153, 100732513, 2181107297, 36179553, 69733985, 2150108769, 101191265, 302517857, 2181566049, 2416447073, 102764129, 2183138913, 2216693345, 369102433, 2248150625, 2449477217, 101197409, 2181572193, 2215126625, 2248156769, 101254753, 2181629537, 2248214113, 103286369, 2183661153, 2217215585, 369624673, 2248672865, 2449999457, 2250245729, 2516584033, 34343649, 2148272865, 100928225, 2181303009, 2214857441, 2248409825, 34343777, 67898209, 2148272993, 100928353, 2181303137, 2214857569, 101450593, 2181825377, 2215379809, 2248409953, 34351713, 67906145, 2148280929, 100936289, 2181311073, 2214865505, 34359905, 67914337, 2148289121, 100944481, 2181319265, 2214873697, 101452385, 302778977, 2181827169, 2416708193, 103025249, 2183400033, 2216954465, 105122401, 2185497185, 2219051617, 369363553, 2248411745, 2449738337, 2483292769, 2248417889, 2248426081, 2516845153]
def ts134217750 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1529451041471011278576686140956149044131415009773801504, 1530900852477531365737186836795318132733217603450245376, 1529451041470651589138000817434821166173696549439606816]
def K134217750_4_0L : List (List N) := [[0, 3, 5, 6]]
def K134217750_4_0R : List Nat := [0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 0, 3, 3, 3, 1, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 3, 2, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 2, 1, 1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2, 2, 2, 2, 3, 0, 3, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 1, 3, 1, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_4_0 : Block ids134217750 ts134217750 (K134217750_4_0L.flatMap fun l => Pool134217750_15L.map (l ++ ·)) K134217750_4_0R := by decide +kernel
def K134217750_5_0L : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10]]
def K134217750_5_0R : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_0 : Block ids134217750 ts134217750 (K134217750_5_0L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_0R := by decide +kernel
def K134217750_5_2L : List (List N) := [[0, 3, 5, 6, 12], [0, 3, 5, 6, 15]]
def K134217750_5_2R : List Nat := [0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_2 : Block ids134217750 ts134217750 (K134217750_5_2L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_2R := by decide +kernel
def K134217750_5_4L : List (List N) := [[0, 3, 5, 6, 17], [0, 3, 5, 6, 18]]
def K134217750_5_4R : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_4 : Block ids134217750 ts134217750 (K134217750_5_4L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_4R := by decide +kernel
def K134217750_5_6L : List (List N) := [[0, 3, 5, 6, 20], [0, 3, 5, 6, 23]]
def K134217750_5_6R : List Nat := [2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_6 : Block ids134217750 ts134217750 (K134217750_5_6L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_6R := by decide +kernel
def K134217750_5_8L : List (List N) := [[0, 3, 5, 6, 24], [0, 3, 5, 6, 29]]
def K134217750_5_8R : List Nat := [2, 3, 3, 1, 0, 1, 3, 2, 3, 3, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 0, 3, 3, 3, 1, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_8 : Block ids134217750 ts134217750 (K134217750_5_8L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_8R := by decide +kernel
def K134217750_5_10L : List (List N) := [[0, 3, 5, 6, 30], [0, 3, 5, 10, 12]]
def K134217750_5_10R : List Nat := [3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_10 : Block ids134217750 ts134217750 (K134217750_5_10L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_10R := by decide +kernel
def K134217750_5_12L : List (List N) := [[0, 3, 5, 10, 20], [0, 3, 5, 12, 18]]
def K134217750_5_12R : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_12 : Block ids134217750 ts134217750 (K134217750_5_12L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_12R := by decide +kernel
def K134217750_5_14L : List (List N) := [[0, 3, 5, 18, 20], [0, 3, 6, 9, 12]]
def K134217750_5_14R : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_14 : Block ids134217750 ts134217750 (K134217750_5_14L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_14R := by decide +kernel
def K134217750_5_16L : List (List N) := [[0, 3, 6, 9, 20], [0, 3, 6, 12, 17]]
def K134217750_5_16R : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_16 : Block ids134217750 ts134217750 (K134217750_5_16L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_16R := by decide +kernel
def K134217750_5_18L : List (List N) := [[0, 3, 6, 17, 20], [0, 5, 6, 9, 10]]
def K134217750_5_18R : List Nat := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_18 : Block ids134217750 ts134217750 (K134217750_5_18L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_18R := by decide +kernel
def K134217750_5_20L : List (List N) := [[0, 5, 6, 9, 18], [0, 5, 6, 10, 17]]
def K134217750_5_20R : List Nat := [0, 3, 3, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_20 : Block ids134217750 ts134217750 (K134217750_5_20L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_20R := by decide +kernel
def K134217750_5_22L : List (List N) := [[0, 5, 6, 17, 18]]
def K134217750_5_22R : List Nat := [2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K134217750_5_22 : Block ids134217750 ts134217750 (K134217750_5_22L.flatMap fun l => Pool134217750_14L.map (l ++ ·)) K134217750_5_22R := by decide +kernel
def refs134217750 := K134217750_4_0R ++ K134217750_5_0R ++ K134217750_5_2R ++ K134217750_5_4R ++ K134217750_5_6R ++ K134217750_5_8R ++ K134217750_5_10R ++ K134217750_5_12R ++ K134217750_5_14R ++ K134217750_5_16R ++ K134217750_5_18R ++ K134217750_5_20R ++ K134217750_5_22R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work134217750 : certified 134217750 4 ids134217750 ts134217750 refs134217750 := by
  have l4 : Pool134217750_04L = K134217750_4_0L := by decide +kernel
  have l5 : Pool134217750_05L = K134217750_5_0L ++ K134217750_5_2L ++ K134217750_5_4L ++ K134217750_5_6L ++ K134217750_5_8L ++ K134217750_5_10L ++ K134217750_5_12L ++ K134217750_5_14L ++ K134217750_5_16L ++ K134217750_5_18L ++ K134217750_5_20L ++ K134217750_5_22L := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids134217750 ts134217750 (menu 134217750 4) refs134217750
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool134217750_04,Pool134217750_05,Pool134217750_14,Pool134217750_15,l4,l5,List.flatMap_append,refs134217750,List.append_assoc]
  exact (combine K134217750_4_0 (combine K134217750_5_0 (combine K134217750_5_2 (combine K134217750_5_4 (combine K134217750_5_6 (combine K134217750_5_8 (combine K134217750_5_10 (combine K134217750_5_12 (combine K134217750_5_14 (combine K134217750_5_16 (combine K134217750_5_18 (combine K134217750_5_20 K134217750_5_22))))))))))))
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
def K24585_4_0L : List (List N) := [[5, 6, 12, 15], [5, 10, 12, 15]]
def K24585_4_0R : List Nat := [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 3, 1, 3, 1, 1, 1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, 0, 3, 0, 0, 0, 3, 3, 0, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 4, 4, 2, 5, 2, 2, 5, 5, 2, 5, 2, 2, 2, 2, 2, 2, 2, 5, 4, 1, 1, 1, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 1, 1, 4, 4, 4, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 4, 4, 5, 4, 4, 5, 5, 4, 4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_4_0 : Block ids24585 ts24585 (K24585_4_0L.flatMap fun l => Pool24585_15L.map (l ++ ·)) K24585_4_0R := by decide +kernel
def K24585_4_2L : List (List N) := [[5, 12, 15, 30], [6, 9, 12, 15]]
def K24585_4_2R : List Nat := [2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 6, 0, 0, 7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 3, 3, 6, 6, 6, 3, 7, 3, 3, 3, 3, 3, 3, 3, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 0, 0, 7, 7, 0, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 0, 0, 3, 0, 0, 0, 3, 3, 0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_4_2 : Block ids24585 ts24585 (K24585_4_2L.flatMap fun l => Pool24585_15L.map (l ++ ·)) K24585_4_2R := by decide +kernel
def K24585_4_4L : List (List N) := [[6, 12, 15, 29], [9, 10, 12, 15]]
def K24585_4_4R : List Nat := [0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 3, 0, 4, 7, 4, 7, 7, 4, 7, 4, 4, 7, 4, 4, 7, 7, 7, 5, 7, 5, 7, 7, 4, 6, 4, 6, 4, 4, 4, 7, 4, 4, 6, 4, 6, 4, 4, 4, 7, 7, 7, 5, 7, 5, 7, 7, 4, 7, 7, 4, 7, 4, 4, 7, 4, 6, 4, 6, 4, 4, 4, 7, 7, 5, 7, 5, 7, 7, 7, 4, 7, 4, 4, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 4, 4, 5, 4, 4, 5, 5, 4, 4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_4_4 : Block ids24585 ts24585 (K24585_4_4L.flatMap fun l => Pool24585_15L.map (l ++ ·)) K24585_4_4R := by decide +kernel
def K24585_4_6L : List (List N) := [[9, 12, 15, 30], [10, 12, 15, 29]]
def K24585_4_6R : List Nat := [6, 7, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7, 7, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 7, 6, 7, 4, 5, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 4, 5, 5, 4, 4, 4, 4, 5, 4, 4, 5, 5, 4, 4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_4_6 : Block ids24585 ts24585 (K24585_4_6L.flatMap fun l => Pool24585_15L.map (l ++ ·)) K24585_4_6R := by decide +kernel
def K24585_4_8L : List (List N) := [[12, 15, 29, 30]]
def K24585_4_8R : List Nat := [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 4, 4, 0, 7, 2, 0, 7, 5, 0, 7, 0, 2, 0, 2, 0, 0, 0, 7, 4, 1, 1, 3, 6, 4, 4, 1, 7, 1, 1, 3, 1, 3, 1, 1, 4, 7, 7, 4, 7, 4, 4, 7, 4, 6, 4, 6, 4, 4, 4, 7, 7, 5, 7, 5, 7, 7, 1, 0, 7, 4, 4, 7, 7, 2, 1, 1, 6, 7, 7, 1, 7, 4, 0, 3, 0, 4, 0, 5, 4, 4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_4_8 : Block ids24585 ts24585 (K24585_4_8L.flatMap fun l => Pool24585_15L.map (l ++ ·)) K24585_4_8R := by decide +kernel
def K24585_5_0L : List (List N) := [[5, 6, 9, 10, 12], [5, 6, 9, 10, 15], [5, 6, 9, 12, 15], [5, 6, 9, 12, 30], [5, 6, 9, 15, 30], [5, 6, 10, 12, 15], [5, 6, 10, 12, 29], [5, 6, 10, 15, 29], [5, 6, 12, 15, 17], [5, 6, 12, 15, 18], [5, 6, 12, 15, 20], [5, 6, 12, 15, 23], [5, 6, 12, 15, 24], [5, 6, 12, 15, 27], [5, 6, 12, 15, 29], [5, 6, 12, 15, 30], [5, 6, 12, 29, 30], [5, 6, 15, 29, 30], [5, 9, 10, 12, 15], [5, 9, 10, 12, 30], [5, 9, 10, 15, 30]]
def K24585_5_0R : List Nat := [8, 8, 8, 9, 10, 9, 9, 11, 8, 10, 11, 8, 10, 10, 11, 9, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 13, 10, 13, 13, 11, 12, 10, 11, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 9, 14, 9, 9, 15, 8, 14, 15, 8, 14, 14, 15, 9, 15, 14, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 9, 10, 9, 9, 11, 8, 10, 11, 8, 10, 10, 11, 9, 11, 10, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 12, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 10, 10, 11, 13, 11, 11]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_5_0 : Block ids24585 ts24585 (K24585_5_0L.flatMap fun l => Pool24585_14L.map (l ++ ·)) K24585_5_0R := by decide +kernel
def K24585_5_21L : List (List N) := [[5, 9, 12, 15, 30], [5, 10, 12, 15, 17], [5, 10, 12, 15, 18], [5, 10, 12, 15, 20], [5, 10, 12, 15, 23], [5, 10, 12, 15, 24], [5, 10, 12, 15, 27], [5, 10, 12, 15, 29], [5, 10, 12, 15, 30], [5, 10, 12, 29, 30], [5, 10, 15, 29, 30], [5, 12, 15, 17, 30], [5, 12, 15, 18, 30], [5, 12, 15, 20, 30], [5, 12, 15, 23, 30], [5, 12, 15, 24, 30], [5, 12, 15, 27, 30], [5, 12, 15, 29, 30], [6, 9, 10, 12, 15], [6, 9, 10, 12, 29], [6, 9, 10, 15, 29]]
def K24585_5_21R : List Nat := [10, 11, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 9, 9, 15, 10, 10, 15, 12, 9, 10, 9, 9, 15, 9, 12, 12, 12, 10, 10, 9, 9, 15, 12, 10, 12, 12, 10, 10, 15, 9, 15, 10, 12, 15, 12, 9, 10, 9, 9, 15, 9, 10, 15, 12, 9, 10, 15, 9, 15, 15, 10, 12, 12, 10, 10, 9, 9, 15, 10, 10, 15, 12, 9, 10, 9, 9, 15, 9, 12, 12, 12, 9, 10, 9, 9, 15, 9, 10, 15, 12, 10, 10, 15, 9, 15, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 10, 10, 13, 13, 11, 12, 10, 12, 12, 10, 10, 11, 13, 11, 10, 12, 12, 12, 10, 10, 13, 13, 11, 12, 10, 12, 12, 10, 10, 11, 13, 11, 10, 10, 12, 12, 10, 10, 11, 13, 11, 10, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 8, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 14, 14, 15, 9, 15, 15]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_5_21 : Block ids24585 ts24585 (K24585_5_21L.flatMap fun l => Pool24585_14L.map (l ++ ·)) K24585_5_21R := by decide +kernel
def K24585_5_42L : List (List N) := [[6, 9, 12, 15, 17], [6, 9, 12, 15, 18], [6, 9, 12, 15, 20], [6, 9, 12, 15, 23], [6, 9, 12, 15, 24], [6, 9, 12, 15, 27], [6, 9, 12, 15, 29], [6, 9, 12, 15, 30], [6, 9, 12, 29, 30], [6, 9, 15, 29, 30], [6, 10, 12, 15, 29], [6, 12, 15, 17, 29], [6, 12, 15, 18, 29], [6, 12, 15, 20, 29], [6, 12, 15, 23, 29], [6, 12, 15, 24, 29], [6, 12, 15, 27, 29], [6, 12, 15, 29, 30], [9, 10, 12, 15, 17], [9, 10, 12, 15, 18], [9, 10, 12, 15, 20]]
def K24585_5_42R : List Nat := [8, 11, 8, 13, 14, 11, 13, 11, 11, 8, 8, 8, 14, 14, 11, 13, 11, 8, 8, 8, 8, 14, 14, 13, 13, 11, 8, 14, 8, 8, 14, 14, 11, 13, 11, 14, 8, 11, 8, 13, 14, 13, 13, 11, 13, 14, 11, 8, 13, 14, 11, 13, 11, 11, 8, 11, 8, 13, 14, 11, 13, 11, 11, 8, 8, 8, 14, 14, 11, 13, 11, 8, 8, 8, 8, 13, 14, 13, 13, 11, 8, 14, 11, 8, 14, 14, 11, 13, 11, 11, 8, 8, 8, 9, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 8, 8, 8, 14, 14, 9, 9, 15, 8, 14, 8, 8, 14, 14, 15, 9, 15, 14, 8, 8, 8, 14, 14, 9, 9, 15, 8, 14, 8, 8, 14, 14, 15, 9, 15, 14, 8, 8, 8, 14, 14, 9, 9, 15, 8, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 11, 8, 9, 10, 9, 9, 11, 9]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_5_42 : Block ids24585 ts24585 (K24585_5_42L.flatMap fun l => Pool24585_14L.map (l ++ ·)) K24585_5_42R := by decide +kernel
def K24585_5_63L : List (List N) := [[9, 10, 12, 15, 23], [9, 10, 12, 15, 24], [9, 10, 12, 15, 27], [9, 10, 12, 15, 29], [9, 10, 12, 15, 30], [9, 10, 12, 29, 30], [9, 10, 15, 29, 30], [9, 12, 15, 17, 30], [9, 12, 15, 18, 30], [9, 12, 15, 20, 30], [9, 12, 15, 23, 30], [9, 12, 15, 24, 30], [9, 12, 15, 27, 30], [9, 12, 15, 29, 30], [10, 12, 15, 17, 29], [10, 12, 15, 18, 29], [10, 12, 15, 20, 29], [10, 12, 15, 23, 29], [10, 12, 15, 24, 29], [10, 12, 15, 27, 29], [10, 12, 15, 29, 30]]
def K24585_5_63R : List Nat := [10, 11, 8, 9, 10, 11, 9, 11, 11, 8, 11, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 9, 10, 11, 9, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 8, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 10, 10, 11, 9, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 11, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 13, 10, 11, 13, 11, 11, 12, 11, 12, 13, 10, 13, 13, 11, 13, 10, 11, 12, 13, 10, 11, 13, 11, 11, 10, 11, 12, 13, 10, 11, 13, 11, 11, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 15, 8, 9, 14, 9, 9, 15, 9, 8, 15, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 9, 14, 15, 9, 15, 15, 8, 15, 8, 9, 14, 9, 9, 15, 9, 14, 15, 8, 9, 14, 15, 9, 15, 15, 8, 15, 8, 9, 14, 9, 9, 15, 9]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_5_63 : Block ids24585 ts24585 (K24585_5_63L.flatMap fun l => Pool24585_14L.map (l ++ ·)) K24585_5_63R := by decide +kernel
def K24585_5_84L : List (List N) := [[12, 15, 17, 29, 30], [12, 15, 18, 29, 30], [12, 15, 20, 29, 30], [12, 15, 23, 29, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
def K24585_5_84R : List Nat := [10, 11, 12, 10, 10, 11, 13, 11, 10, 8, 8, 8, 9, 14, 9, 9, 15, 8, 8, 8, 8, 10, 10, 9, 9, 11, 8, 10, 8, 8, 10, 10, 11, 9, 11, 10, 8, 11, 8, 9, 10, 9, 9, 11, 9, 10, 11, 8, 9, 10, 11, 9, 11, 11]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem K24585_5_84 : Block ids24585 ts24585 (K24585_5_84L.flatMap fun l => Pool24585_14L.map (l ++ ·)) K24585_5_84R := by decide +kernel
def refs24585 := K24585_4_0R ++ K24585_4_2R ++ K24585_4_4R ++ K24585_4_6R ++ K24585_4_8R ++ K24585_5_0R ++ K24585_5_21R ++ K24585_5_42R ++ K24585_5_63R ++ K24585_5_84R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work24585 : certified 24585 4 ids24585 ts24585 refs24585 := by
  have l4 : Pool24585_04L = K24585_4_0L ++ K24585_4_2L ++ K24585_4_4L ++ K24585_4_6L ++ K24585_4_8L := by decide +kernel
  have l5 : Pool24585_05L = K24585_5_0L ++ K24585_5_21L ++ K24585_5_42L ++ K24585_5_63L ++ K24585_5_84L := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids24585 ts24585 (menu 24585 4) refs24585
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool24585_04,Pool24585_05,Pool24585_14,Pool24585_15,l4,l5,List.flatMap_append,refs24585,List.append_assoc]
  exact (combine K24585_4_0 (combine K24585_4_2 (combine K24585_4_4 (combine K24585_4_6 (combine K24585_4_8 (combine K24585_5_0 (combine K24585_5_21 (combine K24585_5_42 (combine K24585_5_63 K24585_5_84)))))))))
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids134217750.map (fun h => (134217750,h)) ++ ids24585.map (fun h => (24585,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(134217750,34081257,26,0x10afdebd538daa5f0943838bba3cc8b3220e8c12bf7af50685325903f0b42840e161ee8f2a1ce8c222429d9f),(134217750,2148010473,24,0x5b84e893a146a0b922e4499),(134217750,100665833,23,0x5b830a851a4d0b152912a546e58af08623952a372c56fbc3cf0eac1a70c0cbb7b579d5f09e3ad0e342cd0a9420284b324cc893b97120c29126d1a53910a24dcb1542444ac1cb068ca34b6d735f09268588b42a50e3f1efcf3f3aec99f),(134217750,2181040617,30,0x5ba50a95a88f308158570e78706186245a142028b54a3636c1e6309868719972a519166441991244e13a14e891a),(134217750,101188073,20,0x13265fbf6e938d2f0aa14a448b3c765cba1469342c54c5caafcb9eacfcbbf3c75a166854822248488a12ec59fb6bc5af3e3c70da34b8c12470e0c248e13049a1622d0ab4207120c),(134217750,2181562857,24,0x5b852ad54c1e612c2d8b241852a322cc0a1088f0a2c1870f0e254a0d48969e1e187189560508ab1241112142e13a24e851a),(134217750,2248147433,12,0x152a54a6b2a9a185b9726c89166244a909306154a93673c3c77ddd53f0ef6ac7e17878efdee67e16c79a9d2e3cb15a8c8b312ac0c10254a6d2a7ababa184b967860eb12a41112563c53b26445cf9559e5138450fa30a8d39db3cba185e183c5d9162a4883b26ac7ab142d09112b072c1a71214),(134217750,34089193,10,0x16ed5299bdf72d8521418f8e3f1efcbbe1c58f1fbf7afde8942e5903f090746150818d0a1c2e587aa1ce8f3b3e69112),(134217750,67643625,9,0x5bb346cd1a992caa1859122cd0a1030f4e3f2e54e9fbf7efcc9571f8850c90b852e18387973ce4c2910e4ebb3e65091),(134217750,2148018409,24,0x5b84e893a146a0b922e4499),(134217750,100673769,28,0x112553a56e9d2fbd58ac2fcebe3c58bb12a7d0892046fdf7874f56b963cac25ae3f11e1eecf93444852c1cb040ca34abe0ba48e12ecc992685908922d0ab42090614),(134217750,2181048553,22,0x42a56a95a89068610270895021e1c1861891685081e274e953a9c2eb2185d1e38e8c176255a142045d93342adb226c8d12),(134217750,2214602985,9,0x1468d9a36623ac204e15021e1c1875a142a61912204e9d1912aa322cb0e0e485062214a4439304093b2665091),(134217750,101189865,28,0x1128d291824891844221449a1642248b42ad0814932a8508144e1208890a583909112b06ac1090a0c),(134217750,302516457,30,0x5b953652c1033dbce370ac1834752ab49a1029eeeb2b85a142af8716444853f3afcbbf1e7e13a24e851a),(134217750,2181564649,10,0x52b54ad4479b60ac2b872810f0e0c3cd0a16304265ca15b8c96430962071214747862a1ce8c2a1069112),(134217750,2416445673,24,0x5b84e893a146a0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(134217750,102762729,28,0x44a54706d2470c8c12448c2210893e46fdf7874f332eecfb3224d10a24d0b3420524caa742840a27090268890a583909112b06ac1090a0c),(134217750,2183137513,10,0x52a56a95ac564d0c3131a18430a810f0e0c2e79a142c61891204e9d29126e3a3c90a2c383462112a843a30408bb2669112),(134217750,2216691945,9,0x14e8ca9946a322c41214587060e523510a5220c92a366cc28931a1c2943a8138568d485062810299123a6083b324d091),(134217750,369101033,15,0x16e0ccbf75af1f84f5a7e23a3215f996d4e9f8445f5c7861d665d91025315085c3050e997e15f665c92e147872910b4ead18344c2a57e64cba978fc23445c7e2beb4e8d18b871e2cccbb120290896648893a74e4cdab5375953f0966240aa428b070c113a52c103178e1a8852112488bf2eec9bf3cfce9f),(134217750,2248149225,28,0x44a34b06d2470b32649a1642248b42ad0814932a86ca270f74144e1268890a583909112b06ac1090a0c),(134217750,2449475817,30,0x5b854a9448343c8158540812b870c68518912058541952a25adb0798c2619166440a2c1838409664510a244e13a14e891a),(134217750,2248155369,12,0x54a9529acaa68616e5c9b224598912a42549a1b289c342840a270904244989a506953e2f5d0c37d0bad85e1e30ac7972cc4a9120ec9ab122d11214b072c1071214),(134217750,2516582633,11,0x41852224ce30a88c23b8c292308d99854c11847614b04611a6181028224ca58386d4a93676ef3a5e13cd4b9de373c8c3be0c1f84c7dee67e16c79a9d2e3cb15a8c8b312ac0c10583960d1090a0c254a4cca54f8bd7430df430be1305cb312a90a0c543958f1a415084448511854664aa34f8bd7430df430be1305d9162aac78e48506291a4148824848ab1425d93),(134217750,34089321,10,0x5aa54ad5b897306158570e18f8e1f3cd0a162062fdebf39f8af50c9640fc241a14381cb961eecfba3ca873a3069112),(134217750,67643753,24,0x16e0d1b346254dd8549c259f9718f4e342854e901366a60eb08e16a54a5462558142111e0c7850e4ebd8307c2f0e0cbc7c4383bf1efcf3f2e75089227e0b912e4899),(134217750,2148018537,24,0x5b84e893a146a0b922e4499),(134217750,100673897,10,0x14e953b74aa7deac56188b060e7e74e3f3cd0a166254f972046fdf9912fbc3a50e5c7e2b8f287c21c62e1c3cf41a1469342c54a44a9c6281384af08623953161027095bef0ebc3cb071c3032eded5e749c278eb438d0b342a508096644bbb3e4d112),(134217750,2181048681,10,0x52b54a0d28969030a270ae1cf0e1e18d0a1612c4890304e9d2a5c52b2185a142ce8f2a1ce8c1042248bb2669112),(134217750,2214603113,29,0x5ba3068d988eb081385e1c186191268508092b52c3ac623149a1638518956241992224e0b912e4899),(134217750,34146665,26,0x42bd7afc4e36a8ec25160c2e38e3a3cc8b3a304af5fbd138cae5b08c6850b0f38e8f2a1ce8c222429d9f),(134217750,2148075881,24,0x5b84e893a146a0b922e4499),(134217750,100731241,17,0x16e153a53699d13708d7e3db877e79f9d6e54b17151264d9afce8f1d3a73f3c3eaa4e370af1e386949b39f9e3b72ad6f74595c258abf2e71f9e7e747d4a972e7d530b616a5ce987c78b155870754b973da58370bf1e78c3d3a5561c58386a4283110a247e157bf7ebdfcae287c2b870f0e78e966255997767c533244d089),(134217750,2181106025,18,0x16e55a836aa4cd9e614c3b62f3184a8d4830a44785160c38604b32ec8b1e1ccc893a97120c2912b549d39f8a0f169e4e113c66e1f85a9d221c7ac1a54bac1c3277dc547611c9061438e8c3a3cc8b32266910a),(134217750,36178281,26,0x10afdebd538daa5f0943838bba3cc8b3220e8c12bf7af5068534c96430b42840e161ee8f2a1ce8c222429d9f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(134217750,69732713,24,0x5bb36509113528cc997b089d8470d4830894a9be4c2d859122d598126858a1088f0a3c1872b4cdef607c23520c7870a6e3e22c1df977e79f8f3a7e0b922e4499),(134217750,2150107497,24,0x5b84e893a146a0b922e4499),(134217750,101189993,20,0x4c997efdf79d6d7c2d8b352a5cf1deef38dc35fdeef370957e5df163d5feeef3b0967e5de957e78ede3e2eef347c2fce970e7efd7aed0b153b76e4ef36be16858f159dd6d7c2d4a9d2ebc3af3e3c70da34b8c12470e0c248e13049a1622d0ab4207120c),(134217750,302516585,30,0x10add2a512aefa2cae12a31a142cfcebf2e41f8f3ee8d0ab72ad54db0612c2520d4f71615c25581412c089030f8b0e7e75f977e3cfba3488512),(134217750,2181564777,10,0x52b54ad4479b60ac2b873c3830f342858c10997121419429342c52256e32590c2586342840e3a30e8f2a1c69112),(134217750,2416445801,24,0x5b84e893a146a0b922e4499),(134217750,102762857,23,0x5b830a252a13265f9d8c4bc38f1a39b1e30d0e16bd3266d8bc6e1db179dc27570f1a38f3438d0b102942a719628612dc2188e54cb1610c25afbc3cf0eac1a70c10485060a12cc8b3244e9d2a573ef745b09c6850816233ae7ded47613971214587060e442893f3afcf3f1eec99f),(134217750,2183137641,10,0x14ad52834ad4479840ac2b873c3830f3428584b12240c13a74a9d2b9c68b2184e3a3cd0a162ee8c1042248bb2669112),(134217750,2216692073,17,0x16e95ca890a0c9b36a7bc4e7e1e373c7c3ef199f84b872c3d60e485067bc526e1583069c726110a24e4eb120664d9b34aa6f83ac6128ccb963b6622c18f0a1d38618901ac4cb3244d089),(134217750,369101161,23,0x5ba34e0cdf67549c290a0c9d7d539d8472214344b70edcb122b3675949c6e11d3bda4d2b08a583860d42248bf1efcf3f3a7e0c289428d26858a98bb7f8d9e4309e1bc6aea184eddbfb3cc15876b1e6308e3c375758270dfd5e758c27968f1a74c342cd0a902943843154ab93ac2184e96ad8bcc2184f372c54c10485060a12ecfb324cc893),(134217750,2248149353,28,0x44a34b06d2470b32649a1642248b42ad0814830aa549beced9f85b54f1f0b72e1c7fdc36b617861a977878e962b51916625581820cc992a5c36815866dcd9e5611ec4abc3a608546255890268890a230a8f0da04e1a3eb6a9384abc3a608546459910264a9d0ed0289c2409a2242909112b072c1a90a0c),(134217750,2449475945,10,0x14a95aa56a23cc205615c3861e6850b186244813a74a97dc2c8616850b3a3ca873a30408bb2669112),(134217750,101196137,20,0x13214b976ee3f3afcf1f1e26fed53c7616c58f57aed0a96aa99d7c2d8b175e1d5891eecf8b256e5d0a349a162a62e567e5ced57e5df9d3cd0b342a410911371f9d5c7879f444950b143a8d2e30491c383092384c12685908922d0ab4207120c),(134217750,2181570921,24,0x5b852ad54c1e612c2d8b14a8c8b30284223c28b061c3c38952835295a88f061e2c7189560508ab1241112142e13a24e851a),(134217750,2215125353,9,0x5bb97120c29468342856ab429ef188a9038e4eb930668c2a352259b2f0e981871a146458a9220ac529322d091),(134217750,2248155497,10,0x16e0cba94a65cfb0616c26171e1cd0e332e5920c28c4a8f62408c4a349a162b56e5cd9e609c278c17995b5750270eaeb04e1305de753270eaf3a4e12eb879e1c75a1c6859a152052854e31409c25784311ca98b081384ad6590289c259e1e5838e182090a0c4244493834a9d289538a56430f17528613df7b4ad85e1d7878c1c18d0a162ec4aaa1cac79022ec9ab122d112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(134217750,2248212841,9,0x5b852a5c499578b5d270bc3075a15395fdc67570ad3ad0e155e1c694a8b0e242831997645878e251264cb973879d530f193a9e16c5cb718bc9e16a5da162a7968f3b56e3cc286e16c58f17758513c3abac2984be4eb09e1d72758c25cb1dc584cec38bcc2784f7b8b06e16a74bb42c56e2e3cb4e8f30386d5acf0f1d99378d5d2709dfb8ac9c2b8f0f1def069587de2b2b08ff78b0dc3ef16578478e9dc6b61d8473c3cb479d1a5eacc9bf56c138478e9ded6c15847fded8c611c35e1e2ef0e986859a153852a54c56553c2dcb962b3eb3ca2708f583960d3890a0c444851385469c498d0e149f5276cf243e13c71b960f52e7d53076130d8f1658707242830b95563d48d24ac53b262d091),(134217750,103285097,20,0x4c99065d271a5e15e3c5cbb6bcf8f542c511b72ee52e3140dc3ee2c1b84c107c58f5ca5bb0b1d85f972d59f9768588187e78ea2242978f3e848a9162470da50654bb7f247138578d7c78f8f1d32fbb3fb5491d84f2b1e3948d16278c12470e0c248e1304510a24d0b34207120c),(134217750,2183659881,10,0x5b834ad44a56ae798330dd4bcc611af0e1e2cac7aa1c3181430408ab122e644a4d0b342050e5ca15b4c9643096207121418e8c3a3ca872a1669112),(134217750,2217214313,9,0x16e151b312a597874e322cac7a91a31814304092b142e644a12a5f0e24761f78d92c279a161e3910a24d0814397287bc62861207121418e4c393aa46a91665091),(134217750,369623401,17,0x4b932edd6fbd58ac259f97a5f7ab1585a142cc48157e7978e7e74f8f1a8890a8552a44bf7efdaf3a6615c3968d1e78edf6c79a9d2e30b159b326f1854ee13a387e149a5e19dc614bd84f2f1c3c6a41852a54897efdfc2d758c2b468f3c76fb63cd4e971858ae0c622862a322cc4ab028c0c10257e7df9f7e979d1f0b52a5c39d1a7950e563c53b3e2d089),(134217750,2248671593,12,0x152a41a9c658a1872c58430986448b096244a90930614d9cf0f1da953def8730fbde0c6131ef7c5d85e183df77c5b85e187878e962b519166255818203c94d9f41112ef8747c2c4a9078603bc3c7558f14445ca9d567fbdaa3e10e55e1d3cac78b9ed9e513847ab162909112b072c1a71214),(134217750,2449998185,10,0x16e0d2b51295ab9e60cc3752f318469e2cc4aab1ea870c6050c1022ac48ba14294997f70b2387ee3547097685478d2c844914830a44e10c55b8c9643096422488c9d32b4ebe283c6ab9b878d711d23c56ba185091121cbb42a347b42c9061420e8c3a3ca872a1669112),(134217750,2250244457,28,0x44a5460ca9739e7138773891f087fbdb0ec2b4e8df78d89c3ef1b59846bc3af0c1e1eccb8e12ec593e30491c2cc9e0c248e1664cc1144289342cd0814930614d9cf0f1da9ef0e23878b5d4709dfb0611c263de2e470bc3af0c1e2d5a75f1719b8be1ced757c274397f78b9ec2f0e9e6459818203c952a5378d1d4309d2d35e1d3041112563c53b26445caa30a7d3e17407c2c8b170e4a73c3c6083b26ac78bb73eb3ca2708f44489ab162909112b072c1a90a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(134217750,2516582761,21,0x41b70aa4a97c4e793878dc91f087f78b15c2b4e8d9d83c9c383048f843e1630ae15a746981e3920c28c8b332ec8812a113843162c204e1c58550c2b4e8d30308526859a10288890a270a8c4a73b67903309eaa75d0c37d480f8438e9db3cc1984f553b0be1bea607c21c7182ec8b2b1ea468c6850812764d58a1626dd289526fbc2a661f78a95c2387f0e985e1e2d74cc23f8a9d5b0f153a5e15c3cf0e3bef14ab867714bc5e13d7d258f843ad1eb071d1bc6739787de339f0b53a3db872e58657e30487c21da97685920c2912a7b830ae1c1d60cc3854eb18471dc29615c3852c178568f5838e8dcf09d8c2dc3972c33063114308851262405a112c4991),(134217750,34105449,10,0x14ad52b56e250c18561502063e387cf342858c10bf7e73f117bf7ef56a4d081439526241853e7563f0b42871b952c74b871eecfba3ce8c2a1069112),(134217750,2148034665,24,0x5b84e893a146a0b922e4499),(134217750,100690025,31,0x53a722454a9ee0c2b85e1d2a718103090a0ca95225458706162b8554918520c29519166255814202110a4224911b97120c29f7b7cf84e51a94b5cef1f09228dcb116e543bf1efcf3f3a5dd93),(134217750,2181064809,30,0x16e942a56a2308185615021e1c1861891685080a2d52c6d83cc613145a1538519166441991244e13a14e891a),(134217750,36186217,24,0x16e15a952a260c289616c5981028f8e2c183841e256a952894306158570e502063e38d0a162079112147e13a24e851a),(134217750,69740649,29,0x16e0c9b33afa8e230ac183a72818a870a30208d1b35b7c96430b4285ab3028c8b12304109112fcf4e9d5b71f116444860a7e7af1f10e0efcbbf1e7e0b922e4499),(134217750,2150115433,24,0x5b84e893a146a0b922e4499),(134217750,38283369,12,0x54a906c658a04e16448d4a84c891ac68609c2e8d0a316a132246940a50604096244a90956ad3c3c6285fcae40fc23dd9f747883a306911214b072c1071214),(134217750,2152212585,24,0x5b84e853a246a0b922e4499),(134217750,101197929,28,0x112550a5430b1585e1e2c620d08144e113538c902b09662548d6ca858ac259e1e304111214b072c10328d291824891844221583692387bc124709f7875e1e3049a1622d0ab42090614),(134217750,302524521,10,0x5aa54ad5b894306158540818f871f3cd0a16206265fbd72c799852142c3dd9f747862a1ca843a3069112),(134217750,2181572713,10,0x52b54ad446d830ac2b872810f0e0c3cd0a16304265ca15b8c96430962071214747862a1ce8c2a1069112),(134217750,336078953,9,0x16ecd1a312cd0c2a4e15020c0c685083f2e54e9fbf7e73f15f90b862e147875f912970e1973c7958570e147838f2ee4c2910e4ebb3e65091),(134217750,2215127145,9,0x51b346cc475b609c2a043c3830eb42854c10997121419568b42052250e31550c2406342854e393ae4c291065091),(134217750,2416453737,24,0x5b84e893a146a0b922e4499),(134217750,102770793,23,0x5b850624ca4d0b3420726526859a1038a870829431a10270904851408182453322cc913b971214191277dede7611c52752a74bef745b090225911214b07242830e3f3afc7bf3cec99f),(134217750,2183145577,10,0x52a56a0c4a4d0b14c68409c290a0c50204986244813a74a452b9c68b2184e3a3c5950e485062112a843a30408bb2669112),(134217750,2216700009,9,0x14e8d1917252c1c7121418e4c10522110a7274c92b346159a1d609c2a04446851e0c38605322440ebb324d091),(134217750,104867945,28,0x44a34b06d2470c8a52448c22110a3e4afdf7878eb32eecfb3244d08922d0ab42052553a56e9f0e20561fbda0ac261f8f7e79f9d2ec4a9f4224811a106840a27089215189562408bb3e4d11214b072c1090a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(134217750,2185242729,18,0x5bb52a0ca8946d6f83cc61665cf343854a0e503048830c8833224e8c8b9f7149184e54485161c18210897479d1822c8832266910a),(134217750,2218797161,9,0x51b3468c2b3950813854083029a1464488153a4e9d1912ae393ab0e0e48506393041488442893b2665091),(134217750,369109097,16,0x5b830a257bf7f6b9e3f0ae1c787de79dc47a7757270dee923e1d5d409c343ac1384c2e3c3c3aa1038e976859a1529c50813868610270985021214182991212c489385128b42ac0894a9069cebe754ec239b877e79f8f7e74b896244aa42831916254e944a7f7b3ad85f9dfaf9d6c239b877e79f8f2e31a142cc4aa1124511214ec99f),(134217750,2248157289,12,0x54a9529f796286126c89166244a909542850db0561ee860ac24c898a7df0815849f0da0561624c8d6fa858ac259e1e304111214b072c1071214),(134217750,2449483881,10,0x14e952a54fee16430b4285d895746083a3c5950e422550834469528312d50c204e130a040c68504b1225883b344d112),(134217750,2483038313,24,0x16e0d9a9ae0eb184a312a7599262408d9a30a8758270a810299122075091124e0b922e4499),(134217750,369625193,16,0x41851264caf5ef1f11f0f7f575b5f09df7bbcdc2fce9f2f7d71e5a7579f1ed0b342a38694e28409c3c508158560e1b4308138686102b0ac1c34c24283224c543948d28a06283020554892b8c50270e34304e130b068e9dc636a1847f18bc8613cb07291aa0c0818564241932af1b544612fc54e9184eb42a3948d4830430305191644289098552249e3240ac3950c1584c2c1c366f195c8611fc64ea184eac1aa87283020616909064cadc6b49184bf14bc4613cd0b0d543920c10c0c14155191660509312a84491),(134217750,2449999977,10,0x52b54ad4479b60ac2b87281030f342858c109942b7192c8612c41214747862a1ce8c2a1069112),(134217750,106956905,23,0x5b830a24ca132fbc3cf0e8d30d081c98a87291a20a50cb1a10c241214502060a12cc933224e9c19d73e3b11cb890a2c38b068c1c885092536e7a6e23971214587060d42248bf3cfcebf1eec99f),(134217750,2187331689,10,0x14a941b5126343852d50f308617870f2428314083025891204e9d29126e3a3cb0e0d485063a304150842248bb2669112),(134217750,371198057,9,0x14e8d3b73a6fde9c4e158212141839f8f95e9d8978f58307291035f9d7e78f97645910a204a14c9912fdfbf4b6c5e770906c58b9e3b7d71e5a747941c368718d0861214318b1a18430a42840c0c98a87291aa06081552fd7d9e507c21cf146459997644093b3e4d091),(134217750,2250246249,28,0x44a54706d247091832267bde0c61787469899df151187bc2a3b0bc3c607291a2199712cc89344289342cd0814932a86ca270f74144e1268890a583909112b06ac1090a0c),(134217750,2451572841,10,0x14e952914b8d16430ba3c5950e485061074615084224d11b54a0c4a4d0b14c68610c290a0c50204b12240c3b344d112),(134217750,2485127273,9,0x51a30acc49932cdf43ac615a3ceb42c38694b343ac2184ea428314083029912204e9d1912a9fbc2e8617274bb22c3948d48506393041488442893b2665091),(134217750,2516584553,9,0x53a3469c495c368138686d827098583474eb5b40fc23f679b4309e583948d506040c2ec8b342854822144a14c9912851a4d0b153156b76f3a9e13c77def8430f1aba8613bef7431875a1d6309d305da1668548141c36877c50861ee8610c260824283262a1ca46a81820551a922677830ae19585ec1d8568f1c7469899df151187bc2a630981ca46884830a322cccb95644110a244d091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(134217750,2248171625,9,0x16e150894205138540818426516855a103942e5c79dc479a163ad0ab438414181090614152a8d4b9725e0eb07e11e74c4b78fc5b3c78f8438f3cd0e241851916665cab2202110a244e9d1a3129d4be75d5c3edf883ab1ff717a18558f7879e183a70bb22c31a142a41488442893b262d091),(134217750,2250252393,16,0x42b7120cc5221a1c12c0894a92960e5820e24283191616c8992893262a1c21a1c2906dd2a773da18330989dd5ccc37ba60f8439df749d7c3ee978f843f1a3a8617860e9c2eac7aa105950e16c4991b78d081385408c68409c2a041842449ab1625214188890a),(134217750,2252349545,12,0x54a906e7b430ae15020c53cb1750c24e9db957ceeaf86f7501f0d0eb03e1301d58f1c88529102cbb22648e896244a909526941a7c4eba187ea275f098faf5c7c21cbb12a4483b26ac78bfa8289c2ac589a1c5cf218483c307911214b072c1071214),(134217750,2516590697,10,0x5b83265d4a5c4e7918709d83f09874fc474b241851895665ea52f773c7c3aba78f84e964830a312accb8754387b120208cc89428d26858a98abef081387da18270982f59e7532709ed5d409c343ac1384c173ad0b342a40a0ea1c50813868610270982090a0c8942b4ee2b40fc23cbf0f623cd0b342a4141828a87281821091124e0d2994a9fb3ae661f6f307c21e7757330dee983e10e74b96625521418a872b1e4150822ec9ab122d112),(134217750,34081513,26,0x17efdfbd0af322c4950a1d12f42db55cec24950a1cd0b342a52d3f12c1cb068c385c79d84e893a1479d9f),(134217750,67635945,28,0x1128d291842911844610a48e17264c221449a1622d0ab42052550a10281c344281584890ad7fea162b09f7874b3c3c6111214b042c1c90a0c),(134217750,2148010729,10,0x16ed5298e0e54c68401c255c1c48506381041c913066cd8b112b510ac8612ce8f2a1c31a14384150822e8c3b3269112),(134217750,100666089,12,0x54a9529e58a00e126c89166244a9095438a102b090444afd6fa858ac2591123ef0f3c3a6052c1cb06ac1071214),(134217750,2181040873,12,0x152a54a6aa680385b9726c89166244a90956a856e28590c259d1e2069112b48893c3ce8d1814b042c1c71214),(134217750,2214595305,16,0x44a9529aa9a00e16e5c9b22458acaa10281c365e1d7064c0a582160e38328d176649b42a52db132c4991),(134217750,101188329,12,0x54a9532c50070b224598912a42550e28401c3c510a184890444afcfae83cac23dd8b3ef0f3c3a6052c1cb06ac1071214),(134217750,2181563113,10,0x5bb54a62a1d6aea1e630bc387958f543861030a840b9972856ca8590c25881c4851d1e18a873a30a842a1669112),(134217750,2215117545,12,0x152a54595401c3672c500709985950803854081460bb224598912a42550b3c5080384cd9b68850c2758992241112ad42d8aa50b2a0e1fa8856c244afd950b61205cb2224f0ebc3c6052c1cb06ac1071214),(134217750,2248147689,28,0x44a34b0852470b32649a1622d0ab42052550e28401c3c510a184890ad42d8a9fd442b6123f50b0385991265de1d5834b3c3c6111214b042c1c90a0c),(134217750,34081641,10,0x5aa54a25ab7730b1585e1c5c39f973e786342858818bf7af5068538c96430b42840e161eecfba3ca873a3069112),(134217750,67636073,21,0x44b7668d9a9bb0a8384b3f2e6083d3874fdfbf7e754f070ae1c7aa5fb9e541c2b071e38dcb071e5ea718a00e1726083d3875d9f336ea59a90b0b2b85b972cb073c3c61e9d38c481f626488c994a651a92341c2f4e99c2a852c2446a21449a1668407343890614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(134217750,2148010857,10,0x16ed52a512d3c8140e15c38f383831a142c41c913066cd989329342cd081c2942e716c28615834e10485061d747950e22e8c3b3269112),(134217750,100666217,20,0x4c997ee57347c41dd937e5df163c7efdfd5e74dc2d8b352a5cf57bc7c41dd937e5de957e78f9db77ebd76858a9d857a8b42ad08165c7853324cc8975e1c9af3e3c68ea34b0852470b32649a1622d0ab4207120c),(134217750,2181041001,10,0x14e952a5c42b2185a142ce8f2a1ce8c103446d52a512d5c8140e15c38f0c6850b312240c3b344d112),(134217750,2214595433,19,0x51b346cc4a993080384b3c3830eb42854c322442a52b177085d6309d30d0e332e58a312ac48332445d99),(134217750,101188457,20,0x132642976d79f1f51c6978578f164addca572abf2ed0ab0226083e2c7ab7cb1c6e12cfcbbd2afcf1d5e3cfa224a858a1c368d2c21491c249a1622d0ab4207120c),(134217750,2181563241,12,0x54a952d658a00e1350b1610070ba3428c3224598912a4254a762cd5ab4f0c1ead3edad63f08f542cb3a3c6911214b06ac1c71214),(134217750,2215117673,20,0x4c990a5dbaf7369de3709e7a74adcb8e4c1d6c78b19da75cec3b4f88f362c5d7871f51c6978578f164addcb947d60d07095aaf2e68384bb42cd0a907244f18b943840d070907244f393076e5c7260eae3c3cca224a858a1c368d2c21491c3c610a584ca2150b092385c993049a1622d0ab4207120c),(134217750,2248147817,12,0x152a54a7962803849b224598912a427cfa74e7558552c7c255e1d3c88512230a76cf163e16c58f12a54a9f10a03e1fa1587c2f0f3c3a618952240b222428b87764c5d5a956a4285b3cac2ac58a6448b17624c811f6d541c34aa4af6d855c3ee76c384b8b4428b12624d8902256854a153ee2d87096624c91523c5b8883c30f0f1d1eb06ac1c71214),(134217750,34089577,24,0x5b856a554db0612c2c08241851f167c7071e256a952894306158570e502063e38d0a162079112147e13a24e851a),(134217750,67644009,12,0x152a54b396280384cc2ca8401c2a040a30c89166244a909542840a070d10a05612241112bf66b510ac5612c889117664fbc3af0f1814b042c1c71214),(134217750,2148018793,30,0x5bb5691121552a7b8aa0e12a4264c8547dc080709524e082a1420724185223c18f0a1c7275c91306613a24e851a),(134217750,100674153,28,0x44a34b0852470b32649a1622d0ab42052550e2840ac241112ad7fda162b09f7874b2224f0f1814b072c1090a0c),(134217750,2181048937,12,0x152a54a6aa680385b9726c89166244a90956a856e28590c259d1e2069112b48893c3ce8d1814b042c1c71214),(134217750,2214603369,16,0x44a9529aa9a00e16e5c9b22458acaa10281c365e1d7064c0a582160e38328d176649b42a52db132c4991),(134217750,34097769,12,0x16e152a56ad50c2c5617e5d40830f8e1e2c4055a9552a32205961c107910a247e156bf7286542c8612071d185420b9674785546459910442893b3e69214),(134217750,67652201,21,0x44a952ce58a00e1330a840a070a81028c322459891217eddfb553c1c23d891325ecd9fa8858c2f0f3120608bb327edbd32f4f9d5835608383294cb952440385a913b85491184c2214209342cd082418d0e14),(134217750,2148026985,10,0x16ed5298e0e508140e148506381041c913066cd8b15b2856430966850e3a3c4150822e8c3b3269112),(134217750,100682345,28,0x11215ba34e8fdeaa0e17e799167a74a972152a7b0acae16e5df1e2cf4e95a8c8b312ac0c10227ea322cc8833224c950e2840ac242fd6fa8c458fbc3cf0e98444852c1ab040ca34b0852470b32649a1622d0ab42090614),(134217750,2181057129,10,0x14ad52a56a2508140e1502061868518912058f13a74a97d0ac8616850b3a3ca843a30408bb2669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(134217750,2214611561,19,0x146cc2a312840a070a81031a142a28c322442154a562ee10bac613a61a1c665cb24185189514c48332445d99),(134217750,34146921,24,0x5b856a554d9848ec2906147c59f8f7c7071e256a94ca18c4a040c7c39f1c2c79112147e13a24e851a),(134217750,67701353,13,0x449932e5cb7c5440385c9132fcf9d3d0aa38d230d4db0461a8e348c2f2469185b163ce4e995e7c79230a850e117e8d99d0a271b8473c3c608bb327ebdf9d7c5b3cb9b8578e0e78bd75e1df973e3edbd3ef4c9d6859a153852554ca858ac395d41584f16485161ca9950c1584b2428b0e18444852c1cb040c),(134217750,2148076137,10,0x52b56add489430a83854081856ab62ed0a9488f06342871c9d7244c983c5a658adf6542d84b24287062a10eccba30e8f2a1c69112),(134217750,100731497,28,0x44a35e15fbb7ee78d070ae1c3c69ebd7e66b3ae0e15e1c6aa103c73c3c74533245dd9f274abe70a48e12e4abbb3eccbb3244c8b42cd0a94954f8a212b0919f6d0795847bb3e4d60dad430b1584b3c3c6111214b042c1c90a0c),(134217750,2181106281,10,0x52a74a653b9c510ad84e3a305d21418a843a3c5950e226a95ab53286310c98a8728182223428f061c3c60b3b344d112),(134217750,2214660713,12,0x152a53a746e5c7260eb63c649175954c1c2c89372e4edb132c49912c56553a216cac3c5109584c91b366da212b09d22ecc93444960dadf50b1584b2224b06bc3af0f1814b042c1c71214),(134217750,36178537,24,0x5b852ad4a9979c691846ac1821f167e3df1c3c38952b532ea182b0a81031f977c39f1c3c59112147e13a24e851a),(134217750,69732969,28,0x44a5464709100e1117de1e7274c3b3e664610a44611184292385c99304510a24d0b342052550a10281c344281584890ad7fea162b09f7874b3c3c6111214b042c1c90a0c),(134217750,2150107753,10,0x5bb54a638398d08038521418e04107244c19b362cd889442ea18560d18d0a1c3a4150822e8c3b3269112),(134217750,38275689,28,0x1128d2853150e5421d18146a4610a24611184292385d1a308851222d0ab4205255aa1c654218481ab4f0f3a346111214b042c1c90a0c),(134217750,71830121,12,0x152a59655401c38d0a8385c08767cc19b36f7b55070bf2efc7bd1a7cc636a00e17a35d9f7260c9d6244a9095432a102b090444960dbf67ea212b0917664fbc3af0f1814b042c1c71214),(134217750,2152204905,25,0x10ad52b531c1cba878ac2b87242831c083040f0a956ad54c1e481c251c1c3ce48b820604221449d9a),(134217750,101190249,12,0x152a54cb1401c2c89166244a9095438a102b090444afd6ee858ac2591123ef0f3c3a6052c1cb06ac1071214),(134217750,302516841,10,0x16a952b56e25d430561502063e1c7cf342858818997ef50ba8590c2412142c3dd9f747862a1ce8c2a1069112),(134217750,2181565033,10,0x14ad528969e6d82b0ae1cf0e1e50206342858c109972877c50861207121418a843a30e8f2a1c69112),(134217750,336071273,29,0x44b722151e12201c2d0b15e08c440908a15f55d0070976855a16208890a7260cd1a2d0a907e5df8f7664fdb9d0bec213b0b0204ab7d0ac7612c8890a1cfcf3f2efc79f7264894b7421714200e1e10c420554e31401c25591644289107260cd1ad92c803859122cfcf107e5df8f7664fdbad0a7d10ac56158206fcb621cb0f8838a9df42b1d847221448b3f3cfcbbf1e7dc992290a0c),(134217750,2215119465,28,0x1128d29184291184442da48e17264c221449a1622d0ab42052550a10281c344281584890adf50b1584b3c3c6111214b042c1c90a0c),(134217750,2416446057,12,0x42952960e11519166440d12a54ad5aba878ac2a04185c38f16215a86542c86120e8c16747950e5420d222429214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(134217750,102763113,28,0x4495438a102b090444afd6f6858ac2591123ef0f3c3a6052c1cb06ac1032951bf7de1d3cecfb32e4f0852470b3264510a24d0b342090614),(134217750,2183137897,10,0x52a56a944c68401c2a040c6850b186244813a74a652a21590c2e8f16485062a1ca843a30408bb2669112),(134217750,2216692329,28,0x112951a2ecc9385b491c3230852230887260cb3264510a24d0b342052550a10281c344281584890adf50b1584b3c3c6111214b042c1c90a0c),(134217750,104860265,28,0x44a34b085247092bf7de1e3accbbb3ecc91322d0ab42052550e2840ac242fd3fa884ac245d933ef0ebc3c6111214b042c1c90a0c),(134217750,2185235049,12,0x54a94ed42a18401c2a040a30ecd13b6c8d3226498912a4255aa1f7142185d1e2069112b48893c3ce8d1814b042c1c71214),(134217750,2218789481,17,0x16e954918429118442418e4e946255c9844289312066154b18510b184c4c9967ed61230bc3c77ec21370bc3cf0e981a7150e10906146255997624053132cc913),(134217750,369101417,16,0x14e144e28401c23384310889430803854081862bddbfb3c68384f0d993150e1179d38d070ceeae0e15e1c78ed5e741c27869d4830bb42cd0a94767c513a34edfb3aa0e16e1df9d3e5d9166850aa214c8992b74e152fa7856c2dc3bf3cd0a1614fce97a8c8b302848fb12ac4991),(134217750,2248149609,12,0x152a54a7962803849b224598912a42550e2840ac241112adf50b1584b2224f0f1814b042c1c71214),(134217750,2449476201,10,0x52a56a944a18401c2a040c6850b186244813a74a671442861485062a1ca843a30408bb2669112),(134217750,2483030633,19,0x1468c289668610070a8106063428299122a42152a966c6b0ba46110770a21630ccc2160dc3842eb184e8d54384184830a332e5989014c4ab32445d99),(134217750,101196393,12,0x152a54cb1401c2c89166244a9095438a10070f14428612241112ad7fef685b09f7874b2224f0f1814b072c1071214),(134217750,2181571177,10,0x5bb53150ea56a8798330bc387882b1ea870c30a840b9972856ca8590c25881c4851d1e18a873a30a842a1669112),(134217750,2215125609,12,0x152a54b396280384cc2ca8401c2a040a30c89166244a909542cf14200e13366885d4309d62558992241112ad42d8aa7ded0b612bf6542d8483c3a5cb2224f0f1814b042c1c71214),(134217750,2248155753,28,0x44a34b0852470b32649a1622d0ab42052550e28401c3c510a184890444ab7ded0b617874b2224f0f1814b072c1090a0c),(134217750,101204585,12,0x54a9532c50070b224598912a42542bf7de1e3b7eedfa9c6d6bd848362c5cabc307afdb3e2a9531b50070b122548546e559102c1cbbc3cf0c1d1eecf9217438a10070f14428612241112ad7fea311f2cf0f2224f0e9814b06ac1071214),(134217750,2181579369,30,0x16e15a9511e612230b020d8b3c3852a54645882428b0e0c1060952a512d54798401c2c489578714083031a142059112142e13a24e851a),(134217750,2215133801,12,0x152a54b396280384cc2ca8401c2a040a30c89166244a90950ac59b3519166254e9121670a21630b02045e1d30ecc921742cf14200e13366da214309d6264890444ab2225f5188b3c3cf0e9814b06ac1071214),(134217750,2248163945,12,0x54a9529e58a00e126c89166244a90950a8d4a90b8b2b87eb615b09da21616c263ef73870b53a5fd8552f0fb6c2ae11ef0ebc30d8b9e2c548d4a7c2a803878b500709df68541c2f0e982ec4895645883b26485d0e28401c3c510a184890444ab7d4622cf0f2224f0e9814b06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(134217750,101253737,31,0x4b9f3cd1f14c7a70ed4a16287c2592145871608193ab242831f9e6e58b871b3267de9c6e17c78e4c7a70e8db943188c2428b0e2e3c315081c8890ab9712141912bcc5e3578e0ed0b342a52555badad5c255214583452c1c30e3f3cfcebf2e3dd8b),(134217750,2181628521,8,0x10a55a956a23cc244616c59e1c287960c1c605dc747b82311c94b070c7461d8b344adaa16a8d0a),(134217750,2215182953,28,0x11254fae83cac23ecd9ad6d10ad84b3c3c44ebb32ac78b444ab7d950b612c8893c3af0f1814b072c1ab040c853265babeae68384bfbc426e172608fded66e15c787bd3a646aa163a65bf78348c2f4eb830646aa1ca8588152a44af9238bc33178d1e39e1e302e8c292246123c1188ccef92388c239e1e302110a24d0b342a90614),(134217750,2248213097,20,0x4c997265c85c6cf1185b16247469e9909838d230db9d8201c2bc3b322ccbb22c4d78b1e48698542840eaf5e5d69a68f886bc3a791121556b4af8e1c1c23910a24f0f1d855ab85e1f0ae1c785332444787762c9d1d615d1c24614c99c1a403878ac80708f1b3a67b59a0e1787468f7878c0899e9c68387dd8d0709ed4e341c2f0f1dae75c1c2bc38f1aa840e762c53324cc8932ed0b342a7120c),(134217750,103285353,12,0x152a42cb1401c39510a1872a2163098e32850c2a0c0822299122c42550c68401c3c510a184890444afcfb6ba0ac23dd8b3ef0f3c3a6052c1cb06ac1071214),(134217750,2183660137,14,0x42956a55a88c2891185b166041e1c286160c10785cb9573ee0e2309c746160c10c8b3a3c3dd8b344adaa34a858a),(134217750,2217214569,28,0x449542ce34200e13366885d4309d6264890ad42d8a86d62b0d9fa8856c24558f17f7b42d84c972cf0f3c3a6111214b072c1ab040ca52adca97c24403870852230911e38ce0da44617064c08a3842923848bb322d10a24d0b342090614),(134217750,105382505,28,0x4495438ca843090bf3edae82b08f762cfbc3af0f18444852c1cb06ac10328c2b73664c542070ff6144dc237ed61470bc3c74fcc5439508162b08524709222d0ab42090614),(134217750,2185757289,10,0x16ed4c543ad50f627870f2a1c30c2a102e65ca1c654218481c485062a1ce8f3a30a842a1669112),(134217750,2219311721,28,0x112550ca8401c39510a184890b741c917040cd9bbf510b1858902a45d99563c5bc3af0f18444852c1cb06ac10328c2b73267b0b86e10105111450104414c6b9b88bdf09a3e10eb879e1c3667109a4611aa87087275c98333150e5421d99162a4610a446110885610a48e17264c1222d0ab42090614),(134217750,369623657,31,0x4a852a5fd39c46158317877e7878e24227cf8946afb39a0e12e43d851370fbc426e16060811f4dc454a2a1159f97f9638dc2fcb967e78eac18386d6fab9d6c259f9e7e75f971f5ab52ab30d1f10d483381f10860608bf3ad0a903c52ad16840a6f0ac3e1de1447c2d081423b8f88a96ad4a6cebce347c2386a41841f9d6e54a3f3cdcb17adbd6b0f84b3f3cfcbaf1c3c3a22429d8b),(134217750,2248671849,12,0x152a54cb1401c2c89166244a9095438a10070f14428612241112ad42d8bea185b0fd950b61205cb2224f0f3c3a6052c1cb06ac1071214),(134217750,2449998441,10,0x5bb53150eb5750f3184f2a1c30c2a102e650ad950b2184b10485062a1ce8f3a30a842a1669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(134217750,2483552873,10,0x5b89469342c566708100e1706044cabeae68384bf081a0e17260ed6fab5c1c25d71e1e355081cd0b342a40a50e28401c3c2188455a15401c255c9d5020c104850650a53267b09c6e10105111440504414c668f883b62e7bdae13708f1a3a67109a4611aa87087274b312a9061472618902266659a1532a21430966254811a18c543080386a65442c612cc4a91206121418a842b1ea873b322d112),(134217750,2250244713,28,0x112951c21491c24654b95c1c403878d880709e665f0388070bc3c6040f1cec5b3224d10a24d0b342052550e28401c3c510a184890adf7b42d85e1d5834b3c3c6111214b042c1c90a0c),(134217750,2252341865,28,0x44a34b085247092853264fde1347c21f8ae1230e15c26e17874c0f1a2267d09c6e1fab9e1c2bc38f1b30041444514041105319a3e20ef0e8d5c3de183ca840e665dd8b14cc91322d0ab42052550e28401c3c510a184890a74a885b2b0d3fa8857c25d895563c590233eba0f2b08f762c9bc3ab06bc3c6111214b042c1c90a0c),(134217750,2516583017,16,0x14e144e28401c23384310889430803854081862bd57531c1c2743cf9d7341c236b9d70708f9932f347070af1e386f08100e19d33dacd070eb5ba0e13a347cc78d1c1c3756f038478d3ca8718101cba418d0b342a5053b164edd1a71275cb070db3ae0e19d7541c2b4e8d1f39e2c70709ebcb1c1c23bdb55070ca750201c280a08828020a22298cc083b75af0384f2f1cbc68f0e30bb22cd0a1544285b2264adc2a74a2714428619e1617c3442c0f843ab1e6150e18d0a165420b8aa8c8b30284989516c4991),(134217750,34085097,10,0x16ed52a5bdcb0985a1420fcbbf1ef87163c7ef5fbf79c58f130b42871d182e3cb2a1ce8f3b3e69112),(134217750,2148014313,24,0x5b84e893a146a0b922e4499),(134217750,100669673,31,0x14e8d3a353d715130bf3c71f9d6459a142a5c812a54e954f9c584c2f8f1c7e75a142cc4a972152a54f77544c2f4e9c6e5cb1591848891870912230b42cd4b95118318b0918470b42a730911230e12244616859a972a20c14a8c8b312ac0a1044289211245d93),(134217750,2181044457,18,0x16ea519184889186e353ad0e1510844917479d1828c8b32206ad5aa3537db0930b32e50ab22060f322cc8d33224d10a),(134217750,101191913,29,0x16e0c2a952fd4bf75a78985f0e7a34f1c1ed4b962b51916625486b8488e16a55810284a4dfbfadcb9b85a952e7950e1aa842224ac78a230a55fbfb5ab9d85b162e787291049091523558f562848b972eb55dd6c4568b420d0a942cfcbbf3c8892122284bf1eec59f),(134217750,2181566697,26,0x12e4aa102a14aa3425db21e4611ea46942a2191074619162542b50b202612d79a1c6858a105439d18747950844485212225d8b),(134217750,2248151273,9,0x5b852a8d497bdb21f847a91ad0e1464599972a219102542a654202612d8d080984ad4e31404c25784311c11532a1013096c68404c25540830428d26858ad5b64753c3448ea7854881a768917430d1230be131c48ba185418105da1c6859a152051112144e151a34ea4abd7384c23958f5234e176459a142aa441024ec9ab142d091),(134217750,34085225,24,0x16e15aa54aa6ec2c2612afcbbe38d0a16207855a955369183b0947c71f977c59f8f1c7910a247e13a14e891a),(134217750,2148014441,24,0x5b84e893a146a0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(134217750,100669801,31,0x14e9d1a353d715130bf3c71f9d6459a142a40b92a74a954f9c584c2f8f1c7e75a142cc4a902f52a54716544c2f8f3d3a71b972c56a322cc4a90c24491c3735c244709d6c79a1c2d736c244b09e6a75a1c6858ae78488e16a54be0c62c24611c2d0a9c30c081444289211245d93),(134217750,2181044585,10,0x52b54a0d2b553161013095b90284c2f871c3cd0a1612c4890304e9d2a5c2c80985a142ce8f2a1ce8c1042248bb2669112),(134217750,101192041,11,0x418552a54bf7eff175a2617c387bd1af0c1e3b7db1e6a74b9c2c570912470df6c79b172d7da9d6a5da162b8318b0918470b42a70c14a8c4ad4645989538c0c30284094fbf3eea4d1f0873c3558f54385119f7e7db51c3e10e7472b1ea46ab1425d9f),(134217750,2181566825,26,0x4b852a5d4a372474e270ad1a75a1c2ae8c1464410916459d1e1e3890997260d2a172e91d470b42a75a1c285b8b90130de6858a5ce202616850e1022347d0b979a1629c2189a14384109112e8c3a3ca87222429d8b),(134217750,2248151401,11,0x106154a9538715130f0e2c2619fb96389843f175a2611ef871e7a34ee0c2a261c18584c2f0f3d1a74c7b9b82616c7b3a4d1308d6a74b9c2c570912470dcc24751c275b1e6871b172d73091e4b09e6a75a1c6a5da162b8318b0918470b42a70c14a8c8b312ac0a10254a9d2a8e2c809878b901309e9d7584c3f2c389843cdba9344c235e1d3c60e342858bb12aac7aa1c411121446151a34ea38aa0261e2d404c27675d5130faa8e2610f3ada8e1308e7878e98385d9166850aab1ea469024848ab1425d93),(134217750,34093161,14,0x10addab5536be43b0947c70c3f1ef8b1e3f7ef54da45cec2d0a9438c8b176441d9f7478d12b76a93e2c78fa224a8d0a),(134217750,67647593,29,0x5ba3668d4dd6544c259a142061e9c2b664d7a951c1039e6b23b85a1c285aa3120d4a3d385441842248ceadbdeb0f84b22242af1f10e0efc7bf3cfcb9f82e44b922ecf99),(134217750,2148022377,24,0x5b84e893a146a0b922e4499),(134217750,100677737,10,0x14edd3a54aa7ae2c2617e74e3f3cd0a1662548173e460d0a10244c3538c5013095e10c4704508122615020c10a349a162b5eeded6479dc278eb4385da166854814135295fbbe6b23b84eb43878b146255890665c8bb3e4d112),(134217750,2181052521,10,0x14a941b54a8409130b428594083025891204e9d2a571c5901309c6850b3a3ca873a304150842248bb2669112),(134217750,2214606953,9,0x146cd1a30acd08122615020c0a68519122054e93a746551f55404c2d0a1572747393041488442893b2665091),(134217750,34150505,10,0x5aa56addd430561833eea583708ddee607c21df8f22a04887c71f977c38f9e2c62fdebd738b0985a1438587bb3ee8f2a1ce8c2a1069112),(134217750,2148079721,24,0x5b84e853a246a0b912e4899),(134217750,100735081,31,0x53a75ebd5a8b2238985f1e387671c3e21cd8f14ab75a1c5e34a3f3a3c396ad53d552130bd3a70f5c9beaa689846bf1ef871ef74544c27277cb1c2611cfc7bd1afcf3d3874b579a68f886de5e39f9e1e1da1c6a75a16285510a4224911a336a54711344c270b6b2226e12835089234a74e91c2619e448ec25072214dc3926e58abf3cfcebf1e5dd93),(134217750,2181109865,10,0x52b54ad41a18c543050985f0e6850e281026a557874e79448c61ba4798c2a87086870a312accba11244f16304e9c9a54ee70e2c26139ac889b87591d4709d6871a15285cb3a3ca870d746150842248bb2669112),(134217750,36182121,10,0x14ad52b56f7b96130bf2ef871f3cd0a163042fdebd738b0985a1438587bb3ee8f3a30a872a1069112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(134217750,69736553,9,0x5bb346cd6c96404c2c8916acd0b3024d0e14ad5981229b8f88b077e5df9e3041f8f3a7efddbf7ed9d73f0d0b5c404c24285b22e961685893420503975220f1c72607a91ae4ebb3e65091),(134217750,2150111337,24,0x5b84e893a146a0b912e4899),(134217750,101193833,31,0x54a953bdd5130bd3bdee389843b72e70b158346958ee4488c22309184b098ef6912c25d10a24d0e342c544c2a563b91123088c24611c263bd64470976870b0aef0911c24a97784896124d0e342cd4eb52e5508922520d4ab55f9d2e5bbc55130f78aa2617e74b951352a7792c261644bbc96130b22439f1e385989542248d7bb7c868f846debe4387c239f9e3b7578d7e74787bb7af90e3708ebd7c871b847091afc7bf3cfce976871a166854a10),(134217750,302520425,22,0x10a9507460d5bb53ee58d130bf3a36e587130877e3df0e7e5cf1fc96404c2e8c3b3ee8f1a214afdfa3ac8ea38489d2eecfba3c69a106854a0ab76a53e1c78fa214c8d12),(134217750,2181568617,10,0x52b54ad54c5b404c2c4895a1b284c2f8750d942617c384b81070f342858c10a14ac343858a56c96404c25af3438d0b1420a873a3ca843a3069112),(134217750,2416449641,24,0x5b84e893a146a0b922e4499),(134217750,102766697,18,0x16e0d1a73aa7ae1c26139718186870a3f3a39f8f7e799162e404d4a93be591130bf2e3fe44e1308e7c78e16a9238231086060e322c4246122246111848c238709112308830c0814422489f8352fdfaf7ed91d1f0ad1a7438f3c51916665d91012ecfb3224d10a),(134217750,2183141481,10,0x52a506d52c68404c2d0a165020c096244813a74a95c716404c271d1e6850b2a10e8c1042248bb2669112),(134217750,2216695913,9,0x51a30acd9758404c35a8590130967878e5123ac616870a1d5020c0a6448813a7469ca5cec5b4eb9d84f4ebe21f51c5d01309cda45cec3b48f2f84f34385038e727548d2ec8b2910e4c10442893b2665091),(134217750,369105001,17,0x16e152a74be9d6130b70efcf342859f9d2ec4a9015224ca60e344c2bc78e1b83188a302062a54e15204c3c2c40985f9e3adcb962bc6121184a7046221830409870918230946040c08442891f855295fafac8e8f8439d767d9972c518956240533244d089),(134217750,2248153193,16,0x41a70bba10130f744886129dd080987ba24630b43850c77c20261ef8910c25141810289d1a75386d0130caa1b384c3b50d8984f0e7020c1c2ec8b34285510a644c909a70a954e1b404c32686cd130eb4362613a35c083071a142c28bd4645981424c4aa112c4991),(134217750,2449479785,10,0x14a941b54a8610130b428594083025891204e9d2a74b8590130ba3cd0a162ec4aba30a841042248bb2669112),(134217750,101199977,9,0x16e5c2952aafb3aa7612afceaf0efcbbf3c384121f428409130d4e31404c25784311c114204898540830428d26858ad6aafce9ebd448713855081cfc7bf3afcf176871a166854814444851f852afdfa9536c4e13095217e47573b0b52a74a362c5cf0e522092b1eecfab142d091),(134217750,2181574761,10,0x5b834ad52a96bdba8130aa1cf0e9e38598956050c1022a842b122e4d0a10244c344881384a10746109112a842a1669112),(134217750,2215129193,25,0x4b94a44098342ad0aa02612b568917430976859a1c6854a107275c9852204c9a5425dd21e4611ea87142c21890726189542248a22429d8b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(134217750,2248159337,16,0x41b70a8409130d12204e129420489868918270b43850c54e31404c25784311cbd748f2184f3438d0b342aa8714506040a64489c2954ef9d73b0b22c5ef1f15e762daf387c2799162e1d58f1ca4432264958a1626dc2a74aa38b20261e2e404c27bea16130fb7502617874f1838d0a16563d50e5420b8aa8c8b30288851262545a112c4991),(134217750,101257321,30,0x16efdf8352a4fd51344c235f0e385b5917470b62c51a95233e7c2b52387c2d8b1242443a9103958a523449d2f0614ae2e788c3c1188e5cf24461bef3040985e1c3ad8bb62858c089354e91186a9c8130b6285a75d2230b62c5d78710bc68e244558a562478b972e7cfaf42a68987da24370947c70abf3a355087c58755df1547c2550917e743bf2e284bb16fc79f),(134217750,2181632105,10,0x16e0da936aea183709e54386ab1e608aa10ac48b935b2a1613096bd5b8a245f0976854e5cca891dc275a156870b14746109112a842a1ce8f2a1669112),(134217750,2248216681,11,0x14e0caa34ea7c91c26139b4891d84a7d39c2616e1da142c5cad1a7b247098769123b0946c58b953c3958f523548844284928526953a9ea268984e6b2226e129ece68985b876850a972d4a9ea89a261d6444dc251a952e58eaa1cac78d54205489329838d2f0af1e38698a972a70b10261e1d204c3c524098469e6a5cb1d2bc48891878912230b42cd4e9529c1188e24890261611204c3556448130bc3c7734481309738598488130d6552204c2f0e9ecd2204c25ce30a90261758204c34b04098469dd15204c3a2c40985e1e7a34e9cce7204c2dc3972c564491230c8c224616871b172d23091185a1c6a5da162a50c0844289211245d93),(134217750,103288937,11,0x106149957efc844e34bc2c08182e7578f1c36a708902613984889184a54645b82311c6050860890261c24448c2518103020949bf3efdf797347c371a38985b142c8891d2e1cf2a1cac78d5420511957e7dae9c3e10e7472b1ea46a122a442b1425d9f),(134217750,2183663721,10,0x16ed52834ad49ba8344c23558f5438f16605089030a842b122e4d0c68404c38d122184a1042444aa10e8c2a1669112),(134217750,2217218153,24,0x106dc2a366da1d1309d523581420a441256285b932264c98582240987091123094604092a14205a112e4c91),(134217750,369627241,31,0x4b93265fb74e6e15e1df9d543878d102a54b95f5b39d857877e7870f5234450e28404c3c5122184a10a18c543080986bd12303e10f448c138689183708d7e3df9e7e74bb42cd0a9420628708629f6d7221847aa1ca469420a0c0844485212225d8b),(134217750,2248675433,11,0x1061499579c6978578f1c36a77c1026139de121184a77c102616050877810261ef0908c2518103020949a542c343853ba18370982d56bb42c53b9d737097625487779a3e10f52a7791a2612c43bd6437094a8f4e3120d4a153a8892a1cac78d5420511950a8d0b0d0e14ee860ec260ad6aed0a94ee75cec25d91621dde70f843d4a9de270984a90ef690ec252a3e38c88362858f12424558f1ca46a910ac509),(134217750,2450002025,14,0x42956a55a83830409870918230946040898522441e172e57dc1c4617479d181025d8b344adaa34a858a),(134217750,2250248297,9,0x16e14a972aa5b3c87e1ded907c21ca322cccbd4b5dc56c8e9185e183851916665ce8e1ea46b22020950c68404c38d122184a10a14a8631343858a63420261c68918c2d0e342c508189f75b59f847aa1ca4688444851385465535cec5b4eb9d84f5eb9c3e10ec8b171cac7a91a4148824ec9ab142d091)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(134217750,2516586601,8,0x1065c2a95382c8130ce790261dc81c4c21f8a881308ee29204c2347f19902612e58af184846129c1188860c10261c24608c2518103049d93176e5c9a94beba45b0cf23c7e1ba4787c21cf332e58a312aa870d1ec4822244d50b1446dc2972a8d4f6d915c33c8e9f86d91d1f0873a51916665ca8e64407929f75b59f847aa1c8890a52349a122a4589),(134217750,34113769,10,0x16ed5298f8e54deec455f977c7121418f87163c7ef5f997a86572c86120e8c1c485062a105cb2a1ce8f3b3e69112),(134217750,2148042985,24,0x5b84e893a146a0b922e4499),(134217750,100698345,12,0x152a41a94d6553430b72e4d9122c258912a424cab68289c2284ac10b072c1a71214),(134217750,2181073129,12,0x152a41a94d6553430b72e4d9122c258912a424cabada09c2284ac10b072c1a71214),(134217750,101220585,20,0x4c993259c69646116a8529122070da34a460922461113703710d7874c12685908922d0ab4207120c),(134217750,2181595369,10,0x5b834ad449351895587068c6050c1022a842b122e4cca17574218483a308488c12a843a3ca872a1669112),(134217750,2248179945,12,0x54a906a535954d0c2dcb936448b096244a90932aba0a270ab16284ac10b072c1a71214),(134217750,34113897,10,0x16a952896addd3ac561b87c41df973eb871e18d0a162062f5ea0d0a7192c861685081c2cecfba3ce8c2a1c69112),(134217750,2148043113,24,0x5b84e893a146a0b922e4499),(134217750,100698473,28,0x44836e942a5f5cb1584b527c58f0a2152a7afacae17c79b972cf4e95a8c8b312ac0c10442891fa8c4ab120cc91323569df767c9db3aa4e1b55247c21cb95a1c5b8883c30f0f1d42444ac1cb068ca34abe78248e12ecc992685908922d0ab42090614),(134217750,2181073257,30,0x5ba50a95a88f3081585e1c5c386186245a142028b54a3636c1e6309868719972a519166441991244e13a14e891a),(134217750,101220713,12,0x152a54e32c50c3962c2184c3224598912a42ed5a956a7d94eb6164488116e1cb3f3c5cfdf932adaca2708a12ec59f957e154e36b9ec2f0c106c58917767c5d0e2ec441e18444851e2b26f5f83538d6d770bc3041a95225cb3b3e2e8716e220f0c212225e1e3ab072c1a71214),(134217750,2181595497,10,0x16e941b55225a787861c6255814304482b122e65c4850650a4d0b14895b2b964309618d0a1038e8c2a1ce8f2a1669112),(134217750,2248180073,12,0x152a54a6b2a9a185b9726c89166244a909306154a9ecea9786d9d62f0bc3c77754b1f0ef6963e13a1fdce72f0b53adc3972c56a322cc4ab03040952a54f8b96430dd3aeb61fae587c21de1d31c5d89e183c5cb312a4111214ec99117569fb6aa4e1762c9fb6ceae1f6d547c21cb9542468716e220f0c2122f0f1d12b072c1a71214),(134217750,34121833,28,0x11255aad432b96430907460b3b3e6ad3c30e8d1e444852c1cb040ca34a4614a24611088512685908922d0ab42090614),(134217750,67676265,28,0x1128d2b3230a52230883365e1d7264c12685908922d0ab42052556bff5cb1584fdd3ac561b96287c21cb96444a85c86292844b1324482224f0c1e14b042c1c90a0c),(134217750,2148051049,24,0x5b84e893a146a0b922e4499),(134217750,100706409,12,0x54a9529acaa68616e5c9b224598912a42556a77dd9f2774eb1586e58a1f0872e59112a1c5c8158482224f0c1e14b072c1071214),(134217750,2181081193,12,0x152a54a6b2a9a185b9726c89166244a90956ab50e2e590c241d182c69112b48893c30e8d1e14b072c1071214),(134217750,2214635625,29,0x16e8c1a36623ac204e15021e1c186191268508092b52c6b83ac613149a1638518956241992224e0b912e4899),(134217750,34179177,24,0x5b856a94c7c72ea182b0a81031f0e2c7854ab52a26cc247616c58a3e38b060e3c2110a247e13a14e891a),(134217750,2148108393,24,0x5b84e853a246a0b912e4899)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(134217750,100763753,28,0x44932ada0a2708a12b042c1cb068ca306bc2993275ce370ed3ae6e13daceb9d85e1e3a386f13e2506044c997f8d8d1f0bc307b8d4e1f0bc30f0f1d1c3662a1ca46a8302038a6648bbb3e249d2af5dd9f0eccb93afae692384bb3264908922d0b342a90614),(134217750,2181138537,18,0x5b9506d4c8969e1e287148d5030c0910cc893a97120c292252c1c327707621cb060838e8c3a3cc8b32266910a),(134217750,36210793,12,0x54a90ad5aba860ac2b871e5020c5c7479d1834299122c424cabada09c2284ac10b072c1a71214),(134217750,69765225,28,0x449526eb682b08914b042c1cb068ca5460cc52354881266460922461e30488c2650891165e1d4225c99304510a24d0b342090614),(134217750,2150140009,24,0x5b84e893a146a0b912e4899),(134217750,101222505,28,0x1128d291824891844221449a1642248b42ad0814932ada0a2708a583909112b06ac1090a0c),(134217750,302549097,10,0x14ad52b56e250c2c561502063e1cfcb9f3cd0a16304265ea195cb2184824285862a1cecfba3ce8c2a1069112),(134217750,2181597289,10,0x14ad52b511e6d82b0a810f0e2e1c30f342858c109972877c5c861207121418a873a3ce8c2a1069112),(134217750,2416478313,24,0x5b84e893a146a0b922e4499),(134217750,102795369,28,0x11295b835efdf7878e87665c4b3224e8c8c12448c22108922ec99f44289342cd0814932ada0a2708a583909112b06ac1090a0c),(134217750,2183170153,12,0x54a90ad5aa1e60ac2b871e5020c5c7479d1834299122c424cabada09c2284ac10b072c1a71214),(134217750,2216724585,28,0x112549bada0ac22452c10b072c1a32951a2ecc93c1b491c3238c12230887260cb3264510a24d0b342090614),(134217750,369133673,17,0x5ba54e15289f5d3ad87e9f10e18d0a1014fcf372adc3972d224ca58386a42832271822461e30488c2d0b15c18448c383091185a162a618102952a4efacae1f6e9d5c27beb675b0bf3c77ddd51f0ef6ac3e17e78e876e5cb15a8c8b312ac0c10583960d4850608442891f854abdfa8e8f8b574d1f08d4830a1d0ec4a96624053b3eccbb3244d089),(134217750,2248181865,12,0x54a906a53ef2c50c24d9122c258912a424cab68289c2284ac10b072c1a71214),(134217750,2449508457,30,0x16e152a5120d0f2056150204ae1c31a146244816150655a89b60f318591628a06186440409664510a244e13a14e891a),(134217750,101228649,24,0x44a952a42c68610c2a040a6448b31225484a937de1d767c5d74144e1562c48a5839e1e5820e0c9932151c1848ec2d0b15c0ec445810250b06123b0b62cc08123ca850e11469342d7fdc124709f7875e1e68589116855a103890614),(134217750,2181603433,10,0x5bb54a0c4a969e1e38c4a8c605089030a842b122e4ccbaba09c23150e7479d1812a842a1669112),(134217750,2215157865,9,0x16e8c2a35224a58394881871a146458a9220ac50b9542255ae8550c25464c687120c284111214e4eb930a44291665091),(134217750,2248188009,12,0x54a906a535954d0c2dcb936448b096244a90955a9fd72c561762c9fd74eb61fae587c21cb96444aa5593ef172185112168449121edd88abc3af0c1e14b042c1c71214),(134217750,101285993,13,0x41972624ce11348c2d0adbadeea89b84bb42cf0f1f6855e1d3070a2a1cb060844485429149a5918444a5839608184a65e5872e7b16573c6e1b9e751c395cf2d85a972a76e631182cb0e24287862a1ca84222429d9f1646dca991267b59c6e17c79a157a74e141d7574158560e188890a5220fa122a4589),(134217750,2181660777,10,0x5b836a4ccb573188f2c383150e1a6150822ac48b9332e717574613890a2122304aa10e8c3a3ca872a1669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(134217750,2248245353,28,0x1124caae8289c2ac58a12b042c1cb068ca30614c9956b9d7370fb59a3e10e5eb7dad67612ef0f1d1c3662a1ca46a8302055795c0f8aabc3a60422141d9972425d8b272e4d2afc0f8ab3c3c603b32e4d112102a957cd7491c25c93b262d08922d0b342a90614),(134217750,103317609,12,0x54a90b2c56430dc8625c38f634308615020c4992b06889379d9fcae790c3750f3184c3b3e7950e1aa840b422488a6448b10932aba0a270ab16284ac10b072c1a71214),(134217750,2183692393,12,0x152a42b56aea1e630ae1c794083171d1e7460d0a6448b10932adae8270ab16284ac10b072c1a71214),(134217750,2217246825,9,0x16e54ca16d742184839308890c14a44393aa4699b36665aee2787061d5234c2910a4cab142d091),(134217750,369655913,9,0x16e54295128fdea4761fad48ec274af07626060814f8ec45a255f7654ec255f9728f8b3f3a7960c1ca46921132644a1469342c54c55f6b38dc2fcf17acfcbbf3c75a1668548141c368715d0861ae8610c260824283262a1ca46a81821112147e14c957eedfdad795c2d8b174850a9eb5dc542d63118c6d74ec38daf3b84f322c412142a7470c5235d9f24a442b142d091),(134217750,2248704105,28,0x1128d29182489184422144908922d0b342ad0814932a85d6d0861208890a42444ac1cb06ac1090a0c),(134217750,2450030697,10,0x16e4cca17574218482122304aa10e8c3a3ca871ab52665aba8798c27862a1c34c2a10a8d2b122d112),(134217750,2250276969,28,0x44932aba0a270ab16284ac10b072c1a3294b954657139c461fb09cec260e1f107665f8d8e230bc30787291a4d09110268e09225e142248bb262d10a24d0b342090614),(134217750,2516615273,11,0x418522271816461c182c8c26181028224ca58386d4a9c4e5918709d82f098dcb207c383058f84c07f739cbc2d4eb70e5cb15a8c8b312ac0c10583960d1090a0c254a9d28926e9d75b0fd72c3e10f74f8ae7901f0d0f303e1301cf2a1c346342858bb12a41508444851185468c4a72ad9d7570fb6aa3e10f6cf8ad7501f0d0eb03e1301ce8e5234bb22c31a142a4148824848ab1425d93),(134217750,50858217,12,0x54a952141a10c4a040914c48b22440b15952685086220848a2242452c10b072c1a71214),(134217750,2164787433,9,0x51b746144a10c43150814c89342840d15992a9508624850822242862910ecd291a65091),(134217750,117442793,12,0x152a54a6b2a9a185b9726c89312240b15932a850862208892122284ac10b072c1a71214),(134217750,2197817577,9,0x53b745910344a15289421894081949a16284054a95128cc6870a9458307291ac8808442893b344d091),(134217750,2264924393,12,0x54a9529acaa68616e5c9b224c48902c564ca9f41f887ab16284ac10b072c1a71214),(134217750,50858345,29,0x16e15fbd7ef44bad58fc2b068c6850e172c3d50e747855ebf7ef44d6a5cec2d0a945830e171e39916747910a246ad5a442893f3cecd1f),(134217750,2164787561,9,0x5ba30a251b33ed4091f087b50c43d68d3a5550e1945a152829912206a14ab5126516855a103852a54645882c3890a0c3c38952895692a862c67550c2dc3972c546526858a1044485393aa46bb3465091),(134217750,117442921,12,0x152a54a6b2a9a185b9726c89312240b159f3e9d39b52a322059e953a844922351b966e55f9d2e1dd933f6efdf7878ece7e22f7efbc3c76a372cdcab3225c393ab5bd716570962afcbbf3cfce9f1eb072c1a71214),(134217750,2197817705,10,0x52a56a9448372051386e7902b0ac3836e4310f12b870c6245a142078b13a74a944a753e716430eaeac8613ab069c2ec4a8c6850b3a3ca871042248bb2669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(134217750,117965161,20,0x13265fbf6e938d2f0aa14a448b3c765cbb94aabf2ed0a907c58f51acfcbb42c41f9e7a54ea2248488a12ec59fb6bc5af3e3c70da34a5d7c17491c25dd9f168852112488b420d0b342a7120c),(134217750,2198339945,28,0x449529d9a176ed4d7874f2b1eac48b933edacf2708f12a859a444852c1cb068ca5465dadb0491c279d9a16844a2144493420d0b342a90614),(134217750,2264924521,12,0x54a94ea2caa68616e5cb13a8c8b126244a909306154a937ef70730fb85cae16c5cf0f9df616ad85a971ef0f1d2c56a322cc4a902536952f9d590c259895208893c3c7558f14ec991172a755a30bd795430b22c4883b2655e1d3cac78b9f59e513847ab162909112b072c1a71214),(134217750,50866281,26,0x10af5fbd528eb82e8e122d0a946440e171ce8f322c4af5fbd320dd42c7e148508dd41e4e11231508383cb3a3ca87222429d9f),(134217750,84420713,12,0x152a54830a84312810284b224c48902c5654983518906254899a142188822248488914b042c1c71214),(134217750,2164795497,10,0x5ba50625086218a44526858a096244819933150ea342189214208488c12a843b3269112),(134217750,117450857,12,0x152a54a6b2a9a185b9726c89312240b159506953a54368158685902b0be3c7cb17625485462558902688911a142188822248488914b042c1c71214),(134217750,2197825641,9,0x53b745910344a15289421894081949a16284054a95128dadb0788c2d0e1e665d9162a5160c1cc8808442893b344d091),(134217750,2231380073,9,0x1468c289421894081945a152829912204e9d1a313da154308c6850ab93a41488442893b2665091),(134217750,117966953,12,0x54a9520c2a10c4a040a12c89312240b15932a850862208892122284ac10b072c1a71214),(134217750,319293545,30,0x10adca951269a4621b3548d125160c1cfce887e5df8f3ee8d12b74a944aaaa188ad5625488c6850b3f3a41f977e3cfba348890a),(134217750,2198341737,12,0x54a952141a10c4a040914c48b22440b15952685086220848a2242452c10b072c1a71214),(134217750,2433222761,9,0x51b746144a10c43150814d0a322440d1595329508624850822243052910ecd291a65091),(134217750,119539817,28,0x112951bf7de1d3cccbbb3e4e4604621088521124493420d0b14932a85086220848a224284ac10b072c1a90a0c),(134217750,2199914601,10,0x52a50625086250206526858a096244813a74a9d28926e50eac8613ab0e3a3ca870d18d0a162e4150842248bb2669112),(134217750,2233469033,28,0x44a5468bb26664604621088521124493420d0b14932a850862208892122284ac10b072c1a90a0c),(134217750,385878121,31,0x53a34e8fb3aa8616e1df9e7e759166850a97204a953a5f4eb2185b877e79a142cfceb12a5c848932960e1a322604626040a54a9ee0a9187ec16230bf3c75b972c56a322cc4a90485160e583460844289211245d93),(134217750,2264926313,12,0x54a9529f796286126c89312240b15932a850862208892122284ac10b072c1a71214),(134217750,2466252905,10,0x52a50625086250206526858a096244813a74a652fa8590c25921418a873a3c4150842248bb2669112),(134217750,2264932457,28,0x112549834a953fa8590c3edd42185e1d3cac79762548164449d93222e8508622088921222452c10b070ca34a46046210844a214488b420d0b342a90614),(134217750,2533359721,9,0x16e14a972a251c273c8c3be040f843b32ec8b1528b060e1ea46b2202094c99128d26858ad7a13407c21e89d7430df4203e10e5fdae8430ad3a3da1668548141c368508622090a0c98a87291aa06084448513854664aa34e89d7430df4203e10e5d9162aac78e48506291a4148824ec9ab142d091),(134217750,570951913,28,0x11295191ae0891844211245a1544289342cd0814952685b4204e12084889583511214b072c1090a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(134217750,604506345,28,0x11295191ae0911844211245a1544289342cd0814952685b4205612084889583511214b072c1090a0c),(134217750,2684881129,24,0x5b82e48b9126613a24e851a),(134217750,637536489,12,0x152a42a94f2c55430936244a8a6448b109526da0a27089583511214b072c1071214),(134217750,2717911273,28,0x44a546be782e8e12ecc991685510a24d0b342052549a76d051385d9a2684889583511214b072c1090a0c),(134217750,2751465705,28,0x44a546be782e9612ecc991685510a24d0b342052549a76d051385d992684889583511214b072c1090a0c),(134217750,2785018089,12,0x54a90aa53cb1550c24d8912a299122c42549b68289c2ac589583511214b072c1071214),(134217750,570952041,10,0x5aa54a25ab7537616570957871f973e786342858818bf7af5068532716430b42840e161eecfba3ca873a3069112),(134217750,604506473,9,0x16e8d9a312b64b2a8612d52b3c3c719162552b4e7e3d10a583893c3c71b962e31a142a6081f89328b42ad081c29427dc84b851e1d6a1887f086239519169eb07716e21e70910485063930a46bb3e65091),(134217750,2684881257,24,0x5b82e44b9226613a14e891a),(134217750,637536617,20,0x4c9906e5bbeccb93a585f49b8493b267cf306e23149a16624d81220468dfbf49b166648b9e767c9d1af7b6d5e3709e2eecfb42cc891368548212226ddfaf5da152c7a0c2bd45a156840b2e3c284b324cc8975e1c9af3e3c68ea5475c12470b32645a1524d0b34207120c),(134217750,2717911401,10,0x14a95aa56a23cc205615c39e1c1879a142c61891204e9d2a57387164309c6850b3a3ca873a30408bb2669112),(134217750,2751465833,9,0x1468d9a359655343096a95a23c1878e372c5da1464488182a4e9d1a3138b554308c6850aa91a88539304093b2665091),(134217750,638058857,12,0x152a42a9962aa1858912a299122c427cf767c5c9830aa54bf6cee1f86d9d83f0986e1cbf175aae17861b173c54b546255916606081222ecfab142e55b5944e114ac5891eb06ac1c71214),(134217750,2718433641,10,0x5bb54a9448352d3c30718952231a142058f2b1ea872b122e644a4d0b342050e5ca15b271643096207121418e8c3a3ca872a1669112),(134217750,2751988073,28,0x1124c976645cfa30acce7878c1220ac529322ed6cf270cab6b3cac228cab163d09112b06ac1c3295197ae092385d991684491685510a24d0b342090614),(134217750,2785018217,28,0x44930614e9ef2458f86a6ea963e12a5b81f1107863378b1f0b62c5c39ea953eb56570f175aae17860f676ce7e16e1cb952d518956459818203c952a54e7f1aa03e1fb5587c2f0f180ec4a972c4158f444853b26445cf85467716bc8617860f322c4093b26ac50b9559e5138452b163d09112b06ac1c32951d70491c2cc991685510a24d0b342090614),(134217750,570959977,10,0x52b54ad5b894306158570e502063e387cf342858c10997afdeb9c58fc290a161e71d9f747862a1ce8c2a1069112),(134217750,604514409,28,0x11254983518956240899a1420513878a102b099a10289c2e0c982084889444852c1cb040ca54646b8244611084491685510a24d0b342090614),(134217750,2684889193,24,0x5b82e44b9226613a24e851a),(134217750,637544553,28,0x112553a56e9d2fb558ac2c4abe3c58b9f4224811a106840a27089215189562408bb3e4d11214b072c1032951d70491c2cc991685510a24d0b342090614),(134217750,2717919337,12,0x152a42a94d6553430b72e4d8912a299122c4255ab4f0f18a15b871643096747883a306911214b072c1071214),(134217750,2751473769,9,0x51a346144a15409c2a040c68505322440a93a7464519551916587071548506393041488442893b2665091),(134217750,570968169,22,0x44854ad5af2860ac2f0e1e5020c10a17327164309c747883a30a841a155252c108851c644191a243264c83ad289b85a1522a448d68404343890614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(134217750,604522601,21,0x41a366242a96d0a938560d38c8b12a1540ac28890a5020618685084ca18daaa18482428e4c0c522148d32264c9b3129342d5306918510a24d0e146240c2c18206a112c4c91),(134217750,2684897385,24,0x5b82e48b9126613a14e891a),(134217750,637552745,28,0x44a34b5c12470b32649a1642248b420d0a94930a8dba34feb55270bf3cc8b172a7c8546459910264ada0a2708a8546d6cf270d37e5cf90a8c8b32204c95b4144e1143d09112b042c1a90a0c),(134217750,2717927529,10,0x52b54a941b511e6102b0bc38314083025a1462448163c4e9d29126a312ab0e0d485063a304150842248bb2669112),(134217750,2751481961,9,0x51a366144a2d0a94a342a81584aa428314081461912204e9d191529d1e2d550c2a46952e71916485062214a4439304093b2665091),(134217750,638060649,12,0x152a42a9962aa1858912a299122c42549b68289c22560d14b072c1071214),(134217750,839387241,10,0x14ad52b56e25d430561502063e1c7cf342858c10997ef50cae590c2412142c3dd9f747862a1ce8c2a1069112),(134217750,2718435433,10,0x52b54ad44f286d8c2a043c3830f342858c109972877c388612071214747862a1ce8c2a1069112),(134217750,872941673,21,0x41b346230aa016195430a938560d1c4a8615430a2242940818d0a1031328636aa8612090a0c5221c985234c8993664c4a4d0b60c1a4614428914583043120606a112c4c91),(134217750,2751989865,28,0x11295191ae0911844211245a1544289342cd0814952685b4205612084889583511214b072c1090a0c),(134217750,2953316457,24,0x5b82e48b9126613a24e851a),(134217750,639633513,28,0x11295b837efd791c6c40f844077860f0f665c4b3224e8c8c12448c22108922ec99f44289342cd08149526da0a27089583511214b072c1090a0c),(134217750,2720008297,10,0x52a56a95a898d0c2185408787061e6850b186244813a74a452b9a38b2184e3a3c59214543862112a843a30408bb2669112),(134217750,2753562729,28,0x44a5468bb324f06d2470c8e30488c2e0c084224cb3264510a24d0b342052549a76d051385d992684889583511214b072c1090a0c),(134217750,641730665,12,0x152a53c554d0c2c8913834eddc95f50c2b8472214a04187e78f92cb1550c2c8913125d8912a42549b68289c22560d14b072c1071214),(134217750,2722105449,10,0x14ad52836a64c88d0a1c1d750f158570e18a041812c48903c4e9d29126a312ab0e0d485063a304150842248bb2669112),(134217750,2755659881,9,0x1468d1c954d0c30ace542a8615020c0a2ed0a322440a93a746451a72ae5af2a8613cb0e0e2e5548d48506393041488442893b2665091),(134217750,905971817,16,0x41a70a24c995efeb3ae861a27617c2617871fb6af1b8570f3c5da161cd0a8d296d0813878a102b0ac1c368610270d0c205615838698485064498a87291a5140c506043b3e289d1a76e77d3aa7611cfc7bf3cdc39f2ec8b34285510a644c909b74e97daceb616e1df9e2d49a16285ea322cc0a123ec4aa112c4991),(134217750,2785020009,12,0x152a42a94f2c55430936244a8a6448b109526da0a27089583511214b072c1071214),(134217750,2986346601,10,0x52a56a95a8905e6102b0ae1c254081879a142c61891204e9d2914bee16430ba3c59214543862112a843a30408bb2669112),(134217750,3019901033,9,0x51a3668c2a18550c2a040a68519122060a93a746451e2d550c25548d48506107261488442893b2665091),(134217750,2785026153,20,0x132642976e8cbb9b3ca9184f60c2a761c1e615c278c0f2accbb22c848b2204c4c1c2aa48c2c0811764d489164950a1c22951d70491c2cc991685510a24d0b34207120c),(134217750,2785034345,12,0x152a42a94f2c55430936244a8a6448b10932ada0a2708aa30a9d1e2d550c3f5b42b85e1e3054bb22c4883b26ac50b9541e5138452b163d09112b06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(134217750,3053453417,16,0x106dc2896d0813878a102b0ac1c368610270d0c205615838698502064c995ef4cd1f087d675cdc3ade68f84397adad73af857872eb8f0f1c3662a1ca46a8302120c6859a152829912270a651954ed9d7570df6aa3e10e5d916563c71548506291aa4432264958a1626dc2a74a249d675cdc3ade68f843ab1ea870d185a9342c50baa102aa322cc0a1262545a112c4991),(134217750,34086057,6,0x52a55aa54e31b90c254e5462548ba30788242869316444930e),(134217750,67640489,6,0x14ab54835ae797430bf3e784b12254b904c5930e4851112),(134217750,2148015273,24,0x16e1567479316485033a246a0b922e4499),(134217750,100670633,14,0x112146b74fec113b0b63cd0ab02045b173ec89962451306),(134217750,2181045417,6,0x52a4ecd134c59112),(134217750,2214599849,6,0x14aa41b352cd67878e9c30258912aecc934c5930e4449214),(134217750,101192873,21,0x1123342c52b52835ae797430bf3e7930e12c48902e98b222490a06),(134217750,2181567657,6,0x52a55aa54e31b90c256a312a4530e38e8c1e34411124c59214),(134217750,2215122089,18,0x11a2518df6f81d85b1e1c45a156c5d9102859106),(134217750,2248152233,6,0x14ab52a98dcf2184ab12240f24284d316444930e),(134217750,34086185,6,0x14a7d6ba75cfc25c7bb3e693164c393074851112),(134217750,67640617,6,0x14ab4facfcf1fad74f88f0f2e413164c393074851112),(134217750,2148015401,6,0x52a55acd942248ba307883b32693164449214),(134217750,100670761,6,0x529f5ab5d3e23c5c7bb3e4d3164c393074851112),(134217750,2181045545,6,0x52a4ecd134c59112),(134217750,2214599977,6,0x14a951ad66a59acf0f183874b95766589126411124c59214),(134217750,101193001,7,0x46851a21c3e2bebcf8f6c79b176440a162439306),(134217750,2181567785,6,0x14a954a9c21898917060e1534413164449214),(134217750,2215122217,6,0x15ab5d3bcbe13c5d3164c393074851112),(134217750,2248152361,6,0x529f5ab5d3e23c5c7bb164d3164c393074851112),(134217750,34094121,6,0x14a7d69cfc45c7bb3e693164c393074449214),(134217750,67648553,6,0x14ab4facfcf1fad74f88f0f2e413164c393074851112),(134217750,2148023337,6,0x52a55acd942248ba307883b32693164449214),(134217750,100678697,6,0x14a7d69cfc45c7bb3e4d3164c393074449214),(134217750,2181053481,6,0x52a4ecd134c59112),(134217750,2214607913,6,0x14a951ad66a59acf0f1d3860b95766589126411124c59214),(134217750,34102313,7,0x112146b7477c111f09168559106c79b173ec8d162451306),(134217750,67656745,25,0x5fbf7e34ef2e7e14c1c3426c493062c7879782e48b91275d9f),(134217750,2148031529,24,0x16e1567479316485033a246a0b922e4499),(134217750,100686889,31,0x10a3468947ec111f0b62ed0a916441b1e2858392a498b222419d93),(134217750,2181061673,6,0x52a4ecd134c59112),(134217750,2214616105,6,0x14aa41b352cd67878e9c30258912aecc934c593074449214),(134217750,34151465,6,0x14a7d6ba75cfc25c7bb3e693164c393074851112),(134217750,67705897,6,0x569f59f9e3f5ae9f11e1e5d3164c393074851112),(134217750,2148080681,6,0x14ab59b2848897460f3b32691124c59214),(134217750,100736041,6,0x529f5ab5d3e23c5c7bb3e4d3164c393074851112),(134217750,2181110825,6,0x52a4ecd134449316),(134217750,2214665257,6,0x52a906a59b359e1e3a60e096244abb324d3164c393074449214),(134217750,36183081,6,0x14ab4f9d7c43cbbb3e693164c393074851112),(134217750,69737513,6,0x15a7cebe21f59f9e3e5d3164c393074851112),(134217750,2150112297,6,0x52a55acd942248ba307883b32693164851112),(134217750,38280233,7,0x11a144bfbde70f84fdfbbf5e70f84e5e7621afceb72aecd1fb6e8d3f3e78bdbbf7ed7573b0b52a7578d74619102ee8f1a5e7c7942439306),(134217750,71834665,29,0x16e346387c4383cfa8f4e3d2a352144c393070cfcf3f2efc79f82e48b912ecf99),(134217750,2152209449,24,0x5b8542a4970210893846e548343a813872a15430d13ae8612eb478d70204b12254eb83841d1e4c39307485033a246a0b922e4499),(134217750,101194793,6,0x14ab4facfcf1fad74f88f0f2e413164c393074851112),(134217750,302521385,6,0x14a956e2e790c2e8c261cecf9e20693164851112),(134217750,2181569577,6,0x14a956a9df17218530e38e8c1e34411124c59214),(134217750,336075817,6,0x15a7dcf621f59f973e793164c393074851112),(134217750,2215124009,6,0x56ad74ef2f84f5d3ae7e11e5d3164c393074851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(134217750,2416450601,24,0x16e0b922e4499855921474793160ce891a),(134217750,102767657,6,0x14ab4fba75cfc23cbbb3e4d3164c393074851112),(134217750,2183142441,6,0x52a4ecd134c59112),(134217750,2216696873,6,0x15a956ba7797c2789dd3ae7e11e5d31648511124c39307),(134217750,104864809,6,0x14e95ba736a7b3ae6e13835f9d42258957e3cb9f20467dfba778fc27a85d3a07e120cc8971eecf934c393074449214),(134217750,2185239593,6,0x14e952a73d73716b3ae6e13a3675f10f2ec4aa11240d11a506d5aa98dcf2184add43c8617020e1e302589120ecd134c393074851112),(134217750,2218794025,6,0x1429546254991a7068d9b3950c21874ca84309ccad750c2a46b83820e982a25d99276d899624c890444930e4c1d214),(134217750,369105961,6,0x14ab4fb9ec43cf3b3e4d3164c393074851112),(134217750,2248154153,14,0x428d128fd83676122c88363c519132c49306),(134217750,2449480745,6,0x52a4ecd134c59112),(134217750,2483035177,6,0x14a941a35ab5d3bc8613c987260e5ca896245d992090a134449316),(134217750,101200937,6,0x14ab4f9eecf8bad74f88f0f2e413164c393074851112),(134217750,2181575721,6,0x14a7d69cfc45c7bb16693164c393074449214),(134217750,2215130153,6,0x15a7d6ba7797c2785dd3ae7e11e5d2144c591124c39307),(134217750,2248160297,6,0x14a7d69cfc45c7bb164d3164c393074449214),(134217750,101209129,28,0x112956a95a7797430a60efcf976244a9e20889262c1a3342c90314),(134217750,2181583913,7,0x112342a3be088f848b42ad8bb234c88122c51306),(134217750,2215138345,6,0x15a954ad3bcba184f31225481748513164449307),(134217750,2248168489,6,0x52ad4aa56c67790c278ab12240ba4284d3164449307),(134217750,101258281,7,0x10a3448c70f8afaf3e3db1e6c5cb141c49306),(134217750,2181633065,6,0x14a7d6ba75cfc25c7bb16693164c393074851112),(134217750,2215187497,6,0x15ab5d3bcbe13c5d3164c393074851112),(134217750,2248217641,6,0x529f5ab5d3e23c5c7bb164d3164c393074851112),(134217750,103289897,6,0x15a7cebe21f59f9e3e5d3164c393074851112),(134217750,2183664681,6,0x15a94f9d7c43dd8b345d3164c393074851112),(134217750,2217219113,6,0x15ab5d3bcbe13c5d3164c393074851112),(134217750,105387049,7,0x44851addfbf7f55ce1f0b52a74f175e3c5cba354e1f13f3c7486e3e22b46e3030fceb43841b957e78ba12225d8b5e3cf8e2451306),(134217750,2185761833,16,0x112141b76148868718186854589604591a2452ddab5531b9e430b122567dcf1a5e1522469c8373d8aacebe22ef0eb12a708ab123cf18173f2ba73f08f762cd261c983a22490a06),(134217750,2219316265,13,0x1062468d79c68f8578f1c1ca49b3664d4a8e081ca8c483d385441d302ea312ac483b16e4e99444930e4c1d2140c46da916a4c89),(134217750,369628201,6,0x15a7dcf621f59f973e793164c393074851112),(134217750,2248676393,6,0x15ab5d3bcbe13c5d3164c393074851112),(134217750,2450002985,6,0x15ab5d3bcbe13c5d31648511124c39307),(134217750,2483557417,6,0x15ab5d3bcbe12e793164c393074851112),(134217750,2250249257,6,0x52a55b19d7430a60e5d8912090a134449316),(134217750,2252346409,16,0x10a251685581128c8992a73ee9d03f08f762c9d3b73e75cd2f08d422675f10f16c4a97624c8a61c983a42888906),(134217750,2516587561,6,0x15a94fb9ec43dd8b26793164c393074851112),(134217750,35130537,18,0x11a344b12560da18c42561c30b040c1cc88323459106),(134217750,68684969,6,0x13264ca56782311970614892020e0d4c391124c5920c),(134217750,2149059753,6,0x14a64c9965c18522441c1aecc9a4c5930e444920c),(134217750,101715113,6,0x13264c834a931204d31622a4488383530e444920c),(134217750,2182089897,18,0x46b6c8d322659106),(134217750,2215644329,6,0x4c994a0d262408934c591125224688483130e),(134217750,102237353,6,0x4c99329704625225c182020e0d4c391124c5920c),(134217750,2182612137,6,0x13294c994b82311070614891070d262c8890d4c3920c),(134217750,2216166569,6,0x5299320d9626663838608a9123442418987104c59112),(134217750,2249196713,6,0x13264c834a931204d31622a4488383530e444920c),(134217750,35130665,6,0x529f5ef5d3ae7e13c5c7bb3e693164c39307444920c),(134217750,68685097,6,0x132652b766ca11245e9d3fc21898917060c904c58e0d4c39307444920c),(134217750,2149059881,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101715241,7,0x448d0a35bbd6387c2f8f2f1edcb9f644cb121c31306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(134217750,2182090025,6,0x52a4ecd134c59112),(134217750,2215644457,6,0x132652a5668bd2a7589120ecc934c58e0d4c39307444920c),(134217750,102237481,15,0x46891adaf16bcf87583460e995eb2224fcf1fbd74ef2f84f3f3e5d3164c1c6a41898706),(134217750,2182612265,6,0x132652a5c218abeb3ae8612ec4aa11245c1820ec59a4c58e0d4c39307444920c),(134217750,2216166697,6,0x1326528326cd7d57c45d8953a2d899236d48b5264490383530e4c1d1124c5920c),(134217750,2249196841,6,0x132652a5067d73a07e11e2589120ec5934c58e0d4c39307444920c),(134217750,35138601,7,0x1121468d6ef1f1372ebc79f6468b0e2431306),(134217750,68693033,6,0x132652b36508923c118948932e0c10109839c4c591124c3920c),(134217750,2149067817,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101723177,7,0x1121468d6ef1f1372ebc79f644cb0e2431306),(134217750,2182097961,6,0x52a4ecd134c59112),(134217750,2215652393,6,0x4c994a959706189120ecc934c5841c4c39307444920c),(134217750,35146793,6,0x52a55e7dfd675d0c3aaf8889d1b3af887e33ae8616244a9720ecf9a4c59307444920c),(134217750,68701225,25,0x5fbf7e3426c48b4ef2e7e14c593070c7879782e48b91275d9f),(134217750,2149076009,6,0x52a566ca1124663810e0e1820983bb3269316444920c),(134217750,101731369,6,0x52af4afed3bc8613c429419cfc53a18a89d03f0985220689203d9912e983bb3e4d316444920c),(134217750,2182106153,6,0x52a4ecd134c59112),(134217750,2215660585,6,0x14a941b3668cc98e041c98a443d3834a983a2589120ecc934c59307444920c),(134217750,35195945,7,0x448d0a35bbd6387c2dcbaf1ef8f1f6468b121c31306),(134217750,68750377,6,0x4c9932cf04623366dbd3e75c1930a4488383530e4c1d1124c5920c),(134217750,2149125161,6,0x5299326597061489109839c1aecc9a4c591124c3920c),(134217750,101780521,6,0x5299320d7625599722a448d10906261c4d3164449307),(134217750,2182155305,6,0x52a4ecd134c59112),(134217750,2215709737,6,0x5299320d7625599722a448d10906261c4d3164449307),(134217750,37227561,7,0x1121468d6f71f12f1edcb9f6468b0e2431306),(134217750,70781993,6,0x4c9932959e08c465c185224808383530e4c1d1124c5920c),(134217750,2151156777,24,0x16e0b912e4899854af38389873a3c413160ce891a),(134217750,39324713,6,0x13264c836a7d339e4611eecf9aa4e083834608a91220e0d4c39307444920c),(134217750,72879145,25,0x5fbf7e3445c3074ef2e7e14c393070c78b8f82e48b91275d9f),(134217750,2153253929,24,0x5b8532638107130e483033a246a0b922e4499),(134217750,102239273,6,0x13264ca5c11894897060808383530e4c1d1124c5920c),(134217750,303565865,6,0x14af4fba778fc23d3073cecf9a4c591124c3920c),(134217750,2182614057,6,0x14a652ef8408c2e0c1010983a61c9061a4c59112),(134217750,337120297,6,0x4c9906959b76673f3cfc79d3e618992045489109838d4c591124c3920c),(134217750,2216168489,6,0x13294c8366638386189922a448d20213074c3920c4c59112),(134217750,2417495081,6,0x4ca532cd27040c2912213077664d262c8890d4c3920c),(134217750,103812137,6,0x4c99320d2a4c48134c588a91220e0d4c39307444920c),(134217750,2184186921,18,0x46b6c8d322659106),(134217750,2217741353,6,0x132641a5498902698b2224454891a2120c4c39307),(134217750,105909289,6,0x4c99320d2aeccbb12aecf93e08c442957665d895767c9b820608a91220e0d4c39307444920c),(134217750,2186284073,6,0x4c9932d52e08c441d933549c107068c291221307388890d4c3920c),(134217750,2219838505,6,0x132659834989022ec999996677d39e4611ef0f1d7064e185224688483130e4449307),(134217750,370150441,6,0x132641a5498902698b11522440d4c39307444920c),(134217750,2249198633,6,0x14a652833148d12c489010983a61c906134c59112),(134217750,2450525225,6,0x52a4ecd134c59112),(134217750,2484079657,6,0x132641a5498902698b11522440d4c39307444920c),(134217750,102245417,6,0x132652e08c5c218909112e0c10109839c4c591124c3920c),(134217750,2182620201,7,0x44851a35bb17b188c3220bc78b6468b2c10b0e0e2431306),(134217750,2216174633,6,0x13294cb3c1188cd9526509112e0c1c20213074c3920c4c59112),(134217750,2249204777,6,0x529f5ae9de3f09e9cfc45c7a60eec5934c591124c3920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(134217750,102253609,11,0x11a146897efb63c5e0c9bb85ae9184eac39770b5d6309d5870c0822bc6ab123c6322058907af7f69de5f09ea50675f1312a4482b123cba62c889260e19d9f),(134217750,2182628393,6,0x14a941935e5cebe21e5d8951a46e4cf78710c237843108393d03f10f995d7431177a54e291034ecc7021c1c308488920ec59a4c59307444920c),(134217750,2216182825,6,0x14adc198a46a910e4c096244cc198a46a910264d9935f59d7230976254698108449176645904c593074831112),(134217750,2249212969,7,0x44851add1c2f2c7c32704481f0ef8103e12ab0e085e347eb9e08e16e54be03e29383088f877c181f095587042f1a3f5cf0470b72a5cc21124591016c89962431306),(134217750,102302761,15,0x46891adaf16bcf87583460e995eb2224fcf1fbd74ef2f84f3f3e5d3164c1c6a41898706),(134217750,2182677545,6,0x13294c99c118948970604260e70d222498b0d4c3920c),(134217750,2216231977,6,0x13264cb3c1188cd99d5a75f13d2a5c7bc3c75c1930a44884c1ce222498b0d4c3920c),(134217750,2249262121,6,0x4c99320d2aeccbb12aec5934c588a91220e0d4c39307444920c),(134217750,104334377,6,0x13264ca5c11894897060808383530e4c1d1124c5920c),(134217750,2184709161,6,0x13264c834a97046220e0c1a4c588a91220e0d4c39307444920c),(134217750,2218263593,6,0x4c99320d9a4c4819a4e08184c588a91220e0d4c39307444920c),(134217750,106431529,11,0x42891a35fbf77c79d1f09d587160d3c5d78f0e386129f3265fa67788c27a99d72309710355891e983a61c906222419d9f),(134217750,2186806313,6,0x13264c836a5f139e4611eec59aa4e083834608a9122130738351124c3920c),(134217750,2220360745,6,0x4c9932cf0e1a4617a74cd983275c11230bd2ae080b2275c1930a44884c1ce0d4c3920c),(134217750,370672681,6,0x4c9906957d675c8c25d8952098b11522440d4c39307444920c),(134217750,2249720873,6,0x13264ca5c11894897060808383530e4c1d1124c5920c),(134217750,2451047465,6,0x132641a54b8231383041d8b3498b11522440d4c39307444920c),(134217750,2484601897,16,0x112146645890c99320c9afaceb9184ba62cc4a8b62648a912206a61c983a22490606),(134217750,2251293737,6,0x4c99320d2a4c48134c588a91220e0d4c39307444920c),(134217750,2253390889,6,0x4c99320d297c4e791847bb164f823110a52f09cf2308f762c9b820608a9122130738351124c3920c),(134217750,2517632041,6,0x132641a5498902698b11522440d4c39307444920c),(134217750,34082529,17,0x42b712c58b5b6091185a163c7044c9931838d230af1e38688bd82489d8473c3ad0ab42cf0f1c30c0814a952a7bbacae17c79b972cf4e95395191662548242830fd4bd5f5c17470976855d18389061464599107479d9f3449083),(134217750,2148011745,25,0x41856aa58db0488c2d8b084830a3120e4e9e7261895244695ab54a255c68550c255c0818d0a103ce4e982c88921220dd9a),(134217750,100667105,3,0x14d1124245193),(134217750,2181041889,3,0x14d0914449193),(134217750,101189345,23,0x43830a26b82e8e16a558102952a54bed8f353a70b15a8c8b312a4121418488bb3e2edd5a37120c6871a162052b526840a372c55f9e7e751124245f8f3e8c583),(134217750,2181564129,11,0x428312c58c12448c2d0b342a7044c9930e34b230af1e38688bd82489d8473c3cd0b342a70c302052a54a9637a3118582160e5836d7b850c616a7560e5820c363c5cb153951916625482428308bb3449183),(134217750,2248148705,3,0x5b462d193),(134217750,34082657,3,0x14a850a349a162a50c1ab54ad5bab8acaa184abf2e7cf342858c5ca9138cae430be1c30b1ee10c472bf13ae8612ed0a94bf7ef653ac8616850b38385c7ba3c61d9f34411124245187),(134217750,2148011873,3,0x5ba366cd189532595430e53ac8612ee8f1618d0a153ae0e18206a95ab54a254c56550c38ceaa184b9518d0a163ce4eb8386083b34651874449091),(134217750,100667233,3,0x14d1124245193),(134217750,2181042017,3,0x14d0914449193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(134217750,101189473,23,0x43830a1c4c17491c2d8b352ac0814a951b962b51916625482428303bb3e4888bb73e79c6e27e79f9d583070d7e3d1873e88921228c583),(134217750,2181564257,3,0x16e844a9538cb1430962bc2188e54a9962b2185d1e2c55c1c3030851a4d0b15af3173714eeae6e13a3675f10f2ed0b342ad0e104830a230e8489a444918b),(134217750,2248148833,3,0x5b462d193),(134217750,34090593,7,0x42836e254a9eeea8f85b977a74a9ca8c8b312a40658b16b6c12230b42c78e08993183881f0af1e3847b8248e17875a156859e1e386120c6040a1fa97f5c17470b52a5ca322cc883a3cecf9a2249183),(134217750,67645025,7,0x41856e254a9eeea8f85b977a74a9ca8c8b312a40658b1675c11230b42a74e08993183881f0af1e384609223e1d70491c25de1e6859a157874e184831810287ea5dbfae0ba585a162e9061c28c4ab93ae4c3120ecf992445183),(134217750,2148019809,25,0x5a8362d54f76c12c2d0b146255c9d3c718902288192834ad5289531a15430b93a55c0818d0a163ce0e1044481b92261d9a),(134217750,100675169,3,0x14d1124245193),(134217750,2181049953,3,0x14d0914449193),(134217750,2214604385,3,0x14d1124245193),(134217750,34147937,3,0x16add299531b9657095485063e38f873f2e59f8f3e7afdfbf3af8b29d75b0eb94ebe1285ab658ceb612cd4a153a5c7cc897264cafb4eb9184bbe2c3869d2822a54b93f1ba73f08f7c38e952c90a0caf3df0e9d7c5c633af84a8f2ef8b1c7460f3b3e690914449187),(134217750,2148077153,3,0x5ba366cc4a9950c2d84b3c393d60eb4fc4b070f583440cacd4bb42c50eba3c60a9aa56ad44a98d0c2b84abc393d60db8fc4b068f583840caad8bb42a50f393a60b3b34651124245187),(134217750,100732513,3,0x14d1124245193),(134217750,2181107297,3,0x14d0914449193),(134217750,36179553,30,0x41870adcda953ddee1f0ac1c7082428337bcd1f08d7e7771f1167e3df973ee8d120e4695ba5be2b2185a142cfcb9f214224fb90c43e7ac1ab878e195f19d7430976858a107461d9f34889230e84883),(134217750,69733985,25,0x1061c2bf7efd4db05d2c251b163c3cbb93ae4c312048391bf5efdfa19633a1848393078e961f3efcf9d738dc2b060e3a3675f150a17db1e7275a1c30532c675f0902c3cba2248c3a1220dd9f),(134217750,2150108769,26,0x418562258b30f04481f0e0ba24612e1dd1e6458e9c296161c1821d186440911a3666383966877154ca8750c25869d707121418e04182088921220dd99),(134217750,101191265,23,0x10e0c2a9ae092385b162951b966a50ad464598146254812221e7df9f3b671b8560c1c746d1ab7120c6871a162842b526840a372c55f9e7e74fd1a149a16285675f1653b6be12d8ceda185a142a41f9f1e88921228c383),(134217750,302517857,3,0x16e95aa5571595430957e5da142cfc79e207e251a4d0b15af7e7ed3ae7611c7a75f10f6858bb42a40a50bfc513a184bf144e8611fc2188456ca8590c259d1e7020c10485063b3e691874245112),(134217750,2181566049,7,0x106154a912a6f4363e15820e0c6e5cb15b16306d1230b42a2120c393306d823088c1b491c2d0b3c3ad0a9c4830c14a8c8b312ac0a10a97267dde07611ddf18118441c4831d1e28c8b3a30c881a2445183),(134217750,2416447073,3,0x5ba3668c4b35b2a16430967478eb81031a142a6081aa56a944b5571a15430957274f381031a142c6083b34651874449091),(134217750,102764129,3,0x14d0914449193),(134217750,2183138913,3,0x14d0914449193),(134217750,2216693345,3,0x14d1124245193),(134217750,369102433,3,0x14d1124245193),(134217750,2248150625,3,0x14d1124245193),(134217750,2449477217,3,0x14d0914449193),(134217750,101197409,16,0x43830aa322cc4ab0284888bb73e257b8fceb438fcf176859a152972a3e2c7aa634308612ab04185871214183aae35ceae12afcebf2e3d1873e88921228c583)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(134217750,2181572193,7,0x438506254a95371f16f72c3e1deec47960e1edcb962a72a322cc4a901962c609224616859a15382264c38b207c2bc78e117b04913b08e7879a166854e1848318102845d9a242d183),(134217750,2215126625,7,0x10e0c28952a54dc7c5bdcb0f877bb11e58387b72e58a9ca8c8b312a40658b16707512309d6854e089930e2c81f0af1e384609223e1c17491c25de1e6859e1d6854e1848318102849d99222d183),(134217750,2248156769,3,0x5b462d193),(134217750,101254753,3,0x5b9f3e21c6e2ab8aa71b84abf2ef8b3e387ab64b1c6e12cfcbbd2af4e3f3c74a2c18386d5c6b9d5c255f9d7e5c7a30e88921227d18b),(134217750,2181629537,7,0x43850624cbcd2c7c2bc78dbc89c58f8578f1db2488f8755d2470973cd0b342a70a54a9b8f8b7b551f0ef6e23abc68f6e5cb15b575058f86eb68470fb75b4612af0e8f3d7a860b1f0dd6d0c611ef0e967878c2c10b072c1a71214184493b342d183),(134217750,2248214113,3,0x5b462d193),(134217750,103286369,3,0x5b9f3e21c6e2adbac71b84b3f2ef4e1da5ee271b8483e2cf8e3f3a78a2c18386d6deb9d6c259f9e7e5c7a30e848a2247d18b),(134217750,2183661153,3,0x16e250ad8d0b2184b513ae8612fc6281184454cb1a10c259c1c7020c10193264cf4dc5ed739b847d26859a103a7070da1c62811848529933e38d2308dae7388c23c73a3cd0e167040c084830a230e69112424518b),(134217750,2217215585,3,0x5b8942b6342c8612d44eba184bf18a046111532c68430967275c1c7020c10193264cf4dc5ed739b847bd3a7070da1c62811848529933d38d2308eae7348c23c6b93ad0e167040c084830a230e65112424518b),(134217750,369624673,3,0x16e7cf38dc555f97f4dc454f567e5fe3b1167e78eac18386d5f6b9d5c255f9d7e5c79f4449091461d18b),(134217750,2248672865,12,0x438706154a9b8f8bbded1f0af1a3db972c56a322cc4a90244438ba13e7ac1c36b9db4308f9f3d60e1b44eda1847d4a9962da184b1558704182088921228c3a3160d214),(134217750,2449999457,3,0x5b89469342c56bcf9f3ae71b8470d9d7c43cbb42cd0a9029427cf58386d744e8611fc2188456ca8590c259d1e7020c1048506230e8489a444918b),(134217750,2250245729,3,0x5b462d193),(134217750,2516584033,3,0x5b462d193),(134217750,34343649,28,0x1128c2af6a66d8226e11af0ebe1c79d9a3fae0ba384bdbbd850c2385508787471f7469e1e302908322d0b3420d0a9495067dab17508158483c3a79d9a3f75b41f847dbbd42d8985912b0e0787483f1edca972c7dd1a7878c11440c52c1ab042c1c90a0c),(134217750,2148272865,3,0x16ecd19532a7d42c8612c90a0c7071d1e1ce0410306ad4a9512d5199ee0691846b93a54f38385160c1ce080830ecd19424510a),(134217750,100928225,3,0x16e9d1a33af5503b08e7e79b96685083f1efce952e7d10a4245193),(134217750,2181303009,10,0x438352c58b5b60f1185a163ca8708393262a1c22f4cc2860dc235e1d54207342cf0f1c309061462419976255d9a224d103),(134217750,2214857441,10,0x438352cd8b13276b81e4611e35e1e665da1654384241870ecc98a8708bb81b8b0a18370b570280f0c8d028b63543840f6859e1e1af0e9c665d20c30518906255899224d103),(134217750,2248409825,3,0x5b464d18b),(134217750,34343777,30,0x42836e1cd347c436adca943e12ab87242831f9d7e5df8f0e7c8ba342adcaaf6aa3e3936f54e3708d4830a3f3a60abf2ef8b3f1e38fc4a35ee353ad0e176858ad7da75d0c25da1620528549f74e81f847be1c5b84311c2090a0c7461d9f348c3a12288503)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(134217750,67898209,29,0x10a0db871276b79c3e16a56f1f10d1c52b2c3e22c90a0c7e79f977e3c39f726488ab746cd1893eda95430bf2e39e8d18d0a153041f8f3f128cc6871e8d2b5f59d7430976854814a1538c6d430bd1a5784311c2090a0c7261d9f328c3a12288503),(134217750,2148272993,7,0x10615bb31264c9dae088f875c17470976859a151e35a103852e56587c45b5b5d1f0b52a5eeb5d3f0dd69e3e16a5ca8f5834e242831d1e3ae8c2a1c6ac54b534d1f10db9e287c2b870fdb5c17c25cf342ce4ea41850e3930c48312aecd191445183),(134217750,100928353,3,0x14edd1a353d9d54309c68508372cfcf3f1e8c3bf3a54f974245193),(134217750,2181303137,7,0x106143a96ac4d347c435e1d387b01f118b5630b8a1f0ae1cf0e9c3d8318b060a1f0e05e347342cf0ebc3c70c0f665d20c28c48312aecd131445183),(134217750,2214857569,20,0x10e0c3b16614ec2f387c23b5c0a1f0fdae03e11c3c53c3cd0b1d398318aee0c1a3e11af0e9c30c4c87665d8956240893a345a1520848a3260d20c),(134217750,101450593,3,0x16e5caab59657116b8d0e241850abf3afcba30efcf21223879f442918b),(134217750,2181825377,20,0x43850e64e99ede68f85e1d38786aa1cac787546850b952a5d1aed0b109972e0c818e0b3618700f633c7709d83b0ba3c606b438d0b34205675f1516840b6d3ae761da7c479a162a5d0911e8c39a1c88523160d20c),(134217750,2215379809,22,0x1121c2830ead4587c4f0f1c3bb8f88ad4a9775b5d1f09d20b069c6e54bab1e1dd9922a870a172e55b3ac7e15c7960d1c8c38f442918b063264ca30e12a142d08322d080d685472418d0e14),(134217750,2248409953,3,0x5b464d18b),(134217750,34351713,7,0x42836e254a8c4815b575050f85f8f3d7a85b1372e59e1e30b042c1c7064c98a840eb585e88f85f8f7e5df0e3d7af44e1f0af1e39a167875e1e30d08342a7120c287efdfbd7f57563f0eaee26870a1d6e54b171ea873a3cecf9a2229183),(134217750,67906145,29,0x42836e1ceacb0f88b242831f9ebc7c439f977e3c39f726488ab7468c4b3537595430967870c3f2e31a142a41f8f3f22251aed0b352e56bceba04612ed0a90282284aa972a62b2a861c05cb2e1e78aac383aa718a04612ab0e082090a0c7261d9f328c3a12288503),(134217750,2148280929,7,0x10a0dbb362658a943ab2184b312a4121418715087478eba30a871ab562a58db0788c2a8708685920c28718903ce4c312aecd192229183),(134217750,100936289,3,0x16e9d1a3eceaa185a1420fce957e3d1872e7d10a4245193),(134217750,2181311073,7,0x43830aa58b16b07881f0b42c7950e107301f14c98a840ebd850c0f855081cd0b3c3c707984830a3120c4ab32eecd0a224d183),(134217750,2214865505,7,0x43830aa59d70747c27701f15dc1dc4770a181f0b570280f0c8d028b6354384342cf0f3c3a707a41860a312ac480a6265997224d183),(134217750,34359905,7,0x10a0db89330bd11f0b42ad081c297d050f86a546240aac38212141978f886da99126606859a1538c0814116d050f8540818bc6987e79f9d1f36a372c90a0c7e76f371546e5921418fce8d7e3db952e7efdfbf12da1d3f0ad1a3264cd705d1c2d0b3420706a41851a951ea84173ae8f3a30ecf9a2229183),(134217750,67914337,7,0x10615b9b1267d85e3e17879e186840e143b76fa0a1f0ac1072b2c3e22cfcf1d485065e3e21b66eddfb7c07c2c481538bc6bf3c61f9d1f76f3715d587060d7e3df9d6e54b9fbb7eedf89b6ab9b85a1628b060f1a5ce312ae4c3b3ee4e991445183),(134217750,2148289121,3,0x16ecd19953ea1643096485063838e8f381040c1ab52ad54db0788c345a152c906147070f382020c3b3465187424510a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(134217750,100944481,3,0x53b7468d4f67550c271b96685083f1e8c3bf3a54f974245193),(134217750,2181319265,7,0x10e0c2a962c5ac1e207c279a16107301f150c143e19983068f8707581f09d1a22860a1f0b670180f0c8d028b63c2c347c23443c3af0f342c707984830a3120c4ab32e29d9a224d183),(134217750,2214873697,7,0x438352c59b1ae040f844241874e42c07c57707581f09dbbf6068f85e1e68586bc3a7078a4830c1462418996255997224d183),(134217750,101452385,28,0x44a30e160da23e1ef0447c27f6d7047097bfde088f8662f1cbc68f3ef0f3c3a60507420c8b42cd08342a525438343650f87ba0a1f09fbada0ac23eff74143e1ee8287c2fc7973ef0f3c3a60887440c52c1ab042c1c90a0c),(134217750,302778977,30,0x41856e1cd347c436aef72a3e12ab87242831f9d7e5df8f0e7dd1a1446dcab52a257c18388c2d08157e5df167e3ca2c1838c083f22251afb1188bb42c57823110282284a9eb06ae1e3b8431082090a0c7461d9f348c3a21484883),(134217750,2181827169,28,0x44a30a1dadb06d1c27a62a10a873a3c6af50db08e1542073a34f0f180e2908322d0b3420d0a94950e0daba86cac27aa77c5086121f7742d84b3a3c6af50dac5612ce8d3c3c60887440c52c1ab042c1c90a0c),(134217750,2416708193,7,0x10a0dbb16665b43a861485064cbe8747c2b478c5439d1e1ac4a9d20e8c2a106ac5499ee0691846aa1c906146255c9d10e4c3120ecd192229183),(134217750,103025249,3,0x16e8d39d34e3710db8b0e24283073f3afc7bf3c5c8230e7d193424510a),(134217750,2183400033,10,0x10e0c3a96b7db01f09ec07c460a6e3e22cc4854b5bed80f84f614303e19979e1e38a87084830c14dd6c5bdcb0f8570e3d61a1cdf0c460a1662407b32e1dd9a224d103),(134217750,2216954465,7,0x428706a58df0207c22301f1184830a6e3e22cc4854b1be040f844614303e199337c0d1f0bc3a706aa1c20c24185226f72c3e15c3865868737c31184830a1662407b32ec4c912629183),(134217750,105122401,23,0x4186cc991b74674d38dc436e2c3890a0c1cfcf107e75f8f3e8c9a21484883),(134217750,2185497185,20,0x10e0c385637c081f088c07c5850c0f8664cdf0347c2f0e8d7878e2a1c207987668507665d8956240893a345a1520848a3260d20c),(134217750,2219051617,7,0x41850ea58b33267dae04611036c2a1039e1e3a7301f160c283e1fb7c07c2f0f3c3a707b32e6120c28c48312ac4c931445183),(134217750,369363553,16,0x4186c4991a746dfb3aa8617e75b963ed0a152e8c3a32684883),(134217750,2248411745,7,0x10e0c2a933bc2f1f08eef0207c22301f1184830a31215264c5e347778103e111850c0f8664cef0347c2f0e8d38a8708309061462407b12accb8a224d183),(134217750,2449738337,7,0x10a0c3a96ac60f103e1543841ec07c462d58b9e207c2a87083d8318a660c283e1df0607c2586aa1c20c0f665d20c28c48312aecd132229183),(134217750,2483292769,16,0x1068d1a71254ecaa861e2d9d0c27560d9d0c43c72215c218840cf67550c2e4e98461cbb42854ca3260e1b12684191),(134217750,2248417889,3,0x5b464d18b),(134217750,2248426081,3,0x5b464d18b),(134217750,2516845153,3,0x5b464d18b),(24585,37366,19,0x4b977edd9bbbbe481858902a44d5abdbbe501859102c4aaef8beae12b41c986649890625489a3376f50cb181fc24199234dcb332265b952e7d71e5a74509a126ae302a4e12ab4e899579d9f5c7853b346599720cc933226d18b),(24585,102646,10,0x5ebd7a6c3ddf280c2dcb93562d40812f4e9f385a4c3bf6687c903098b9c3ee0184e7743e0613066ef78be0616644cb72a5cfdd767dd9936b4e9312a85aa106971e),(24585,2134262,29,0x1264d19d62c3e386a878c248e174689788e228f0e183c45193404150a1622f489762aa4b230bb366a9b922e4d98464d010162170a3cf4fbd3865689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(24585,33591542,24,0x40973a6d0f29612c2e8d12a5e52c25849527c59d123451e1c3a7919316a04a814229ca935b1a16270965c7848a462c9b022c0a302480410),(24585,268472566,19,0x4b9702fdbb365811306aae2fe22ac4899b36bbcb17f09a6649b9532cc8973eb8f2d3a41408142684995571ad5270e35aa5617668c955a75997142500820cc933226d18b),(24585,39286,9,0x5dbb76759b379c54a270b42859d1a36628690384e121418289030ba344981031592449030b32649a976859810284453e3c7ce158756ed0ef19e0c2419923eccd97a14285fc5f540c27d99b3051997258ab8ab577d9553c2ecd9f3cd0e3030d0b302452f5dc67815c2d0a1c3cdcfb336dcb33245c815af41c9866498903eccdb32ec4a91274e9d3a156e63038ae138dcb1560508393048b9ba74e8289220616c59a9528e4c302048bb936451930e6569d),(24585,561526,25,0x4dbd2ebff4cebe12e8c38b5c28f3d3ef4e3d2a761cb953aebe38ecf9e346efdeddf287c25aadce1f707c271c9823deef8f84a9abd77be1f730b83070d372cdca973f42e635c0e613841c987244dae3c283ad3aa4589),(24585,104566,26,0x4e9b2645e7a7dc1c3064ec3bf4e9ba246cfdfbb72ede6e58a9c7260c9bbb4fb7d103091766ccb72a7cb87bfdbe48187b7f119766cfdfee77c0c27d99b2e8c3935a744aa102aec8b3fd501184dd54c0461336fccaa830ba244dd1b7064c085a24ebe3ef8e3e2cb851e),(24585,563318,18,0x102850b13ac3e387950a35375a54470bd38d4a9d5224c912936754a943c612470917a64a96f12c4d8b147871d1a3c7540a5024c089122e59ab8b988a99604581438b8f2d3a284a010c0c10),(24585,2136182,8,0x50a1627587c70f2a146a6d8aa9448c2a851a7a71c9b3aa4499664c8929d36a50a0eb092385c99664c8b62ef8f927c68b78a62a56a833226df1f6c5c9b624f8d1628f0e1d3ca05281261010),(24585,33593462,26,0x13aec8a9e554a984a2020216893af8fbe38f8b1e8122e56c9c589c25af70fb84e1746cfb22c4a9e58b84e126c08b42ad0b302450e2d3a26b5cbd4fbcb113746cfad1274b3028e0e30246082e3ca840a),(24585,268474486,24,0x409b3a8d2b6db092384d922342cb3364ad3336cc911461c9d0a55d187665df1f666c9be2c45d1235428d7461d9977a7d99b26f4a927245c1a3278ea814a0488a7266c8b4e4dae3ce0d0a3a66ae98aa4e1c55c5a633ab84b992ab4e89605118726c09302280410),(24585,2147522678,18,0x409b3ac507850e54a943c612470b32645e992a5b67944b0b62c51e1c3163baa9230ba3665f1c7460d1eb161e9c32a8d283028ed89d65d1b3cb4e9a526541850284889122e59aba62e2b84a99604581438b8f2d3a284b03080410),(24585,626806,9,0x176edd9d0df247030b72e1d58b502053e3c7ce15950ef5ebcf9438185b972c7ce5cbfc3ee0184ff15b8061377f87dc0309fe2b700c26ca1cbbdd0f8184fb838e4d98341d71e14a45a9106569d),(24585,2658422,30,0x4a9536c587a70cd4a141d612470b93245b177c7c916f14c56a872c288e122e4c9b6c48b147870c230e750105224588bb225d4f2a508c3e2988c1440405885a24ebe3ef8e3e2c6970a),(24585,34115702,26,0x4ebb225d7aa99d7c25d18716216893af8fbe38f8b1e930e05ce32709c37b87dc2709f746d91625c64e13858122872e3028e0e1820b4e875c784aa16a840a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(24585,268996726,8,0x4d973abd7b16e874db096125cb6c238489b30f8d3d3258aff3ae5e1b2d48bd3257f5f1506c49b142d41a946a45e992a6cbd9aef8b3f2ef4a917a65f9b3e79187170e4d096e4d9132a0c07542c51d872a75096e8d923c694180ea45a81425010),(24585,2148044918,8,0x4d9d2e850a942a6ec248e17469c996a5cb122a44c58f29508c2f4a99f14c543cd54470916c49f1a2d43cd944b0b62c49a917a64a982941e147860e230e2cf49b0f4e19506151a542c51d956273e3c7169d34a0c2932a45a81425010),(24585,104806,23,0x439b76eb73e56eddbddf0fb985d9b7060d3e3c71b963f7aed2b7fecda584d927c68e1e6e59b9f2a644d1a97bfd574709e7a7ce5bff56d1c26db9f2daa388a11a779b96fdbc54dd123479b9f36d4895bd4ffd6947091a7fd2da585d1a24e4c39226cf3d38f4fbd2a656893a1ecd95a24eddb56970a3dde58cf84d1fbdfe34cf84f3d38b44bd3e76fddb4b853e3471b963cdcfbd3a54cb324cc8b3368c393),(24585,2136422,26,0x13aed4f2a914c252a50f36a94c24a957aa75d4c25d187746c9ba2460a2020116893af8fbe38f8b1e810eb56cb19e4c2c08972992d8b2c675b0b3225ee595a272c71193ad0e3030c08942cc8913a75a9dcd32716c2718182e59814234dd1b6044923261c843a142b50bdbe4fad84fb336d0e182cccb942341d186644913a142953a14dd1b305cb142342859b2b4e89a7b28923878d924709c6c58b99746ca117460923261d01008b8f0a),(24585,33593702,28,0x136740e1c289c3c3988d56716289c2598127068c712384e16060a10a14283051226174689113176f50a1c3889384892ad4a833224cbba2460d1f6859a152880804157605ac5c549c2c0892ad4ad3336c08932ec0918214283091226124610100901a106810a3e2c55f1a7c7d70a3c2675ebd032a5c5b0b224e0c10a141d12308080480d08340850b1a1552a202011f16785170a3cf4fbd2ab449d),(24585,268474726,9,0x5dbb4e9c3a6892381851247130a48923e16858a0460409073646cd0b38b0a9384c106649d9a3742b6efac4e12d49f1a7c58f146649890666c8a30e4e1b70edc9973e56050a1429d5bfde2fab84fb42c5599726e4d923052850a7aa892385b166a54bb936cc99228e4c11094ead3a70f8c554b0b72c1e73a14e8f322c69818365cab0284aad5bbde322985b963eccdb0245ca62ae2ad5fdc645709f3cd0b302452f5acb1aa7c26970a3cdcfb336dcb33245d1872a4e9b936c09312645004206569d),(24585,627046,28,0x4d9d0eeddddf247c2dcb953f7af6ef943e16e5cb1fe1cc57fbe1f7309fbbc6389c912aecf9b28e0c1a321d58b152aebe3ea4c8b7c6970a3c264d99d65e183cac51bafaceba384bbd3e45e95461c5bd32b449d),(24585,2658662,26,0x13aecbaffd53af84ba30e2d6893af8fbe38f8b1e872e4cdbcecfbd3875d18326efd6bd5b77d21f0b02050e12ddfc45af59a0fb8893854449030a022a0008a882208e308508b820e8918ef87dcc2e0c1938dcb173f72871956e612071d187448dad3a243ae3ca858a),(24585,34115942,30,0x4ab56984b1579d85d2c25df1f7875e143976a40f18484c210a9d7c7db176c51f1c2cc08182536bd7a1e52db184c634b6ae1ca96d6c2c0911401087fe52de128f4e162bfd33b784bbf3e75589368c38bbb2ebd54cebe12e8c38b5a24ebe3ef8e3e2c6970a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(24585,268996966,9,0x5dbb0f77c91f0eef923e1ddb247c2f8d1e37bbe48f85f1e2cdcb879d66cda612c4f8b126040c117c68f2b14acd8b3e561cbbf7b77ca1f096abdf0f8f85c9823deef8f84a9abd52a200842050d9f512c24b57d44709109c62fb385811606081434dcb372a5cfae3c2a84ae31acac22aebb3fc6388a9a20e4c39226c3a9166569d),(24585,2148045158,7,0x12e6c9977a85ce32c64c2c093d2a5100420e48b93069e9c5c78d993a2a74a977685db9c658c9858124010a1520e48b93065f1c3668f40b9718182966ed9adc6c9c26ca91b55b8d9584df0e623466db8d944e136e0d383262ef18c8e616060cb022d0a943842e5dbcd0b1529428388922617264898bb7a850e1c491c2488b83068cb42cd0a9438808045c7852d3a2518b),(24585,2723942,10,0x17af5e9b03470a130b4281158b50204bd3a7ce1693021ddbb671a1f270ba3661f711270d6e224e13743e89385d1b3044f9cb98b98af7bc62e613ed0b143977bc687f09f7071c9b3172ff0fb88e13e71c9b72608990e1169d12a85aa106971e),(24585,34181222,26,0x13aec89752aa645309440105885a24ebe3ef8e3e2c7a4c087738709130dde31709c3c388938489f6859a152872ff743e4e13ee8d985a743845c784aa16a840a),(24585,269062246,9,0x10254e9575f1f3479499170eeddddf247c2dcb953f7af6ef943e16e5cb1fbfdf0f8f87ba1f1f098abdbe889848f7c3ea61ee87d4c260a372cdca973f7eede6e59c912a5dc98767cd9a321d71e562c5049d2aebe3e68f2932a45a8142169d),(24585,39410,2,0x13a9527c58d1e4449193404110a),(24585,561650,2,0x12e5509739d1e3660d202088909462d10a),(24585,626930,2,0x12918b402110a),(24585,563570,7,0x42810ae59ab8b988a99b2b44bd3274e3022c0c30284971e2029182),(24585,628850,2,0x12274a9175f1f7c70c1a3cb4e89402110a),(24585,629090,2,0x13ad5a9b76ebe3e71c9912db189f9f7871c993a6cc54caa914c251f1c7c58d22248c3a0087910a),(24585,38326,31,0x1361d9bbbbe48185890665ca91ab42adac60699c2698186e58a106648bef8beae16e5cad0726199262419976254899bbbd6a93859972acc8bb326c9d3bb4e9d0612440c2fa488185d1e3461b966a51810245ca91464d59b52645899346a6aa220612966c3b346d8186050811464de9c7a545bd32b449d),(24585,103606,17,0x439b269eb0225e12f5ef3d38ecd3f3c7f5817470bf3e5cdd3a75ef7fa408e13cf4e35285893d3e6da972a229eaba25e17a7cbbd2ae4d993b769dbb34308818687d1030be3c68c1f2e5569d566d499522048b977ed56c9fc458d5bb4e4c197c68f1f5a7599766484b3368c593),(24585,2135222,24,0x40a726ee98d04e138b4edbb5597067c58f1f707169d7069c9b322518b26c093028c08909b265b936668d3726ccd3a543ce54470947070d1bb7d7292384ddb9c92258d869b62e5831f7479c1c746cd1272648a3262cea020a0488),(24585,4232374,28,0x136edd9d661d966449ab166e0694383616050828106033e3c7cac08756d55665cde58b4ce1766cd3024534c7134285589126e0c10522d48832264c9a35d7471177a7de95228c9a0202c42d12f4c9d),(24585,33592502,8,0x4d970e83324cc89337428d0a6d4b942a4a853d51c45ca50a979e9f7879c1a38629512470eb4cc8e16c18b6a8e22e50950a1529d2c248e17468d967a70c352e49a942a451931676843a0cc91322a0c291625010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(24585,67146934,27,0x43a126ae58d6ae12accbad3a2500820cc8b3244e6c990e4c19a34286a922461284a779cb08e17870f54d58511c252beadae8e12ef4fbc287171e0c62850e58491c249e9c30d4a152345e957244ca02020ea326ac48b),(24585,268473526,24,0x40a726ae98d0ae12ab4e89462c9b024c08b028426c996e4d99a345e953342a4eaef8fb62e7a9d7e58491c2e8d1f36d8b862c4a9eb8288e125aa388b94a14ebb6c248e17468b3d3e6da9724d4a1572648a3262cea020a0488),(24585,562486,29,0x43932e85eff1807c353fc6683096f35c60c250bae0c79e9c20e4c3d2ae48bd3e6cc878f1a750ff280bc3fe502f87fd328309536f8d106c51b127c7df1c3c58bdebd7acd96112c0c2c081822ecd9a7a64b3d2a7ebdebd4329e05f09034d89362858bbd2af4f9c5c783230e2d689),(24585,105526,22,0x13aec7876ed7fe658e16644c19666c9b6245edff3363e1fdbc54dc9132d8917368c9875a24ebe3ef8e3e347a1dabd6af55cb17d5c255e9d3861d996644f9bbfde4fb584fdfaf79e9c2a75d9f366af5eaba3f88ab62872f3d3874fb336c8d12b4ccddfbda653b584e3628cc8b72a75b9f666cd33245c9ae3c98386),(24585,2137142,22,0x13aec7876e87fa658e16c508332265992270d993365edff3363e1fdbc54dc9132d8917368c9875a24ebe3ef8e3e347a1deb542d69962b616050c201041991367e850bfbe4fb584f94666c8c892e0c98bf93f89d9b3eb4e89402081aa0d8a3322c8812a1a658cf85b1420cc8b3245c9ae3c98386),(24585,4234294,28,0x136edd9d66cc3d1f715c3bbee2385810289cb87664cd9181a50e138581420a04180cf8f1f2b029d3aba62e2b84ab02848dd5ab7717dc670be3c7d99b2e534c713428549d5a6c0939365d814625589322e0c105220c899346bdbd5b5d1c26cbbd3f66ba30ef4f98666d9972645e95404042d12f4c9d),(24585,268475446,23,0x43a11ad4eb757fd32c709d32dcf9e6e558143139f1e345ad653b4361d329dac2d8a1634b8f06666d00820cc933224e752ad4d811284204db7d3cda584dbf3e76c2932a0c091122c53aba62aa584aad3a6ccb022258184021814214e0505d4491c2d4a9474604302045d1b7c7cd12a775b95a7feb337848b72a75f1a36d89373e58f23269c307),(24585,627766,29,0x499322f798960617244f3d3ef4e393660c8b932ef7f8c04617244f3d3ef4e39306ccc78d3adff4c05e132f8d7f940be1ff4ca0c255b147c71b127c68dbe3e78b17bd7acd9bcecd1b317bb8112f0bb36688bd2af4c963f7abe93c0be16c50bbd2af4c967a7ce2e3c191871621689),(24585,2659382,29,0x4981224de8de65897858122cf4fae0c79c1c7069c9b461d811326080b930e5d07245c98361ccce8d1e83624d8a177c7df1c2c7af5e7a7ce50a0d8a12b3428362848ddebd9348978777d12f0b62ed8a12766cf9abcf4fb834f0a1c2379c1a7070c982cb8f06461c5a02021689),(24585,4756534,29,0x499322f40f3278bc2c09383440f3d3ef4e393660c8b932e83922e4c1b331e7515d1c447fa572f099fd7c46e83528d48957e7cf17bd62f59ed12c6c245d9b3461e993f46bae8e22e45e957a65e9f38b8f06461c5a02021689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(24585,34116662,26,0x13a1cd8122f5eef2c4ecd9f60518122ce0e1821428529103616c58a12bd7aa774a85e128f4abb367cb383861010107605fedfc5dcef8d8729df6b0b22458b9f566d69d20a4409177ab56817a6f0fb896150604bd3a70430205091f4e5d18b4c583868d764cbace895074490107460b9b10b449d7c7df1c462c3be2cb831e),(24585,67671094,29,0x4981224f79625e1726ccb022c0918208c38b872e4d07261c91326c3ce8d1e83628d89172c7a850a1ab0a2385e1c2941a942ae4c98237af3d3e72850a95de9f3979e9f7a70ab93261b1722d8a1624b8f06461c5a02021689),(24585,268997686,18,0x1026c99741c917260d998d1e7363c5cb5ebdda458d85d9b3e6a850aec248978796124709bedf44bc2e8d9a3fa3092386fba3669e9f2ae4c9130d8bb6285971e0c8c38b3b42c59bb42ec3deb7d1c21da973ee8f142a6d69d3445499506148b1222459ab8ab8a1cec5e552c3c698ab84d373e793860e5f4c7116522ca995a7581460444b03080410),(24585,2148045878,9,0x40873aeddb95ac658b4ce1c06cd176049a16298ab8ab3024dcb176050c312254cd8b55b1adb1f0e35b6be12ed0ab02250dd5c5c552c2558116050919acc0a302461f1a7c58e1ead5981424b8f262c9cb860f66cb0226159b5264590b361010bb42b71b470914041f1e3868da830a4ca9162169d),(24585,2724902,6,0x1021cdbd7acd9bcecd1b3179a44b230e48e2ddf44bc2d8bb62848c3b36688bd3258fdeb379c1a3179a44b230e48e2d1c448c2d8a1236e0c1a22f4c967a7ce1d52245d6bd7b791f530bd3a7ce144e5d3160e22b5ebda4ee2f85e9d3e70ba42898b260e1171e),(24585,4822054,31,0x4dbb7675987bd6fb9853970eac59b810f4a1f730ab362d3074850228106033e3c70ac0873aee332a3e1b0f8d393045b972af8e1e4c18384522d48832264c9b366f3d38fcf3b3460dd4511c4510047a708bd2a2c42d12f4c9d),(24585,269063206,4,0x13a1c68fa64b8986469930261316d499566c4be3455b127c7db142e585c9bb56addb58d0c2984c6d8a896124f8d362cfcd9f2e50cd9c68609c2634c55130d6c55487c24ade58b4ce1db1652c24b03a2460d635bcde1ff8c6bc269c9836dcf976858a192b76eee8923e16e5cf95b769f487130a89223e1ddf487c254a60d54491c251b952ef8b123f76fe9934261e34484c249b966a50b957c7cd3936e4c1922b4e89462c39e875ab5ebd27b9df4b0ad3a27b9d22f0a91265d9b3e689175c7931648505a60e19008),(24585,40370,2,0x13a9527c68b1e44491934041106),(24585,562610,2,0x4ea14285d9ae449992e4cad1275e1c2260a22248c59e4041106),(24585,627890,2,0x13a4d6ad76ebe3e72ed97860e5db18d0c2984c3e34fcd9fb58d6daf85f1f36f8d3c3070cb52254b94baf8fbe38f8d16444969d128c5a01079106),(24585,564530,2,0x4e8d423b62e511122c79010461d106),(24585,629810,8,0x42877a15ebdc3ee2585c187a74e1a247d3975c793160e19002),(24585,630050,2,0x1191874011106),(24585,1073779126,27,0x43a1265cdff180ac275d9f7668519ab8c0a938715715d6870a3b3e64aad3a2599720cc933224e74da75ebd3a1cb088184c3d38d4a302048b1523468d3b2c0c122057fd57470b52a44bd3af4ea3d38d8a302048b3d2a45f973f4ff5f1536c48b3d2a5dc91767cc9d0c8c9ab14ac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(24585,1073844406,27,0x4e875aae332cae12b32c5018729a05b0882994cb01855083459997664999126ac58a952e1d95061499664569d26244489b4ebd3812446c3fe902385a942c49c992a469c0ba43616c5896b02e8e16a54897a74e04911b0c0922461818491c261e9c7669b142c49c997a548bf2e7cea3262158916b8506),(24585,1075876022,18,0x1024488772b322cccb9c605199b26ac5ae0c2969d12c0c10872e5a8142599b2736750a092240d85b1622529d34912c6c2d8b393244bd1eb9491c2e8d117264d980ca851d52251931680808),(24585,1077973174,24,0x1025cd9d46dd48963613549247112e6a446c268dd0f12446c249e9c6a50a91a6e48b9366431d464c5a814a0488a72656544c5615c1969db2b4eba36e0c9a142518b26c09302280410),(24585,1107333302,9,0x102548a6c08b02461193170eb56b5962d138581134ccdb0305ca653144e1ca6689c395731384de544c4e13068b56665d814645892e0c4d58b14421d0a0cc89250609a020a45a8142169d),(24585,1140887734,24,0x40a72a4d660532a262b0965c1848a462c9b022c0910973a6d1a752489784950e75a91c2539a924709237e54c2385e9c2a468bd2ae48993a8c98640405a812a0508),(24585,1342214326,24,0x1029c9955b2a265b0965c18509462c9b024c08b0284274b9b468bd2a66854a75f9612470ba347cdb62e589288e2a6d8bb62458a50a75ffe74470967a7cdb52e49a942ae4c91464ce8b0c8082814a0488),(24585,1073781046,23,0x439d4a9d66050890a1b2450184a24894061a1d2450184c353a57648a0309423428289220616a54a117460d53ea048ac2e8d1b60618146044812bb6e9d3d66440c2c081222668eb3368e12347fa66830907244cad126ceb73edca96149c307a166cad1276ef78c0fe13ffe34c1856897a7cec6c67806c219b966e7de9d2a6599b20cc933228c393),(24585,1074303286,28,0x4d873aeddddf247c2dcb953f43881c2b0f0e623442850712280c3c38881878712030b42c54d12726c8f18c0e616044814a143a48a03092726dc1a28e48b82060c8a952eed072478731576854a107060cdd7dc549c3bbe48185a102855d993e6cd272e98b2e14183cebb76cd9715440c2fa230185a1628c08182256ed99df706c2dcb352844a973eacda9328c3865628589935ecffaae8e1233bf5f150ca7817c241b126c50b065628d977a55e9f461c5bd32b449d),(24585,1073846326,25,0x136a4e8f0ffcb15b0b324cc8932f5e9ffacc8e1234fa99b4b0ba3449c91365d1930e2abc3ff2c67c2cc933224cba60e18b48f29814c2229d7f35c54c25d18726e4db92260a3d2af4fbd387674895769f78be061267dc1c726cd3922603468f0eeb73edcab324cc8932e5a9d3e92280c2e8d1b254e9db7d2280c27eedde1c480c271b962bdbe88185b953e68b92726dc98228c9875c1852d3aa4409),(24585,1074305078,17,0x102850bb62c6b5224615428d1c5a24ecdb162a712470a81469a976858e096a74acdd69511c2f4e352a754893248a4d9d52a50aef4fa60ed8b927068b1cf11c4f0e140d52750612443c3e5488784d3d3e493070cd4b967a71a942ae4c9d50294093022448b95b4c9c5b096604970638c0a2d3a284a010c0c10),(24585,1075877942,24,0x1029c9bba62e1384e2d3a26556cb158ac25970614e0d3838649b024c0a30224274d8742cb3364ad795348e17070d3336ccbb324449d1a49238a9ba3668911464d3974c583d0f14c541b122c51c1c7244c9d0c8082814a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(24585,1077975094,28,0x136048bb569b936c09312644ce8e622b769e58b8561e32c5cc2689b024b83302265a15282aee8e2a4e16044ab028e0c98214285db142a712470b32648d152251010526541850284099346bffaae8e12f5d187665c9914041e957a7c43d32b449d),(24585,1107335222,16,0x48914e3658ac5616053bcb15b0b028e8d9a2c8c393604981130b830a9d2255da7962a9385814461c995707181234c08980d1a3c3badcfb72acc8932e5a9d3e9b289c2e8d1b6060953b95a67162709638c0a1b6061812228c9875c1852d3a25008),(24585,1140889654,9,0x409d229d6ab8cea8d84a976052ae9962ae12ac0a16461c9b022c09180d1a3c3badcfb72acc8b2244cb96a74ec38d944e138e4c9b60608d9a772ae2e2a5612a7181436658186044923261d706144275da142a712470b326488a020714995060328142169d),(24585,1342216246,8,0x136743a142857aef4f956c58a332e60950b542a694470b52a5199734ccdb93261992224e9d3af5de9f2a98b12229cba3261c358a1421db7a7dc9b0ecc992226551a50617061476750bb42c5087528923853160ecc9923450a915a7549950603281425010),(24585,3221264438,8,0x4d9d0e850b35e8362859e957068cb336619972542d79dd4d617070d3336e4c98665d992224e953af51e9c6a50a91248c9a72e98b070d62c3d386551a506051da162859b1538da384e1b5a7599324688a932a0c281425010),(24585,1074368566,6,0x10e448bb2aed9edf440c244fab3668e2d3aa4c981336cd9abe4f03184bf98c0c612be40c2987cc6063095295de95fe781bc25de9f39ff954185d9f7070d1b315e99e05f0977a7de9c7a54cd7aefa259186c3b346e07d12f0f9cc08e136635814470947a70b1fd67811c25e9811230b93066be9022461f34811c260b3d3ed4bbd38d4a3d325489d522440b952e54bbb77881f7309c3eb4ea9326cd28309cba62c24423161d70a),(24585,1076400182,24,0x4e815b4cb15b09660518126044828102a1c8816559b52658115a748099b4286ca243616c59e1c284a854f18491c3e5489785d1b34d8b9625e2388a50491c5a248978746d24709b7a7db172ce0d127850e393244ea020a0488172a5a8122118b0eb8506),(24585,1078497334,25,0x136a48abff98af84bb022610082102879aa88e123e2988c0890c0c2010c089028f4abd3ef4e1d950e055bb9633398581238c0c14d31995c3963315872c711a6049a1c6060a15b4e4ddcc9cc471814726cd3024c0c11201d70614b4ea916a4409),(24585,1107857462,18,0x1026cb9d4a440d86948b1b0f54a43613662aa521b09aa142a577a7ce52c248e1f2aa51c269e9f7a70a9130d8bb628591870c2e5d8ffa6d2c2f4f9c36a8d2830a858a3b2a5d09d0e86ca248e1d94491c3b3892384e2d3a9cb952898b070c44d9a506148b502848891221d55a76e62e6238b4e9560503ae0cac58a12c0c2010c0890),(24585,1141411894,16,0x48953a459566d8115a75499308c38616261c88d27bcb15b0ab36658116050b3024615891726b56b3962a15872c5c2b09cbadcfb43854cb0305d8112994cb1586eb42ad0e142d66ab0297317311c6050a99606181124b4e89462c3ae0c29008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(24585,1342738486,6,0x10e440916559b5265811304169d1336850d94486c2d8b14254355111b0d7a1ab0a23872a944709a30f4c9f6c5cb352a52854aec248978796124709ba9f44bc2e8d9a3ed8b96afa30923874a912f0ba3668b3d3ed4b957264c289223616c59a9528488a02075489102e54ba14254bbb42eeca248e14c58a943e6cd1252648a8308082d3a24423161d70a),(24585,3221786678,10,0x1026c3a14284b92e4c9b2444a28301d50b3aa04889b0ee55d31715c256b65338b612cc09113956b5132cae12c558126044c59ab7717172b0e58b8be134d0b1c2f5ac658b4ce1c06cd34385da162a658126045818281d58b13263488f272c575b0bd2ac09192ea8d3028c08982c8c38b5a24ea01041706),(24585,1073846566,18,0x43a74eed7af39244a1f0ba3429e9c5a253062c7cedd9b75f4491f0be9224e14c5831c127ebfeda23e14c18b3d3e74acd7225c9d3244dce8d0245098768122b094091a9d9b2b449de20484c3c6d02584a6b0248e16a54ef10389617a74e197460884746cd44bbfcd00984eb73edca846c50b0a4e18b878f5ecd95a24ed7c5fc47de9d3256ad9b2b449dc55c4f4e992ad8a2608c8d165c29991666c3230eccb93),(24585,1075878182,16,0x11a344a6c08b02450b23261e1dab55a6e58ac4e113962c2d874cb15b09c5a24e96665d814376a6b912e4e9b32c0898caa686c396350d85811319358b2c6a6b0b3226eef99635613ae0e3832c0a302260b1ab2ccdb0316991a666d81832ccbb028c08b22c489d3a6c08924e5d316464c3ae1419004),(24585,1077975334,24,0x409d1e1d06645992265e953746cd753245617468923261c550874199126492145c293070c12253b5572c551b095665cdd4cb1a86c255c1c348c393604570a0cc0a302480210),(24585,1107335462,20,0x1029c6b58d523584d2e141918726c093030c08909d1a3c3a0cc8b3244cb969b469b52e575a511f0ea8e22ed4a913b469d0badcfb43849a162e56ed7a5aa4893849176858e52491247c249a166a5ca915a744a3261c5202090304),(24585,1140889894,16,0x11a246a6c08a326c0916281e1d6caa9c6c25f2aa41b094ab8d4b2b84ad5a95de9f38758952356a7f9553e16e7ce1d6e559912f57ccaa930b43875a156045b17285aa6352a3612accbb028c8b3022489d3a6c0892464d3974c583ae1419004),(24585,1342216486,20,0x1027438f1a83322cc9162e4e9d3a7d2450f85d1a36488d29bb28915868d3eb648ac26ccb522544eaa245616a54ed3d54491c2d4a91746cd12a175b9fd51c541c983275a1522d89162e8c9871490304a71ad65548d6134c0c2e141918726c09302280210),(24585,1074368806,31,0x1361ce972aeeef920612aecc9a3698b272e98206891b77c7030b72e58a40f923e1c607c7c303e88f848ef03e3e12a66b81f1f09bbb77181c130c0e222612303ee3387181f2b0b83463581f47091c6b81cc2e4c39226ca1c32dcb372a5c22e0c283d9bb1ecddb4fb09238497753e8e13470c06461e75d9df711c271a946e583230e5ca91526559b56285899366cd5f18c4ecd1430ac53f2e6e3d7a922888184a26085970a0d67cd58470987e6cb917a55e9c461c5bd32b449d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(24585,1076400422,20,0x409d0e6c99741c917260d993b768596d8289c2e8d1b3175f711270d6e224e136c2251385f4710022a0208a882208e32ee891ae6b449c26cc1f22d0b1ca162838922561227285d7d4491c27f87124709c22e8d9a2543ac522b0ba3449c91726cc5dde67c7c2dcb9f6870b195a744879b1a3d0f18c541c9132d0e185469b122e58eab128c38b1490304b3656893b1a34eb5372c6b2b089f32c4ac275a1c3796388d0a462cb07b596323584d2e1418cb022c09303080210),(24585,1078497574,25,0x4d8153ccb1530b024c08942152750f35511c246874c28961746893922605240c5101008f4abd3ef4e1d873a044ab778cb1730b03070be58b2561cb1acac26f2c711a6061a1c2ac09302250850a143a9922b0ba3460a12a16267122b09c726e84ca248e1de6487c2d4b95e26712c270a3936689393045010082a04bab8ab8b7c6457094df1c47cab9226d39720b8526081969d0ea4589),(24585,1107857702,20,0x408d1a75acb16cac26d18b153aef9c658e13ad0e231628d160f6b2c646b09a5c28330311ad658c8d6134c0c2e1419a162ac093022427438d1e836253754711d22d0a972cac48b9736c507448d74db05617468c507863fd5b470916855e9f3874dd0a0c2451385d1a304aedd7d1247c341844a270eafa24e1746cd18d52449c248b9f6858e56491247c249a166a5ca915a744a3161c5202090304),(24585,1141412134,20,0x1027439b265d07261c9136f4a993b76eb43856ed6a141c98225eebe9143e1a1b3e91585c9b31aa4895848973e49a16395a835225eebe9143e16e5cf926871a162a6569d121e6c68f41b12d51c541b127260c912ed0a963aac4a30e2c5240c1234397678cb1930995a74487caa906c28c38b5c2835db3e7196384cad1275a1c6854b3024c0c302280210),(24585,1342738726,7,0x4b97266d7ab43fe311f0907260a16a113fe35c70944010839305de957245e9f3a64dae0c2a74a9702b71948d616060a596046a62ae22ac08bb3e65818605091036693974c593040d12046ab75b9f2ed0a9660498112052850a1d3091585d1a305095dbafa248f85b973e56850b6fa58b67d22b0973f32489585a152d77be1f4709fbfbbe90f84fb52ed0b1534e4d9424e4c1922808045c1852d3a2518b),(24585,3221786918,17,0x409d0e4cd96e4d9d3376eb88922616850e15a142eb8922561e1c491c269a1639ba450f87bdd21f09a6a5da162ae4d9228e4c195a744878d363eaba2261d51c4535a57470996a54b9d5468b2b128c38b150e850a9526b8c248e152644bd3a70af75248e1a8e0e19746cd262c48c2428b850b4c1c304896aa71938d61390f26b14dcaa691c3954d2d85a972a755897664d8b4c1cb1a604970a606032008c0a10),(24585,1076465702,6,0x1021cdb366a79962c61eb1612c248b63230a61295ffd316f096c676d7c25de9f7850e798d4ee1767f1aa4530947070d1b3166c7eda24617a7ce7f522461767cd1ba9e3a89787ce5d4709bddf44bc3e73ba384d9ff329d1c2d89172de2388a5bff96d1c26de9f7069e1438608d2c96461ff1a48c26fcc692f0b93661e9f7a72944b230b936f4e393044c9d52245cbb375c47148e288e14c58a1c22a0c2932b4e89462c388910e45d9566ee8fb88e13e4559b3498b242870c2932b4e8b12804260e1170a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(24585,1078562854,28,0x13604e87a4ce0986eddde67c7c333ee1587899f7309aae670ac2ecd1ba267cac2e0d393660b9f32d0a940eac58a8775499912b4c5c570ddd1f711c27c8ab366949930545ae1490a260e1824a97778c9c6b0d9e1c491c24491f3669499506148b50284099326757fe75c6c25de95461c32008a850b10f4cad12f4f9d),(24585,1107922982,29,0x1224c08d1e4798b0261611c447cd1813095f18c4534617130bd3ef4ab4287159b30a8d172c8c3845c1858a9d0e24697fe2d8f85b47111ff76c7c257f6f117ddb507c2f4e3d2adcb9f36a0c2a3458a07542c54ba952bff4cebe12ef4f9c2d531a55230f98d2ae131fe34cf84bd2896461a5b448c26eaa512309af29611c3e554a384d186a5c8bd3e59e9c2b4c8a0d86be34c8a617a70fb62e5b5a6447091f31a64c2f4e352ed4895288c38b5c283200821689),(24585,1141477414,28,0x4d812a45d9ddbee3185214461c31f566d499302e1b8512261e1c284c266ef1938561e1c48ac249a1632d0a94a18289c343850986ee343e5613e51c54a130b42855c91726cc980eb832b162824bbb67871b470913e6d499506148b50284099326757fea9d7c25de95461c32008a850b10f4cad12f4f9d),(24585,1342804006,4,0x4e87224cd8ffe2c2f85e952ef4fb92274cab36a8d1856245c9bb56addc5f50ac3962fa984d62fa8961258d6a1585d9a36dcb1f2e50cd9c68609c2634c55130d6c55487c24ade58b4ce1db1652c24b03a2460d635b6561ff8c6bc269c9836dcf976858a192b76ebe8923e16e5cf95b769f48a1f092b4fa4895849372a5cfddbfa64d09878d12130926e59a942e57be1f1f0f7c3e8e16e54b9f34e4db930648ad3a2518b0e2a443917655def47d8c27d59b345569d5264c262c90a0b12b85260e19008),(24585,1073781170,2,0x4e4429106),(24585,1074303410,2,0x4e441910a),(24585,1074368690,2,0x4e441910a),(24585,1074305330,2,0x4e4429106),(24585,1074370610,2,0x4e4429106),(24585,1074370850,2,0x4e4429106),(24585,1073781172,1,0x1368d17a54c9d42451934041089),(24585,1074303412,16,0x1061c1b2b4eab36c0c29324558a1625001),(24585,1074368692,1,0x12518b4021089),(24585,1074305332,1,0x50a1426c68ed8b96d94486c2d8b2e1419e1c3a60a124041091461d089),(24585,1074370612,1,0x48933634791ff98af85e9c30f4f977a54b230eb83212274c8a4021089),(24585,1074370852,25,0x40873a0c1b9c385098787311a397fb7ca1f0f6fe2347eef1ab88e138d4a9728e4db9304569d12293060e1234da9e5322984a3d3ef4e3d2a750895c283230e80201),(24585,1610650006,27,0x43a12e4ff8c0561767dd9a322aae32c0ae12ab4289665c83324cc8939b3a8d3b2c0c12214aa4450309a491140c352228184d12a1418491030ba3461a9724d4a15b5fd503585d9f34c0c3024408d3af4bfa52030926240a91a74ae90d85b1625ad2b8b85a95225dd9f7668c860a8c9ab14ac48b),(24585,1610715286,11,0x4d91229c9a76fa7d20309f226492b36a8d185c1854ea74f68121b0b62c5c9408962e1af03e88b84f9bd60445c25e981117099a74ebc0fa43613f54090d84d69022461e74811c2634a60230b930674731690388e17064c1c2c6c9352ed4a15221950a1016748a72a9dbe5f440c27c91a22acda9326032d0aac5291025193),(24585,1612746902,18,0x4091221d66459997605199b5a149ab16b830a12c0c10872e5a8142599b273a6d0a089030b85b1622529d344b185c2d8b112fd2430b868749222e122d8a167468d980a1950a52251931680808),(24585,1644204182,8,0x4e970e8506644928304c4cda5429b62e50b52910361a522c6c3d5290d84d98aa9486c26a853a1d52923848ba346cc362ed8a16241519352245868742833224941826a04aa1629010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(24585,1879085206,24,0x409736753a74f544b170b52a5c911a3cb088b879a911709aa7cb092385d1a24d4b9523428f54a4361a0d8a162a49c1a7244c9b0c1519316a052812229c995571a25570955a15814142518b26c09302280410),(24585,1611174166,23,0x10e3cd8b6ad3090c0616040c12fea5c6c3dd4f8d84f9ab7fe553585b1234dcfb6285959b5264aab142434e8d66cb088a0616040c11fe95c5c3dd2f8b84f99b7fe34b385a9132dcfb5285559b5468b0a9d7185c34329e0170906c51b122d42ce33c05e1ff19e0c38cf00d85b963e6d812318d33c184c906a51a912ab85065a2428b9b3addba14287faa20616a54a1223c63033878ca06b0b02447fe207309c2141d127245c103068cff5b64e1a1fe35c18483930e48993752ad66048890a1aa8881848f8a623143651203092d54440c244e5981b289c395701384d1b81f64ac38d701584df1963061346581860498112051b966e54f8a462c4a70c9c287),(24585,1610717206,23,0x438f166dbff2c46c269b9f1337fc46030b73eb85291024cb72c54359914c0c8b84446cb1645c25b19d917086311b19d91b0866e59a946e7ca995a242b336cc933224e6cea76e9db5d2440c3fcc88184b7f2a40616e58ab9306891923fb6481869b691406174689392264dd3abb2890184a12aca2248184a24892061254df49103092726cc916e59b953ea040a128c9a70c9c287),(24585,1612748822,24,0x10274d8742d54d222e17064d3336ccb91b38d2c8b84cb336cc8b32e489a70e1432814a0488a7263c795962d1384d2e141999b2eb42a30e265468f962b1585814666cb965c1918714e0d1926c08b02480410),(24585,1879087126,7,0x4d9d029d3abfe92ab85b9f6e58ab0285d818254eb7fa4cb616e7db952cc0a1760618122241408154ebd3814369544b09450604302044a924c593975c283099d4ebd3814359944709450604302048b114a5539714b44a70c15193),(24585,1611239446,21,0x1363c38f22562d0c061c52180c24b944603091d32680c2d8a36245959b34a4c982eac529102c34ead2a43818494d28e0612d6ffc65030d6fe5480c249a942265b96feb940c26db9f2ea040a952a5e32c0ae1e65811c244da932694184c5939710b8506462c389873a3c98da62c8184b3528acd996a44baa102a459b3e63031874c60730e3036361c607c6c27da976858a1ceb1812c24b2c6a830ba2468d98a60648c3e634c185c1c3066b5781f486c27c969940b61d20448c3a5301184cf9a408e1f34a60c264c6fa40fe13e4b4731690388e17064c1c2cd4bb5284442e14185ad1294385),(24585,1613271062,8,0x50a142c589ce2892385b160c7150a35361d28902e154285cb97d2892387a992470a60c58daa342918b0e154893244a12973a6d9a1d2430b868362859d1a246ed248962e1254a830a222e1e5b445c3bbe88b84f9c6c5ca16e52445c248df95222e17070d11a943ca52170922de52a0b84a3838e0d190a1918716a05281261010),(24585,1644728342,8,0x4d873a850a14a890d85b16da9486c2d8b383470a18255297111709cd69445c252850a52446c34b09238697124709caa944bc2e8d9a2c61a9724d4a15221950a173a850a09238b59924709654689144a548a8308c58a4e18385873a550a1436512470ed2a48e12a513162444d2830183ad0aa45a81425010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(24585,1879609366,6,0x1361c0912a2e58b4ae12ac0a2b366981252658113041488172a850952e8288e24c5a5512470a62c54a1b344949922a0c20202118b0e261c8a14365121b0b62c50950d54445c2d4a94a092230b86bbe8e2e5f445c26cfd29222e17068cb62e5abbe962e9f486c26cfd49223617064d68c248e1d2a44bc2e8d9ad2948bc2e4db83464b352e54c6aa222e16a54a1222808085a245a70e1570a),(24585,3758657558,24,0x4d81563ef8caae10f1e1cac57546c3a658ab84b1a16b8506acdcb270c1cbca878d12ab843ae0c2948b3255814604981120a04099126049f3bc59c2e0e3024a8d2b3665811208c3ae0c2c54b9d42a54a1bb092387cdea4709af37a52c2e0d192459a972a4686ca243616c5896aa222e16a54894b369244b170b89225e16a50a92234286cda43616c58a12e5b445c3cb8da385a942a44db834e0c9c40411870c2d40a10b4485),(24585,1613336582,24,0x1026c79d8d129386895127091c6894ac396344b85d1234e4db9226518b141e1ca8f962d2f876c574b092ef17d7c27cba62c90a475d1c5cbeba384f974c5921422acd9a52645ae149838613221c98da62cb1874c711c2c90a46f34611c31f2716470e8e248e1245ce1648508ab36a8d1916296894a1d2060a125cd9d671606170e2e0c2e13922830b84a658b02e1cb1705c2732c64170942dd6290b849658d42e17448d1bb492258b8497288c2e1e72445c25b94911709237e5488b85c1c3447cc69170b8394a258b85c9b22e0d19461c32008145a814a0488),(24585,1879674886,23,0x438b1e6c5912b4c58570f3a308e122acd9a5264c154851316562900812182408d3ae30b8729c8170e53962e1ca75c5c394ec0b85d993e6cc6554e2e134d89169e4505c252cd9c675c6c3fe98cf84b633b03617669b963e6cc35298d338d874c699f0966a50cb5225550a0c2244691274c59630eba308e122acd995468c16485129514804240c116890a2e24d9d6edffc62ce1e32691c3c2e92387fe264709625c6928985a942a47fcb1a30ba25fe344b84ab92260d19feb6c9c3571ad7530ff8d73612ce4c14ff1c455c91326ead6491244c24ab3e92226124e4d992361f694270e55a84e13669f6542b0e35a856137c658a984d19a18509c38d0fa985c9b326365122b0ecfa8961746cd12d54449c3abea2385c9b3244a372cdca9f462c50940202270c9c287),(24585,1610652050,2,0x4e4429106),(24585,1611174290,2,0x4e441910a),(24585,1611239570,2,0x4e441910a),(24585,1611241490,2,0x4e4429106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
    · refine ⟨_,_,_,Pair26.work134217750,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work24585,fun h hh => ?_⟩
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
