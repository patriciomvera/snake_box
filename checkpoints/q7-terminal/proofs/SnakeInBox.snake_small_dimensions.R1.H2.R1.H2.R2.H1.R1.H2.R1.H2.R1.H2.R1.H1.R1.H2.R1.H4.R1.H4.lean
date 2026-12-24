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
  ids2105353.map (fun h => (2105353,h)) ++ ids268443657.map (fun h => (268443657,h)) ++ ids2415919113.map (fun h => (2415919113,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(2105353,537002934,18,0x10eacb977e73e50c0610cbc71fb6ca450184cb62ce8d2e1c7852d183d99b6040a332e4eacd993a754da0706c2c0c106c5831e5628e2b36bc70fa15275458707360cd8f163172740e24361e20706c269b160cb071ca93edf103296132fcdbe347d60e38d8b1e606082d1e30bd39b5e75531c0611cd83363c5958a18ac79b6041a97288c98b),(2105353,537019062,11,0x14e9d4a922458ad6ef7dc1b09f0ce8f1aad33291585d1a3cc8d88319563c50c38804303042ddfa1520381070c0f6c7991034dcfb60c59a94245e6c8814e95ae66c4d831e6e7cb54e72a8cc259c1c354ad7933c6616e7db063ce0e167068c9760518122062c2c38808283142858766561c28490105060d0818ac52b1e6d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(2105353,570557110,24,0x102ad4ad4a648acb830a1c4de0c3ce0d1c874e44f6d858ec3e4cdb184f5532c7617478d5ad030a00000e07040c66971e0cb0e0e6e7d58f18ac51b16dc9962ec093028426cc9d2aa509cd83122cf0a0b3ce0d1c872e8576d858ec3e4cdb184f5532c7617478d5ad0a030000070e040c66971e0cd0e165e7d99728cc91b26bc58e1ea052020a0608),(2105353,604111542,24,0x102ad4ad326d65c1878e7830f1c874e6cfaa66d8c354cb1d87ccaa9b09e33954db18740c280000381c1031995c7832b14b0e0e18dcfab1e6c5b726598122ec0a109b32754ab39b062e59e143c721cbab5ea99b630d532c761f32aa6c278ce5536c61d0a030000070e040c66571e0ccc9343858a2f3eccb9b26bc58e50287a020a0608),(2105353,805438134,15,0x13274ea95e5bf36bc59f6a5ca506c49b142c18f50a10ec4eae1602101208180a138cf867479916356ed32a245616c58f1f9cc8d8833a3cc8b1a32ccbb3364c914506158b1480808872eddfacb833324dcb175c79508342abd5814399b15932c76104050c090b080109c679c1a336becacab09a5c78328146043420519922cccb9b5e7c9af163968c),(2105353,537004854,7,0x4daf5ead399f1c0c2d83363c49a1c6840a163f52a4f6e7d60e3841a946e58b8caebcfa72e3d193),(2105353,537527094,7,0x13e6cb9f2eb372fbccf8f85b972cb832e3c28fac386c60eab32baf3ed0b342070a2d18bc7272e3d18b),(2105353,537020982,22,0x1560438f5e3d0b5f6550d84d2814d8f186c4831f5a30793a74ebdf33e3e15e3cfb63c6db06248c987687043420521b726dc397),(2105353,537528886,12,0x409f4284f9d3b68d21b0b62c18f28147c9352e514180eb0708ab1e457ad5ae8ca1b0ae1c18f30247c53030d0b07293ea4f6e7cb2c383aa4f6e7d60e38dcb076a50ba0104168f),(2105353,541198902,7,0x1569d79b4e0585872c3b32b0e1a506160e10c081218bc79f36526cf817242e147a9f3362bde4cf3784f383464db0246161c20b04270c39b9f6a506271e5d193),(2105353,570559030,20,0x57ae8c98781326d75e7d7871e3a8589cd832814b073226d8f1a24a0c0c68704342059a97),(2105353,604113462,20,0x57ae8c98781326d75e7d7871e3a84e6c1968f5839b1e24a0c0c68704342059a97),(2105353,805440054,12,0x47873db9f265ead7814e72814d832c1c484342058a549f5ab485c298183c493861cdcfa01041b966a50ba3261d68f),(2105353,2684488246,22,0x5586dc9b70e5e04d990e3d0b5f7395585c1934a052e3c61b120c4d7871c3e3d09cd83363cb0712464c3ad1ea0c0c68704352ed0814),(2105353,537021222,20,0x57ae8c98780d08340859a97),(2105353,537070374,23,0x54a9361d6ad3c078d8570e0c79992666db9f269c38f5830e0486dc9b70e59a94),(2105353,541199142,4,0x4d8752ad06648b9c8e903352e509d75e7d1934e5c38fa8b0e242831010),(2105353,570559270,20,0x57ae8c98780d08340859a97),(2105353,604113702,20,0x57ae8c98780d08340859a97),(2105353,805440294,20,0x57ae8c98780d08340859a97),(2105353,537543462,22,0x5580d083408521cf895285954c2616c1891c404022d18ac50f6e7c5b528dc397),(2105353,571081510,14,0x1361af16bc38f8152b565c783352ed0b3024c0c14587082d1eb020c),(2105353,604635942,14,0x1361af16bc38f8152b565c783352ed0b3030c0914587082d1eb020c),(2105353,805962534,22,0x1561cf9d39b1e0cbc72d18ac50f6e7c5b70e5e03420d0214),(2105353,537004978,2,0x1429b52e511934449010),(2105353,537527218,2,0x12e5d0a13ab733626d858ec3e4cdb184f5532c7617478d195e7da1c2c38c352e5111236b460f4429106404118b),(2105353,537529138,16,0x42850eaa72e1c3302849002),(2105353,537594658,2,0x1123ad1e311874419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(2105353,537004980,16,0x10ead6a95a7fef1e361ff23c6c26968c1f3570f5830706666db9f38799926e58bd6af5a678f18361f32306c26968f193570f5c307063ec0c3438798126859a97284d001),(2105353,537527220,1,0x1367cba93e5d6de67cac3f6f33f84d165c18d9f6a5ca2c38b8f0a1c32ad4a94284eb26712c3f5933984d0e6c19b1e24dcf983858bccaf3a55048ac44853e34f0c1e9c50d8ab38914361746091a1528a1b10a7c69e183c18fb42c72bdcbd7ea9963b0ba24e851b3462c4bf266d8c26cc3e34b851eb97afe5536c61d0a030000070e040c665b125c28d9a30b8f066870b2f3e39a9728b460f404118b),(2105353,537529140,20,0x10e0569b5a7f8f18361f32306c2698183eb871e68706271e1981268588078f5e6575e7c73438b461640407a30e05a97),(2105353,537594660,1,0x13624caebcf8e6a5ca0f8f3ea2c3839a942eb478c461d004),(2105353,537920438,17,0x53875e9f2922061604093b34ecc9f563c59b976edd097cbe50185d1e5e38518347d8991e8c5b336cc931204da97),(2105353,537922230,17,0x14ebc0a75e6ce9cd831e502960e193a72450c1e174685067e7978e5a3079f3620b30204a0509b6a63839cd51b586bbe2c7979f1c6940a666c7b132a061810cc931204da97),(2105353,537936566,27,0x43aaccbb3224e6c0914d8126044c10b161d9934a0c2020b0e0818ac52326ac78b),(2105353,537985718,18,0x43a74da912f367ce955e7360c59f971079d9a3f23c612030ac38e8d18582070c562958f362eab322ccb93),(2105353,538444470,12,0x40ab2e7cf977ac3b32e8c1a6e5961c5c78d9f1c2a44af328ccc2e0e38326ad799551e1356a68de5f0bf3e6f2aa68f09af26c4597063cb0e0e6048c4fbeb8f0e9d6a378c2b0bc386368d22b092ef28d0c2e8c3a2468f46f94361ee37c6c26b6ba31b09e0d7961c546971e1cdcb1f566c50b2f627c89f63b8df730be3c68fab36285ac1c718996061a9722427d0b13e37d92f0bb367da9732b0e11506101050285ac1c2168f),(2105353,542114486,18,0x10e9d36a5c8cd9d3e524362404043b347c34090c0c10582070c562958f362eab32ecc893),(2105353,571474614,11,0x51a74e9c8606158a402158f365c910a75e9c09b6161c5060608604093b34ac51f563cdb52e45193),(2105353,605029046,27,0x10e6c0914d8126044c10a33ec2c38ecca8307da97228082c1c2158a18ac78baaccbb3228c593),(2105353,806355638,27,0x43aaccbb3224e6c0914d8126044c10a35ec3b34a0c3b327da972280808562919318ac78b),(2105353,2685403830,27,0x10eab322ccb939b02453604981130428d3af3a7363c18b126a5c8a020b0708562862326ac78b),(2105353,537922358,17,0x11e1c7af42bcc716180c2f8f1c5e38fb336618992ccc90662409ad183e9d7a75e6ce98a1c0c22af9870308e9cfa450185d1a14d8f261c1862f1e7cd966040923261da97),(2105353,538444598,7,0x13e5cdad3db9f2f3e67d61f09f6e5cb2e3cb830c143abce9d6eb99b2b09b98f8e1a147968c2c9c32f1cbcfa72e3d18b),(2105353,537938486,7,0x4d814e9d191332915869ba36685303065b96249c317a6c09352e44858a142bd3b0ecc9b3ed4b912469418404161c502840caebcfa72e3d193),(2105353,537987638,7,0x539b4e8d39f7b69920309e58716081cdcf9b32dcb124e186271e5e9d7a75e6ce98a1c0c22af9870308e9cfa450185d1a14d8f261c1a74e6c7832c1ca050818bc79f36589352e45193),(2105353,538446390,12,0x479f3e3c8bde5430784d18587171e6e5970a582030e3e5e0559f7a42e15e4d1bd872aa68f09a604970a307961c6e593861cdcf97b1227d88df70ac2f8f1a3e2960e38c4cb030d4b91213a7ceb1e5518d85f16348082830b0e1e3e9cb86502960e101d68f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(2105353,542116406,27,0x439b029cfa76243a146981824b0e270c39b9f2f4d8126a5c890a16161c9ce8f2c1ca051a248082830206574e5d79f1e1eab32ecc893),(2105353,571476534,7,0x14e9c0af5e6ce9cd831e5029418583862f1e7cb086040911a3369cf917961c5c785270c39b9f6061b96243100820d48a71e5d193),(2105353,605030966,7,0x4d814e9c89edcfd199948ac26470a6061b964e18917a6c09352e44851a73abce6c78b06583892814d4b91404040caebcfa72e3d193),(2105353,806357558,17,0x11e1c7815e8579d69f1a3cbc71f666d40a6264c16664842d1819890263e9d7814ebcd9d39b1e0cb0728143178f3e6c4166040923261da97),(2105353,2685405750,7,0x53a74ebc09b3a7363c1940a583864e99b48ac2e8d0a5e393865a307882cc081236468d39b469c86d948ac2e8d0a366581818804270cdcb1220d48a71e5d193),(2105353,538460726,7,0x4d973eacb8161899b1cbee1584e3a3cc4c9a606082810288b72e7cd8cab5e0486060850b73378ac4ce369613864ddf96e851eb933988e3a3c6cd1297ccd89c9936a051840404270c5979f22b46272e3d18b),(2105353,538509878,14,0x1361c79f1ef48f2a180c260d372cb852e3c18f97172e7cb99f1c0c2b831b6e5cfae3c2918b0eb0e2c10321af16bc38f),(2105353,542638646,14,0x1361af16bc38f81561c7916971ef32a86c26981230b8506173db9f462d3860e5ec3132c0c1120b0e2d1eb040c),(2105353,571998774,7,0x13e5cdad3db9f2f3e67d61f09f6e5cb2e3cb8328103050e993a757996eb99b2b09b7c68e163c2938610b462f1cbcfa72e3d18b),(2105353,605553206,14,0x1361af16bc38f81561c7913fccaa1b0b024dcb1f5c78c2e14185cf6e7d18b0e5ec3132c0c11587082d1eb040c),(2105353,806879798,31,0x1367cf462c3c08f0e3c8b5f6550d84d3024c08985c79b965c2830b2f2e5d699f587c2597065c78d8a462db970e416081c321af16bc38f),(2105353,2685927990,14,0x4d86bc5af0e3e055871e45acaa5c6c3f7995584b1a604971e30b8506172eb5896e8d9a606092e3cdcb270c2918b0e5ec3132c0c11587082d1eb040c),(2105353,537922470,23,0x146833244e24d9932d54e6235698127068c2e3c7170a5e7c70f0d4e8d39f7b66570f09e99b643c2c8d363cd8316587075e719483c271f9e7669b963e6d818324afcfb5e6554784d2e14b0e2e0c38f3336dcfb72ccc9135a3c6200841a91),(2105353,537936806,17,0x53875e9f37a48e1604093b34eccab1e7c59b976edd0975b27d62b0967478518347d8991e8c5b336cc931204da97),(2105353,537985958,27,0x43aaccbb3224e6d3a33e9d4ba4061bcb0e363c5893b3439d9f325ebd3e52440c249d9a7664fb52e467240cb0704562862326ac78b),(2105353,538444710,14,0x1360449732d715381e135698127068c1c36b852e3c18855a14685b96e851afdb483c2e8d1b2464c17af32c207865ccd881e136f8d2e14793062cd4b91404022f3ebc58f812e7cbbcfac50785b972d5b29960f0967449d1834b831b3eb8f0aab7afdecaac4c892a1468d96bd546f9785d9b5428d372c7ed7fe551e17e7cdf9546be17c7df1634b852e0d6bff2a8f0bf3e6d812f2ac46970a5c18c1e2f632aa36b0f99551e13d95588b3024a851a62658186a5c88b587082c08b478c),(2105353,542114726,27,0x43aacc8b32e4e6c0a74e8cfa995d2c2c0c3b3439d9f3248bd36049a9722427240cb0704562862326ac78b),(2105353,571474854,27,0x43aaccbb3224e6c0a74ed4fffca9bc2b0e0e7e7cf4fbcc8b2c38e8f0e767cd303048bd36049a9722427240cb0704562862326ac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(2105353,605029286,19,0x4baaccbb3226e64497559976644dae1418755a0cc917b74262f1d2df7182b0d6b98286c219f163c2978e3860fb132ccdb324ccb91404022d183d18b),(2105353,806355878,27,0x10eab32ecc8939b029d19f4ed7fc54ce13cc0c3b344873b3e64bd36049a9722427240cb0704562862326ac78b),(2105353,2685404070,27,0x43aacc8b32e4e6c0a7469dad995d2c2d8b1e6061d9a2464bd36049a9722427240cb0704562862326ac78b),(2105353,537987750,4,0x4c9b2245eace891a5c7a64ce14261fa6704c268e2e3c5970614bcf981e3a7ce9162c79db256132e8d9a153bc2b13a3428c1e481961c3eb47ac1c31008),(2105353,538002086,17,0x43a75e6d3e6f491c249d9a562863b327d58f362e5db976eb4c98802087c70f6f93eb617c78b33246852d187d8991eccda3164da97),(2105353,538509990,4,0x132448993667040f0ae3cb832b163c70a307274f9d627d8f3b8d9c264fab366a88d82b0ba3460f2c382c52d1eb07240c31008),(2105353,542180006,11,0x14e9b52e466cf953a9d8766561c506093f2e7843b347e02c08b040e562862b1e6d193),(2105353,571540134,27,0x10e6cf9d2abd39cd83122cfcb883cecd1f80b022c103958a18ac78baacc8b32e8c593),(2105353,605094566,12,0x13e7d39d5e7536c483163cac51ba745d9936d48973e8c98b80b022c103968f),(2105353,806421158,11,0x53a6d48979b3e54eaf4e7360c48b3f2e7843b347e02c08b040e18ac52b1e6d193),(2105353,2685469350,11,0x53a6d4b919b3a740afb48b8d84bd36c49b172c212040c7a02c08b040e562862b1e6d193),(2105353,537938726,19,0x1563c0af1ebd0b4fb0b158582b13e387857393eb617c78d18626599b3e18b3324b46041ec4811a11a7cc9dc3c6c3b4e78d84f1c5a307b73eccd866e5900420cc933225d187),(2105353,537987878,7,0x53af4e9d79b3a748f9406114902069dd2450f845360ce8d1e99f587c29833e3c3862f1e7cd922c469d19f369ded9b480c27aa48e030ba3ce851a24dcb2c08313861c64db522dcfa71e5d193),(2105353,538446630,12,0x102ac79f3ea9060f0b72c7d61c5c287068d7bcaa37b0e5546861f36aa3c248d79546f61f2ac468c2e1479b9f58707372c9c3072f1eb57ad24660d86d4919436114f8d1c5c38f1f0d6b9ca36f09bca3587c33f7ca48f09f4c3831a2c1da97606189960488909d1e7584043c2b118a0e8c2020e891a141cf2c1c9032c381168f),(2105353,542116646,18,0x10e6c09c9158854f9d39d0a3c7cd2c1c90304a7469cf99b652c3c5533385d0a34b0e270c39b9f36658182ec08a008406575e7d3971e1eab32ecc893),(2105353,571476774,7,0x51a7369c6a77bff366f09e6e7cdac38c0c0e6e589270c3138f2e80210a75e6d3815e74c8943e114b07164818230204862f1e7cdb52e45193),(2105353,605031206,18,0x439b0274e48ac532450f85b172c7852c1c90304a71a8d3e1b652c26db9f32c0c0e4e19b962ec08a008406575e7d3971e1eab322ccb93),(2105353,806357798,18,0x439b0274faf3a648a1f08a7c68b372e7cf2c1c90304a71a9d1e1b652c3c5589d0a34658186e7cd8e4e19b962ec08a008406575e7d3971e1eab322ccb93),(2105353,2685405990,19,0x558f023d7a132d72c1e56115df391f84d1c666d899309871666483045a307b12046846993d68f1936d7794e36134b8f0fb5de520d84d2e3cb478c666c7066e5900420cc933225d187),(2105353,538460966,11,0x478f3604fb3e4860d86d3834f0f1c6048c63232361336aa9121b0927669f9e766558a367c835233db9f2c9020c0c5ed5aaf53cba585b162e7979f255e240a86c5955899122c40351a99c542a6574b0d53322616c18b3a3ce0e12306501008d48975e7cd2b36b462b143d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(2105353,538510118,7,0x4d9f2e7d67d61c0c259b973eb8f2e0c296041c3264eaf3a680a1308a2c7979f4e1822f1cb46272e3d18b),(2105353,542638886,12,0x4f9e8c587811e1cf8f6bcaa41b098faa906c26970a2e7d71e161a5cfde67c7c2dcb9f5c79706148c587587082c083968f),(2105353,571999014,7,0x13e6cb9f5a67d61f0966e5cfae3cb830a581060e893abceb6d9588dcc7c70d0a2c7822d189c32f1cbcfa72e3d18b),(2105353,605553446,11,0x479f367c78195520d86a9121b092587171e6e5882e14196041c30fb5225e64eaf47baa7670996a44baf3eacda0201958a08bc72d183d187),(2105353,806880038,7,0x13e5cd812e7d699f587c25971e6e5cf9b20b022e0c3050eaf3a24e99e284c332c50985d12746cd0a087968c2c9c32f1cbcfa72e3d18b),(2105353,2685928230,12,0x4f9e8c587811e5cbbcdac50f85b972d5beca65b0967449d18346d71e148c587976ad3024623d522e361caac4c89166a44b9a461c5ae14b8f06587082c083968f),(2105353,538004006,19,0x11ebd5af1ed5af39c98c2f8e183dde4fad85f1e34cc9062cb463132ccd913e3e7dab78bcc9f84c9ead94e78d8434890e85188994e78d843200820f1a5a307b73eccdb324dcb33225d187),(2105353,538511910,14,0x4d80b042c0832bc48132a9dc0f09c5c7970a101a44c90e2e2078667040f096307171e5c185201011a912ebcfad18bc38f),(2105353,542181926,14,0x4d875ed5a5c28f40912266533826138617065c78504caac4a850834cc93336cc8975e7c9af0e3e02c08b040c),(2105353,571542054,14,0x1361d7b55bbcb19f086351242e14804045c18f3324dcb3322ccd975e7c9af0e3e02c08b040c),(2105353,605096486,14,0x4d875e048acb8f2e0c28244caa9c6c2b8506401043324dcb3336cc8975e7c9af0e3e02c08b040c),(2105353,806423078,12,0x4f9f4e9d7a73a7749143e114e8d1e813940a10902363c18916226db973e8c98780b022c103968f),(2105353,2685471270,8,0x4d99121ccb553988d5ab4ccd927068c2e3c709ae14197871c3e7cea75e9ce6c78916228c9a72e1940a0eb072d1e31004),(2105353,538526246,28,0x4d875e45ab6e0c98e2a708c2e0c1a10ac5175e7d59b175e248913158a658a130ba246851840202270c5979f4e5d18b0e3e02c08b040c),(2105353,542704166,12,0x4f9e8c58780b022c103968f),(2105353,572064294,12,0x4f9e8c58780b022c103968f),(2105353,605618726,12,0x4f9e8c58780b022c103968f),(2105353,806945318,12,0x4f9e8c58780b022c103968f),(2105353,2685993510,12,0x4f9e8c58780b022c103968f),(2105353,537922482,2,0x1469b52e889114041193),(2105353,538444722,2,0x4ba1425ceadccd88b0e4419c993661a97228892d183d10a404118b),(2105353,537987762,2,0x53a6d48974449193),(2105353,538510002,2,0x1225ad1e3118b4429008),(2105353,538446642,16,0x42850eaa72e1c3302249002),(2105353,538511922,2,0x47908852d183d1064021187),(2105353,537988002,2,0x53a6d48974449193),(2105353,538510242,2,0x44968852d1e31106401118b),(2105353,538512162,2,0x1123ad1e311064011187),(2105353,537922484,1,0x145010464d091),(2105353,538444724,11,0x41816ad2b146eb57adde4f8d8433e1cbc7bb367cf5fc9f696c27efcc7c7168c562978e1ef8f9ebf3df0e3cecfab1e6cb1a6a5d81262658182045181),(2105353,537987764,1,0x53a7469cd9123a6d22b08a7468c3f3e3e7d890e851af1b612c2e8d18587075ebcb0e0e7e79d9a6e58fad1e30d992480417464d091),(2105353,538510004,1,0x559b32448bd59d123532dcce365613794d89d123470b2e0cb8f0a5e7cc0e1f3e5cbbd59d12353db9f2cb832e3c2961c363968f185d091462d008),(2105353,538446644,1,0x156850a33675ebd64ce2584e16eea64ec2e8dba146979f1db4e90d85b160d1bfd974b0af3e3b64b1066c59d1a3c3e7cfbde2588f2c39dd589d1b7428d372c7c72d1e30c92305d0914041187),(2105353,538511924,7,0x4083366579d3a67112b0f133856132f8d1e50605270c5979f38bc70f9f3a75af32a86c2f8b1af36486c2d8b12587031e5028fa830b072d1e31a972221181)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(2105353,537988004,1,0x14e9d1a736644d97486c2d8b061cfcf8f9f7af553327617461d0a34d8316f365d2c2d8b1e587075ebcb0e0e7e79d9a6e58fad1e30d992480217464d091),(2105353,538510244,1,0x559b1264c976bfe2a7309aff971bc3fe2e3785c1a326171e36bcf9c5c287061f2e7cfad7a5ba366892e3cdcb1f58717061c2968f188c5974011091),(2105353,538512164,4,0x1061cdaf3a64e996284c33245098493e3428e1e2cbcfaf1c9c30f9f3a7587d9287c3e3c50f87798a1f0963667c2b118ace893e2c6852c3878fac1c9032d1e31a970e45001),(2105353,537924022,11,0x53a6d4b919aac4ab1e6d193),(2105353,537925814,23,0x51a746453913ef372cfcf1f5a3ec38d941e1bdc283c27fa70a0f09e38b478e746851b12650086060910a16ace31b2861326ad5bf318dec2e0e193d26ff99464e17070f2d1e25c193461b9f666d0086e58833244da91),(2105353,537940150,11,0x53a6d4b919aac7ab126d193),(2105353,571478198,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032630,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359222,11,0x53a6d4b919aac7ab126d193),(2105353,2685407414,27,0x43aacc8b32e4e6ab12ac78b),(2105353,537925942,7,0x4da34e9d1a73e681b4b0d53407617428d0e6e7cdb03065b96249c317215e9d3e51240c2c08127264d9f6a5c889aebcfa72e3d193),(2105353,538448182,7,0x12e5cf973eaf289206181b289c3ce501384d3024439449030b02061c9922dcb9f3638509ab265cbbd73650184f507448d0a5e39386726179f36c4819229cbad123d18b),(2105353,537942070,15,0x10eac0af1e857b5de550d84d28147d99b30c4c862ccc90862408d9a122462c9e56114e0d184020833246599b6e7d9912e4ebaf3e8c9a72e1d689),(2105353,538449974,23,0x4f8f3e6c0916aa3860f09a6048c2050c1e1a0a183c26324060f0e540c1e1306922860f0ec48c1e1db1183c264d6ce0c1e138c0c121442a3860f0a81423cd860f0be38784b72c3831f8126448f31283c2e0d0a7070c192146850f29483c249c1a5029c1c306501010b448f9f36f4d1b876139024793467619a3389c2e0c9c313468158689a32b098ca68d0c2e8c1a9a348ac2e8d121442a9a33b0a81420f096e587270cdcfa71e1da91),(2105353,542119990,7,0x53a7029d79b639a92470a8146941852644af1e7cd886040911a34e6d1a73e44cda4561746850e4e19b9f36c0c19402049220d48a71e5d193),(2105353,571480118,7,0x4daebcfa72e3e8d3a7229b69144e17468d8a6061b96249c3174020853af4e0579d32270f8474e6c7930e0ca0c1650284302048f9b6a5c8ad1e25193),(2105353,605034550,15,0x10eac0af1e857ef2a86c2a052f1c7d99b6264c062ccc90862408d9a1de58b384833246599b6e7d9912e4ebaf3e8c9a72e1d689),(2105353,806361142,7,0x53a702bd3af36c7dcbe8e17478d2830a4c895e3cf9b2c2181024468cda7469cf9133691585d1a14393866e7cd996061b96242500820d48a71e5d193),(2105353,2685409334,19,0x156bc78f4205acaa3c6c3954d2d8571e1c6940a666d40962644181e18b3324c4811a16ace58b2861326ad5a8c50d883475c3d7061c28f498fde448d8432d1e25c19346199b4021b9620cc933225d187),(2105353,537926054,23,0x51a7469dee1c483c271b5d20f0bf3e7af70e361e138dcfb63c5af70e6238ecfba3cc8b1a4010d996060910a16ad5bf318dec2e0e19307ab652463610d6718d943099b3e65193844b832e0e183c690046e7d99b6e58833244da91),(2105353,537940390,11,0x53a6d4b919aac7ab126d193),(2105353,537989542,11,0x53a6d48979aac4ab1e6d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(2105353,538448294,9,0x13e5cf96d9448786adeb4e245078491c7261b967e78bb92266864f921e1c90243c2d4897fb2243c25887ce121e138e8f3a30e893b326851f363ad5bb5e318ad30244275ada3486c24833e2cf871c3c7cc4f9d3bbaa31b0867c58f1fa8ec57ea8df3b09f0d7e8d9f2ac4e0e1820d48be2c5df1f3c38d2b36ac529322d68f),(2105353,542118310,11,0x53a6d4b919aac4ab1e6d193),(2105353,571478438,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032870,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359462,11,0x53a6d4b919aac4ab1e6d193),(2105353,2685407654,27,0x43aacc8b32e4e6ab1eac48b),(2105353,537942310,7,0x53a75e053af7cc3898578f3e6d306085981024468d3a7466ded9e6d2c27af54e6238e8f3a146938640118181264db73edcb124e3c835225d193),(2105353,537991462,18,0x10e9d7a75e6b69224e1e5f449c2e8f1a612449c2e8d1872644af1e7cd96233e9deff66d2c27aa3b13a3ce851a3639b9f4e19b966a4538f2e1eab322ccb93),(2105353,538450214,25,0x4dab02850a52103c34ce90784352ca41e1746cd527881e1a66103c239b1e6e7db062c609048d1b2c690f0e34b21e160609165e7c7533c81e10c802104e1cbc08f5ebdaee9483c24aea4a0f08aee97c3c2f8f1ab0ecd5a70ac429d9a38e4c3f3c6cfa61c58357a668c4c25979f5e393860ed4b84624088fab3e3cf818c830784850a1b3e90785c9b31b2589f1a3c490100839b960c7e7c0bd8c6e1d84e63546761c6378ac3e718c784d0ae318dcc270f56f318dec2e0d383879812304284d1a426124808046e587270cdcf872f02847bfdc6fa587b7f1771be9617c58f1a3e1da97726c939301189022b4789),(2105353,542120230,7,0x53a7029d79bca489385c9912bc79f361181024468cda7469cf99b48ec3fccda584f7154c7617428d0e6e7cdb030649094e1900420d48a71e5d193),(2105353,571480358,7,0x53a75ebd38132238985306086d78f3e5981024468d39f4ef7fb369613d51d89d1e7428d1b1c9c3372c4883522dcfa71e5d193),(2105353,605034790,9,0x11e1cf6e7c997a75e9d36d2449c2c08127264d9f23469c6a34ea6d23b0f0da456114dcf9b6060c8e6e5938624802106a44ba3261d68f),(2105353,806361382,15,0x43ab5e3c0af42d305621593ec2d85f1e3460fb336c4ca61c10316664989023668469e4646c2190046e58833246599b6e7d9912e4ebaf3e8c9a72e1d689),(2105353,2685409574,7,0x1469d19b4e353bdb48ec3b5eda584f717d47617428d1b1cdcb30304849940113864e3cb90a75e9c099b484c354cb0985d0a7478d5f30e2615e3c7260c1181036589352e45193),(2105353,538464550,9,0x10e5cb9f5796ca270f2f944e17479d1834e4c916e5cf9b141e3d18f3ecdaa86c46958a6048c1f566e7b73e5832008414996a44ba30e2d68f),(2105353,542642470,7,0x4b9f2e5cfabbb6513879ddf270ba3c6b76ca270ba3461c9922dcb9f36287099726acba0915889507448d0a4e1978e72618902264daf3e9cbad123d18b),(2105353,572002598,10,0x10e7cb9f2eabed944e16ca247c2b831ead93eb1384b3a24e8f1a226db973e2475796d958b26d62b0ba24e8f1a36b44965e7d3974e1978e1e1e6ab12ac78b),(2105353,605557030,7,0x4b9f2e7d597cb651385c993645b973e28709ab265c0975e66ca1309614bc7270c10daf3ec481922b44a72e3d18b),(2105353,806883622,7,0x12e7cb973eaf2d944e1fb97c9c2e8f1a6d8289c2e8d1872648b72e7cd8a1c265c9ab5e5deb9e6cac27a83a24685165e3938672618902264dad12bcfa72e3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(2105353,2685931814,11,0x1363d5af02d6554836134c0910b36b061247092ef2a91c3de15238491a316ad363c4bbcaaa70d54b4ce1ef0aa9c261b1e2468ca02010b110d66d5a7995d2c2d8b123ddd54b384d196a44bab36bc72b143e3cf8f46cda6048c59ef2aa4c2c091834acda008414996a4430e5628bab1e25187),(2105353,537926066,2,0x1469b52e889114041193),(2105353,538448306,2,0x4b96b448f442918b),(2105353,538450226,16,0x42850eaa72e1c3302249002),(2105353,537991586,2,0x53a6d48974449193),(2105353,538515746,2,0x468f1a3daff2a9bc26f2ab11a5e7cb961e3918744191124429004),(2105353,537926068,1,0x145010464d091),(2105353,538448308,1,0x12eac9a12e5d0e9b48ac249d1a14fcf9b3064b8f462d0104245089),(2105353,538450228,7,0x1060c0ad5eb5ab8a246c22bcc891b0be386ad2e14f8d0e3c7c35ae726c9c26e65891f0cfc9f589c2f8f1f4c3831a2cc093030c4cb52e408ad1e25181),(2105353,537991588,1,0x53a3369d3fe96d2c3ff14b385d1835fd2da585d1a3cfcfa0086c90f3284497464d091),(2105353,538515748,25,0x1066d58d1b1aa93b0e58d2b61c6948ac3de34b385d1b344857f8d54e15c28f165e7c7634cf2610c5c7a30e8022122060c0877ed5aedf48ac248576fe2f3be1fc2f8e1e347da975a3c3b936e4c042284089),(2105353,545264054,10,0x10e5cb5a247d0ab6ac798c0561327af3b3ee8f1a68718186858a106649991364e6ab12ac78b),(2105353,545265846,17,0x54a10285b6d2443c26d99324e0d2814e0ca81220c1c91629f2e121e1367189912c0c2010c09312641a94),(2105353,545280182,24,0x40aac0a3022425cdb76dc1934acda326bcf8f16a052020a0488),(2105353,578818230,27,0x43ab42458bcecfba3c69a1c14c0c342c8041028cc933224e6ab12ac78b),(2105353,612372662,24,0x102ab028c08909b2e8d0a96d79f566dc193849a94228c98b50290101ea0488),(2105353,813699254,24,0x102ab022c0a109736ddb7068cab368c9af3ebc70f16a052020a0488),(2105353,545265974,17,0x54a1421d49bca248185c9913338b0187f992030ba347979f5e396894e187960ecc99230721d39b6bf6f11eb9c40e3784e7f540de1742978e3c6979f1fcc0d9386a739404e12dc40e1384e1a5a3c49b626581860483b12641a94),(2105353,545788214,7,0x4b9f2e5cf7db289c343181f2b0907245c983353c98a1f0947c71f165c18f50ca07c9c241d127461d997478d1f3628709972e4defcac47979f326e5de9394cb1585d127460c965e7dd1e36685270cbc72d123d18b),(2105353,545282102,17,0x142054a16f36d24709b664c93834e0c9c502441891629d8ad938b1384b487428f1c36684b1328043030c09312641a94),(2105353,545331254,19,0x13e6cf8f6ad50f9406114a0418edf240c353f8940a11dbf88c9aab69f609030a8106199228ecd3322ecc9ba9e6ca0d84a2e14f8e3e34f8b1e0c7c48e91224d5c58280c379a16398dc50184f5ec66280c25979f5c1971e1de6588185c1c7448d146244c8a3156cd9b5e40db185f9f7870f799550617070d33246d40a318d303387cc69830b83860c94b36aa3839540d2d87ccaa8309e70732ab10e2c6940a30d4a3324c4cb3364442d123d187),(2105353,545790006,16,0x156458b122b64e622cc090a9ef8fbe1c78d1c5a3d89912c0c119162c48bd5af62fb4ce1766cf861dde58b385d1b3cd0b302428d19687168f12c0c302251008),(2105353,549460022,17,0x50815285bcdb491c26d99324a053834e0c9c502441891629c8b1a64e1384e0a36684b1328043030c09312641a94),(2105353,578820150,20,0x51a10284db54b0a2585b167870f79dd54e17070d28143d409302199b461c9139122c538f96248d8432d1e8c3b42c4d81234284a010c0c343841a91),(2105353,612374582,8,0x146850a343cee9670b838ccd925024c98284e8549b52843aa6491c2a052f1c9c307664c9161ee0c9c5024c352845010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(2105353,813701174,24,0x409b46851a16a96544b0b62c7999b24e0d19288c393a10ea4efe6792c2bcfba34793862cbc707664c935284540a1ea0488aac0a302280410),(2105353,2692749366,17,0x142054a16f36d24709b664c93834e0c9c502441891629c8b1cb8d9384e0a36684b1328043030c09312641a94),(2105353,545804342,8,0x50a0d48949b2ed5bb5fd54a584f195e7c9230eacdd1a8e0e35284559b7064d0b50287a81261010),(2105353,545853494,15,0x1265c3932ef5eff881cc270d5d0365617468f2f3e6cca8309c32f1c1c508916ad5bf2981ec2e0e19307a7553c03610dfd501187ff2a830b838e0c983c6979f566d78e10ac5230e2d689),(2105353,549982262,17,0x142a5081266db5e7d59b1e2d40a70654097068418384a458b1234c9c270ab1628e1a62644b030804302441a94),(2105353,579342390,24,0x1026cbb56bfa5e4b0d2f30961a1fd29238489c6c19b142c48f5ef3baa9c279c1c34bcfab368c3af1c2d40a1ea0488aac08b02880410),(2105353,612896822,24,0x102ab028c08909b2e8f7552ce13352854a9c491c3fd492384f1624e0c9c6a508af3eacdaf1c8c38b50287a020a0488),(2105353,814223414,24,0x409b2eddab5fd2f258491e33468549d54e88d8431674789352845c1934bcfab36bc7230e2d40a1ea0488aac0a302280410),(2105353,2693271606,8,0x14283522525cdb56a3243620d52807003364000054046322e0c9c6c19b142c48f51a8e0e352845c1934acda30ebc70f16a05281261010),(2105353,545282342,28,0x156840a1521d532426198ac42aa9b13a14693060e599932410c53a96b8c9c5b09ab4d9589f1f14f8d1e2c8021b62658186049893204603408d0814),(2105353,545331494,20,0x43a7469cd8d79a1c6c78b2f1c9c32f3e3e32470e061d921c0c27876d2240610dc5490185d0a353a63870308e6c79a1c6c18b3930b478936649078f1a35effcc80c27b2ab164b26061ff2580c26d71e146af3234d8f125e7da1c2c396891f367cf91f180c321230185d9937948f8185b1e6871b122c7c7099e4180c354f2018570a1cb448f0c8c3938f0e35effcaa0c2b851e5e7c72d124c7d3a34ef79b409613d79d9f7479d18346cc92464c3b42c903343811a91),(2105353,545790246,4,0x50a142f789623d7bca923b0ba1439d1e3461a1c4819a162452854a9423a48881e1a91103c2e851aa52103c2e0d195a247cd18e2619a3444c34cd18984caf3eb448f9a31c4c2bc78e0f3e77110f0d33b81e132b448f4c39b1e4c1c31838589352845010),(2105353,549460262,4,0x50a10ea509ac2489385c9913338909866792130af3e7922b10a5e396894e187db7dc491c27dd1e746dc193460e07664c911a3423d1a14b2c2587cee96709aa59612c2e8d1e666da1c30656891e903230e489b52251010),(2105353,578820390,16,0x156a448752d70e62353df1f3c718184c3938f0e18b3024c4991a71a7e33c83611f6b2c641b09adb1906c279a1c6060706461da1626c09302251004),(2105353,612374822,16,0x1569c69f94f20d847e5548361ca4286c229a1c1c1918726c093030d0b14890e6d4a7ce4d9384db024584b1329c7870cc0a312645004),(2105353,813701414,16,0x1569c69f6679191b0995a247dadaa906c2b851ee32906c268706461c9b030d0b3024522439b4ea4fb5cb651384573c644e1347d8184c38b1b60484b1329c7870cc0a312645004),(2105353,2692749606,16,0x55a9121d3b4d9588554e3271bc270d1b62658184c3938f0e18b3024c4991a71af6d23c3613d6aa91a1b0cdca4246c396320d84c895c3c51af36906c278706461da1c6061a1626c09302251004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(2105353,545804582,16,0x156a5aa96bfc9c6f0be3e78e1b6061899a993989f1e38c0c1a6048b11b16ad43b5e62f1584f07562c51b3366cc39f2f27ca270ba3c28f87562cdad1e278cb1670c39fff1963847bb3e1dd8b3664d3438c093030d0b302251004),(2105353,579342630,4,0x50a942854718491c2c2488985b063d2fba9c4708b746dd0a7478d1c3048b11a14184b134386285ea9848ec2e850e6871d1e30689342c903352251010),(2105353,612897062,4,0x142a50a9418491130cd97dd2909845b9363dc89330e7d53b8961562979f566d5891e9870b4c1db1e0c48e182c468d0a17af3ec247615e3cf8ef12c478c343849a1632903352251010),(2105353,814223654,11,0x4d9f1e7daa9fc46ad51a9f611c246d302440c3e3479499566cf861cac5098d02a599e4646c2658112956cb030c4c916850b100d42854a139e612130ba347ad553b08e1eeaa67c264d363c18c1624463342c90314404022b36bcfaf1cac52b123d187),(2105353,545347622,25,0x4087566d3916922b12450e2614c18b1eb97df7311f38e8f1a1449c9b72604c8a722648a130ba342938624e4d985a24791a74ef79b3c9613d79d1e767cd126870db42cd48940f563c8bde62f1584f778b2561766cd0a5a247a40cd0e342c51891461c9849b0e253a7552c9185b6522b0ba342aaa5b4b0b834a0518fe96d2c2e8d1e3649a91289c32f3e1eac6a67906c21af634bc7e13dde34b385d9b3ed0e16e31a59c2e0c1a28c48a30e4c7a91280208),(2105353,578885670,4,0x1561cd4491c4c3527bee224e1957225138453e3478f9c4c5930e0c26448611284c262456591284c259d1e306852f1c9c32d123c3cd8f3eb4fa8f8e1f3c98b0e0c26448b573050986e2b1063d6971e1d59d1ec96c5de53ad8433a3c58d1814b448f666d992461c991874ec30962314e43a14e8c3a3c6cd120f1e348bcbcfae3c2872d123d18726d0e342c903352251008),(2105353,612440102,25,0x4d87560718d2ce1f31aa9c2a053838604488cd0b240d23cc582b0b438612061c290080851891274ef55bcd0e142d4ff4b1556c50b123c6e248914d22b14c9142612c49c9b302900808d4a11464d78e4e1979f0e3e047ab0d8932290a06ab4e9c848ac532450f8470a7260db42c4920629229cfedf48ac27d2287130a60c389393629c986a508a3261d68f08a4409),(2105353,813766694,9,0x439f1e7c0b56999237df153f85d9b34a4ca830a0508ab5ad3336f8d2e14799924c590082290a041c18f93ab46053a72122b14c9143e11c2a43a1469c983649a1648182291064a40895275ae32a91c269b123ca0c2932a05261c583089d3df287130bc50e26198a1c4c25ab2450e26124f8b1a3c7c5569921c4c24b4987130961d3e75648ac49225138787d22b0997461d1b344854a914dd1b7448c1aa491588953746dd123428f1f4c5930e0c804046a508a3261d68f),(2105353,545266098,2,0x50a0d4a114449010),(2105353,545788338,2,0x4b96b448f442918b),(2105353,545331378,2,0x48a7229ce991389c23968f4418db932608a326889094429008),(2105353,545790258,2,0x50a0d48944449010),(2105353,545855538,2,0x47908852d123d106461d008),(2105353,545855778,4,0x10a1c2849158aa70e245617460e3a3c6890a4c5930e4e3c3a42819002),(2105353,545266100,1,0x1451934041091),(2105353,545788340,9,0x1021c1b53aa6b10e9d954d0d843547c71f161c78d3024ac52b36c0c30284558f1641081),(2105353,545331380,8,0x10e0c1b53aa6b10e9d954d0d843547c71f161c78d3324a053336a0c35284568f124d001),(2105353,545790260,7,0x106041b563971b2709c37538c9c2709cb993988e4f7c7df0e7c70f1634c0c3024c4cad1e258142045181)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(2105353,545855540,7,0x418106d58e5c6d1c270dce9d3ea3e38f8b1f0c7ae54e623951f167c70f0e34a052830a4cb5284568f1025181),(2105353,545855780,25,0x1060c3816ad4fb5dbe9158491f98a1c4c29830e147ae4fa8f8b0ea8f8b1f3dc398a7be1cf8f9e3869c9b7260235281d68f22266d58d1af63552761cb1a56c3c634b385d182428d7fe634e13cbcfb438587634cf2610c80214461c7a12284481),(268443657,537924022,9,0x4b9f3ee4b87cbe51385d1a7265997266cc3e3c7c70aa76edce7c7afa9f3b0be3c38d1f228c9ab36a4cab142d68f),(268443657,537925814,24,0x102f5ab54f28d62b0b32e4cd8a2ce0d3024c0890bd36f2f3e3c73834a04a02021e1e),(268443657,537940150,11,0x14e9c09b6ec554b24615428d38306579f1ea448860409119aac7ab126d193),(268443657,537989302,9,0x4b9f3ee4b60a240c2e4cba346cc3e3c7c728102a45ba74edf2fa20617478f922269193566d49930ac529102d68f),(268443657,538448054,8,0x142c50b1725d54c646116e851e344948932464cdb4f0f3834acdaf1c3d40a16e0ca81261010),(268443657,540020918,10,0x43972d68f13424d8e71a09c262c3b34e0c1912804106645992364e6ab1eac48b),(268443657,542118070,11,0x53a762dc07020c9881629652230aa1465489706041a60409119aac7ab126d193),(268443657,571478198,9,0x10244fb961f1a3c3958b154e5e34144e17068523164d8126044c1096a0529162168f),(268443657,605032630,8,0x1428588736aa52230ab143c5a91265993224a5cdbcbcfbc3cbc70f16a05281261010),(268443657,2685407414,8,0x142c4da10ec554b24615428d2b362d993243d48932464cdb68c9b834acdaf1ca050f16e0ca81261010),(268443657,537925942,26,0x5c9b0e859666c95fad93eb0184b1f665d99b6648893a34e9ba3649397228c9871f0e3d066499912e4e8f2892061228c9875a3c4b832e08189f1abdd39e3612e1aba3269cb875a247be3ef8b3e1cf0c1e),(268443657,538448182,7,0x4b973e5cfb9cb651385c997468c3e3c7cd8e14265de97fdcd9585d1a367979f4e5c52f1c9c32d123d18b),(268443657,537942070,8,0x172c50a10ec554a44615224c87664c8be2ce8512347a6de876ad33246d40a26bc39f70647b834f0f281261010),(268443657,537991222,26,0x1727c88d5d1934e5c3d50103610d1ab3a249cb87b86c49c38614216891ef8fbe2cf871e933aa3890308ebf43e48184fba362968f12e0cbc3ce0418),(268443657,538449974,24,0x5ebd7a6c0b595051385c1914c091050204af1e7cb0e80e08381069e1e),(268443657,540022838,26,0x1727c8a162aa59230ba3665d0a24808085a247be3ef8b3e1c7a03820e0418),(268443657,542119990,26,0x17203820e04189f22858aa9648c2e8d99742892020216891ef8fbe1cf0c1e),(268443657,571480118,26,0x5c80e083810627c8a1429491230b32645d0a24808085a247be3ef8b3e1cf0c1e),(268443657,605034550,17,0x40b1421cda74b69238696d54b0955e7cda72e3c3b326494893336f4ebd0f2a961b0b324ccb932c197873ef0f0f9b0efb32eccd935e7de1e5e1c78e5029c195024c0891629b936c093126644a010c0c10),(268443657,2685409334,8,0x5cb142c554b24615224cba36f8b3e1ce8512347a6deb50ed33244cdaf0e3940a7069e1e70647a81261010),(268443657,538464310,24,0x17af40b5279c9b270ab1625c1936c09109b0d7875e2c7a81220f9680e08381069e1e),(268443657,538513462,7,0x4b973e5cfb8c1448185c997468c3e3c7cd8e5020509932ee4997740d958579f7468d995c38f28302842d123d18b),(268443657,540545078,24,0x5ebd7a6c0b52e86ca270b8326d58b14c091050204af1e7cb0e80e08381069e1e),(268443657,542642230,24,0x17af4d816b2a0a270ab16298126045c1920a04095e3cf8e80e08381069e1e),(268443657,572002358,24,0x5ebd7a6c0b59505138558b14c091050204af1e7cb0e80e08381069e1e),(268443657,605556790,11,0x4d812274feea7cec2acd9f526473c3c6158a20a4409917ac554b2461566ccbc307979f404042b14bc72b123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(268443657,2685931574,24,0x17af40b5272a0a270ab1625c1914c0910973578f16a04a81420b0e80e08381069e1e),(268443657,537926054,30,0x58b14e9d36d7483c2fcfb62c5cd92c63650c35f2c6343096767d997375fbc636709f665d916666c962ae2c63550c2cc9172a4e9d2a7ab6b8785f1f6254b9636c0931264500432427d0b141948f0f0b32645d1b324a35d21e3610c802105a247be3ef8b3e1c69e18),(268443657,537940390,9,0x12e7cb876397ca270bc3c61d99665d992766899b3e2add3a7639c2a470986040911348c9ab36a4cab142d68f),(268443657,537989542,10,0x10e5cb9f3ee72c144e17264c3b34f8f1f1c6c4cb937bfb8f2b0bb3ef0c1ebcbcfae3c39d9a326d6891e4e6ab12ac78b),(268443657,538448294,15,0x49972ef367941e17e7de183d7979f5c7875c7479c183428d99bd6acd54c6ce13269e183cbcfab36ac52f1c2d689),(268443657,540021158,27,0x10e8499f5a7be1c7b7cb1270963eb4789b53f16502b0ad123dd9f14ecd38306483324ccbb3224e6ab1eac48b),(268443657,542118310,11,0x4da74eddbbdfd54af84f1a32bcf9724acdaf1cac50fa76edce7c7afa9f3b0be3c38d1f22acda932ac52b1e25193),(268443657,571478438,27,0x10e85ab53f1b902b08f9ef8fae1e3851ead962dad877cb15b09f2cf0f18e32c50c2e0c1a401315711520cc8b32ecc9139aac4ab1e8c98b),(268443657,605032870,18,0x439b4ec60c248e130c0811526559b134edd3bdb52ba584f5e5e39b1e2cc0811325d79f566d5891e2e5cb5a247b3368c593),(268443657,2685407654,27,0x43a172b49df2589c225c19df2916c218b18972ee40f2b0ae1c287cb9f59f165c1870a5a3c4bc307ab6f8aa8617860f6eae22c55997401083324cc8939aac7ab128c98b),(268443657,537991334,24,0x17af5e9b02f98e130a60c1140812bc79f2c3a4c09d3e87ca2709f746c54c712261bd7d471384fa62c1afdf43e4e13ee8d8a1c1168f12e0cb81069e1e),(268443657,538005670,9,0x4b813e5c3b143051385c9930ecd13367c228102a45ba74eddf53e8e13ee8f122269193566d49930ac529102d68f),(268443657,538513574,9,0x4b9f2e7dc60a243c2e4cba3461f1e3e6c728102a45a9d7ea8df3b09f1c69e1e566d49930ac529102d68f),(268443657,540086438,9,0x10e5cfb1cef8bf85e1e30ecd3322ccbbb327cd93914edcee6a44ec239e1e344549930ac52b368c9a9102d68f),(268443657,542183590,9,0x43973ec73bb04e15020c3b35bab88ab32ecc8bb327cd93916e75bbea7cec27c73c3c6949930ac52b368c9a9102d68f),(268443657,571543718,9,0x10e5cf9762860a27098502053b34ccb9f364e44eb57efa9f3b09f34acd8e7878c2b148c9a9102d68f),(268443657,605098150,10,0x10e4cf973ee50c144e17264c3e3c7cd8e5a3c4cbb9265f171e561767cd995c38f28303d409104e6ab1eac48b),(268443657,2685472934,25,0x4d932e5c3b9732795859915c38f3b344cd8a7060453916aaa592309a706042b1445193566c58f973e5d886ec99a7260d8e14b47a910a4589),(268443657,537942310,19,0x11e3d7815d51b1312254857a142f54ae27428d3c3c60956a0f0c1e6648895404021fa14205abfde4fad84fb8326999b08f0f182395520d87290a1b08a91c586c2f8f3830690042142f5ab34bec9584c8a666cfb63cc8d18664591024596890c3e85ab569e1e302ace58b286132e0c1a401199b20cc933225d187),(268443657,537991462,7,0x4db97e9d3e5f449c245c99367e75ebcdcf96a8ec46af5e6e7cb537449d1b7064d0a1c9c317314e9d8a6e891a726489b9f1a75248ac44853e3411b963f4adffb369613649f1a7c7df161c9c3177860f09a77abd8a7fd2da5849197861f1a2c7978e4e1968936bcfa72e3d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(268443657,538450214,22,0x5cbd7a6c7be68cec21e3dae5b243c2e4c9b6c48ba60e184af1e7c740a1ae4b2387547117c96444c33f244f0f0acaa21e16e5cf8f4c393070c548ce9d7bba9f0f0b62e7c7a60e1aa98e130a60c39d0a746c9047065c103462c5a9d1ed58ff18dbc2c0899361db177c7c7b60c4ac4f8d753195856894e5c3a0097158830f7c7cc8a7c3883c30f8d1e),(268443657,540023078,23,0x10e6ce9f3a9245628c802102429f1a7e6db963e7ae5ebcdcf96a8ec46af5e6e7cb53746dd127040d0a314adecdae9613649f1a7c7df163c384a70c9c787a166d3c3ce0d18b5962ca184d38306483322ccdb3248c393),(268443657,542120230,24,0x5ebd363c3b4cc933364cbd3bdf6c9c2e4c9b814d811604885f31c261089c317464c3895e3cf8e81468598eccbad1e8c389666c913874e9ba246f547117a74dd12376e6f2da24e1126db9f4e3cb950f7e3c7ef27c6c21978e1e7d997461d992666c99108e0cb82069e1e),(268443657,571480358,24,0x5ebd7a6c758e247c29830786dc9b70e5c4af1e7cb0e814295387aa389b950e5cb5f665eb7793eb612cccb9f666c9919d7a1a60ec89960d4e9c3991384c2983072e46f775623ec8b131ce853a36482382069e1e),(268443657,605034790,27,0x439b02e4fa9bc4d9448f87f6ca270977c59706143a9d360488bf2e7e9d3e366d2c2d8b3f3e5c9392264f5360498117064c10b141c9133cb6c1385c993080804134ebd36d5491c2c08122a469dcaffd2dab84a9e72608994e5d79f5a247878f1e857c64546c256be522c3615e39f1e3f92b88a96401083322199925a247b32e8c393),(268443657,2685409574,23,0x10e6c0b91a753d4ac4dca9114f8d36245a96d7a44e1a7b5eda584d99604493e34f8b0e3d3a9b022c09383439e1e3042e58a139d0a24f871a3d3af98e1308e7878c202011386129c787a16ace58b2861326ad3c3ce0d18666d00420cc933228c393),(268443657,538464550,15,0x10e5c9977ac7ef36561fe66cac25900420f0c1eb8e8f3830685270c64daf3e9cb87b569e183d72fde8166a47155322261aa7691c2d89062a442162ee0cb82062cf7552ce132f0c1e34ac52f3eacda30e2d689),(268443657,538513702,7,0x4b973e5cfb8db051385c997468c3e3c7cd8e14265de97fdcd9585d1a367979f4e5d3865e3852d123d18b),(268443657,540545318,7,0x4b973e5cfb9cb651385c997468c3e3c7cd8e14265de97fdcd9585d1a367979f4e5d3865e3852d123d18b),(268443657,542642470,7,0x4b973e5cfb9cb651385c997468c3e3c7cd8e14265de9773cd9585d1a367979f4e5c52f1c9c32d123d18b),(268443657,572002598,7,0x12e5cf973ee5e6ce289c2983167468c3e3c7cd8e14265cbbdfdcd9584f2f3e6d3865e3852d123d18b),(268443657,605557030,7,0x12e5cbbdfdcd9584f2f3e6d3865e3850f973e5cfb9cb651385c9930f8f1f363852d1e2518b),(268443657,2685931814,7,0x12e5cf977396ca270b932e8d18b16316d02b0e2da4561258b6a9584abe2ce48ae0c8021032f0c3a3478d8e14265cb937ac46dee6cac25900420f0c1eb8e8f383068c9b4e5d3865e3852d123d18b),(268443657,538007590,8,0x5c9b0e3d7b14c8c8d84cbf36f8d1fca43c6c2d893e34f8f960d67fa593f099666df9f2e4ebd3b1fd333784c9b7c693862cbcfa72e8c9871f627dba74f9a9b470914e19f162ee891b464c3be3ea051a526568f127a6de876ad33246d40a26bc39f70647b834f0f281261004),(268443657,538515494,26,0x1727c88d21e307853870c802085a247be3ef8b3e1c7a0499d51c48986a3890f0a60e1875fee87c9c27dd1b14b4789706423c3ce0418)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(268443657,540088358,24,0x17af5e9b023df31c2610e9830450204af1e7cb0e93023cf8f3e1f793e4e1664999b267cba62c38353a6e891bb7cbe89384ff28e236451930e1168f12e0cb81069e1e),(268443657,542185510,24,0x409322f4dbcbcf8f1c29c1a331e7cf8f0ed7dde4fe134cc933364cb9f1c1a74c762a26384c22874ebd4d3977448d0a4c38323261d68f1212f4dbcbcf8f1ca053834e0ca81221e1e),(268443657,571545638,9,0x10e3cf8f3fbd717f0be3c383372ccc9372acc8b3367cb938172c489ef8fbe1c28d1e9d31c4898475e4c5930e0cf0f18097274fa5b4890d8493e34f8b272e7c35ab4da589f1f36f8b127c6872814790045060423261d68f),(268443657,605100070,19,0x479f1e7f7ae4fe16e55f1e1c19b96664999b3e5e4498122f76562766cfbc3d1ef773142612cccd975e7d71e5c1870a0864c5c8d19f165c28755210361ba4286c22970e0c7a35ecaa906c354878d86a91f1b0b3367d9972459e1e0d7b2ab15f666d997245979f787872814e0c98401042d123d187),(268443657,2685474854,30,0x409b0e3467c5875d21e3615c383138d4e9d8a74b69118696d22b08a3665f1a22493972cbc7270c8c9871f627cea754890d849272ef8b06464c3be1c69499502968f1222448b1627d37449d1b464c3be1c68c8a5a3c4a01011e18),(268443657,538529830,7,0x12e5cf9761b60a270b93262c3b32e8c1a502051f36264cb932ee7ef36561fe66cac2590044e19d1a3c9cbaf3e6cca8302842d123d18b),(268443657,540610598,7,0x12e5cf973ee36c144e17265d1a30f8f1f363940814264cbb9265ff7365615e7dd1a3664f28309c32f1c2842d123d18b),(268443657,542707750,7,0x4b973e5cfb8db051385c997468c3e3c7cd8e5020509932e4cbb973cd958579f7468f1b32a0c2f1c2842d123d18b),(268443657,572067878,10,0x10e0499f3ee4c7122614c18c3e3c38fad1e2424bb92ffb9b2b0ba346d79f3cbc70f5025418101e6ab12ac78b),(268443657,605622310,27,0x43973e7dce5b609c2e4ca81061f1e1c7c4c993725f173656114bc72f3e79c1832216891e1e6ab12ac78b),(268443657,2685997094,24,0x40933642b143c5c3973e898e130a60c385078f3ef47eea5cec25d59b5264d262cac50e0c8c38b5a3c4849b2ef2f1c2d40a70687a81221e1e),(268443657,537926066,2,0x142752aa658ec25873c3c611124429106464d010),(268443657,538448306,2,0x4b96b448f442918b),(268443657,537991346,2,0x48913ab222531d88b3c3c3968f302510a4021106),(268443657,538513586,2,0x1265ad1e88509402118b),(268443657,538450226,10,0x10e0428572e48a1b0b62cb873a3479818249c786201d102),(268443657,538515506,2,0x47908852d123d1064021187),(268443657,537991586,26,0x42870ae3a30e8f0a666c992a73a32008f8b1ead54cb1d84b3e3c391064428da32688902),(268443657,538513826,2,0x4b96b448f442918b),(268443657,538515746,4,0x42850a1a4562bce8f1a4c5938f4c383862429002),(268443657,537926068,1,0x4da14e9d0bcfcfba3448d977878c21223d0894041193),(268443657,538448308,1,0x4ba1265debcbc71f36e0d3c3c64c21228080f462d089),(268443657,537991348,1,0x489b269debcbc71f36e0d1942447bc3c8c9984021089),(268443657,538513588,1,0x125008462d089),(268443657,538450228,1,0x136850bd7979f1d65d1b7064d127878c21228080f461d089),(268443657,538515508,1,0x489b26f5e5e7c73834647a30ef0f184021089),(268443657,537991588,1,0x4da74e9dcbce8d18ff65d2c2d8b3c3079f9f246cba1223d0894011193),(268443657,538513828,24,0x41870604ee6a44ec23822b36ac511526558f16265cb932ef5e5e7c70a7068c9b1e8c5a11205e1e),(268443657,538515748,4,0x1061c1b97f97d12709fe51c4db0893879a91270ba1468a9b7264c589ef8fbe1c6ad4fb49158893e2c7ed4c91426124f8b3e3e9830e153df0e7c7cd393665e183c4568f0e25001),(268443657,553652662,11,0x14e9d3a8a2488185a952971b1e6c50b1760409119aac4ab1e6d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(268443657,553654454,20,0x5ebd7a6c0a8ec57d470d843281422b53d72be3c24d81168550082ec091012bc79f343a051a17ad6f1be561de68dfc2d830e147d99b6469997244e9eb8221e1256b5ca36b09a666d992274a9ea8e2d57443c2ecf993669b12664cb9168544342059e1e),(268443657,553668790,11,0x14e9d38136ddbaa9648c2a851a32bcf8f522441760409119aac7ab126d193),(268443657,553717942,9,0x10e5cf97cd04818540814cc8bb32ccb9f364eddb9cfb47018473e3c7cd2932ac52b368c9a9102d68f),(268443657,554176694,20,0x409b2e4cbbd79d9f357979f546871b322af2f3ebc72b142c7cb502968f522c488ad7ab6b92e3610c68bb42cc09342ac08a01041e1e),(268443657,555749558,27,0x43a1265f38d04e1153dd9f32b4789402083322cc9139aac7ab128c98b),(268443657,557846710,27,0x10e8499fcef91385d993eb4789402083322ccbb3244e6ab1eac48b),(268443657,587206838,27,0x43a156b3c3cd0b14c55c4d0a1520cc8b32ecc9139aac4ab1e8c98b),(268443657,620761270,27,0x43a15ab3c3c52ae4ae22ad0a1620cc9332ecc8939aac7ab128c98b),(268443657,2701136054,27,0x43a1265cfab8d0aa184ad67879a1628ccb8e14b4789402083324cc8939aac7ab128c98b),(268443657,553654582,15,0x438f7abd4ad5151b11560449107850f9eaebcf8eb942bded72180c26978e3ed0a916c49a102971e30186e80f1b0906c51b127c7d70e3c58350b38d303384cb336419926644b93a75e9deffa99bc2e8d1e5e393862458daf3e9cba3261d689),(268443657,554176822,7,0x4b9f2e5cfb979f38a1f0b72e98316a1ce50138483a25ca24818581022ecc9a28f8f1f3628709977a5f5736561372dd1b347979f4e5c5270cbc72d123d18b),(268443657,553670710,19,0x4d8f3e3d4b5abed0d84d3c3c51b956649b960cccd9f2e2604892c958bbc592b09ac593cac2ecfb324ecd1b6244c8a21428332446847af5ef76faa361666cd1f2ad8b06665c956af1ed64fb436134ccd863ed0a96665d99222f0f14404042d123d187),(268443657,553719862,23,0x439b3a7d46e55e146e58f9ead33891d86f5f3247613e50956a96fa99b4b09b2af8fbe3449e143d7ee536c4b59b111286db9f7c79b952c384a70c9c7879f3eb47d5f506c2dca8628f8f372c38fd9b552d6373256114f87167850f77962ce1358b388a995a247b324cc8b3368c393),(268443657,554178614,22,0x1727c88126e3ca0f0dd3465610e66e2b106202a847a9346aa584a876c5db0624808085a247be3ef8d3e1c7a04daf1e86a88c1e122d892f1c18fd06c4b54716b4a21e132d89116c18bde5e3979f4e5c38f9d1e63b1078ed8ba60e1872814b4789685443c3cd0814),(268443657,555751478,19,0x479f1e7dcb5dbed0d84d332451b967c78706666cf979126062ce2c4ac57979f5c7873b34cc91b62448191542847bcf0f575e7c7362c199972452847ad7ed64fb436134bc71f2cf0f33361999728cc911404042d123d187),(268443657,557848630,18,0x10e6c0a36f94b11b22a4ca8153a7be3e7aa7123b0cc762bf53e91d84fa72e18a3e3c3940a34229d3b9ff4da585d1a7e7cf1b60510082ec0890134ef74f369617468f2f1c6d79f4e5c7878f663b2362beb8f2f3e383195a2599b66447b32e8c393),(268443657,587208758,16,0x172a56a78ab889b0224a1cfad8ccaa585f1a60449270c39b9f4e3c3cfff1550c23db9f461d99262449972b2a7c7fee3cac25e9b6562368c9a72e1d689b8ac4187be3e29f1a7c38b1ebd5af53d72c5ac2ccd936045a153e5cd3024f0f342c51008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(268443657,620763190,22,0x5c9f0e050a0cc892112322b10a4021912204ebd3fe66d5c29c31b2a8c9a72e1d6891ef8fbe1c7a051a11db06461d997244e3c3afdeb93f85992666cfad124c7d7a7ae09238491f464c3c39c9c7eb3621c1d9936c18b91685443c3cd0814),(268443657,2701137974,18,0x438152e50a9bccaa585b067c68a916c5cf16bd7afa923b0af1ea850e354f5c26470b60cd0a916c5cb3c3c5045ca736a53e9b552c2e8d1b4e18a894e3db162ec08a01079814201e3c7b343b6521b0b62c52ab2ae22ac0a10ed9c468cb336199915a247b32e8c393),(268443657,554192950,30,0x1528476c5ea6f32a9612ad8b876c19f1a245a4c89aac78a172e1cb9f59f977c5ba2b1123e6e5ba366838a9f1e3d4b58aa90d8581124acdbe345433e2c5cfa30eac50b5a3c4a01041e14),(268443657,554242102,27,0x10e5cf973ee5e98e280c298316e68240c2ecc9a28f8f0e502051f13265deba06cac2e8d1e5e7d78e14216891e1e6ab12ac78b),(268443657,556273718,8,0x5ca942847de6491c21db177c39b0622f8d122c7a6c3977979f5e38507bcbcfaf1cac5230e2c7cb502968f522c4bc3c51010),(268443657,558370870,31,0x10e5cb813ee4bca898ec3be543f853970cd0ab0246d81128f8f0e20a040a12bc7879b027dcb553ed1d84d3024ac52b36c08947c7871052204af1e8c38b),(268443657,587730998,11,0x1367c79f6aa7da3b09a7c78fab361872b14a4409917aa508ed8bb60c49f1a2cf0a20207978e10ac52f3eacdab123d187),(268443657,621285430,11,0x4d9f1e7f753e7617c78fab36a4c861cac529102645ea9423b62ed83122cf0a20207979f566d78e10ac52b123d187),(268443657,2701660214,11,0x4d813e3c7b96b65d21b0927c69b163daae70d85e1e6855a1628acda9325c30e5628829102645ca9423b62ed83127c68b1eb5dd4d1184d3c3c5159b5e3901010ac52b123d187),(268443657,553654694,20,0x40a75ab6b2463612e19a1626c093022d0a90bd5ab4cba41e1664cb921cd0b342a903202011e1e),(268443657,553669030,11,0x14e9d38152e363cd8316c17491c2d0b342a5021760409119aac7ab126d193),(268443657,553718182,9,0x4b9f3ee4b87cbe513859977669d99266ca3e3c7c70aa76e74f7c7cf5be6fa91c27c71a228c9ab36a4cab142d68f),(268443657,554176934,20,0x40ad5b59171b0970cd0b3024d0ab02242b5eadaccba584bb42a389342c903202011e1e),(268443657,555749798,20,0x5ebd7a6cb86ec99ba9f68ec2acdaa142c4af1e7cd0e80d02342059e1e),(268443657,557846950,9,0x4b9f3e5c3ddf289c2eccb32ecc93b344cdbe3c7c70aa76e9f35248e1604091a228c9ab36a4cab142d68f),(268443657,587207078,27,0x43a156b3c3cd0b14c55c4d0a1520cc8b32ecc9139aac4ab1e8c98b),(268443657,620761510,27,0x43a15ab3c3c52ae4ae22ad0a1620cc9332ecc8939aac4ab1e8c98b),(268443657,2701136294,11,0x14e9c0a752e363c5b5c17470b42a50b8460409119aac7ab126d193),(268443657,553719974,14,0x5c8136f5ecaa688c35db17644c9342aa851a2cbcf8fbd7afaa63b0df5487610c58fad1f51d8aa90e1b0d52347616c48b06526568f34a0509115af5ead32e90785993247e65d10f0b3264500834d0a9768592060852a54b76f18d9570b122649d2e9b483c24ab3324ccbb3224cd954021f1f7c6823c28f8b1e),(268443657,553734310,9,0x10e5cf97cd05138540814ecd3322eccb32e7cd93b76efa9f6b0be3c7cd2932acda326ac529102d68f),(268443657,554242214,20,0x1026cb932ef5e767cd5e5e7d51a1c6cc8abcbcfaf1cac50b1f2d40a5a3d48b1222f56adaccba584bb42a804121cd0b240c11e1e),(268443657,555815078,10,0x43972d68f13279c68270a81026f4fffac59c2b448f3cecfbb3465991665d992364e6ab1eac48b),(268443657,557912230,27,0x43ab7ad49e77c9fc2b4789766451f7878a6f962ae12b267bb3eb47897664d332ecc8b3244e6ab1eac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(268443657,587272358,27,0x10ead6bd02d4bdf2c4ac2bc70f50245083f3e04bbca870a10b448f767cd340859e1e298ab8ab3c3cd0b142acc8b324ccb939aac4ab1e8c98b),(268443657,620826790,27,0x10eb567878a5581265cbc593cac38cccad857061c3c53b3e665a814b47a9322443c3cd0214df2c55c254b332ecc8b3244e6ab1eac48b),(268443657,2701201574,9,0x43814e9d3e755d1c37395d2470b62c79a142a44b92566d4995628229102e5c09f2eaef8d0ae12b59a167878a332ecc933226c7045020523164d68f),(268443657,553670950,4,0x1528508752e5532426198ac429f1a3c983160ecc9922256b56a2cc9eb8248e1664c89724f0f342cd0aa40c51010),(268443657,553720102,31,0x1363c3a96b5c9f6b09a7878a372ccc9372acc8b3364cbd3a7ca38a9f2aa24e1e51240c2d02142455c99226ea4ea7ade91d8496b7a27612239e1e28dcb270cdca97464c3898772f46ca4180c2d89066811b972c523d47852b54ba0546c2549242811f160cfcb9e5e389ad12bc38f),(268443657,554178854,21,0x172054a1423cd1aa2610ed8bbe1cd83122258254893d53c60f0a70e3df1f6c5df0e0c59004207a03408d0814),(268443657,555751718,16,0x44a9729c7cae3c6c2f8f8f461c9b62f3df1fb8ac43c53e34d893e1c78b06a75ab5ebd96320d84d0e2e8c3867879a1626c09302251004),(268443657,557848870,4,0x142a5ca10e9f4daa961eb7552c27fa4b10a376facdb4b09b6e7d38f2e1e9c39ef87271e1df1f2ee8d9a664c91e2a463c7874199266449971f3af2f3e3e8eb322761228c9af1e383b42a9033c3c51010),(268443657,587208998,4,0x142a508752e4c9222614c19f1a3c583b32648a91bd5ab51664f5471332644b921cf0f342c903342a51010),(268443657,620763430,20,0x40a71ab6b9483612e19a16461c9b022d0ab02442b43a3ae092384887acccb9324d0b240cd0aa02011e1e),(268443657,2701138214,4,0x54a142a5c87bcca89843b60cd8b9e2ccc9922256f56ad4705d247091664cb921cf0f342c903342a51010),(268443657,554193190,20,0x5ebd365c3975ab270c5dd1214ecc8737dd4fb58559b562858986bc3af163cf9a80d02342059e1e),(268443657,554242342,9,0x10e3c79f3ed3e3d53ed1d85f1e5264d0e5628fab365c30b9f2e7dc975af567448d372a5df387030b72ed0ab4085af567448d272e98b061451f1e3e6c723161d68f),(268443657,556273958,20,0x5ebd7a6cb970eb564e5c33a241c51ba9f68ec2acdaa142c4af1e7cd0e80d02342059e1e),(268443657,558371110,7,0x4b973e5cfb903298e2b0e523e5614e5c3342ac08b024428227144e172648cc96224808240c13ee72270ba24ecc9a28f8f1f3638509977a5dcf36561372dd1b347979f4e5c52f1c9c32d123d18b),(268443657,587731238,22,0x5c9f2a5b6562362ad476c5db06248c3ab36ac50b5a247be3ef8d3e1c7a03420d0214),(268443657,621285670,21,0x5c81528508f32a909843b62ef87360c48896095224fcae546c29c38f7c7db177c39b120c59004207a03408d0814),(268443657,2701660454,22,0x1727cf461c5ca8712e98a130844e1838ab51db176c1892b36ac5230e2d6891ef8d3e1c7a03408d0814),(268443657,553736230,23,0x439f36a5ad727dac269e1e28dcb096e54fd9812192b1658b25613428254d71a59c251004118b388a995a247b336cc933224e6c0897ad36245ab5ebea512c2dca9f2595533585b122ca4c9a5029e1e2822b56a933c90986a992130ba14e8d9a6e7ca923d7ab6b7cc961685491f7878a5ca7acc889848b72ad89373e79a142c804044e184a3269c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(268443657,554244134,31,0x1726cf8f023c870c1e15029b162e212040c3a04ebea8cec23940a113af9a33b08e4819a164020207137a340bd94830785b1234d0ab62e20334085978e5a257871e52a4aad71430786b272e1ee2b10f0c9158890a7c69f0e402023e2cf0a1e),(268443657,555816998,18,0x10e6d3a7ca389c99226ef44949158854cba42617c7c7201011e143d3af5f524761bdf48ec2e8d8a3e3a73a14f871e3571b146c78b270c5c4d7bd4ffe9b4b09b7c68f2f1c9c3165e7d3971e1e3c7b38b388cb322b44b336187b32e8c393),(268443657,557914150,23,0x10e6ce9f4e72456250205127c69f9b3e7a05a48ec44aa3b11a88f0a1e502844c76299c384c3ad131d85a15282adff33626136f8d3c28f8f9e402020e129c3271e1ed5a9f73c7958570e1f3df0e7e3cfbc2828f4fef27dac2f8f1fb393388cad123cd3324cc8b3368c393),(268443657,587274278,22,0x5c9f1205d49e361109c3869171e50986e98a13087b8ac41852010116891ef8fbe34f871e81361c7af95320d85b125e38f868dae58d385992664579f1cd8317277979f5e393860e3e747b554c70f85b172551d88d078ed8ba60e1872814b4789685443c3cd0214),(268443657,620828710,23,0x439f53bd727f0bc3c51b953f67bcb1670995a247b336cc8cfb393388cad123db9f666db956644b33244e6c0893aa3b1281439e1e2822e56a93e648e130cc9142611439b9f2a4a75131426114f87163d5a75ebe648ec27c7127879a1628804044e184a3269c787),(268443657,2701203494,4,0x17244d9373c50986e3ca130dd3142610e5ae2b106eee64ac2e8d9a5c38c8f150e3cf8f6999b664970a7c68ba62c38313ad5aa4a992384c23a848a1308a2a5e73a14f871a253a898a1308a7c38b539491588553746cd124e5d30e4c58323261d68f127af56bd5a1eb32e9610ecc99287accba3843b32644d342a5d2061cf0f342c51008),(268443657,554258470,7,0x49972e25e975a4e3332b61ca6591c244cb42a59d121469e1e289c32008bcf9b4e5c788972e7c0b95922b1127c59f973d79a16787920628139a0a270bb32694083e28dad1e2518b),(268443657,556339238,31,0x4d81727cf462c3be1c7a3d6973ab513247612438523165c3b42c9033c3c5024b502948b10261af16bc38f),(268443657,558436390,11,0x13604f8f727be3e792140c3958a08a4409911af54b9e206c375440d84d157850f2f3eacd865e3900410ac52b123d187),(268443657,587796518,7,0x4b973e5c09f44c713853067c78704502051f36264c4977979f787978e1451386401042d123d18b),(268443657,621350950,11,0x4d811e7dc9ef8f9e485070608ac5291026446bd75440d84f2f3eacd865e3900410ac52b123d187),(268443657,2701725734,15,0x43911aa5e7878a5acae206c2d891eeea206c268b06401042b36bc72b142e4c48d2e4de97962cad875c96470916854dcb746c91a329cb8a2cbc73c3c510044e18423161d689),(268443657,553654706,2,0x509d4a955362345873c3c511124429106464d010),(268443657,554176946,2,0x4b96b448f442918b),(268443657,553719986,2,0x489d5a63b116a4f8b3e34787220c8892326b47894429008),(268443657,554242226,2,0x4b96b4789442918b),(268443657,554178866,10,0x10e0428572e48a1b0ba34b87362c79814249c786201d102),(268443657,554244146,2,0x47908852d128040f4419187),(268443657,553720226,10,0x43850a05cb92286c2e8d2e1cd8b1e4850206244d102),(268443657,554242466,2,0x4b96b448f442918b),(268443657,554244386,2,0x11a3c48d69e1ecaac468b141e3918744191124429004),(268443657,553654708,1,0x4da14e9d0bcfcfb62c48d977878a21223d0894041193),(268443657,554176948,1,0x12e5c9a1425f4ca45617468d922880821226450f462d089),(268443657,553719988,1,0x4d934e453e9948ac2e8d12146cca1228c98f4021089),(268443657,554242228,1,0x125008462d089),(268443657,554178868,1,0x136850bd7979f1d1db066c5cb127878a21228080f461d089)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(268443657,554244148,14,0x4187020f3522761b6f8f9ee6a6d1c26d4992372a3b15ebea7cec27d3974c583147c78d2814203ad1e266c8b97a3ded72997c2d0ab62468bae0c5979f28b8f0a40211871e84481),(268443657,553720228,1,0x4da74e9dcbcd8b14a8d8b3c2879f9f246cba1223d0894011193),(268443657,554242468,4,0x418706e549ef8fbe1c58f4ed6a44ec239e1e29727da9dca488d843127c59f1a3f6df1f7c6871e6850aab1445499566d58f1625001),(268443657,554244388,4,0x1061c1b952b4fac92248986648e130cc91426114e4d9924f8d0e6e7cbcfacaa48938777d54b0b9366522b10a24f8d1f4e5d30e0c567be3ef87260c58f4eadacc89d85a152e392066859e1e284568f0e25001),(268443657,1610617270,27,0x43a1265e303256114ecd3830667d8e607c9c261d9a7664fad1e2599720cc933224e6ab1eac48b),(268443657,1610619062,8,0x50a1628589b4e96510f0b52a5eaa480f0ba146c79a664c9291264894a152854b6da488784db8345999324548b832a04bc2861010),(268443657,1610633398,19,0x12e5ad1e2684997639a0a270b832627bb3e6852d1e2500820cc933226d18b),(268443657,1610682550,19,0x1265c9972ffc60670a83029d9a767d9913664788972e7be5120615021d9a7664fb32e6c52d1e2518b),(268443657,1611141302,9,0x4f973e5c0b161d9a33cd048785c193040d9f502050e9102d3024e0d10566d49930ac529102d68f),(268443657,1612714166,10,0x43972d68f13424d8e71a09c262c3b34e0c1912804106645992364e6ab1eac48b),(268443657,1614811318,27,0x10e8499763aca82b0989eecf9a14b4789402083324cc8939aac7ab128c98b),(268443657,1644171446,27,0x43a1267cbb18d051384c3b3428fad1e2500820cc933224e6ab1eac48b),(268443657,1677725878,27,0x10e8499f639c9f270987664fad1e2500820cc9332ecc8939aac7ab128c98b),(268443657,3758100662,27,0x43a1265cfb161d9a3343651385c1a7064c0e14b4789402083324cc8b32e4e6ab12ac78b),(268443657,1610619190,24,0x142a50a90e9f2aa20617264db72e1cb332648a91a7663cfa8dcab72c7cbad1e26ad6c60595c258ab32e6d18770689b024e0cb02241e14),(268443657,1611141430,11,0x4db942a50a91d8491030ff52206135fd290185c1a325ee546030b62e18b122a46cb022e0c903166d554b4ce13465e1828acdaf3ebc72b143e3cf9f1ec5a612380c2c08127850c7753e76134a4cab365cfab143832b1e25187),(268443657,1610635318,17,0x409b0e8507860a33244ebd3a75ff996570b42854d922c9cbaf3e9c323261c7d852654181222e3030c0a10),(268443657,1610684470,15,0x10e448931a3dcb140616648b96b8ac41a3e2c94061664599b2ebcfae0c39c1a32f0a0a3172cd9666c8e34c0ce1d69819c2ccdb32ec4a913252cda66488d5ad8c0b2b84b15665d9926644db834e0cbc28a0518104ebd3a74ebe932cae16850a91246cb23269cbaf3ebc7270c1d689),(268443657,1611143222,20,0x488122c58cb1699c33ebe58c6be12e1dd9f36b47b42c698126854cb02228809a142c589b55289186aa52230b42c56aa480f0af0e3bbba9670ba36a870a1e6948932488a02021e18),(268443657,1612716086,16,0x48b1729b025632c5a670bb3669a1660489b02250c89934e3cf8f8be48d843372c7d99b2eb47a30e4d81112e0cb834c09302861008),(268443657,1614813238,16,0x48b962458a7962d3385d9b26c091a14d0ab02264a09a7263cfb543e513845372a7d99b2eb47a30e25c1926c08b834c09302861008),(268443657,1644173366,16,0x5c91624538fae589385a152e8c393604451a68598125a3c494a756a5a9ffe5895847b73e2999b2c5f157156b58aa50d845333619b962e5518726c08b834c09302861008),(268443657,1677727798,9,0x40b0a4ca830221dca6c093022629b024c08b42cc0c140f1e3cf9fde4f8d84fcf6e7cb33243999b6644317461c9a0104168f)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(268443657,3758102582,8,0x1428509b6f96d24709b664c7b83449c1922a0498a1421d8b1369d54a2461aa9488c2d0b155e39d0a369cba70c3d48934643b326488bc3051010),(268443657,1611157558,7,0x4b973e5d8a1b289c2e4c98b0eccba3069408147cd89932e849b12e83a246cd192880828302842d123d18b),(268443657,1611206710,7,0x12e5cf973ec587668cf34120617264c1f363940814264cbb9265d7ba0655c35bfba04b0922257fba6830964e5d79f4e1978e3664a28302842d123d18b),(268443657,1613238326,8,0x142c509b6284b96e8d8aaa9448c2a850b24687915224c949336cdb5e7c8ab36e0d28148c38f16e0ca81261010),(268443657,1615335478,8,0x142c509b6284b96e8d8aaa9488c2a850b24687915224c949336d5b5e7c92b36e0d28148c38f16e0ca81261010),(268443657,1644695606,27,0x10e5cf973e058b9962f93875cb1270976045a156859812286a86ca270b8346080e502051f13265d8a0e891a404141814216891e1e6ab12ac78b),(268443657,1678250038,27,0x10e7cb973e058b9962f95875cb12b09768598126854a39226686ca270b8326080e50205093f265ff7365615e385085a2579f1e1e6ab1eac48b),(268443657,3758624822,7,0x12e5cf812ec58b996331d840002a02038019b231a72e19a1568598126044a1a33cd0d9385c19306c80e5020509932e849b12e83a246cd192880828302842d123d18b),(268443657,1610619302,16,0x5ca951657153c63595c24c33834e0cd36e4cb966048ab022629d8b35dd9f665cd9ab55dd9f665cdf19631e13465a1568589b024c08b03051004),(268443657,1610633638,11,0x14e9d38152a50b76dc1a32dcf982ad8316d57491c2d0b342a5021760409119aac7ab126d193),(268443657,1610682790,27,0x43932ead7ff2c40c2d0216298ab8bfc55030b40850abb3e3cccfb1cbec1384c3b34ecc9f5a3c4b32ecc933224e6ab1eac48b),(268443657,1611141542,20,0x1026d9978d31b3845cbc59283c3962c8784d0a562cd991f2e7cf975b55ce0f09791f183c322e30784b86367c70ab2acda9322d68f12d0b3024d0ab02242850b162beafa48e1766cf9a33aae92384bb42c49a1522903202011e18),(268443657,1612714406,27,0x43a1267ef8be4e13eb4789b53ffc592b0ad123dd9f14ecd38306483324ccbb3224e6ab1eac48b),(268443657,1614811558,19,0x12e5ad123e854df2c55c256c5a9ffe5895847bb3e29a1532c0c14665d004933dd9f5a3c4bb32e0c1a20cc933226d18b),(268443657,1644171686,27,0x10e854ad5ed6321436114ecd1f0cc0c342c53157134285500420cc8b32ecc9139aac4ab1e8c98b),(268443657,1677726118,27,0x43a152b579394848d844bb327c3342ac0c14a992b88ab4285900420cc9332ecc8939aac4ab1e8c98b),(268443657,3758100902,19,0x12e5ad1e26854a9962b2b84b15ad3ee90f1b08fb12729091b089356b190a1b08a7668c8e0cc0c342ad0b14665d00420cc933226d18b),(268443657,1610684582,25,0x4d81729d3a7fd2c8785f9f2e6c96b4a21e1a75df6520f0c6486c41978e7668d9f68589352e548e34c6ce1d698d9c2ccdb32ecc9312a4499470604489171420786e8ca13093b8ac41ab4c914261253142078668ca130935e7cb2e0c39c1a14f0a18402020f8172458af4f55d20f092d57443c244bcfee68cec23bb7f177ac6fe12e7dd9b2669a1668545240c529d5b58d119584533245f15715aa2354ac2299926e7cb9526e4db834e48bc286168f08a4409),(268443657,1610698918,27,0x10e7cbb1cbec138540830ecd3b3224fc993fe2c9f85c1810ecf995a247b32ecc933224e6ab12ac78b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(268443657,1611206822,9,0x4f97027cbb9cd048785c993162c3b3465e18286cf84502050e8122546c1c261b71bec1d84f861d3a7f71be361ef78dfc25bb8df1b0e51bed616c48b173e1a68ce130d4aa354ec354689d848954c5830e34acda932f0a185628229102d68f),(268443657,1612779686,10,0x10e5cb5a3c4c9b1ce341384c2810267c9b9fe2ca9877cb167096288022830216891eecfbb3465991665d992364e6ab1eac48b),(268443657,1614876838,27,0x10ead8b1962ca98500452244197860a6f962ae12b3e4bb32b448f767cd332ecc8b3244e6ab1eac48b),(268443657,1644236966,9,0x1025c3973e7e2f944e1664473b347d997364c548a74e9d4d66444c2d8316953fb7d2470b72c7cd4c89c261d9244ec298b061c548922eacdbc286158a464c58496a0529162168f),(268443657,1677791398,9,0x10e5cf9761f60a27098502053322eccb32e7cd93914edf2fb08e13e45193566d49930ac529102d68f),(268443657,3758166182,27,0x10e5cf9702c36c144e17468c587669c98321140814384c9932ead6919506c21b7cb1670964010a6f8b2ae12a29d9a70604195a247b32ecc933224e6ab12ac78b),(268443657,1610635558,20,0x1029c6afb6b20d84b86685918726c093022d0a90a142bedaa48e12ecc99268588b42a903202011e18),(268443657,1610684710,23,0x10e7d9ff1a59c2656891f52cf7ae2ce132f0c146e58fcfb2b44ff8d2ce15a24cb72c3db9f2accdb324cc8939b1235248ec44aa3b11aa54e9a889c0616a5489b35b247018490a1d4f547153726cc916855b122cf0c149f3aa53d6048ac24b58112b09128dca8a6e58fd53407619a0384c3acd01d85a15282a680e130b428587044e184a3269c787),(268443657,1611143462,24,0x102a54cb1595c3962a8785b872e598122ac0890a152854595103c31ff4440f0ff4881e132da220785c9936b44b73e3cbc6b2a2616e5c3c7b95443c3752a8784cdca941e114b44a61c3db174c1c31624548a02011e14),(268443657,1612716326,16,0x172254a71e7b73e5ece58b6b61df2c56c27d99736b448f461c9b022e0cb834c09160c629c6b38c848d844e23628fb6320d84bd32323615a2478e321918726c08b42cc09303051004),(268443657,1614813478,4,0x142854a10e9b0aa48e17264dce48ac42a64b10e4e3d3862e1e9db86dc39f2ee8db832699932254918a162843d66491c21d99322d0a9a249033c3051010),(268443657,1644173606,4,0x142854a1521acaa22614c19b970e599932454898a142bea8e22ed0b12a0cc91368548bc3051010),(268443657,1677728038,20,0x40a71abeb9483612e19a16461c9b022d0ab02442850afaa588bb42ccc99168549202011e18),(268443657,3758102822,4,0x50a9428548732ca89853066e5c396664c9112a62858a15f55d247097664c9342c9031922d0abc3051010),(268443657,1611157798,16,0x172a54cb1595c3132c551b0866e1cbb02255c196048b18af5a5cf972e47ca1b08a367c4a3169c7860f1b59171b086972e7cbd5b289c200015011150045118cceb9144e17664d0a3e6d386128c5a71e1cbb42ac093022d0b303051004),(268443657,1611206950,11,0x1363cf8f3ec54fb076131dd4f9d84d2932acd9f2eac50e0c26e44a952e546030dd38c0612e54b068d1edff54026135fd300984c972d6ecdd5408e1226ad5d4c096124e0d190c10c59b5552d3384d197860a2f1cac52f3eacdab123d187),(268443657,1613238566,11,0x4d8f3ec4f8f69f6123b0b02048b9f7850c4feea7cec27cd2b36a4cab14383098142a50a16e3d4ba22612f15004510000150118db170c6a9491130dd4a48e10ce0d192248b188cd0b240cf0c14091abae3622f72cb022e0c986850b06401082f1cac52f3eacdab123d187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(268443657,1615335718,7,0x4b973e5cfb162e6531c4e1ca47c9c29cb8668558114010a3a2440d72d944e17468c58b98cc715872c642b0866049a1560450042841d9a7260c8e147cd89932e5ff736561b9fe571585d1228e0c1a14bc7270c9cbaf3e6ccad123d18b),(268443657,1644695846,7,0x12e5cf973df3891f0d4a1ae27138486a89c4e122f0c146e55b962f5206323e4e16045818685581220513044c593970c7cd8e14265cbfee6cac26d79f4e5c52f1c9c32d123d18b),(268443657,1678250278,25,0x4d871ffeeaa7097eeeaa9c21958a5e7d78e566c5cb97fdcd958579f36bc70a4e5d386462c38f873e7cbb9425f196256160485342ad0b200841c9128e4c1b3e383ad1ea4589),(268443657,3758625062,4,0x142a50a1521ccb2a2614c19b970f1e7a61c1a3b0922261eea444c26bba52130b83464bef72a8e1deea55c265b170cacdaf1cac52b123d18716548922c62858b1423ea9223e1972dd0a36b448f462c3eaba48e12ed0a9132689342c9033c3051010),(268443657,1610700838,7,0x13605ca76ef7d12709f23469cca922614e18b95e51c5caa893866449130a70c5ca91374dc91726dc1a3262c58af4e9edacc961246e9eb3248e124e4d912e65a166854d240cf0c140972c53a7469ed5369616e7c9270cd0b152e6ea47153a7cd4923849342c6da972a4540a34a4ca0085141810269d7895da1529224d37244c985a25008089c3165e7cda72e3d193),(268443657,1611208742,24,0x40a912a4db95183c374e30784bdbfea6c3c26d79f1c9c38f2c19c1a7064aa814a048891266dc5081e1ba3284c21ee2b1061f363fe5081e12ebcfaf0eb830f1ce0d19151e7c7a93f15490f0f28921e1238bea8785c9b7244c9f2a5d3161c1a75119426115346709847549fbc6fab84fa72e553164c383075a3c4a01011e14),(268443657,1612781606,23,0x439b02e58b1229d3d9244ac332489d84711254dc917448d8a3269a16294e9b0912261746891be51244c2469b922e4db83465e14301224eb0a4cd4762343940a288022830204a70c9c787b3667c7a93f17d8270e58be4e1343900808f0a372c18fad1e24c4d9f6bbc5f2b08aef1c468fa91027167148c4ac5fe2c958579f1c29c1a7020c2d123ccb322cc933368c393),(268443657,1614878758,20,0x409b0e347b4ccdd4d1c4615428d3324bcf971d74840d86e1b10aaa4206c2b850e0c4e9d36d2c5fd2da584cff5244617428d12368c9a72ebcfaf1c9c3071f6274f9f548f8d853973e1c32d1f51d8aa90e1b0d3aa444ec2451934e5c3865a3c71a526540a1222448b1623cfee67cac2ecd9fa74e9ba246cbeb322761228c98e0eb479a32d0a8a48184a01011e18),(268443657,1644238886,15,0x4391024468f72c509859922e5ae2b165714361caec459d12341a3d4ff1984c25bfc5513095664599b5e7cbae0c3853c2810c5c8d1a3eb9634e16645a156648b961d75320d86aa64230ae14383148952a62ae2ca9595c2cc9116e5cab834a05160cf0a184010413a74ebd76d6551c2d0a164e1978e2a44daf3e9cba3261d689),(268443657,1677793318,23,0x10ea59d72c59c265e18293ecad13ff796384c8f6e7cab336cc8cfb3de58b384cad123db9f666db956644b33244e6c0893aa3b10e502949928a0c089d3eb53d4ac445a1528915889372c7c548aa6384c2f0a1898e284c3acc71585a15293247158494c7142616850b0a1c804044e184a3269c787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(268443657,3758168102,23,0x10e6c0b93a82891308a98e244c23a9b922e4db83464c53db55d2c249a16d51c563bd57470b93668cb42c45a157860a04893ac293351d88d0e5028a2008a0c08129c3271e1ecd98f027d4c58549c3962a9384d154c587045021e140cb4789316ad40a9de589584b778aa5612a11e1414e0418ef2c57c3de388af79622c68cb336cc933228c393),(268443657,1611223078,31,0x10e5cb81625b6c144e17267a2b11236f0a189761d997460d9a08a040a12bc7879b02c478f6b2a9f6b09ad9f486c2d8b12566d58a0c5de1430a4c8452204af1e8c38b),(268443657,1613303846,20,0x122c4391625cf767dc9136685075a3d48b32266c3971a4cbdf1b99c3fef723848af3e9cb9b325978e149c3078d74840d8432f1cac5230e2c7cb502968f522c4a00821e18),(268443657,1615400998,7,0x4b973e5cf8162c3b3466898e270b93261306087cd8e5020509932e4cb89fdcd9587fe32bb0ba24693975e7ca20089c32f1c6cca8302842d123d18b),(268443657,1644761126,27,0x10e5cf9f2e04c7122616ce289c394c71385d1234f0c1498e244c2d0a164c18228102871f13265ff736561ff8b9bc2694185e385085e7d6891e1e6ab1eac48b),(268443657,1678315558,27,0x439f2e5cf8194c71586648e2b09298e284c2d0a164c1820e50205093f265ff7365615e385085a2579f1e1e6ab1eac48b),(268443657,3758690342,25,0x4d970e4cb891b7b9b2b0ef95cb617448d342a9cb9628802270cbc70a70604073723ba59230b8302158a5e39187566c58f970e4589f032c663b0a60c11d12724471a141dc9836b47a916a4409),(268443657,1610619314,2,0x50a0f0c144449010),(268443657,1611141554,2,0x4b96b448f442918b),(268443657,1610684594,2,0x48913ab222531d88b3c283968f302510a4021106),(268443657,1611206834,2,0x1265ad1e88509402118b),(268443657,1611143474,2,0x50a0f0c144449010),(268443657,1611208754,2,0x47908852d123d1064021187),(268443657,1610684834,23,0x10e133244e253b5ad4d2384d3c30d4a91444910a2888320088c982),(268443657,1611207074,2,0x4b96b448f442918b),(268443657,1611208994,2,0x11a3c48d69e18caac468b141e3918744191124429004),(268443657,1610619316,16,0x1060dc60618142225001),(268443657,1611141556,16,0x1060dc60618142225001),(268443657,1610684596,8,0x10e0dc837ed3ed6234cc91f666d99722a0514506168f124d001),(268443657,1611206836,1,0x125008462d089),(268443657,1611143476,16,0x41b8c0c302845001),(268443657,1611208756,1,0x4d91224c78d8dcc9587ac6e2b09bc4ac454b17b8ac41a3ff8ae561ff154ac254bae0cbcf8e7068ca12229e14303d0894021187),(268443657,1610684836,1,0x1369d3a7522360c5bfd974b0b62c5093f3e6cba1223d004464d089),(268443657,1611207076,26,0x4187067f753e8e13e460c0a8ec4e3489d879a913b0984850304223958a526559b563c589972e4cbff8c59c2ecfa12229c18326c7a31684481),(268443657,1611208996,1,0x4d891a3c6b38d2caf84cbc30bcf8e6854b962952a59b3fe2dab871b951b0af1c7cd98c55c46719dc570ff8ceae16e7cc634ceae1325ca96b38d323384cbc3050321228020f461d089),(268443657,537956758,27,0x43a1271819430b83066ae32c0ae12ab4289665c83324cc8939b468d9a6c091820575445030eb0222e1214ec7382206130c08126a5ca91bd62d7f4c0ce160449107860f3b3eecd1956282a326ac48b),(268443657,537958550,25,0x172440b1229e31b286162449ba36f8b3a242968534404d8a14296520f0be2ce8db3264889a4041489107a03820e0418),(268443657,537972886,8,0x5cb1425ba3752459185d1b464d48916e853e2c48d1e936a8d2c2a491c2488a3266d40a16e0cb834f0f281261010),(268443657,538022038,27,0x10e6c8b962d530244612466cd502246122f873b3268f5eb554091d8490e7065e1e7068c0856282ab122e4c9c60719c32ffc60670bb3e28f3b34e0c1911565549030e32c0ae1118ab88c955a144b324cc8b32e8c593)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(268443657,538480790,8,0x50b136858b92eaa632308b7428f1a241548932464dabd6aa8d23b0921c6de1e706940a16e0ca81261010),(268443657,540053654,25,0x5c91021d891962ca18591214ecd9a6244990522c4d8a12e964b230aa148c98b746c91a4041489107a03820e0418),(268443657,542150806,8,0x172c509752459185489464c5ba36f873a1448d1e974ad51e70491c245c19364919316a053834f0f281261010),(268443657,571510934,16,0x122458b90f2b8a27093746ee1b1067c59d127c38f1a562c52d0a269dabd271a0a27089462c70a7879c1a26c09302261008),(268443657,605065366,9,0x40b1221d5c5940ac2cc933365f19552b095624498a522ccd3ad6e5d0f944e114dca9f666cbcbca8289c22b9c96270b32e6cb23164d81278798117064c10b0a4ca020a0c291621685),(268443657,2685440150,8,0x50b136843b14b25918550a766cd0b664c9055224c91936af5aa9b48ec28c9921c6de1e706940a16e0ca81261010),(268443657,537958678,5,0x10e85066488d08f7ecd2fb2061327d99b0cccb92ad1efdac9f580c268fb33618b332ecc9117878c5cb38d303384cd9666d899227acdead940fad84b332e7de1e7068db024e0cb02260813a75e9eb32206160409164e188a52a9cba3261d689),(268443657,538480918,26,0x17284bb1dd490184c8b746dd0a251ab4d9795d015845650364e1ff8ca0c265d0a368c5894e14b87cae806c21a5c6baa806c21918716e8dba144883e2cf8fbe1c7a4cdb3aa228186ff6fa20613ed4b952379d9fa8ec542a44e03091744830e5628da30e145c38f7aa7c60309f0d1e2c7a95380c3522701848972a1872b14acd8b97439449030917448550744b9449030917428da3161d68512e0cbc3ce0818),(268443657,537974806,8,0x58a172858a59488c2a44ba366599322f8b3a147891ab57ad51a9b491c245993365892814f0f3834e0ca81261010),(268443657,538023958,5,0x10e449917af76f94061766cf8e7879c1a1464c5cb36599b238d3033875a60170b12a44c9eb56999236f0f3834a05383260413a75e9c9d66811c2229d799f591c2f8f1f3664916228c9a72e94aa70c1d689),(268443657,538482710,24,0x102d5ebd272a0a2708970658112c3853024e0d10bd6ad54da4761364872814e0d3832808281221e1e),(268443657,540055574,24,0x5ebd7a05ab5279a0a270897064d8a604885ab553691d85c19664cd92404140a107c71680e08381069e1e),(268443657,542152726,24,0x5ebd02d5a93cd0513844b8326c5302442d5aa9b48ec2cc9925025c1936808281420f8e80e08381069e1e),(268443657,571512854,8,0x162e50a14f6a9247097746d99322f873a14f8b123c6ad5ebd55331d861da666c9a60e1871624a053c3ce0d281261010),(268443657,605067286,8,0x1428589b0f5a52470a52a1c2a91265993224a6cebd7a1f753e361a9f586c2cc91b6e5c99f2c9c386787aa3b143a16599b257ea7f11f665d99b66488934e1c33c3c382a814e0ca81261010),(268443657,2685442070,24,0x40b57af5a93436513844b8326cb0e14c09383442f5ab553691d85993246c72814e0d3832808281221e1e),(268443657,538497046,26,0x172440b10e457ca554ac257fca62b0a70c5dd12746c507522ccad0a404d0b12fba594b08b5224cba364901010f8fbe2c7a03820e0418),(268443657,538546198,26,0x5c9122e289030e57140617448cba36ac589152ea80d230c6aa0206c2191870a2e5ff940de1744949936a458996e8daa16a048a10f8b3e3ef871e930e3c58f7bb7c60309f5ce180c353470185b122d53e70184f8e2e5432b36ac50b972b93890308e376e87c90309f746c523161d68512e0cbc3ce0418),(268443657,540577814,10,0x1024497064c43b9632ba52b0ba24f871a3d44a51385c197879c1a301d58b5a14490b172c507448d1e328082812a0c08)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(268443657,542674966,8,0x172c50a1625d54a446116a449922f873a1448d1e9b26d5abc91d8aa48e1b0861c6c93c3ce0d28148c38b70642a81261010),(268443657,572035094,8,0x58b9425d291646152245ba36f873e2ce85123c6a5deb555291d8490e16a053c3ce0d281261010),(268443657,605589526,7,0x1024dcbd5ab270c5c74ac8ac42a658e270a60c39c192cc09302262c48c6e287c395c50f85812238dc815871b922b0b62c4ae9552b095d72b8ac2c4ab936c09112f71588357fe65cac25e69552b0b122557067c7df161c28cbc30796851242e4b502940931626cba1425eada48e1b9244ac2f871fd66491c259295364888a4e193970aa44997860f20202118b),(268443657,2685964310,8,0x58b942c4baa9488c22d48932f873e2ce85123c6a4dabd6aa6d23b0921c6de1e706940a16e0ca81261010),(268443657,537958790,26,0x5c8146859a32c6a9384aad0a2599b244ebd3a6e891b2d3754490f089d51c414bca89a1e1951243c2252852b7eb651beb612c7d997666d992264423832e0818a142058a7b2e90784b99746d9930844946baa183c375518d849ed7543612f70d88506401083e3ef873e2cf0c1e),(268443657,537973126,19,0x4b932e862ca0561706083324ecd0a6644c9b891602a362df1546c25b15491b0e236232cc9372c5d8912054350a12eddb7cac4ccb9f7878cba342999b304a85b976f97ca2709f747851a666dc9930cc911404022d0a2518b),(268443657,538022278,18,0x10e6d3a7aa228185a952e46f58fe9480c2ecf997860f5ea92380c23ac7f4a4061767ccbc30f87360c78b5c7479d1834ac51ba7469eb4c0be1767cd992fac09238759a047096d51c5ad302384c972294aa40c102d3b7169eb5408e12e129db7dc691c3cd4fa384c3e3c7cb955a1558a3445499566c48b972eae2a944e1b2e8c1ac55c464ab32e2968512ccda316cc893),(268443657,538481030,26,0x17204da32aa48784af28921e1237bbaa37f09f566e68ce130deaa37cec27d316566c30e56285899346b4d1ac8e12daa388b914a5520616b448508e0cb82062858812fbaa34b08b742823a3664946972ffb860f09b5a144dd5463611770d88506401083e3ef873e2cf0c1e),(268443657,540053894,27,0x43a126258cb1409c26ab658ac4e12cf0f38346032d0a26d5aff140ac229d9f3cecd38306500420cc9332ecc8939b02e5ab18d2c8b85811324a9ff5222e1767df0e22eccba2468f5360498117064c10b161d9a333af4c7622d51d88d0e7878c240c8080456282a326ac48b),(268443657,542151046,11,0x13605ca74ed53ff2a97c25dd9fbaa906c219f0e7664d2b146c8d9a7fd2ca585d9f5629d1a3665811247a9b022c091821469eb3248e125accba384b914a568d3d66491c24b59b1172294a8e481901008169dba7630a9247098604091a56288a932acdad0a25193),(268443657,571511174,24,0x17af5e8131d8a66163b0ccc247617d858ec2ccb932429306096ad43c9f58ac2ccb93562c51b604881f1c5a050a54e9c3bdfd489d8472b14ecf8b365cb4b977eb64fac4e12c7d9975a1448a462d99b26465de9d4db170c5aa3b153daa48ec25d3160c3919316e853a36482382069e1e),(268443657,605065606,4,0x1361d0a156fbeae23ef0f15665cc33364a85be5f609c27d9977264c3324ccd91274ec53c18491c248c29324559b464c589872e83324cc89b2746bd3d66491c248b6a8e2a7ad292384950ce9491c249c983664b91464c5a52ab44a40c15010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(268443657,2685440390,11,0x4d8172cd3a74e96574b0b62c5d58a24ecd1b334ed46baa906c219f167c39d9934ac51b604889ea6c09302260851a75ec6b84c8e131ad332384c9625aaf8b5997470962e45295481901008169dba7639c2a47098604091a56288a932acdad0a25193),(268443657,538024070,24,0x17af5e8131d89f58e2b0cc7141e16e4cb8a4c1825a8954cb1d85b48e0f0b326482a00936d3691c1e1664c905401032812e0c9b502841f1c5a4c0a7ca2487848cebd946d13859122c1aa8ce2708eca88c9c2e890a274f9ca327093744b94490f0b32645d0a36b428412e0cb81069e1e),(268443657,538038406,27,0x10e6c8b562d554a44612464f5abd7a9d4fa48e123ad490b85b952e7cb127065e1e3172cd35d1205c2d4a977c59d1222ecc9e7060d20082158a0aac48b9326d4bff164ac2ecf8a3cecd383064455b1ce2a9384c58cb1715c31151b1067c590043c69418118ab88c955a144b324cc8b32e8c593),(268443657,538546310,26,0x172448b8a243c395c50785d1232e8dab16245469b2ffb860f09b522c4dd2103615a242dc362141900410f8b3e3ef871e81265cae4e243c238ddba1f243c27dd1b153af771be361ca37dac3def1bf85b172458f869a3384c37aa8df3b09f4c5830e566d58a16b4289706423c3ce0418),(268443657,540119174,27,0x10e6c8b966c548902e13446d529102e124ecd193d7ad5491c2e12439e1e7068c2008202ab14ac48b9302c738ca4e13012c5c8996370d85f0e0cf8b281478d2830802085a144deb16a6ff8b22e10a80228122843c3079d9f7668cb322ccbb3248c593),(268443657,542216326,27,0x10eac993962c8b8500470604195a242ef962ae12b26ae4ae22ab42897665d9f34ccbb322cc9139b22e59d51205c363fa91230bb3e68a91b5fd291185d9f24ecd193d69e1ebc91d8a448e1b0861cf0f127069c19308020856282a326ac48b),(268443657,571576454,27,0x439b22e5aa5b488c31921b1067c38fed4a44612f4b691185f1f2c4b8aa92309a3d7ad554a47612439e1e7068c2008202ab14ac48bab265dcc6e285c3597067c5873a347941814802085a242e2ae2812ee6372a561acb833e2c39d1a3ca0c0a10b44a50814ab322cc9332e8c593),(268443657,605130886,25,0x17204d872e5f1962ce1664999136289f1552461e2ea59c2acddd4c83610ca870a464c585522444887231b8a130e571426166488dc5620d94c50986648a130927c7df165c1870a26a45ad0a25008087a04d872ef6343e5613f572c682b0b3245c70a726e5d12aa56114e4d9572449a916264c8a74e9ea962d66491c2903162e94a9222acd8a464c5ad1215e1e08e0418),(268443657,2685505670,27,0x439b22e58b51a948e2308e912206c21a9652230a48902e1de9488c2548b62ef87360c58919b31a44481b0867c59d1222f873b3268f5ebd54cd9d84b552367610c39c197879c1a308020856282ab122e4c9b52e6d6919185c21b2c5917096df1655c2542a00828f3b34e0c191156b6f8aa4e1df16d5c3be58ab84d087860f6eae22d8ab88c955a144b32ecc933228c593),(268443657,537975046,23,0x10e6c4a562f3c3c62a992130cc9142611468951d66444c245b952c808044e184a70a1e845b38d2ca185c1832ccdad121500420cc933228c393),(268443657,538024198,23,0x10e2d9d71a59c2656890b7acbc316b8cb16709a7860c9e6e59b9f2accdb324cc8939b128d3a77205d2130b62cfcf9e24e4c1b33ac0889848defe5804c279b9f6e58a844e184a3269c287)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(268443657,538482950,26,0x5ca102c50aa9652c3dd4909876baa4b0865a144913211d1b74289468b748307842dd546361ba3286c2293974e14386401083e2cf8fbe1c7a04da31f5471172294aa40c943858f163d0552243c2d8b12e51243c244b950d428cb1aa4e12a4b98d1270910eb4289706423c3ce0818),(268443657,540055814,4,0x1363c7874199266449970d42851a6e4d99304ac732a24e13142c5ca7b4a92384bbe2c78d393649c9832451930e263c3a0cc933224cba40cb44a50e15010),(268443657,542152966,4,0x1361c7a0cc933225c9dcb142858a7fcc909853867c7cbb93664892347a95e992c49830e25469e09224e1254f9471732a24e12a5dd123645c1934f0f18464c389871e83324cc89748189a50e15010),(268443657,571513094,23,0x43a1175c69170ad1280205bd6b8cb14309a7860f372cdcf9520cc93336cc8939b128caa922612baa24898654491309522808044e184a3269c287),(268443657,605067526,17,0x10e6c0b172853d52444c3b4a90984aa70c5dc9ba6e4db62e5891e33cb089385c993012e44a6c09272e18f30308021013029b0249cbb030412840a1e3c7816599b626581820902065a242b32e8c393),(268443657,2685442310,27,0x10e6c0894e9b024453970c42c507244cd1e5b449c245c99308080413029d360488a72e9c3104a102878f1e059a64650c266b65236b612cf0f3834e0c98664999120902065a242b32e8c393),(268443657,538497286,24,0x1026c38f1e2dabddd4f8d84fd0caa691c245b122c6958a2a5c32b36a4c8b97cb6c1385c99377a62b1260c5855b9759f58a27096744854cf922614e19b962e7e83a25ca38b995127095744889b7064d23161c4c38f46f50d69992c248b38346754716b4ae8e1d69991c259c1a32452952e9032d122d2870a12f5abd6a4d6d944e112ac58a3ec089b7064b3024802383441e1e),(268443657,538546438,7,0x1365c9977235cd940617c7cb7ed940617c7c73a347af627140611cf0f3834e489836653974a545270c9420589171549030e2ae232aa2481865dcb95280c2b871e14e4db930648a72e5434b9d2bfca0130ba24f8fba3068f4d01c2611c6ef5d0142613d03850986e80a1309e80a244c2e0c983534070986680a130be347a680e130be3c5870abd2abdd2c0ae12af8f9a7862e2b1657405617449d183428f272e98b261c1822d0a2518b),(268443657,540578054,30,0x508142c5897dd4923845ba3665f0e7429f1634482118b126ca97fe570d85d1236f8fbe2c6ae2b1657143617c59d12342ad4bff66d2c2f8f9b24f8d2e1498b0e4e5d18b12183c38d19f161d74830b86a906170be2cb850e0c2e4cb978958b16d92b0be3e39d1a369cb8a4e1a5d6cae58ac2f87164e5d812149c311328c5875a242a00841e18),(268443657,542675206,7,0x13604b93725e3732561d72b8ac2c0911fe66cac2f8f8e7468d9e7060ca72e94a8a4e1882508160448bbe2a9387157119b9be4a93858996048f3030453972a1885ca142c5896e4dba1468c91247a75eca6284c2e891a1531d8a82271226172648cc91c261242875eabbbe89385c9923bcafab84a9f4e5d30e0cf0f18404022d0a2518b),(268443657,572035334,30,0x58a1025d0eea491c245f0e461c5ba36e850424f8b1a8b36245c55c56ae2b12e1c2b8c952709a60488954e5c309462c3c38f1a33e1c58bdd4c8361aa9906c2b850eba9906c2f87160c2e5cb8cd9589f1f2d5df167c7c73a3494a9b149c3272e8c5875a242a00841e18)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(268443657,605589766,5,0x40b90e3467c5875d548361ba4286c22abcf22e3612ef8fbe2cb850e0c2e4cb971b22b1637325616044916ff86cac2f8f8e146cca3169c3073d26cc6caa906c21aa3b1655487610cf0f0e604958a461cd8b6045c1930421c7a14686b4ae9619dad2915845533247611cd8f162464c2021aa38a86b4a48e125deb4a385c9b3065010225d29516903250e11689),(268443657,2685964550,5,0x4087723467c5875d23c361baa906c26b2ba41b0b624f8d16b86c574850d85f1a2c2ad552243616c5893e34b850e0c7acda604958a7879c1a36c08b832605cb9726e46dee6cac25ab74da456124f8b0e7468f383064da72e94a8a4e1918b0e421c7a146f3834f0f50d695d2c2e0d127878b1931aaf8b54716b4ae8e132588974a5501048185a50e11689),(268443657,538040326,23,0x10e6c4b962c53da6484c248cc87428dbe3e68f56bd32448985c193449e1e3172c3e347af51991c445c1934f0f186e55b9f2c80404129c3270a1ed5a7878c458f172c551b0950c12cf7962ce132b44858b675cb1670995a242b72a58d3324cc8b3368c393),(268443657,538548230,24,0x1026c9917af4c7141e12c3853834652064a1c2c78b1ef5ebd51c4878687c90f0ba3629c19347c75e6e7d30e2c5ca869d4465098454d19c2611d793164c383075a14484bd6af5aa9b48ec248f9b1ca053834e0ca81221e1e),(268443657,540121094,30,0x58b1361e34b22e1b4cc93336449d3a75e33e1c7ffa5b4b0be3e5891b4e5d1934e18385401148932223469174a5098452010942840f22bdd52e3612f5d1934e5c3a008229d7cae5c6c25d18726e893a362833e3ef873e2c69e18),(268443657,542218246,23,0x10e6c4b922e98a1308a3d3a898a1308a7878c4ce1c261b0f8d1e98ec544c7098453c3c6072010104a70c9c287b569e1e31162cdcb1549c280409cb1c464a84b3de58b384cad1214d3324cc8b3368c393),(268443657,571578374,23,0x439b12c5ca7b244898497ed9226136f8fbe2c78d4ea0a244c22a63891308e7878c2010104a70c9c2878b6ad3c307bbd72c709a5a242deb5ff796384d3c3079b9f6e58ab322ccdb3248c393),(268443657,605132806,23,0x439b12e58914e9b9364522b112ba6284c25bf98a130be3ef8b0e1464f4e60a244c22983891308ea6e4db92265e1e3080404129c3270a1e3c58b372c55270a01027bcb1570992a10359ef2c59c2656890b16ceb962ce132b44856e54b3324ccdb3228c393),(268443657,2685507590,23,0x10e6c4b172c48a6e8dba24f870a32f8b1e353a82891308a98e244c23af5e98ec531c509845161ce0d197878c2010104a70c9c287b569e1e31662c5cb1549c25500808b4289ef2c57c3de388af79622c64d3336cc933228c393),(268443657,538562566,11,0x136047916a3c5bddd4f8d84fe3534ae1caa691c245b9f6c48b152e6959b5265e1e30ac50608a440991024c8bd1ef7733e5613e5cb240cacd8a7068cbc3c10c5cb14b2591871a59170e2ce22b6a3243620d1db176c18b12222bfaa9230bb3eac51b331aa1b1067c5950a347ad5ebd6a3c8fa43610dad490b85b956c18b922c7cdb832a053834f0f18401042d1215187),(268443657,540643334,30,0x48b122c63732561cae44ac2e89117c7df0e746cd0a522cc898b126d897fdcd8d85f164e5df1f36f871a526540a462c4860f0e3467c5875d20c2e1aa4205c2a850e0c2e5c9978dcc9587fc5b670be3e393978dbdc89584b56e9b491c249f167c7c7272e45d1a3664523169c3075a242a00821e18)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(268443657,542740486,7,0x4d81125d8b995cd8d85f1f7c39d123c68da932a05065060448b162e5d314261caec419f0e746dd123c68c8a9544c5098454c762a26384c22874abd95d41585d12342930e0cf0f184020209812e4cbb973cd95877cae2b09fff299bc2f8f8e4e5d295eae48ac3d4cda585f1f1c9cba52a49d1a3c6cca8302938610b44a5081518b),(268443657,572100614,30,0x122c48cae289c2e893e3ee8dbe1cac58a34266c38d19f161d75320d86aa64230aa143830b972ebe37365617c38b637365617c38fba346e5b68e2b9b44ac2f871f7468d914e5d295148c5a70c1c2c5891715714b95fb6aa385f1f1dc5caa385f0e346c8a72e5540a462c3075a144a00821e18),(268443657,605655046,5,0x102e438d54840d84346aa4206c219f167c7c746b86c595d89b122c1950e142e5c9971b8b9b2b0be3e5abbe2cf8f8e4e5d2953664523169c3073d2635ecaa906c354890d849167878354762aa438bc3548d9d86a90e1b0fd5487612c7cd8678787230ea050b7064c08910e4498fdeb8b387bd57470f7ae23e44ba52aacd99142cc2010903250e11689),(268443657,2686029830,24,0x1026c7876a2c7bd962d2b879c9a470916c48b7752e7614c587172a6959b526558a161a55ea0a244c2e0cba366854a96d9c48985c19366a898e1308a1d793164c38323161c4c39126f5eca658ec3dcc91d84916566c738346450b5a252064a1c284936af5aa9b48ec24871b706940a16e0ca81221e1e),(268443657,537958802,2,0x14275298ec45873c3c6111244291064041193),(268443657,538481042,18,0x10e05c850ae1b1362cb870a0c79818202d102),(268443657,538024082,2,0x48913ab222531d88b0e787849844291064021193),(268443657,538546322,6,0x42810ee5c36284d89163ca870b50614091029102),(268443657,538482962,10,0x43810a15cb8ac4e8d2e1c79818249c286201d102),(268443657,538548242,2,0x47908852d12151064021187),(268443657,538024322,2,0x1129d3d51c5ad288b84cb52a5c8a2148892326b44854419004),(268443657,538546562,2,0x44968852d1215106401118b),(268443657,538548482,2,0x112346caa58ec2f8f161c8c38544191124429004),(268443657,537958804,1,0x4d4225085),(268443657,538481044,1,0x4d4215089),(268443657,538024084,1,0x4d4215089),(268443657,538546324,1,0x4d4215089),(268443657,538482964,1,0x4d4225085),(268443657,538548244,1,0x4d4225085),(268443657,538024324,1,0x4d4225085),(268443657,538546564,1,0x4d4225085),(268443657,538548484,1,0x4d4225085),(268443657,1610650006,20,0x142c50b10e9d2ca20616a54ba912ecd8b34cc99232469d5938c0c8b84cad1216cdac60699c268cb3365d18b68589b024d0ab02241e18),(268443657,1610651798,8,0x1428589b4294450f0b32649a950aa449922526d4a142db69221e136cc992706940a70648950af0a281261010),(268443657,1610666134,8,0x142858a10ec34c96461766d50a342d99324a449922524d0a152a5beb9491c26dc1a2c5492326445b832f0a281261010),(268443657,1610715286,27,0x10e4c9ff1819c2e0c083357fc65570955a144c9b0fb04818540830ecd097664fb32ecc933224e6c8b962cd5022461226ad5302446124ecd1929469d381b5d2c204144411114050518d23b10eda0486c218f97eb4812c258915e60445c34f9812470926a5ca917851c1a7064c0856282a326ac48b),(268443657,1611174038,5,0x4991024b83240c0b974286a88a1e16a548945060550a152854de3491c2d4b96706893832548a8146286b1a22e16a548bc30505a02021689),(268443657,1612746902,20,0x122048b1629e58b4ce1766da16266581134c090a2026858b1421d54a246154285b3264548934649202021e18),(268443657,1614844054,8,0x50a162c5086ca45918550a766c5b32648d291264894934285beb9491c26c9232645e14706940a16e0ca81261010),(268443657,1644204182,16,0x1724488762ae58b44e1666cbb42c6981226ac58a6045a155a14494a7265634144e1142518b26c08b834c09302861008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(268443657,1677758614,9,0x102e588722ae58b2561666cbb42cc090a26a45996045a1529569e58caae126c09156045c196050c10b0a4ca020a0c291621685),(268443657,3758133398,8,0x1428589b421eb4a22e116cc9926a542a91264894934285be5b491c26dc1a24a0511464c5b832f0a281261010),(268443657,1611174166,24,0x54a1528478f0d8491030d48960617429d1b354a458187aa520308aa5f480c27dc9b7068cad122c305de5540c2942878ed83350adc3972458895a956ac3b3036b8b872816170e53c02e10c7d58a362d6894e1c2972d5ab43c6e806c366a80e1b0ab1426054d1b0e33c03610aac49b1c2d3870c5f4cb1830962ac093834c08b83241e14),(268443657,1610668054,8,0x1361d0a14199222a0518a14199222f0c142752858d69991c2648bc30512954e191930e16c2932a0c2d0a25010),(268443657,1610717206,17,0x439b62e58914e9a89220616c59a952e4851a726ca19e51240c2e4c98b962a81a470f35408e1375238871a502a9cb0248e124d0b352e54a2932a0c0813269d7af340fa384b270c7cd88a722981c470eb4c08e12821c9836653974a556890a1e3c7af5ade4e34b6192e041834c4c966a50ad7b593eb0b85e143193f88d16ada64fad84b352854fb336cc9065a242b32e8c393),(268443657,1611175958,16,0x4d9125c1930163c5b98aa48785c196044c34285435cab8cb1ab84ab02262458b1571ba32b0e33467611c9c3176858d302465a15604453030503ad0a25008),(268443657,1612748822,16,0x48b1729b025632c5a670bb3669a1660489b02250c89934e3dac68289c22999b2eb42a30e4d81112e0cb834c09302861008),(268443657,1614845974,8,0x50a1628589b4a892385a950aa4499664c89a24526d4a10e833244dc1922943950af0a281261010),(268443657,1644206102,16,0x5c9162445a6c08a3261d685685451a685981212529d5a916d658942e114ccd85461cb17ad962b2b84b56b450d8bfc4a1b0b73e385333619b962e8c39526c08b834c09302861008),(268443657,1677760534,17,0x40a1626d0d69491c2cc9926a542a91264a4da90e833244d2872a15e1470654093022e3030c0a10),(268443657,3758135318,18,0x409b0e8507860a33224e9d7a9635a66470997860a164a548a72e9c323261c2d852654181222e3030c0a10),(268443657,1611190294,7,0x136048b962ad8cb198ac2698124e19a162e658116854a0aab8caa9384ab022e0cb028608584041499506140a10264cb932ec507448d20206cca8302842d121518b),(268443657,1611239446,21,0x4db90e3c79572a30186e4460309135a5c30184b62a9c061e51380c24472b36a4c97562830bc65540c32a248185c99228c5875020c588723194a030e58ca061c65480c248d0a9163295a030ca90e061da5480c21896f2be0613ee4d9a14d4b910ea459987625e32c0d61c65812c24b996047091366949950283a91621a167860a098772449b99280c38b2701871646030e58b20612d8b2901849061cacdb8351ee1b16970c0612d5f4c96030f5a24061245ab64fac0612dd3e9018491f566d51a1c19a9722645598d1f4c606f0b73e5cb637403610d8d501d8471b8f74088d86a8113b08e0cd4b917069c19502841891671a60670996a4443c30505ad1294385),(268443657,1613271062,10,0x1024497064c43b962c632b4ce1cb1ae5c26d81234c08996858a512944e17069c19301d58b5a14490b14285896a85ba366891432a04a020a0c08),(268443657,1615368214,8,0x509b425d0a91d21b15491c3611c19a972a4518716a053834482a81262850b1375512470b52a15489324493c3051010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(268443657,1644728342,16,0x172448b10eae58b44e1cb1ac9c26d3862ec08b42ab4287685981234ac58a1252a55ab221e58ac2e1cb19c5c21959b16296894e1c2972d2a45a566c48b938d0513844cdad5ae1b1633ae361c677c6c27c7062f962b2b87fd32c70b73e5cb2b368c385562458a2ac08b024e0d302861008),(268443657,1678282774,17,0x40a1626d0d54491c31f5992470876c19b172c49a950aa449929266d4a9423d4922361a9244ec2383122cd4ba30e542a814f0a0b70654093022e3030c0a10),(268443657,3758657558,7,0x1265d093625d07448d9a325101050605088122e58b15716995f0e58d6be1369c317685981234c08996854a0aab8caa9384ab022e0cb028608585265010506042d0a2518b),(268443657,1610717318,4,0x5c9b52ad5e51243c2e4cb3265c896955243c32a2487848f32921e1372c6a938658d5270b3225c9e32aa1e1c658d5c24dc9132544c8a926e98a0f0dd3465612731c5078668ce2b0931ce0d192c94a8a48196890a62458b122bd5accc911274f55d10f091fd7c46fb7d70f0bb367f18da670b336cc933224cb8a4818cb42a69a1612902bc3051008),(268443657,1610731654,11,0x13605ab16aaa5223092326ea5b89529f552436125cd488d848960c6dc192af0a18b953459186cd48e26a548bb326ca38306ae58a74b288b85a95226559b5468a28302844891269d3e9244ac249c1a22acd993094aa42829008081645ba74edf353e8e13e4889a566d49930ac5291025193),(268443657,1611239558,21,0x4d890224a978dc30786e4460f0913669499b151c30784d293239a16502832830a4588297319550f0ca8921e172648e32c6ae1e658d1c24559b526558a166100868502098172254938dd18d86e8d11b091c6a8cec354689d8488e706940a16e0c960c62ce2ce297fe2c878717d90f09f158d31b38459b6859a9732d48bc30516891094205),(268443657,1612812422,11,0x53a74eddbb325c0831620732be8e15a15e1408ac518522049f3536052ca22e1706044891d2e92387ad12470a42858538346100808154893244b929136e59b152240b84d11b54a440b8493b3464a53a9129b62e18b12a9129b6ba22e1b91185c352270b8471f2fca488b849062c45e147069c19301500410ac52b126d193),(268443657,1614909574,11,0x53a74eddb9afae92385a950a7d489333755d2470b52a16c72ba48e181cca9238422d0a5558a30a44293224d122e4644db962ca88902e16a5489ab5fd291185d9f24ecd1929529d36a5c8c4486c552470d847062455e147069c19301500410ac52b126d193),(268443657,1644269702,27,0x439b22e54a9129e34aa961ea9491c2449536a45b126e7cb862a59c1a314f5a4817097a51205c2469b522d4bb42c55e1828802080aac52b122ead5932eb48a0c2e10d962b0b872c6417086e32c45c268b200829e1810b4485298ab8a05c96a051810b44a50816b40c46c52f154e1b0ad0a266e3236361c647c6c27d51a0aa048a1cf0c080cd0b340850ab322cc9332e8c593),(268443657,1677824134,25,0x17204d972e1f18b22e1ff8c59c2ecfb32e55991266c553a59445c2d4a91e2aa48c2ac51b464c5855224448910eae3732561666cbd6664999722d0b240d8cc71587298e2b0b324ccb9168592061c4da1514a45894021205085204d93229d3a94f5992470a40c48b17228c9ab3694a8a16161cbab44aa9584ab922289b936a45ad0a25e1408e0418)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(268443657,3758198918,27,0x439b22e54a9129d36c5c973bb68e16a5c8862a59c1a7064c53d57205c25f544817091a6d48b52ed0b157860a2008202ab14ac48b9326acb8b8b2a0b872c59170960aa0c3b34290042936b54df1906c25032008177c71162a64455ad962b2b84b4089be2a8d843342ca0c086810a155a144b32ecc933228c593),(268443657,1611255814,24,0x4481521c4a96ea7cb1b09fc6a546c3cd488d8489bc6a9c6c2d4897706940a2c19c19169439550244059b0e2c78f6b66121b092c6a546c3cd488d8489ab7a6553585b1234dcf96562832b36a4c972a2ead4ab32389c9922983162f8caa9387157119955449c2e4c91ad34a909849270cdcb172a8c587130e4d48f2319992b0eb32256122acdb83428b964818ca52a2d6894a1c2a01011e14),(268443657,1613336582,6,0x1022c49b625ff8dcde1df1b9fc27f1a943b0a62c38d9ab12f9b9b470ef73e8e13fcd489d8471b34454994e5d40a506118b12503c3b952ce370c2e1c6a385c238db83572230b86a44e1708e70688b8325940a3174830b864388170aa1439e18282d6894e1c2889b721c795fe372f87bc6e7f09f35fe2b9d8717d73b09f4c5872b372b9b97470f373e8e13e6b95d13b0a62c3959b22a4c9756285caba894ac22930e462c39812804242890284),(268443657,1615433734,7,0x4d8912045b12f7c9b6b0ffbb696125be58ae7d21b0d4fa47611c48f9b34a4ca8309cb9550284140d2ac5d44c5613195d31586e9922b092342a63b14ce1c261a26384c262c58ca6c533291d8664913b091746c91a32f0c342a5050eb92ae2b1657627448d0a4c38c242819008082624097265e5728561ca650ec23ae5122b0cca247611c4b8cae530aa1ce891a36654184e5d2951421689289c325081518b),(268443657,3758723078,4,0x4d871ee458f2bbc6e570f7cdc8e1226b15d53b0f2ba27612298b0e566d4992e5558a3090a06177255d414261155a648e1309298ec45a898e1308a1d2ab5d424561249cba62c2930e0c62458b18dc50f871b972b097eee44ac2e4d91c66387c38ccb9d84bf7322761726c88e3465a1668545240cf0c14462c3898722447a927bb972b0f732e7611ce0d2b3664b174a545240c6121416b44a50e15008),(268443657,1610652050,2,0x50a0f0c144449010),(268443657,1611174290,2,0x50a0f0c144449010),(268443657,1610717330,2,0x122453a74f9471732a24e12a45c99365d6857851112126110a4021193),(268443657,1611239570,11,0x10a1408570d8ae2830d8a1654385082419182),(268443657,1611241490,2,0x47908852d12151064021187),(268443657,1610652052,1,0x4d4225085),(268443657,1611174292,1,0x4d4215089),(268443657,1610717332,1,0x4d4215089),(268443657,1611239572,1,0x4d4215089),(268443657,1611241492,1,0x4d4225085),(2415919113,1610650006,11,0x14e9dba76e8289220616c59a9528e0c1a6040919225e9d7b1cb08818581030ecd2b14548bb32ac4bf2e6d193),(2415919113,1610657942,16,0x1729c9b72aba0a2708a70699973625c19462c9b024c08989162c53918b4c9385d9b128c59334c091960445303051008),(2415919113,1610715286,11,0x14edd3b74ee2ea248e16c59a952849c183444c97a75e458a7cc092384918766842b14548bb32ac4bf2e6d193),(2415919113,1612746902,8,0x142850b7d7292384db8344a833244dc192262858a1629c36512c8c2a8529122cbbb366999324648bc3051010),(2415919113,1644204182,16,0x17244887632c5a270bb366981226ac58a685581112529d5a8dcb17ad962b2b84b372e549b024c08b02861008),(2415919113,1611174166,20,0x58a162fd0512440c2d8b126a54bbb3668899af66d63034ce134c09197e6cbb42cc08b42a41e18),(2415919113,1610659862,18,0x40a162858a7aa892385b166a54bbb36659932268a54b7d52da58599336e0ca812a05383459e143022e3030c0a10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(2415919113,1610717206,7,0x14e9d3af5ee68da48e17469c9930d0a162a4889ba74ea6aa248e128dcb126e548a70c9c2bf365d193),(2415919113,1612748822,8,0x50a162c50a7b2892385b162ecc991766cc9a2452854b74396d247091664cdb832a0538345893c2861010),(2415919113,1611182102,8,0x142c50b17e86aa248e16c589352a5dd9b3444c94a152a5fa1d72923848b8326db972a5893834a053c2861010),(2415919113,1611239446,25,0x172448b10efdaa12061954340c2353866e593856e54b87766cd2b16284cb970ebd5c66819c29c305816447c37408958530e0d2c089b846eb9408e10bd40923849112d5a064a1b0cb032ae14e14706c52c449a16ad2c050d865710000268c8000318e0dd4b025849342d29b886b50a44abf2e1dd9a146f1a60670d303ece1a60651c2d4a97461c8d30326e11aecd8b972b1b603b0b9223948d7668da814a45891052ddf9152ae2c8a0610b16944d0308dc91140c217a49103092225ab62c8c0610d8a5889372d1ee1b14e2a000049d10000631c1a3ec90c0610c49b96a65340c235a852254545c6d540c2e4895b45c58db89a912a1548d5628497461c5c893d1a5018468a762dc8936e0d3c28e0418),(2415919113,1613271062,8,0x142850b7d7292384db834494097064898a142c58bfb2892385b162eecd9a32488bc3051010),(2415919113,1644728342,16,0x5c9162bc8cb1689c2ac5896045f9b2ed0ab42cc091a1452ad4876aae58da2e1c69345c2355890a285bf36dc3962f5b2c5657096876ab5c362c12aa68d846db38c2e1a67346c23428e562430a16fcdb72cdc3972ac08b024e0d302861008),(2415919113,1611247622,4,0x1721df8f1d2060a6e3c8ab7238a95d11b0e57528e16c48b192374aa8d86e9511b0dd4ca3613245b962b52dd32b2ae19c54000093a20000c644cf5b4a96124a8d154c5870a9556e95527095e6e449c245c19355319553b0ca89c4e172648954c5872b14243488d66ea5917099d6e445c245b952d6f1a593b0d289c2e16a54899546870a8d2b2696170cd1900004ae2000063d51245c245c192469b952d526389170e331c2e13332270b84896ad8a4713849372d89d88cb5225472b14252060afcd97177eacaae2e65551c2e4c912b564a24e212e4c914a5429b9751b966e544a70afcd97462c39891623c8af62e94a270cd29c4e11c69f9b2ed0b0a462c3a40c65a1512902bc3051008),(2415919113,1613336582,5,0x1021dcbf66da59170992f651171117665f973652254b775a30b86da8e1708e445c445f9736e0d38325940a0cf0a18b45c4271a4d170d289a2e1234b268b85d9b7060ca912345df891a5da762b1534a1d86a5123b09234a4c8d135ba5123b092546850e9766c648e27448d11c6d645c38d2c9b846ef6a22e1de944dc2348bb346454aded245c2ecc9ab4ec43ac6f934b6100004c59000023a9c6000098b2000047538c892dea98ec238d29323540a1259e18289c31b462d3970e22e47871a45a762b7534b9d86a5d23b09234a4c8d135ba5d23b092546850e9166de48e27448d11c6d645c38d2c9b846e96a22e1d2944dc2348b8346454ad2d245c2e0c9ab4ec43ade9934b61000045c900002a39c600008b92000054738c892d2a98ec238d29323558a1259f9b165eb6fa4cb612c9cb874818c201090a04),(2415919113,1610652050,2,0x50a0f0c144449010),(2415919113,1611174290,2,0x50a0f0c144449010),(2415919113,1611239570,18,0x1021c28572e1b1362c5141854385061621102),(2415919113,1611241490,18,0x10e0428572fd7b1d6d2a5853853254ded7243615438d362c51418149cb86101d102)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(2415919113,1619005846,11,0x5fb74edd54b4ce17060d2f1cac51132bc6ab123ec50e58440c2469b024c08907850c3b34ac53b32ac4ab1e6d193),(2415919113,1619007638,8,0x50a162858bed3240786964f0f0aa1c29a6480f0dd4b21e114bc70db6a683c2a46a814247bb36699932464894a15285be73443c26d993245540970648bc2861010),(2415919113,1619013782,11,0x5fb72158ab54b4c9184d2b14e0c0832ac48f91628d2ce9491c2488a02061d9a10ac53b32ac4ab1e6d193),(2415919113,1652560022,17,0x1028508762fd2d22461562550a1eecd9a16cc992295285beb3491c26d99324e0d281455e143022e3030c0a10),(2415919113,1619007766,20,0x142c508762fa8922061d66440c25b6952030b42c5578e4e1978d4e147bb36683b32648c91a77ec3b34ecc9bb38c0ca784cbf363da16461c9b024d0ab02241e18),(2415919113,1619530006,7,0x12e5cf973ee72d944e17469c9931628392266038d1f0ed2c06e10dacd01d853860ad0b3024d0ab02241e18283850d126e5cbbad289c22978e4e184af1a9c2bf363d18b),(2415919113,1619015702,26,0x102850a10ec5fa65651c34cb88ad52b48e1aa5692c2d0b1550284af1c9c2a70c3dd9b321d9932444a383022e53c9f693c3232693270891eecda30e4d8126044a383080410),(2415919113,1619073046,15,0x43b162e4891dda48187bb8a030af1c345092868cc79522e246030b83224d5c50c06115222daa920612abc6895c287069322d285030b83428cda48a061132235cb140612d3943018430a5a2578e1a15e143172c59caa81ac36599124a0509356b1a60670da66488a8122b8a60670f1540d61502849a3252db834e0ca81260413b76e9d3b92245a51206114278a60670db540d61502848828e0c1222bc72f1a9c3270a68ca3261df9b),(2415919113,1619531798,8,0x142854a16f96d24709b706891570648a814a0498a142c58bf4b4c9187bba9670aa1c2bba590f0af0e37bb6a6b0a91aa05091eecd9a32488bc3051010),(2415919113,1621104662,8,0x50a162c5fa10e9959470d52b48e150284a70abc6af1c9c307664c88f766cc9a2452854b74336d247091664cdb8325940a706893c2861010),(2415919113,1652561942,8,0x142858a10efeb5348e1d6ea51c2a048a5e393865e347eb9d48e17429f8f37aa3882ed2a48e16859a852a1d9932268914a15285bcdb491c26d993225940a706893c2861010),(2415919113,1619537942,7,0x4b973e5d8a1b289c2e8d18b0ecd393065408143849b976e5dd2944e1502049a14bc7270c9c2bf363d18b),(2415919113,1619595286,7,0x12e7cb9f2ec587668cf34120617264c2810287091a6e5db976944818540814bc7270c644af1a9c2bf363d18b),(2415919113,1621626902,8,0x142858a162fcb96a0509ee9651c2a448b1eecd9a2464894a142a5beb9491c26dc1a2c4940970648bc2861010),(2415919113,1653084182,7,0x4b973e7cb8162e6329a4e1d72c49c215a156045a166048a1aa1b289c2e0d1820a040a1c3449b972eeb4a270af1c2a5a814204af1a9c2bf363d18b),(2415919113,1619015942,4,0x50a942a50872aca89853064a143b32648b112a62850db5491c2cc99268588b42a902bc3051010),(2415919113,1619073286,5,0x10e3c48dada281863342c5578d1cfcd941f7e7cfb1531615030957850c3b34eccb324cc88e1a6ed9c5030dd38c0615e386bf363c313897e74fa7aa45018496a5622294a8d9f4dd12d51280c2452951a6855aa92380c24aa3b11aa3a9c50185d9a33aa2701848d3d92380c249a166a4528d2a2871b464de18289c3271e1ee47871ab54c6d815c2cc895243b2b605b0db030b61b69816c26591a245ad271636c04e17244c898d95302d86cb32248b2f1d1a95b153032b6166449165e38cad1235f9b263e7d44a5668163b0961c946a71e1d2063090a04)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(2415919113,1619532038,4,0x142854a15165440f0c6b2a2610f1ee5520f0dd52a1e134fcddca941e1149870f4c1c347b56443c36d2b0784cbf376ac487844a51a3d28748182962454898a1436d52470b42c4920568548bc3051010),(2415919113,1621104902,4,0x142854a16db612470ba346edb834e4d99664c91622628588f43695247092464c3a40cd0b1922902bc3051010),(2415919113,1652562182,4,0x50a1436d52470b42c4a833244da152252854a9421acaa22614c192850ecc9922c548bc2861010),(2415919113,1619538182,16,0x5c8952a658acae12cc0930225429889165cbb12ee2891b0c000440446002264631c28d4bdb1289c229d9a3224da3169c7870d1b5906170868d2e5ea7122e1126d18b1c9c7a70c1c2b42cc09342ac08b03051004),(2415919113,1653084422,4,0x50a1436d52470b42c492056854894a152854595444c31e1dd4aa8e1562559b169870f4c1c347876d2b2385589566c5a51a3d287481829624548bc2861010),(2415919113,1619081222,4,0x5cbf0e3c74818293ab21b6112b0ba342912710972648caae2e65551c2e4c912b5277532c561746855f32c7611c592064a542a3261cdc38f2a455549c4579b8f2709112e0c9ab8ac595c79585d12342aa48549c42715711991ccaa93844b13244aa62cb850e0d1a52c5621592d88d4ab963cac22991a245a45ba8e245c352a71384af351c4e1226b1389170e2a9c4e12ae48b834644dbc6964ac3ad250b85895238d051385c911266b64b622ce891a14392060a4e9dbb6e0d19232ab8addb7068c912a9c2a3261df9b1e624589162fc7ba5289c2bc7074819a161eecd9a14d0aa40a644bc3051008),(2415919113,1652627462,5,0x40b97e3cf90713884d4996c4b2471585d1a2459295143928d464c39b8722d2712d1a26b64c2c561c96c468b54c5858ac2c8d16b5854ac2e8d5a4e21294695664490a269c3bf363d2063090a04bf0e24eb553691d84954762343a7d3a5b48ec24a96d13b0915468753a5b48dc2e8d12a51c4452951aa048a7860a270c1e3cf9f535c6417094c69c56940a506049566499911c3433b348c393370ee44a952da67170dd4ce3615e386b83458aa812a0506311a36b6d22e1b45c424b466859a912abc68eb554f23584d5d3c83615c385067860a134e1df9b1e80208),(2415919113,1619007890,2,0x14283c30511934449010),(2415919113,1619530130,2,0x4b96fcd8f442918b),(2415919113,1619073170,2,0x1229ceacb1d88b0e4419e147e3cda2246110a464d008),(2415919113,1619532050,2,0x50a0f0c144449010),(2415919113,1619597330,18,0x10e042857364b15f746cd362c51418149c786101d102),(2415919113,1619597570,2,0x468f1b2a963b0961e391874419004444910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
    rcases mem with rfl|rfl|rfl
    · refine ⟨_,_,_,Pair26.work2105353,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_left; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work268443657,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left; apply List.mem_append_right; exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,Pair26.work2415919113,fun h hh => ?_⟩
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
