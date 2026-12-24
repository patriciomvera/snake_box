import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
abbrev X := Fin 28 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 28) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 28) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 28) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 28) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 27 then 1 else 0)

def push (x : X) (f : Fin 28 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 27, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 28 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) :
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

theorem degree (u : Nat) (hu : 13 ≤ u ∧ u ≤ 26) (i : Fin 28) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 28, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 28) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val-1,by omega⟩
      have e (j : Fin 28) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 28, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 27 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 27 ∨ i.val = u
    · have no (j : Fin 28) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val+1,by omega⟩
      have e (j : Fin 28) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 28) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 27) :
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
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 27 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 27 := ⟨i.val,by omega⟩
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
namespace Q6TwoAxis.Pair26

def segment (k : Nat) (v : Fin (k+1) → Word) :=
  Function.Injective v ∧ ∀ i j, edge6 (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem glue (u v : Nat) (huv : u + v = 26) (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : ∃ x : X, ordered u x := by
  let x := fun i : Fin 28 =>
    if h : i.val ≤ u then a ⟨i.val,by omega⟩ else b ⟨i.val - (u+1),by omega⟩
  have both (i j : Fin 28) : (x i = x j → i = j) ∧ (edge6 (x i) (x j) ↔ seq u i j) := by
    dsimp only [x,seq]
    by_cases hi : i.val ≤ u <;> by_cases hj : j.val ≤ u
    · rw [dif_pos hi,dif_pos hj,ha.2]
      refine ⟨fun e => Fin.ext (congrArg (@Fin.val (u+1)) (ha.1 e)),?_⟩
      dsimp; omega
    · rw [dif_pos hi,dif_neg hj]
      have h := sep ⟨i.val,by omega⟩ ⟨j.val-(u+1),by omega⟩
      exact ⟨fun e => False.elim (h.1 e),⟨fun e => False.elim (h.2 e),by omega⟩⟩
    · rw [dif_neg hi,dif_pos hj]
      have h := sep ⟨j.val,by omega⟩ ⟨i.val-(u+1),by omega⟩
      refine ⟨fun e => False.elim (h.1 e.symm),⟨?_,by omega⟩⟩
      rintro ⟨k,n,e⟩
      exact False.elim (h.2 ⟨k,n.symm,fun d l => (e d l).symm⟩)
    · rw [dif_neg hi,dif_neg hj,hb.2]
      constructor
      · intro e
        have h := congrArg Fin.val (hb.1 e)
        dsimp only at h; omega
      · dsimp; omega
  exact ⟨x,fun {i j} => (both i j).1,fun i j => (both i j).2⟩

end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 27) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 27) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 27) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 27) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 27, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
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

    have row (j : Fin 27) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 27) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 27 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 27 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 27) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 27, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 27, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 28 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 28, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 4 + count u x := by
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

theorem charge (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 27)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 27 := ⟨u,by omega⟩
  have alt (i : Fin 27) : tone (q x i.castSucc) + tone (q x i.succ) =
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
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 28, tone (q x i)) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 27) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 27) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem massNear (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 28 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 28) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 13 ≤ n ∧ n ≤ 26) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 28) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 28) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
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
      4 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 27)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 4 + count u x ∧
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
theorem rotateMin (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x) :
    ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 0 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  have nn : 0 ≤ count u y := by
    have q := monotoneZ (fun _ : Fin 27 => (0:ℤ)) (fun j : Fin 27 => if j.val ≠ u ∧ y j.castSucc 0 ≠ y j.succ 0 then (1:ℤ) else 0) (by intro i; split <;> omega)
    rw [Finset.sum_const_zero] at q
    exact q
  refine ⟨p,hy,nn,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26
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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 4 + k
  cap : ∀ c, score f (side c) ≤ if k = 1 then 3 else 4
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 4 + k)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ if k = 1 then 3 else 4)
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

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 4 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 4 + k)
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
namespace Q6TwoAxis.Pair26
def bucket1 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 2 [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]).map fun a1 => [] ++ a0 ++ a1)

def bucket9 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 2 [5,6,9,10,12,15,17,18,20,23,24,27,29,30]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

def bucket129 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 3 [3,5,6,15,23]).map fun a1 => [] ++ a0 ++ a1)

def bucket2147483649 : List (List N) :=
  ((picks 3 [1,2,4,8,16]).flatMap fun a0 =>
    (picks 3 [15,23,27,29,30]).map fun a1 => [] ++ a0 ++ a1)

def bucket22 : List (List N) :=
  ((picks 3 [7,8,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,5,6] ++ a0)

def bucket8201 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 3 [5,9,12,15,29]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

def bucket268435465 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 3 [12,20,24,29,30]).map fun a2 => [1,2] ++ a0 ++ a1 ++ a2)

def bucket105 : List (List N) :=
  ((picks 4 [9,10,12,15,17,18,20,23,24,27,29,30]).map fun a0 => [1,2,4,7] ++ a0)

def bucket32790 : List (List N) :=
  ((picks 4 [7,11,13,14,31]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [7,11,13,14,31]).flatMap fun a0 =>
    (picks 1 [8,16,19,21,22,25,26,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket16777238 : List (List N) :=
  ((picks 4 [8,16,25,26,28]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [8,16,25,26,28]).flatMap fun a0 =>
    (picks 1 [7,11,13,14,19,21,22,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket134217750 : List (List N) :=
  ((picks 4 [11,19,25,26,31]).map fun a0 => [0,3,5,6] ++ a0) ++
  ((picks 3 [11,19,25,26,31]).flatMap fun a0 =>
    (picks 1 [7,8,13,14,16,21,22,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1)

def bucket24585 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [5,9,29]).flatMap fun a2 =>
    (picks 1 [6,10,30]).map fun a3 => [1,2,12,15] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket2105353 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [9,12,15]).flatMap fun a2 =>
    (picks 1 [17,20,23]).map fun a3 => [1,2,5,29] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket268443657 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [5,9,15]).flatMap fun a2 =>
    (picks 1 [20,24,30]).map fun a3 => [1,2,12,29] ++ a0 ++ a1 ++ a2 ++ a3)

def bucket2415919113 : List (List N) :=
  ((picks 1 [4,8,16]).flatMap fun a0 =>
    (picks 1 [7,11,19]).flatMap fun a1 =>
    (picks 1 [12,20,24]).flatMap fun a2 =>
    (picks 1 [15,23,27]).map fun a3 => [1,2,29,30] ++ a0 ++ a1 ++ a2 ++ a3)

def family (D : Nat) : List (List N) :=
  if D = 1 then bucket1 else
  if D = 9 then bucket9 else
  if D = 129 then bucket129 else
  if D = 2147483649 then bucket2147483649 else
  if D = 22 then bucket22 else
  if D = 8201 then bucket8201 else
  if D = 268435465 then bucket268435465 else
  if D = 105 then bucket105 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else
  if D = 24585 then bucket24585 else
  if D = 2105353 then bucket2105353 else
  if D = 268443657 then bucket268443657 else
  if D = 2415919113 then bucket2415919113 else []

def zones : List Nat := [1, 9, 129, 2147483649, 22, 8201, 268435465]
def labels26 : List (Nat × Nat) := [(1, 62), (1, 302), (1, 65834), (1, 316), (1, 65836), (1, 4126), (1, 69646), (1, 69658), (1, 32798), (1, 98318), (1, 33050), (1, 98330), (1, 98584), (1, 536870942), (1, 536871194), (1, 536871196), (1, 536936728), (1, 8421398), (1, 8421638), (1, 8487170), (9, 246), (9, 2166), (9, 2406), (9, 524646), (9, 694), (9, 2614), (9, 524854), (9, 590374), (9, 1206), (9, 3126), (9, 525366), (9, 590886), (9, 4278), (9, 6198), (9, 528438), (9, 4518), (9, 69798), (9, 6438), (9, 528678), (9, 71718), (9, 593958), (9, 16777398), (9, 16779318), (9, 16777638), (9, 16779558), (9, 17301798), (9, 536871094), (9, 536873014), (9, 536873254), (9, 537395494), (9, 1073742006), (9, 1073743926), (9, 1073744166), (9, 1074266406), (9, 37014), (9, 38934), (9, 561174), (9, 626694), (9, 1052822), (9, 1054742), (9, 1053062), (9, 1054982), (9, 1577222), (9, 8392854), (9, 8394774), (9, 8917014), (9, 8395014), (9, 8917254), (9, 8460294), (9, 536875158), (9, 536877078), (9, 537399318), (9, 536940678), (9, 537464838), (9, 1610612886), (9, 1610614806), (129, 126), (129, 366), (129, 65898), (129, 33070), (129, 98350), (129, 98602), (129, 33084), (129, 98364), (129, 98604), (129, 8487178), (129, 8487192), (2147483649, 142639126), (2147483649, 142639378), (2147483649, 142704912), (22, 2537), (22, 66025), (22, 524777), (22, 33554921), (22, 2147484137), (22, 10473), (22, 526569), (22, 2099433), (22, 33556713), (22, 268437737), (22, 2147485929), (22, 100663529), (22, 2181038313), (22, 10601), (22, 67945), (22, 526697), (22, 2099561), (22, 33556841), (22, 268437865), (22, 2147486057), (22, 33620329), (22, 2147549545), (22, 2621801), (22, 34079081), (22, 268960105), (22, 2148008297), (22, 100663657), (22, 2181038441), (22, 26729), (22, 534633), (22, 4204649), (22, 33564777), (22, 67119209), (22, 2147493993), (22, 34080873), (22, 268961897), (22, 2148010089), (22, 35653737), (22, 69208169), (22, 2149582953), (22, 100665449), (22, 301992041), (22, 2181040233), (22, 2415921257), (22, 369098857), (22, 2248147049), (8201, 4790), (8201, 6710), (8201, 528950), (8201, 70310), (8201, 594470), (8201, 536871606), (8201, 536873526), (8201, 537395766), (8201, 537461286), (8201, 37046), (8201, 38966), (8201, 561206), (8201, 39206), (8201, 561446), (8201, 626726), (8201, 536875190), (8201, 536877110), (8201, 537399350), (8201, 536875430), (8201, 536940710), (8201, 536877350), (8201, 537399590), (8201, 536942630), (8201, 537464870), (8201, 536907926), (8201, 536909846), (8201, 537432086), (8201, 537497606), (268435465, 17830038), (268435465, 17831958), (268435465, 537923734), (268435465, 537925654), (268435465, 537923974), (268435465, 537925894), (268435465, 538448134), (268435465, 1610616982), (268435465, 1610618902), (268435465, 1611141142), (268435465, 1610682502), (268435465, 1611206662)]
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area

set_option maxHeartbeats 14000000 in
theorem case1 (f : N → ℤ) (h : Shape 1 1 f) :
    ∃ l ∈ family 1, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 3 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s1
  let yes : List N := []
  let no : List N := [0,7,11,13,14,19,21,22,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket1
  unfold bucket1
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case9 (f : N → ℤ) (h : Shape 2 9 f) :
    ∃ l ∈ family 9, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,13,14,21,22,25,26,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket9
  unfold bucket9
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case129 (f : N → ℤ) (h : Shape 2 129 f) :
    ∃ l ∈ family 129, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e7,t7⟩ := h.port 7 (by decide)
  rw [show neighbors 7 = [3,5,6,15,23] from by decide +kernel] at t7
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t7
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,15,23] = (3 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,15,23] 3 s1
  let yes : List N := []
  let no : List N := [0,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,27,28,29,30,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,15,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket129
  unfold bucket129
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2147483649 (f : N → ℤ) (h : Shape 2 2147483649 f) :
    ∃ l ∈ family 2147483649, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e31,t31⟩ := h.port 31 (by decide)
  rw [show neighbors 31 = [15,23,27,29,30] from by decide +kernel] at t31
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t31
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [15,23,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [15,23,27,29,30] 3 s1
  let yes : List N := []
  let no : List N := [0,3,5,6,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [15,23,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2147483649
  unfold bucket2147483649
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case22 (f : N → ℤ) (h : Shape 3 22 f) :
    ∃ l ∈ family 22, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e1,t1⟩ := h.port 1 (by decide)
  rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
  obtain ⟨e2,t2⟩ := h.port 2 (by decide)
  rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
  obtain ⟨e4,t4⟩ := h.port 4 (by decide)
  rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,8,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
  have p0 := pick f h.bit [7,8,11,13,14,16,19,21,22,25,26,28,31] 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
  let extra : List N := [7,8,11,13,14,16,19,21,22,25,26,28,31]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket22
  unfold bucket22
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case8201 (f : N → ℤ) (h : Shape 3 8201 f) :
    ∃ l ∈ family 8201, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e13,t13⟩ := h.port 13 (by decide)
  rw [show neighbors 13 = [5,9,12,15,29] from by decide +kernel] at t13
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,12,15,29] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,12,15,29] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,6,10,13,14,17,18,20,21,22,23,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,12,15,29]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket8201
  unfold bucket8201
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268435465 (f : N → ℤ) (h : Shape 3 268435465 f) :
    ∃ l ∈ family 268435465, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e28,t28⟩ := h.port 28 (by decide)
  rw [show neighbors 28 = [12,20,24,29,30] from by decide +kernel] at t28
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [12,20,24,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [12,20,24,29,30] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,5,6,9,10,13,14,15,17,18,21,22,23,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [12,20,24,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket268435465
  unfold bucket268435465
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]


end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
namespace Stabilizer26
open Stabilizer

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels26.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

def rules1 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900663897394314649119918822676262572675626300905728,
   1529450852890514538049933899462179296013154572290267168,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1530900852477531365737186836795318132733217603450245376,
   1530900286736041144156930112313408888378436290999556352,
   1529306494106436965612749965350519896370212380810463296,
   1530611569168245688721247567611417967050270368374217216,
   1530804487568174846533248043246226578850134311142214144,
   1529113575706507807800749489715711284570348438042466368,
   1530611569167706154563219582329426150113692677872968192,
   1530804487567815157094562719724898700892415850808019456,
   1529113575705968273642721504433719467633770747541217344,
   1530225732368027683658561292820472865492824022503856640,
   1526455054547535516735689985164735679171571149110297120,
   1520462892120087252526945432087939201133622990299732512,
   1520414709665229148205633373552729485213222113978620224,
   1526455054547175827297004661643407801213852688776102432,
   1520462892119547718368917446805947384197045299798483488,
   1520414709664689614047605388270737668276644423477371200,
   1508478567264831034670771002413018367100008212344150560,
   1526406872092677412414377926629525963251170272789184832,
   1529306164090567669690933542736072837163256615214286944,
   1529113434271135252405685308595233973481653109929824352,
   1530804204697429735743119681005271956672743654916918016,
   1530610909135967562719586737100532031699781146680517376,
   1530803827536076565250929874496004582478504319615568640,
   1530225638077779313395185172073487991433693803762094848,
   1529112868529105496667400598831332912190294106977886304,
   1520414568229856592810569192432252174124526785865978208,
   1526454771676790405945561622923781056994180492885000992,
   1530803827535806798171915881855008674010215474364992512,
   1520462232087809126525284601577053265783133768606032672,
   1508478472974582664407394881666033493040877993602388768,
   1520414002487826837072284482668351112833167782914040160,
   1526454394515437235453371816414513682799941157583651616,
   1526406542076808116492561504015078904044214507193008480,
   1526117494492783675696377213177313045551374358637200192,
   1530225638077509546316171179432492082965404958511518720,
   1508478472974312897328380889025037584572589148351812640,
   1519739495264937561705603723548907526977120623789220672,
   1519739448119813376573915663175415089947555514418340448,
   1526117447347659490564689152803820608521809249266319968,
   1525731657692565670633690938386367943993928012766839616,
   1508333925610008351443458706060404345279675364639050560,
   1530804204696800279225420364842948170246736349332147200,
   1526454771676160949427862306761457270568173187300230176,
   1526117494492154219178677897014989259125367053052429376,
   1526116787315291442203356991412602703681890412489098336,
   1529306164089893251993398561133583065992534502087755904,
   1529113434270460834708150326992744202310930996803293312,
   1529112868528970613127893602510834957956149684352604288,
   1520414568229182175113034210829762402953804672739447168,
   1520414002487691953532777486347853158599023360288758144,
   1526454394515167468374357823773517774331652312333075488,
   1526406542076133698795026522412589132873492394066477440,
   1519739448119678493034408666854917135713411091793058432,
   1526117447346985072867154171201330837351087136139788928,
   1525731657692295903554676945745372035525639167516263488,
   1508333925609738584364444713419408436811386519388474432,
   1526116787315246481023521325972436718937175604947338112,
   1525731327676426607632860523130924976318683401920087136,
   1508333595593869288442628290804961377604430753792298080,
   1530900286735861299437587450552744949399577060832502016,
   1529450475728981522838401431192247982840056006821863456,
   1530611474877997318457871446864433092991140149632455424,
   1520462797829838882263569311340954327074492771557970720,
   1530225449497012805789418937938522334847144521027984384,
   1508478284393816156801628647531067836454328710868278304,
   1525731610547441485502002878012875506964362903395959392,
   1508333878464884166311770645686911908250110255268170336,
   1529305786928899770939894078145643569756013627120601216,
   1526406164915140217741522039424649636636971519099322752,
   1519739353829430122771032546107932261654280873051296640,
   1529451041470651589138000817434821166173696549439606816,
   1529450475729161367557744092952911921818915236988917792,
   1529306494106077276174064641829192018412493920476268608,
   1530611474877367861940172130702109306565132844047684608,
   1530225732367847838939218631059808926513964792336802304,
   1520462797829209425745869995178630540648485465973199904,
   1508478567264651189951428340652354428121148982177096224,
   1526406872092317722975692603108198085293451812454990144,
   1529305786929214499198743736226805462969017279912937568,
   1530610909135877640359915406220200062210351531596995584,
   1530225449497102728149090268818854304336574136111506176,
   1520462232087719204165613270696721296293704153522510880,
   1508478284393906079161299978411399805943758325951800096,
   1526406164915454946000371697505811529849975171891659104,
   1519739495264847639345932392668575557487691008705698880,
   1519739353829475083950868211548098246398995680593056864,
   1525731610547126757243153219931713613751359250603623040,
   1508333878464569438052920987605750015037106602475833984,
   1525731327676381646453024857690758991573968594378326912,
   1508333595593824327262792625364795392859715946250537856,
   1528727738906109958018720553164102244034042862005051456,
   1520318250465264569299633135735325179313290142594632512,
   1508430384809972930349458943877808651179607336023038272,
   1528727408890240662096904130549655184827087096408875104,
   1520318203320140384167945075361832742283725033223752288,
   1508430243374600374954394762757331340090912007910396256,
   1528727597470602519084149375723126978711203111267127424,
   1528727408890105778557397134229157230592942673783593088,
   1520318203319465966470410093759342971113002920097221248,
   1520317543287727374626777248530448852699091388904770432,
   1508141007209809426552444237784599825011522576620477504,
   1508140865774436871157380056664122513922827248507835488,
   1528727738906289802738063214924766183012902092172105792,
   1520318250464635112781933819573001392887282837009861696,
   1508430384809793085630116282117144712200748105855983936,
   1528727597470917247342999033804288871924206764059463776,
   1520317543287772335806612913970614837443806196446530656,
   1508430243374285646695545104676169446877908355118059904,
   1508141007209899348912115568664931794500952191703999296,
   1508140865774391909977544391223956529178112440966075264,
   1508430054793923789708299859502697652993792340259807584,
   1508430054793788906168792863182199698759647917634525568,
   1508140960064775163780427508291439357471387082333119072,
   1508140960064640280240920511970941403237242659707837056]
def refs1 : List Nat :=
  [0,1,2,3,0,0,4,5,6,6,7,7,0,1,8,9,10,11,10,12,13,14,13,15,10,
   15,8,16,17,18,16,19,20,21,19,22,16,23,22,24,25,26,27,28,29,26,30,28,29,24,
   31,32,33,34,35,32,36,37,38,35,39,40,41,42,39,43,44,45,46,47,48,49,0,50,2,
   9,17,51,52,47,53,33,40,51,54,48,55,56,57,41,49,58,59,60,61,62,4,12,20,50,
   63,64,27,34,42,0,1,2,3,2,2,65,66,6,6,7,7,2,3,8,67,32,11,10,12,
   13,14,13,15,10,15,8,26,68,18,16,47,20,21,19,22,16,23,22,24,25,26,27,28,29,
   26,30,28,29,24,31,32,37,34,35,32,36,37,38,35,44,69,70,42,39,43,44,71,72,33,
   56,49,0,50,2,67,68,73,52,47,53,33,69,73,54,48,55,56,74,70,49,75,59,60,61,
   62,65,12,20,50,63,64,27,34,43,6,76,7,77,0,0,4,5,4,4,65,65,4,5,78,
   9,10,11,10,79,48,14,13,80,13,80,78,26,17,18,16,47,81,21,19,82,19,83,82,84,
   25,26,85,56,86,28,30,28,86,84,31,32,33,87,88,37,36,37,89,88,39,40,41,90,39,
   91,44,45,46,47,48,49,6,50,7,9,17,51,52,47,53,33,40,51,54,48,55,56,57,41,
   59,58,59,92,93,62,4,79,81,62,94,95,85,87,58,10,1,26,3,39,0,4,5,6,6,
   7,7,0,1,8,9,9,11,9,80,13,96,13,15,9,15,11,67,17,97,23,79,20,21,83,
   98,16,23,98,24,25,67,86,28,29,67,99,28,29,25,100,38,85,34,101,32,36,89,38,101,
   39,45,46,42,39,43,44,45,46,40,48,60,10,63,26,9,97,51,102,79,103,85,40,102,104,
   48,105,56,57,41,49,58,92,60,106,94,4,80,21,50,63,107,86,36,42,13,76,2,3,0,
   0,47,5,49,6,65,65,6,76,78,15,10,108,10,12,12,14,12,80,12,80,14,67,17,18,
   23,79,20,109,83,110,19,83,110,24,111,67,69,27,60,29,99,27,29,111,100,32,33,87,61,
   32,112,37,38,35,39,40,113,90,45,43,71,45,114,79,48,49,13,63,2,15,18,51,52,79,
   103,33,40,52,104,57,55,74,57,113,49,58,59,60,61,94,47,12,109,62,94,115,69,55,90,
   0,1,28,77,2,2,33,66,4,4,50,7,7,77,8,29,9,108,9,40,12,96,12,63,15,
   15,108,26,68,97,16,47,81,109,19,64,16,23,22,84,111,26,27,27,86,27,30,27,86,30,
   31,38,85,34,116,37,112,89,89,116,44,69,117,42,45,91,71,71,118,85,56,60,0,50,28,
   29,31,73,102,47,53,85,69,53,54,57,105,74,74,117,59,75,92,92,119,62,33,40,54,50,
   63,64,27,112,91,0,16,2,32,97,1,4,5,76,76,77,77,0,1,23,9,68,39,8,12,
   78,14,78,108,10,108,8,17,17,18,17,19,82,110,19,22,17,18,22,38,44,24,27,84,111,
   26,30,84,111,24,31,68,37,88,35,68,116,37,31,35,97,45,46,114,97,118,100,45,46,47,
   41,61,16,64,32,39,17,57,59,47,62,33,40,51,113,81,117,87,113,41,109,119,93,90,61,
   95,5,14,82,112,91,64,30,88,114,6,19,2,3,1,1,4,48,109,76,66,66,6,76,83,
   9,8,11,8,12,81,49,78,96,13,96,78,16,22,98,16,20,20,21,20,82,20,21,82,38,
   44,26,85,56,60,26,50,28,29,24,101,68,73,70,61,35,116,34,101,35,97,102,41,106,46,
   118,72,42,46,47,81,109,19,64,3,11,22,57,59,51,53,73,102,51,54,81,117,56,54,41,
   109,119,104,60,61,95,48,49,20,105,75,95,53,70,106,0,1,7,37,3,3,65,56,5,5,
   112,77,7,77,23,67,32,39,10,79,48,49,13,63,10,15,8,24,35,98,17,51,41,110,20,
   64,22,98,22,89,25,24,27,87,99,28,50,84,99,84,101,32,34,34,88,34,36,34,36,88,
   100,103,70,114,46,107,72,43,72,33,87,61,1,112,37,25,35,74,52,51,62,73,103,73,113,
   48,55,87,55,70,104,115,93,58,93,105,56,52,41,112,63,64,50,34,107,10,16,26,32,39,
   0,47,48,49,6,50,7,0,1,8,15,11,45,11,80,14,60,14,91,15,108,108,25,22,46,
   18,52,82,61,21,107,22,98,98,24,71,25,86,30,90,29,63,30,111,111,72,31,53,88,106,
   35,64,36,101,101,39,42,114,42,42,43,43,42,114,40,41,90,8,91,24,45,46,51,92,52,
   94,53,102,102,93,54,95,55,113,113,49,58,58,90,106,75,51,60,61,50,91,107,63,64,42]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok1 : Cert 1 rules1 refs1 := by decide +kernel

def rules9 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1387233643014898192800282554312399730683396617917747235,
   1530900852477531365737186836795318132733217603450245376,
   1387233643014538503361597230791071852725678157583552547,
   1385783832008018416201096534951902764123875563907109123,
   1529451041471011278576686140956149044131415009773801504,
   1385783832007658726762411211430574886166157103572914435,
   1529451041470651589138000817434821166173696549439606816,
   1530900663897394314649119918822676262572675626300905728,
   1387233454434401452273530312818429982565136180434212899,
   1530900286736041144156930112313408888378436290999556352,
   1387233077273048281781340506309162608370896845132863523,
   1529450852890514538049933899462179296013154572290267168,
   1385783643427521675674344293457933016005615126423574787,
   1385783266266168505182154486948665641811375791122225411,
   1529450475729161367557744092952911921818915236988917792,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1387233454433861918115502327536438165628558489932963875,
   1385783643426982141516316308175941199069037435922325763,
   1530900286735861299437587450552744949399577060832502016,
   1387233077272868437061997844548498669392037614965809187,
   1529450475728981522838401431192247982840056006821863456,
   1385783266265988660462811825188001702832516560955171075]
def refs9 : List Nat :=
  [0,0,0,0,1,2,2,2,3,0,1,0,0,4,4,5,4,6,6,7,6,5,4,4,4,
   8,8,9,10,10,8,9,10,11,8,8,12,13,14,14,12,13,15,14,13,13,0,16,17,0,
   0,8,8,0,5,18,19,4,4,13,13,1,4,16,16,18,20,21,16,16,17,19,22,23,19,
   19,2,16,16,2,7,19,19,3,6,10,10,15,11,14,0,0,0,0,0,1,2,2,2,3,
   0,1,0,0,5,13,5,4,7,7,7,6,5,4,5,5,13,8,9,11,11,8,9,10,11,
   9,9,12,13,14,14,12,13,15,14,13,13,0,16,17,0,0,8,14,0,5,21,23,2,4,
   13,13,9,13,16,16,18,20,21,16,16,17,19,22,23,23,23,2,16,16,2,7,19,23,3,
   6,14,10,15,11,14,0,2,0,0,0,1,2,2,2,3,2,3,2,2,5,5,5,4,7,
   19,7,6,7,6,7,7,8,8,9,21,23,8,11,10,11,8,8,12,13,21,23,12,14,15,
   14,14,14,0,16,17,2,0,8,8,0,5,18,19,2,6,13,14,1,4,19,16,18,20,21,
   18,18,17,19,22,23,19,19,2,16,23,2,7,19,19,18,19,23,20,22,21,23,2,4,8,
   1,0,1,3,3,2,3,0,1,1,1,4,4,5,4,6,6,7,6,5,4,4,4,8,8,
   9,10,10,8,9,10,11,8,8,12,13,15,15,12,13,15,14,12,12,4,20,22,0,6,8,
   8,8,12,18,19,4,4,10,13,1,4,19,16,18,20,21,20,20,17,19,22,23,19,19,6,
   20,16,2,7,19,19,3,6,10,10,15,11,14,4,0,8,13,0,1,2,2,2,3,0,1,
   0,0,8,13,5,4,6,6,7,6,5,4,4,4,8,8,9,10,10,8,9,10,11,8,8,
   12,13,14,14,12,13,15,14,13,13,8,20,22,0,0,8,8,8,12,21,23,4,4,13,13,
   9,13,20,16,18,20,21,20,20,17,19,22,23,23,23,2,20,23,2,7,20,23,3,6,10,
   10,15,11,14,8,0,8,12,0,1,18,19,2,3,0,3,0,0,8,12,5,4,18,19,7,
   6,5,6,6,6,10,8,9,10,10,10,11,10,11,10,10,12,13,15,23,15,14,15,14,15,
   15,8,20,22,0,0,10,8,8,12,21,23,4,6,10,14,9,13,23,16,18,20,21,21,21,
   17,19,22,23,23,23,19,20,23,16,17,19,23,18,19,10,10,15,21,23,10,6,1,1,0,
   1,16,3,2,3,2,3,3,3,4,4,5,4,6,6,7,6,7,6,6,6,13,8,9,20,
   22,10,9,10,11,10,10,12,13,20,22,15,13,15,14,13,13,4,16,17,2,6,10,8,0,
   5,18,19,4,6,13,13,1,4,16,16,18,20,21,16,16,17,19,22,23,17,17,6,16,16,
   16,17,20,19,3,6,20,20,22,21,23,6,4,9,13,0,1,16,17,2,3,2,1,2,2,
   9,13,5,4,16,17,7,6,7,4,4,4,14,8,9,20,11,10,11,10,11,11,11,12,13,
   14,14,15,14,15,14,14,14,13,20,22,2,0,10,14,8,12,21,23,4,4,13,14,9,13,
   20,16,18,20,21,20,20,17,19,22,23,22,22,16,20,16,16,17,20,23,18,19,14,20,22,
   11,14,14,2,0,0,0,1,16,19,2,3,2,3,2,2,4,4,5,4,16,19,7,6,7,
   6,6,6,10,8,9,20,23,10,11,10,11,10,10,12,13,20,23,15,14,15,14,14,14,0,
   16,17,2,6,10,14,0,5,18,19,2,6,10,14,1,4,16,16,18,20,21,16,16,17,19,
   22,23,19,19,16,16,16,16,17,19,19,18,19,20,20,22,21,23,16]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok9 : Cert 9 rules9 refs9 := by decide +kernel

def rules129 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1192488646987999530506585356374485795365229990814204455,
   1192488646987639841067900032853157917407511530480009767,
   1188139213967360200709027298292994895686666828782291463,
   1188139213967000511270341974771667017728948368448096775,
   1189637207429098081629525376188701578166588759114041415,
   1188042849057643992066403181222575463845865076140069127,
   1188042849057284302627717857701247585888146615805874439,
   1189492660064523768665589200583072430405386130150707239,
   1530900852477531365737186836795318132733217603450245376,
   1529451041471011278576686140956149044131415009773801504,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106436965612749965350519896370212380810463296,
   1192536829442857634827897414909695511285630867135316295,
   1189637207428738392190840052667373700208870298779846727,
   1529306494106077276174064641829192018412493920476268608,
   1192536829442497945389212091388367633327912406801121607,
   1530804487568174846533248043246226578850134311142214144,
   1530804487567815157094562719724898700892415850808019456,
   1189492660064164079226903877061744552447667669816512551,
   1526455054547535516735689985164735679171571149110297120,
   1526455054547175827297004661643407801213852688776102432,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs129 : List Nat :=
  [0,1,2,3,4,5,6,7,8,6,0,0,9,10,11,5,12,5,13,5,9,0,9,10,11,
   14,12,15,16,14,17,17,18,10,8,1,8,8,8,8,18,17,18,10,11,2,19,19,19,19,
   0,0,9,10,11,0,12,15,17,20,20,0,6,3,3,3,6,6,6,6,21,0,9,4,4,
   4,7,7,7,7,10,0,9,10,11,10,22,23,17,3,12,17,18,20,21,0,12,15,8,6]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok129 : Cert 129 rules129 refs129 := by decide +kernel

def rules2147483649 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1530804204697429735743119681005271956672743654916918016,
   1526454771676790405945561622923781056994180492885000992,
   1526117494492783675696377213177313045551374358637200192,
   1530804204696800279225420364842948170246736349332147200,
   1526454771676160949427862306761457270568173187300230176,
   1526117494492154219178677897014989259125367053052429376,
   1526116787315291442203356991412602703681890412489098336,
   1530900663897394314649119918822676262572675626300905728,
   1526117447347659490564689152803820608521809249266319968,
   1530803827535806798171915881855008674010215474364992512,
   1526454394515167468374357823773517774331652312333075488,
   6378046373734639179669130135319924493372069130945631,
   1530900663896854780491091933540684445636097935799656704,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1530803827536076565250929874496004582478504319615568640,
   1526454394515437235453371816414513682799941157583651616,
   6378093518229367793657874346488575096929872917316223,
   6378046373105182661969813972996138067364763546436447,
   1530611569168245688721247567611417967050270368374217216,
   1526406872092677412414377926629525963251170272789184832,
   1530611474877997318457871446864433092991140149632455424,
   1526406542076808116492561504015078904044214507193008480,
   6040769189727908930484720388851913050565934883177535,
   1530225638077509546316171179432492082965404958511518720,
   6041146350721389983989203376791409287086809850102847,
   1530900852477531365737186836795318132733217603450245376,
   1530611569167706154563219582329426150113692677872968192,
   1526406872092317722975692603108198085293451812454990144,
   1530225638077779313395185172073487991433693803762094848,
   6041146350451622904975210735795500818797964599558975,
   1530611474877367861940172130702109306565132844047684608,
   6088998789080741865785523135230279574524614990659967,
   6040769189098452412785404226528126624558629298668351,
   1530900286736041144156930112313408888378436290999556352,
   1530225732368027683658561292820472865492824022503856640,
   1530610909135967562719586737100532031699781146680517376,
   6088668773571135382654424042111098325287309728481631,
   6040486318713031061342365506901382404886433407369791,
   1530610909135877640359915406220200062210351531596995584,
   6088668773211445943969100520783220367568849394516319,
   6040486318353341622657041985573504447167973073404479,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1884631730011217998431620930109121408387590586129439,
   1529306164090567669690933542736072837163256615214286944,
   1884065988520996418174896448199877053606278135698463,
   1691336169088579132926662307361013372002772851264543,
   2269902788379312042175847717817100653334163671405599,
   1691713330082060186431145295300509608523647818189855,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1884631729921295638760290049777151918957975502611231,
   2269902788109544963161855076821192185045318420861727,
   1691713329812293107417152654304601140234802567645983,
   3189376775321188667413484414236346455482506969385087,
   1884065987891539900475580285876090627598972551189279,
   1691336168459122615227346145037226945995467266755359,
   1529450475729161367557744092952911921818915236988917792,
   2269808497861174699785734329836318125915099679103519,
   3189046759811582184282385321117165206245201707206751,
   1883971698182703795127444820883033505046444310422047,
   1691053298073701263784307425410482726323271375456799,
   3189046759451892745597061799789287248526741373241439,
   1883971697643169637099459538891216568468753809431071,
   1691053297714011825098983904082604768604811041491487,
   3045065136727490800602934197397261799823885194303551,
   1595254129847714201416914836900295240302831183665439,
   3044499395237269220346209715488017445042572743872575,
   1594688388357492621160190354991050885521518733234463,
   1594876969034077867255093609624737982641186383765791,
   3044499394877579781660886194160139487324112409907263,
   1594688387997803182474866833663172927803058399269151,
   1594876968494543709227108327632921046063495882774815]
def refs2147483649 : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,1,2,3,4,11,12,13,8,14,15,16,17,18,19,
   5,6,7,20,21,0,22,23,24,25,26,27,7,28,26,29,30,31,32,4,33,34,35,36,36,
   37,38,2,39,40,41,42,43,44,44,45,46,47,48,49,50,6,51,52,50,53,54,55,3,56,
   57,58,59,60,60,61,1,62,63,64,65,66,67,68,68,0,69,70,71,72,73,74,75,76,75]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2147483649 : Cert 2147483649 rules2147483649 refs2147483649 := by decide +kernel

def rules22 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1526455054547175827297004661643407801213852688776102432,
   1529451041470651589138000817434821166173696549439606816,
   1529306494106077276174064641829192018412493920476268608,
   1526406872092677412414377926629525963251170272789184832,
   1526406872092317722975692603108198085293451812454990144]
def refs22 : List Nat :=
  [0,1,2,0,0,1,2,0,3,4,0,0,3,5,0,0,3,0,3,0,0,4,6,5,1,
   4,1,1,4,1,7,8,9,2,2,2,10,2,5,6,7,5,8,9,5,5,8,5,8,5,
   5,9,6,6,9,6,7,7,11,7,0,1,0,2,3,4,0,3,0,0,0,3,0,3,0,
   0,4,1,1,1,4,1,1,4,1,2,2,10,2,2,2,10,2,5,6,7,0,3,4,0,
   0,3,0,3,0,0,4,1,1,4,1,2,2,10,2,0,1,0,2,3,4,0,5,0,1,
   0,0,0,1,0,8,3,3,2,3,3,2,3,5,6,7,5,8,5,5,5,8,0,3,0,
   0,9,0,0,6,0,3,3,7,3,0,0,0,3,3,0,9,4,4,10,4,10,4,4,5,
   6,11,6,6,9,6,6,8,5,5,1,5,9,1,1,4,1,4,11,4,4,1,1,1,4,
   1,4,8,9,7,7,7,11,7,5,7,8,8,2,8,11,9,10,9,9,2,2,10,2,2,
   10,2,2,2,10,5,8,5,8,5,5,9,6,6,9,6,7,7,11,7,5,6,5,7,8,
   9,5,5,5,6,5,8,8,7,8,5,5,5,8,8,5,9,11,9,9,6,6,6,9,6,
   9,7,11,7,7,7,11,0,0,1,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok22 : Cert 22 rules22 refs22 := by decide +kernel

def rules8201 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1387233643014898192800282554312399730683396617917747235,
   1530900663897394314649119918822676262572675626300905728,
   1387233454434401452273530312818429982565136180434212899]
def refs8201 : List Nat :=
  [0,1,0,0,0,1,2,2,3,0,0,3,0,0,0,1,3,2,3,0,0,1,0,0,0,
   1,2,2,3,0,2,1,2,1,0,1,2,2,3,2,2,3,2,0,0,1,2,2,3,2,
   2,3,2,0,0,1,2,2,3,2,0,1,1,1,0,1,3,2,3,1,2,3,3,1,0,
   1,3,2,3,3,0,1,0,0,0,1,2,2,3,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok8201 : Cert 8201 rules8201 refs8201 := by decide +kernel

def rules268435465 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1530900663897394314649119918822676262572675626300905728,
   1529450852890514538049933899462179296013154572290267168,
   1530900663896854780491091933540684445636097935799656704,
   1529450852889975003891905914180187479076576881789018144,
   1530900852477531365737186836795318132733217603450245376,
   1530900286736041144156930112313408888378436290999556352,
   1529451041470651589138000817434821166173696549439606816,
   1530900286735861299437587450552744949399577060832502016,
   1529450475728981522838401431192247982840056006821863456,
   1529450475729161367557744092952911921818915236988917792]
def refs268435465 : List Nat :=
  [0,0,1,2,3,0,4,5,6,7,0,0,1,2,3,0,4,5,6,7,6,6,8,2,3,
   0,4,5,6,9,2,0,1,2,3,2,9,10,6,7,2,0,1,2,3,2,9,10,6,7,
   7,0,1,7,11,2,9,10,4,7,4,6,8,7,11,0,4,5,4,9,9,6,8,7,11,
   2,9,10,4,9,4,6,8,7,11,0,4,5,4,9]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok268435465 : Cert 268435465 rules268435465 refs268435465 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok1⟩
  · exact ⟨_,_,ok9⟩
  · exact ⟨_,_,ok129⟩
  · exact ⟨_,_,ok2147483649⟩
  · exact ⟨_,_,ok22⟩
  · exact ⟨_,_,ok8201⟩
  · exact ⟨_,_,ok268435465⟩
theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels26 := by
  obtain ⟨rules,refs,auth,len,good⟩ := certified D hD
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((family D).zip refs).length := by
    simpa only [List.length_zip,← len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change Row D rules (family D)[i] refs[i] = true at h
  unfold Row at h
  split at h
  next t ht =>
    exact ⟨t,of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)),
      List.contains_iff_mem.mp h⟩
  next => contradiction

end Stabilizer26

theorem reduce26 (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer26.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair26
end
namespace Q6TwoAxis.Pair26.Extra
def bucket105 : List (List N) :=
  ((picks 1 [8,11,13,14,16,19,21,22,25,26,28,31]).flatMap fun a0 =>
    (picks 3 [9,10,12,15,17,18,20,23,24,27,29,30]).map fun a1 => [1,2,4,7] ++ a0 ++ a1)

def bucket278 : List (List N) :=
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,5,10,12] ++ a0) ++
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,3,6,9,12] ++ a0) ++
  ((picks 3 [7,11,13,14,16,19,21,22,25,26,28,31]).map fun a0 => [0,5,6,9,10] ++ a0)

def bucket32790 : List (List N) :=
  ((picks 1 [9,10,12,17,18,20,23,24,27,29,30]).flatMap fun a0 =>
    (picks 3 [7,11,13,14,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [7,11,13,14,31]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def bucket16777238 : List (List N) :=
  ((picks 1 [9,10,12,15,17,18,20,23,27,29,30]).flatMap fun a0 =>
    (picks 3 [8,16,25,26,28]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [8,16,25,26,28]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def bucket134217750 : List (List N) :=
  ((picks 1 [9,10,12,15,17,18,20,23,24,29,30]).flatMap fun a0 =>
    (picks 3 [11,19,25,26,31]).map fun a1 => [0,3,5,6] ++ a0 ++ a1) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [10,18]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,5,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [9,17]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,3,6] ++ a0 ++ a1 ++ a2) ++
  ((picks 1 [10,18]).flatMap fun a0 =>
    (picks 1 [12,20]).flatMap fun a1 =>
    (picks 3 [11,19,25,26,31]).map fun a2 => [0,3,5] ++ a0 ++ a1 ++ a2)

def family (D : Nat) : List (List N) :=
  if D = 105 then bucket105 else
  if D = 278 then bucket278 else
  if D = 32790 then bucket32790 else
  if D = 16777238 then bucket16777238 else
  if D = 134217750 then bucket134217750 else []

def zones : List Nat := []
def labels26 : List (Nat × Nat) := []
end Q6TwoAxis.Pair26.Extra
namespace Q6TwoAxis.Pair26
open Area
namespace Extra

end Extra
end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Extra
namespace Stabilizer26
open Stabilizer

def Row (D : Nat) (rules : List Nat) (l : List N) (n : Nat) : Bool :=
  match rules[n]? with
  | some t => labels26.contains (D, bitmap t l)
  | none => false

def Cert (D : Nat) (rules refs : List Nat) : Prop :=
  rules.all (fun t => decide (Rule D t)) = true ∧
  (family D).length = refs.length ∧
  ((family D).zip refs).all (fun a => Row D rules a.1 a.2) = true

instance (D : Nat) (rules refs : List Nat) : Decidable (Cert D rules refs) := by
  unfold Cert
  infer_instance

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
theorem takeRow (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ t, Rule D t ∧ (D,bitmap t l) ∈ labels26 := by
  obtain ⟨rules,refs,auth,len,good⟩ := certified D hD
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((family D).zip refs).length := by
    simpa only [List.length_zip,← len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change Row D rules (family D)[i] refs[i] = true at h
  unfold Row at h
  split at h
  next t ht =>
    exact ⟨t,of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)),
      List.contains_iff_mem.mp h⟩
  next => contradiction

end Stabilizer26

theorem reduce26 (D : Nat) (hD : D ∈ zones)
    (l : List N) (hl : l ∈ family D) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ F : N ≃ N,
      (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨t,hr,lab⟩ := Stabilizer26.takeRow D hD l hl
  obtain ⟨G,lookup,iso,port⟩ := Stabilizer.sound D t hr
  refine ⟨_,lab,G.symm,?_,?_,Stabilizer.image t G lookup l⟩
  · intro i j
    simpa only [G.apply_symm_apply] using iso (G.symm i) (G.symm j)
  · intro i
    simpa only [G.apply_symm_apply] using port (G.symm i)

end Q6TwoAxis.Pair26.Extra
end
namespace Q6TwoAxis.Pair26

def charts (k : ℤ) : List Nat := if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else charts4

theorem pairCover (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (sub : D ∈ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1)
    (notstar : D ≠ 278) (shape : Shape k D (fun i => hole x (E i))) :
    ∃ H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      (∀ i : N, H.testBit i.val = true ↔ hole x (G i) = 1) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  have rows : ∃ l ∈ family D, ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
    rcases hk with rfl|rfl|rfl|rfl
    · change D ∈ ([1] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl
      · exact case1 _ shape
    · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case9 _ shape
      · exact case129 _ shape
      · exact case2147483649 _ shape
    · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact case22 _ shape
      · exact case8201 _ shape
      · exact case268435465 _ shape
    · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact False.elim ((by decide : 105 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 32790 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 16777238 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 134217750 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 24585 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 2105353 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 268443657 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 2415919113 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
  have zone : D ∈ zones := by
    simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at sub ⊢; omega
  obtain ⟨l,h,inl⟩ := rows
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce26 D zone l h
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => (hit i).trans (inl (F i)),fun i => ?_⟩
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

open Area in
set_option maxHeartbeats 5000000 in
theorem cover (u : Nat) (x : X) (hu : 13 ≤ u ∧ u ≤ 26) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (sub : D ∈ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) (hd : D ∈ charts (count u x))
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    ∃ D H, (D,H) ∈ labels26 ++ Extra.labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  have hk : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 := by omega
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  by_cases hExcess : Area.score f (Area.side false) > 4 ∨ Area.score f (Area.side true) > 4
  · have k4 : count u x = 4 := by
      by_contra ne
      have sh := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      have a := sh.cap false
      have b := sh.cap true
      unfold f at hExcess
      split_ifs at * <;> omega
    rw [k4] at hd hw
    have both : D ∈ Extra.zones ∧ ∃ l ∈ Extra.family D, ∀ i, i ∈ l ↔ f i = 1 := by
      simp only [show charts 4 = charts4 from rfl,charts4,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : 278 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 105 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 32790 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 16777238 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 134217750 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 24585 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 2105353 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 268443657 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
      · exact False.elim ((by decide : 2415919113 ∉ ([1, 9, 129, 2147483649, 22, 8201, 268435465] : List Nat)) sub)
    obtain ⟨zone,l,h,inl⟩ := both
    obtain ⟨H,hl,F,adj,fix,hit⟩ := Extra.reduce26 D zone l h
    refine ⟨D,H,List.mem_append.mpr (.inr hl),F.trans E,fun i j => ?_,fun i => ?_⟩
    · change near i j = true ↔ edge (E (F i)) (E (F j))
      rw [adj i j,hE]
    · change occupancy D H i = mass x (E (F i))
      have t := columnTypes u x hx (E (F i))
      have ind := (hit i).trans (inl (F i))
      unfold f hole at ind
      rw [occupancy,fix i]
      split
      next a => have := (db _).mp a; omega
      next a =>
        have := mt (db _).mpr a
        split
        next b => have := ind.mp b; omega
        next b => have := mt ind.mpr b; omega

  have sh : Shape (count u x) D f := by
    refine ⟨hw.bit,hw.total,?_,hw.port⟩
    intro c
    split
    next eq =>
      have b := ofPair u x hx (count u x) ct (fun c => by
        have := ch c
        split_ifs at * <;> omega) need E hE D db
      exact (b.cap c).trans (by rw [if_pos eq])
    next => cases c <;> omega
  have ns : D ≠ 278 := by
    rintro rfl
    have a := sh.cap false
    have v : Area.score f (Area.side false) ≤ 4 := a.trans (by split <;> omega)
    have r0 := sh.bit 0
    have r1 := sh.bit 1
    have r2 := sh.bit 2
    have r3 := sh.bit 3
    have r4 := sh.bit 4
    have r5 := sh.bit 5
    have r6 := sh.bit 6
    have r7 := sh.bit 7
    have r8 := sh.bit 8
    have r9 := sh.bit 9
    have r10 := sh.bit 10
    have r11 := sh.bit 11
    have r12 := sh.bit 12
    have r13 := sh.bit 13
    have r14 := sh.bit 14
    have r15 := sh.bit 15
    have r16 := sh.bit 16
    have r17 := sh.bit 17
    have r18 := sh.bit 18
    have r19 := sh.bit 19
    have r20 := sh.bit 20
    have r21 := sh.bit 21
    have r22 := sh.bit 22
    have r23 := sh.bit 23
    have r24 := sh.bit 24
    have r25 := sh.bit 25
    have r26 := sh.bit 26
    have r27 := sh.bit 27
    have r28 := sh.bit 28
    have r29 := sh.bit 29
    have r30 := sh.bit 30
    have r31 := sh.bit 31
    obtain ⟨e1,t1⟩ := sh.port 1 (by decide)
    rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
    obtain ⟨e2,t2⟩ := sh.port 2 (by decide)
    rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
    obtain ⟨e4,t4⟩ := sh.port 4 (by decide)
    rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
    obtain ⟨e8,t8⟩ := sh.port 8 (by decide)
    rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
    rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at v
    simp only [Area.score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at v t1 t2 t4 t8
    omega
  obtain ⟨H,lab,G,hG,_,hm⟩ := pairCover u x hx _ hk D hd sub E hE db ns sh
  exact ⟨D,H,List.mem_append.mpr (.inl lab),G,hG,hm⟩
end Q6TwoAxis.Pair26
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
def archive : List Nat := [1434000767392507593, 2695026529826592393, 3847912849792923273, 4328353733632493625, 4328353733632493865, 6349164626479100950, 6490081416828061785, 6490081416828062025, 6493278715043329046, 7322969927178424713, 7323251333435658633, 7795840672397170713, 9918432806605857942, 9926844070556385942, 10648365602847155913, 11032907688098083990, 11121236347529553513, 11121236348066424393, 11121236349140165193, 11256344336319211113, 11918364412019828265, 12398804264001374265, 14080092095215396425, 14560531947196942425, 16223472283456545942, 16231883547407073942]
def saved (m : Nat) := m ∈ archive
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 14)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 5 1 t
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
      (t >>> (if k = 97 then 30 else if k = 96 then 0 else 64)) + 1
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
structure Graph (u : Nat) (w : Fin 28 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 13
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 28 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 28) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 28) :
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
  · let f := fun n : Nat => w ⟨n%28,by omega⟩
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
    x ∈ [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 28).val = 0 := rfl
  have h27 : (27:Fin 28).val = 27 := rfl
  let a : Fin 28 := ⟨i.val-1,by omega⟩
  let b : Fin 28 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp [one] at le

def root (u : Nat) (i : Fin 28) : Fin 28 :=
  if i.val ≤ u then 0 else ⟨(u+1)%28,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 28) :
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
      ((bits m).filter a.testBit).length < 14 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  obtain ⟨x,hx,vx⟩ := List.any_eq_true.mp j
  obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp hx).2)
  let f := fun n : Fin 14 => (⟨n.val+(if i.val ≤ 13 then 0 else 14),by split <;> omega⟩ : Fin 28)
  have inj : Function.Injective f := fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  have nd := (List.nodup_finRange _).map (g.inj.comp inj)
  have sub : (List.finRange 14).map (w ∘ f) ⊆ (bits m).filter a.testBit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound (f j)),fit.2 _ (g.inside _)⟩,?_⟩
    have e : root u (f j) = root u i := by
      rw [g.hu]
      by_cases p : i.val ≤ 13
      · simp [root,f,p,show j.val ≤ 13 by omega]
      · simp [root,f,p,show ¬j.val + 14 ≤ 13 by omega]
    rw [Function.comp_apply,g.fixed m fit a div,e,← g.fixed m fit a div i,vx]
  have le := nd.length_le_of_subset sub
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
  · exact few 5 1 [w 0,w ⟨u,by have := g.hu; omega⟩,w ⟨u+1,by have := g.hu; omega⟩,w 27]
      (by simp) (fun x hx p => g.tipBound x hx (Nat.le_antisymm p (g.degree x hx).1)) yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
end Cert26
namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26
namespace Cert26
def b0 : List Entry := [(1,62,8,0x50a1418d7d7351247097ae9ebce9ca060a3ed8f0f8c383b60cd8b96b7765db9d654e348e11cf8f1f1ea061c5235c9d5028d2916e4d8932cabd7b362b599d654e248e11ca063b16a05090ce8f1c3772e4ba595122f08b5025f0e18e851eacffde1f486c2bc70f0cf8f1c766cc873e6ae363cd0e166a75a972ad2bd7b362b599d654d288e11ca0628142433c3c68edab536965448dc23540c502451eacffbe1f506c2bc70f0cf8f1a7a74c873e72d363cc8d16b2d4eb1325599b665c99424465cb9335c9d332a73a3c6aedeaffd9336c612d7cbae0c7a850b2a754470b52a508ba24e8f1a3b72850a5e512370b62c5093922b831e7069c9d32bc3af3f30e0e1a6c7cd9b3273c3c72ddeaffd533ac612d7cbae0c7ad5ea1654da48e1664c896785093c3c70ddaa16e852f2891785b16284c93922b831e7071c9b32bc3af3f28d0e3a3ecd1a1668d0bd4bcc289616c58f3b3eccb947a70a9d24ecd13373a7269d41b146c4979f3d1cb965e1c30fb2aa4d2f0af1e388c932345a818a05281261010),(1,302,20,0x409d3a72ab36ecbf3a7c8cc9af0e9c9234cab12acd8ba0e8c3a24e8d9a14787d6accac58aed0abe3f306bc3a64e38bf5e6798487c21cec74e1eecd6154d2270b122b85095e2d7872abc6bf3a3cfddeac7984b08d7275d9f3665e1c304ec4bb95e84b72248933a3df1f942dd1b32e8c3a14f8e1a3c4a3d7af76e4952259cb00000000a300c400c62991a24e48b91264c3e3cfcd9d5e3578b3e4da1568707c60e5a8d0a342f5ddac6144b08ddb56144b09d3d766cdb2748e270d73a4513845095e2de1e5e1c79f9835e1d39725b91275d1e942dd0a7070d362c6199b2648cdd9b76ecda1ad93b84e17c78939302578b32fcdaf0e7c7b42c72e5d5b7579f1ee44993130e0daa748dcb941c32db17984b0b73eccd9332e8d126a44f186871a9d6858a971c906240c12cd9b2a67c49f5abd8a78d49923e126b851a6870a9ea3abada84e1b4f0f1cd72754270f1ae561384e1a26d4a974c583865a3072d1e36d4e9d6d52184e15a346069438d2b14ac78bad72c51764cd342a31a1c2cfcf3f2efc79f1274ddab56954f9235589563dd9f171170c5c1970f1c28d9ea6cf8cb1513c344ad22c5c9d39f3e7de97738a97507c362011800000000018caae0c31c9d12e851ebb2f8d72a4dc3ae54cc3e14c186363c29c893ad0a960e3475cb97cf1d59778c6964cc2556895a746dcbdff1954d615c297062c7571e1c307bb16ecf97764cdd83868cb030c09302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,65834,2,0x112346889d65fbb76f52f1838586978c287c22b2a4c1c2c2e853b2669b123cb44992a6d79f5a7578b1b3aadae325911f0d832a859a78608a22429a157875e1e383ef4ebd3afddbb60cba30dc98d36a858a7874e0f34d8f373edcab6245ca072c32d5a9569c447851e0c397663c1871c9d9235c89767cc98166cf4e993a2599966ed7b35e8f1000000000000319312bc5876a5ca911a6de1db065e1828f8b3e3e78e0fa74d8d6af2e7a95513091f0a889848f84a0d0e25d8b7e3dd187e75f1c3e7abcf593acaa2661ca7911330945a246e53acaa385a1438f8f3f3a3dd8b3e983962b72e576c59d9f3c52c1c7275c983244dd6acb1a6522899987291e50cc2ecf9b2a35e1c3c52916275aa59a966ecf9f668c0310000000000319116dc9875a3c6892a6de1db065e187c7ce1e68b2f6d23ca1986cbf367f6c6450cc264f3522d4e8d2b3a3a70e3de1e7860e149d1c7a60ed8f162e30d2214889068912b464eb87873d6ad474e1d70f3c629d3caa5910b0df7275d9f32f8f1137285d2266af5a716a5d7000000008b00d000c6e48af1a557871eec5b912c89b93a6cc983ec8d363c48b34b577ecaa502c27f5caa502c276913942cd363cd8916b365c5dacdcb1f7479d12346cc46bb7ef62f28385871794487c24aaa54347c38d4a0e16174484bb1668f1b5e3c6b73e1ef5fb97eee3553385859125a257871aec58f306cd373ed8f16a24ccb522d4e952f7af5a716a9cf000000008bd00000c6dcab91235b872eec9b922a85b93a6cc984448b1f5c7951a5c3c55db2a6cda5429d9a362c49fb5691121560d19786160d7875e1e3830a57ad5eb5a98d2d387664c157e746ae18ec59b7c6970f7c70f1f284ed5aa512d4c71b633b0a613235e1c30cc8945c3099b3d3e5cf9759a4ea1c69386a9e4509c230ad539c6938560c3851f1e12eccbb26fce9f363650b351c79744493074c5910a0c39004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,316,30,0x1020d1a35ab269f54e996361b53ea9de606c330e2e1834c1b946970a16b878e6e1c3373e5d9e992a9a1874c98553c262a1c3748d372e5ac59b2a67e56549938568c1cb478d7429d8b767da973a6cd3438c0c342c52cd86aa67e9654a938558a1cac78b7831e8d7a7ce9c665cdb234c0c322cc0a122a4ed5a5536e4c3835c9d5c317065c3c72b1628dd4b97165a726d70a5c1870c7a34e95a2d78d19552c3c699aa961365de9d2b6955b7c7c74f9bdf0c9856118f4e9f9b567c680580000000000630eb83177a55e9f3ab860e563d48d162aab57274ab32eec59b26728d36ae4e9b6c5cab22659814254eedc9f728d39f62011800000000018c3ae0c5da162a5072d1e306bb3ee4eba14ec59b67538cb14d0c2578c99513c3c6b9289e13bc658b29e16a74a942f48b3b364e8d3b96ee2c94386291ae850b7a7ce972ac8b3028e8db2264ac1c354eab3b77548d16dcfb72c5cab93ac0a38384dc9b6049c1a30644d6ad4aa26b7c66ba23613760cbe3e9c7877c38e5cb3678d33849c3c699c23617c386897c7cd9c6a758992a6aa5ab3678d72849c3c6b9423617c385897c7ce9a666d89938c4a932e1ad5ab0aacd7d336d12b0977c7ceab122df0ea854e5cab75571a67495845be1c35f1f2e71c9d6255c893362aaa93a6561a561563c6ab122de0c7c39f1f3accbb12a71899266c55c59727cfaf4d3e551858f85d0a0c6d8992bae53183e16c19a952e1c5be3eb47ad12746be1c329137c70d1660618146048890a14283268e316144d2c3d62c2896137b62c289612e64a937871d1a30d8b142562859746c91a7142cb2eb36d84b0be3e5999336f0e927850e4b5742cdba9d6142f0b12a4df9f3af0e141f2870b7429d1b7448d18a14a853726cc362e58a54a155c9d30d8b96afb6b9a89612ed8b1424c4ab126650892280801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,65836,30,0x10274e8caadd226f8fba36e891a832664de343ca130b930f4f9d7c69a143866bd7b36e9322469e9c3ac4cb428549dbb7c654ce2617461f1c326b29d1284c395339426132dcad2344db126c50baf3e3559b22ac48b2caab56b76f8c9e50ac360e196e549bf3e5ca5cb7489be3e51f1c2ce8c3a24e8d9a99364c1b769e48a1c4c3a4c50e2612cccb9226f4a91b069e18566ccbc28bcf9d38bc6ab122c38f151ab56a8ca75bb96d4f246615a34e8b746db9f1ee8c3a1469b932b7593726f8d3f1e7e7b2bb60c9a6e4c7b73e55e1d5835e183848b879f1e7d5636a5d2c22697845b91261f1a7e6ccb624dc9916e55f9d3e5c6c98326edda7a32aa4661d18552330987c6893126ecdb72e7cad7b6774f33097aec49b52e55c98726df9f3a6488bbb55ae96c2a99848957e5cfcd3a26e41bb764af167caddbf6f4a67798c3a554ce5e17428d0b624cb95ab6df1a624cabf2ebc59f726cc9130b4ead12347a79f767ce82c75a66447c265b9322285ad1275b951adcf9793764c1b6674c1f0eb6cce9984be96cc60f85a972ae4c393644c9d5e7c5ddab6cca983e12adcb9f9a744dd6b26fdc7260d9922dcb955e7d69d5e2d6891a3c3dd7c7ea15787560d7c69e183859214195ab54b971938c5e6121309926e8d186a45f9f3a5595b836e6cfb26487130877a54ed954e9098558a5e1c7a91a2c4997c7d99b66449be3470b928f3e7add6c5d4370b52a76eeb63aba985a953aa4c8916366adb8e25dbb1850d2b0b72a4dc9114a45b93665f1a30246bf3a7cbc9af2ec9d750dc305a912b7ce9b2ebcf8d5376bdaa78b0aa64e126e48987c69f9b2afcb9faffdb39e4e12efcf9d335eeddb96ede36553a785d122669c9b3065a912a5d79f5a74689af76779d5d4c2d4a9d2ebcfca34bc68b5c287a79baccea83e16a54ed932868f856ddb97dc9b3065a9112575b26507c2d4a9d1b36c994347c235f9d6e54f97bb254dbe2daa6270b93069c9b322578b5c28eaf3ebc68f0f36ebe3ed0a89787660d7c69e183852e5c7105c917225c9b3274c576855b1728f8fbe35183be385ab54ad3d93726f8d3f3a7eecfaa67921f0ca342ceb73e1cb95253df1f8c1cb2e1eb06ae1490a2c383075c9972a389d260d66a5c88b5a247ba24e851a7a64a9d1a627cf5b3e758e1a50d86c60d286c261f1a566d499142c4bd3a7c6d7aed6bd6d275521b0be34ccdb132489917a74a9f8e5c7ce9eaa7be3e686cd5b5e0eb62269787fd6c44dc26de187a648977a55e9f3a367cda30a25123e122f0c3d32f4abf2e75f1a3f6efb1c34ac37d8c1a56130f4e9fb37e8f1ad90a3848bd2a5de9f3ae8c1a52646ab362458aad5ebb583a5aaa64e1ff4b552709b7861e9912f469dbf254db0bc913874b6a849c2ac51a16258997a34eb33644a93ab35aa9f748552709922bc5892afceaf1a7c9272e3c39cb932e5770f4cbe34fc79f9f06bb8a4689917a656891ef4f953a34c577c7ea1538d89362e98396b952e4f70f4cbe34fcb9faf3ecaa7798c328d0b2ef4f8d3a54c4f7c7e60d38b852e1e983a62c39214483030489123464eb2edda55307070b1226578b5a24aad3abcf8d1ed8b872d193b4bb76950d1c1c2a44996e4da911ad4eb73e54b87b51d3876c5df1f30d893e345970f5c2873c385064c889a62db2848a93226bdfaf66899624499b5e2caa72ebcf8f78746bc301db162871354a8d6ca112c4c919f3ecc932a448b1a9c7b73e5de1d2af0c1c58d2450c1c6c3b48a183612f748a183611e546bc38503d458d6ed3b0e0c3e34fc79b3ec4ca112c49919f3efd2a9838386979b307c35526163e17428d312644dbd322d6890eb47bd3e74695b57de1d9c3df1f14f0c3e3471b176c49b142c3224c68b6ecbb0e0c3e34fcb9b3ea4ca122a4589af5efe2a1a38387179b507c38d4a263e17448d291624dbd324da910ed4bbd3e74a8db57de1dac5df1f24f0c3e347170f6c58a2e14b860e0c80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,4126,24,0x409766d5b576ecda7e78eb32e7c79324445cb9329dd7af7eebe387a3de7a7171e0cb429d2c5683324cc89726bc3af3e3868fa1468d9a17ae1e7870a3b3e759972a4c952a56a85db875e1c28ecf9e665cb1362caff59b692384f5cd337124709ceb3612470be3878ff39b6923879cd8491c2f4e3f3c7da853b9e0c248e16871a9d285a9972acc992222cdcbb3655debd3aa7512c6c3534b1636100000000a0228800c6d42b22649a942a197877e5cb2f1a7e85c28e893f3e7a50e1e44e8ba142956665c9cb9376ec70000000000720040c619a855e1d78e764da972a7fce5d511c2d4abf3e7468f6375d9f6a75a972aec98b2c508ba24e8f1b7070d4bb5695ddbb3697922c5c34b2a962e100000000c0448800c6d83312645b142c157877e5caaf1c7e85c28e48bf3e7648d1e48f0ba1428d5665c9cb957af4d0000000000740020c6d83055e1d78d764db172c7fce9e512c2d8b3f3e7870f6579d9f6c79b172cec98b2a5093922e4e9b7071c1a32a05281222ad5ab52b3c3c728db4b2644fbd94cb1c2e1c404808000000000c618e7593ac0b85e1c3c3850b5a2568f1adc39b6e7e91a274ed7996298b85b876e7cf13726dc1a7070c960a74bd6ad5a95b4d2a44fbb8caa9a361a202808000000000c614e738bcc0d85e1c3a3448b5c2970f1cdc39b6e7e899274ecf996298d85b876e7ce93746dc197070d063c5e9e9962c278691aa2649d3bb7bff346d8c27a45e9fce995476117a655b64e1562c78e12e853a3c69a853b7245d9fd698d26e117a635b6561562c7b60c345391279c1a7274cb70edcf9b6e4cbd43858ab028c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,69646,28,0x102244a956ad74af469fbf3a4bee2258b858bb266d51a50605a81229e997a34fcfb33d8e54a2591841c1008000000000318a664898b36f8d3c30b44bd3235f1f3c987271e1c89d4b7de5a5029c1a30dc99f9f7e7d339c58b8550a166de995a2473d3e75b121b1c7b63c9c3972d5ab574cf871fbf3653ee2458d8593b266d49950605a81425f1a7c38fcfb53d963524591841c08100000000003189664498b36f4cbc30b853e3439e9f3a946a71e1c91e4d7de595025c1930dc99f9f7e7d339a58d85489166df1a5c286be3e79a911d1c7b53a9c397bef2cd9b5a66e248e1664c9115028da812e0d383260fdfbf2abdd39e30b874ba99c6c235d9926ac48b36f8d4e14b870f7c7cf4f9366be98db38b8499b6a445bd333448f7a35e9f3b3e6ce50284be3cf4e9f4c3928d4e3c3df8e3db9f6c79a9d4e1cb962a182d9bb66cdd6369992766999726a0529167cd911a26d5a7369957ab5e348ca890d8433e1c1c29f665c9b62c488a81228f5ab57993b267efd5e3371247091764dd8b3ed8b9624a048abab65cfaf1a96d750dc38d2ca86e166449875c18bbe2c38505abff14a86e16c58bcaafff14a84612ef8b0ee2eae92b0ae1c2828f922d4891b5dd937e5df163e78dd83466bd6af16bd691f512170c8a2430b864512385c32550b502450e37c48fa82e1766cd12269c7857a343867a64fdebd6d754ba870d865c5a9b5d43b0e5534a1d85992664498d129c2870dff1528761aa75d41b0a70e1879b942d50a1d60c9ab5662eb6b4a0b842bd1aa050934fcdbd327cbdfaf7ebda89659919a2568d0ad8312a4c891aabc636902e1e31b6b1708a762dc895a353860ae48bb346499b0e3e2a59df4c70e2e11d3a4da6c4951a16a048a4c383495e2e6894e187870af46bd327e25aa3489d83269b12aa442b60c5cb3c3c76cd98966d5a64cc9923d7ebd6e33712470920eec9bb167ebddbfc5d5ca3615c3948b1e343be3e78d28146c3350a444deb55ad5e9bc52fb86e11aa04aa16b878e1418d9fbf5e8b1224cdc64d366cf522c485b53853f369c28f0e19f0eba34f9eb068cdebf12bdfbd278b6ba89c22578b542873d1a3c3866a14d9a7a7de1e7a64ec4b349912b06a89332d48866a15a9d2ed0b15b366d3164d0b15664c9115029e1e36e0d2812f0eb83260a089122c59b2c6da97a34fdf9d562b70e5d2050cf469fbf3e7e52a23898401d000800000000318666483ad0a35f162ef8f9e543958f164eddf6a5d58f16f4f952275e299f567b8712389853060e5d6857a5472d1ef4f8d3ae8f2b166cd5ab4cadaa7c38fdf9b5a3370e5d2060af871fbf3e7e33243898401c801000000000318566443ae0c39e952ef4f9d523558f164eddf6c5d58f16f8f962479e2a9f5a7b8694389852850e5d7067c586ae1ef8f8e3ce4eab166de5fe2eadc2b0ae1c3df1f3d3eab9233428f7a35e9f7a54ecf78f8f3d3a7d50e523558f16f1d1e727558b3668c8a1356ad5ad5993326e8d123d758b7267e45fb76b4cdc491c2485b726dc39fb776fe97533958570e4a1c78d16f8f9e14e4db834e44992c452062e16b56aac6b33244dc9922902862f56ab16d6ed68c2c895864d0c2c893844bd1a2c51f666d91a244dc992290305b77a3ae99b60e2b0cceb070b8666d85cec394cc2c7616649991263558916282ffa4cc0987fd27998c2147c60e9830e376e932244e451a4c8913b2444ba146cd48b77ef45d2d9e6170855e1d3061cf468f1629c89726dc1a33458916e4df9b7a64f972cf0f1dad59ad6656ece8c2a91386550c2a9158453e1c2c49f666d89926e8d1222902867874f56ad79937267efd9d33712470916e4db873ee8d9a2490286bb1d6cfb72b6c1a4e195b617370e32b0a9b85991262d70a36f8d0e121a35bff49581309b7c6876974f28d8570e0c3e2874a146db6e4df9b7c68f9ebd5a6cdf749dc1b0da5c287097e6c7dd1adc3a40a18fdba2c48939149912a24dc9114e449ba4c893726fcd9f3ce0d19bd5a4de9ea74b6a9c9c22d70a1e9838e12f46866a14d3d3ef0f3d3274bd42c54c47ab59e1e3a1e3c58cdeadfb6f8d1e666c8c878616897878e935e2d79f1c347d5bac5b933f2245ab4c9993247afd6e33712470926e4cfddbfc5d5ca5615c3948b1e35f1f3c685393626f526449b93726cfb834f0f183246448ad62d393666cb1664c8dfb6b3ca270f16d73138472b163de8d7a7ccba366890a12f0c3c3c743974819a164815a152880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,69658,8,0x10a14a94cad2bb4a0c095c3cf5eaf5efd9c5e6122f0bc3862c632aa90f8603428000000000031857850e2830a46896645d993a543ae1e79d9f665cd93163a75e4d2978b0e7c7dc6972f59af2d448e247c2d42bd1a25d8b0efc7bb266da917a64fb52e74a94b366cdbe2a68e2f0db53492386fb32e4d48d1e2d8d6fb869447094665c9bd2a7c8893b65e59e33712470b32644a09bf474cdc48ec2d4a15a6459932f26bffc4e40d84baf0e36dacf246c35f8b6b949c2553970f342ad1a26bf154e40d84baf0ebc6ab122c7cb9ff7091c4e1764c3bf2ef4689762df8f3e74dd83272f5996ad78f16754093ee8db832e0e181d2932b9f66cb14912c71b0b50a57b7512c6c3bca58e3616a14a9322f8e3f2e74fa91aa4c89af5efdd29640d86eb654c6c36caf3a361d2eb651b09c6a50889ef8ba51b0994e1578d3a549a72ebcf8f0e2e5df576ecb3224d499125c5ae1ef8f8e746dd183c6a55ab52afd7d1848e2f0d43855d937664fd7bd5ea1538ecc935e7c7a8122cd984c1c74e957ebdcb94c00000002808a20031b50a4578d5025c193076a1c2abc39faf5ef5438543bb3e6c58faf5ee5ca72fed2a44bc22d40922e0cba3660ed4387caa60e3991334d8a363cd8b96241acd9b3624b1b54a1697368958570e0cf0a163ccc9332e4de9f7a546de62ec9bd2af469f9ec69429f4ca89a3e180b0c00000000000c615b140e18b3324ccb937a546bf3e7950e563c59c930a7b17a55d933f7af31e32bab470937a54e167e7c7865439d1e74486aa166889d376ad5b971ae3628f8e169c19f9d5c3879f9f367cda5e48b170d2c9638b85244b1c5c3bd258e2e12645b146c18b050efcbbd2af4e1d3f1a35fb7752f3a3e1b6979d17085df4ba97b095aba5d6d22e10af4a9c6c5099d6c5d79f0e5a7061f246aa1c2cf12a54ad429f387ae1cd8b86767cf1626cafdeaf7ef715ccda584e2f1a743ae0c387ce9f3e27d234ac2f4e8d0e1a3a799f48e1f0cc91c38b85e953b4cc91c3e11a143cfa627d2370bd3a353070c3ae3cab9d6e248e122d0a9438fce8f3f5ee75a62da585c913b50e158d71f9d7c703bf1ef871f6c51b063d738d33712c271b14a645b066c78b96ab5eadebfc6359e561af571b6b985c2143ae0c39e8d1e71b1e2859d9f3accbd12acc893253d50e9235d9f563c59b977ae5eb91a15300000000a2028080c7adaa222e10a45913241e9e5734a27849b62418a167e5de957a34e9f84e894e0c787de767dd1e3760e2a1ca859a32a0c281229002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,32798,24,0x40ab56aa5ad4e8b9326db936e7cb270c1e42d18b448d0a74bd6ad59353a4e8d1b6e4d3856e7c3c85c3170a1c18b9ea6cf4cb1613c348d51326c9d3b972f9e3b76f48bd95ae984e15a35a851c25d0a357cf1d9176e6373c6158570e6c18f0d14e44b93ae0d1918dc3b73e6db932f50e162ac0a3024c08909b352cc9cf0f1ca1465ab16e4d9929258abe6a44b1709b262dc9922383d06a51a916a5ca853b3a726a14a5ab16e8d9a292992bea948b1b09b262dd1a241e83628d89362e5831ea972854b942695838dc2d83128a1df1a3cd4b966a148bd3274acbb346851af1db062d143b32e4c9350af4f953ac5a5de6c5113b0f9cd8a2384f1d66499972c4d6b53ad429523716d0b29512370b62c49c910a79c9d7068c9b576554b05e1946a499362ca4c38386a818a05281280808),(1,98318,12,0x102cd9b2c6d57767e91634cc9332e4e23528d42b52e5489d376ad5a655e8956645997767c9c46c51b066c5cb12367a5ab175ebd74f12f363c5130e0d769dc6a51d1e24d489d4a342872c56e5cbe78eb4bd138a94385c2b06856c187363c5ae5d89ff17526e10cb07350a34f353a54a17767dd93762cdd83868ca830a05281222ad5aac6b5b6e7e91a2ccc933364e43930e44b9366489d2f5ab56656e899664599b6e7c9c87461d0a746cd122e7a3a70f6eddb5722f3a3c6150e15769dc7261b1e24d489d523448b3466e5cbe78eb8bd234998389c2b0689742873a3c6ae5d91fe974a6e114b07391234f393a64c1b6e7db936e1cbd43858aa428903240a80404),(1,33050,30,0x40a14283471398511302c231f0e7428d5dbb4bec28161a5f6142b0be1c2a48b72246be34e4d9f7274cb62ed8316bb35c89331e952958513370d795f6144f09f12c4cba364d10a34d8b068a1c6b50ad4eb52e55e1c3050882850a9524d66cd6a966eaca246c3c5ce92361e2eb251b08d16dcfa70a24e176050eb12a46e4cb9c5cf283617a7de953a34a583864393746dd183556ad5b94ad2aba7286170e973a50b874baca4ac2343bb3eac48b36c4c937c68e30304429d9972e5367fe98dc9e1364d81130f4cbd3e746d43855b176c50b4e18b870a0c801108152b50a9426ce98386b50a45e0c7874e182e55a58b142ba76a143b52ec49b53a45d1b3269c4ef1e6143308cbb4f17d8513c24ebccc2890f843bb266edd4c28917845b726fcd973f1e995850dc3b4ac28961db195853093522dc9b125e287af5f17d8513c2ecd9f26943b52e146d79985121f087726da97624c88eafe3cc283e10ee4db52ef4f9d32e8d182b42758b535c893665f1a98347117861e0c7874e14a1418b89cf063e1cf0e9c2b6d5b9122dc9b32608b628c89b62ec8d1644291060556ad5a9652c685c58ba42e1ff8c6c1709314f8d0e4e183bd1a66f9b7e7de0c38d8b053a5ecd9b3614c295a58da44e1ff4c6c27093be5de9f5c3070656285d42cf469c746849d37721568da636389615c3071715c698b296195a636389615c3071be34c624b08a0d60d542c72e2c84b852e0c3863d1af4e3d3e76893325581860518114008812)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,98330,28,0x409122455ab56ead1ae4c910a5eb56ac889062f50b157851e1e7874c0c120a142b52ad32af67fd31b12c2f0a1da2659912accbbe3e4cd8e3d3aefdc58e1d84fc9b2a38b2308baf5bee2c50ec250fd16246cb322ccd932f7ebf165671385d8b266f8d2c70ec2d4a177a7ca893b3068e94aeca6b3c24896361afc4a58e3616a14ab32e4c8877c7d48d3a245ba36f871eb064d4a9b255b2bcf0f3b3e4cd8b3aa04cc1ae0c8e7068c4ab3255de7479d9f764cd8b3aa04ac1b60c9a58394181956ad5636999b64689df726de9f7a35c89324429d6c5ea156c51b1e2c483200422056ad5a43c30f063c3a50f17b56a4c893558e9930b23849911af0ed42af0a0c54385cb562c4c8aae48d42af0a0c7225c9d326cc4e9125c19316e9d363f655be8e17275b873245b952e7e59b12a85d2263150e356ed4cb722da91624c8d7876a157851e0c304e448786064b132243c3031589166df1f7c39f1a3c591124418159b3658c2a559d1e356a4f19595a3846aa166aadd3a230b86eadb44ac3a5cea22e1d2eb294708d161df1f5c382ba34d8a1e2c19992665c9cd6a15e8d7a7ca913a6e6ade2ca4d2b0c917307051b352dab54a152e31ad3170b922ec5930c5af973c6ebd79d578d0a1c5c3a5258e2e116ccd916c50f7164c38b8475e6c7930e0c4cb32e34712170b628d8f168d6d50b666c7372c4d3862e483bd3e15e957a34ed83465409506140c400840a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,98584,6,0x102942a5599d7aa9aa3428f8e073a842b1327d89522e8dae1c7ab5e4cdc39fbcd1b953f26c3830666c5add513270e3656a2784cb73e1d0916a54ea10a2660d38b862a1638a26a8d0a59b3650892276c1938e8c4e18dcaa70adcf875c38f5eb2e8c4b12a85bb32cc88e767dd1e365c98a355ebb2af4e6c9572c49163e1142cea112c4c91955a4d72a448f844bb325073b16e853a3c6cfc51a692852a1ead7aad2ad7b2f0c2112f4c9f7878e9c281c2d9b366db87a70fdfc5f6154f0e2fb0a2784a3d1af4e1f7478d18421449db2d6cb8bd8bec2a9613ef0f1c3051085137abff8ca90f852850e7af3d38fcf1f3b7ef56afc6328e0e1e319471b0e35ca48f85d8b1ce853d1a243b50ae8c143875d9f7478d1ba264ad7ab56bb4b2f0c2112f0f1c3e7599b6264a074215895224d95eb77ef587060e1d323934a5745499424448b6e553850f46ac74e1c2d46851e9c3a66cd99d8486070cec2448d8676122c6c22de8d1261a947a70ee33be90d85e9d331c2b70e565ab16844a10a4475ee227d21b0d9e338921b0913b60c9cb77170cb070caa1639d18147ea5cb7ff1b629616244cbf3e74adbb065f1f7c38e3a3158a3a147a8d9bd7bfe34cd2c2d4a0e38fcf9d2b7ac1c767ccba314c8ba14e8f1b3566cd56965e1838510851276ac74e1c2dea9ff1b629617860e56287af3d38fcf1f3b563a70e16f587060e54b0e0c1cac51d0a3d51a147a71f9e3e74d19b36ecdbb38ceeb0361d319cb1b0ba1471d1e30d4a291a2c4b70ed429a6e7ced1325599b6644997250a95a676eab6288429f626589522b871eb57953b167ef387664fc5a8d0a159b2677584c5c38d93b09e12aecf8b4245c993a844859834e2e189838e30aac383156ad5421489da854e36293863b32ac4bb3e2d70e3c6ed5eaad8a470a983b72acc88e6e7cdb63c5c9d3a766bd7935ca8943e11aec5873f72a1c6a50a9daae4eb12a65d184225085226efb37f56ce4fb0a2785e1c30510894214eb132c4a913f7ef71956995864d7cab94a1f0871a842b12a45d183875d999625d8b767cd93b97a9c5b74ce89636116844bd3235b8742148b726fcd9f3b563a70e169dbb0e0c1923a653a63618ba65394361ca99cb1b08b1a844b132463856e1c9d1ab1d3870a4ffe34cd1c2cc991b065d18374fed27446c2dc3a10af4c916e4df9b3e74e5e6e7ea1c2ad8a17a77dfb38b958fa66e11a844a10ac4cb12a44ede387c9dc93306d83271d189624ddc8b306d42a71b148e14bae18a85a60e3a9b3bb550856c51f1c3ac4cb12a449ba36f8fb62eb871e342aad542442dcb972f5e70f4c9f5c2875fa6b3ed1f60cc239e8d42148bd327dd1b644dd0a346061da870ab628d8f362e48b01b56a95a94e2ed6bbfe963cc612a5de141af063b3ef0e9c76645d770eccbe387e0b3231c2bf3e5d70c4c1c718266cf56ad7af4e75458b52a45d933760cbc30f0e8c3e722c16a44ac70a9838e285eb34aef8f9cbf5eebb324cdd36793ed289e1c9f6144f0986264893a75e0dd9544491f0bb16344876a15d1876648bb266cfc16a45a853b7ebd9af06ee55ca48f85d8b1a243b50a45d18766499b7c7de1d3854a53b76d5dd8b76c3830703b50a5548d727448b3351a148b720dd3b460d867611306c2e4c9812306b70ed42b52855f9d7c70f91bb458ffc699a385a942a44e5db9ff1b3ca612856c1c32e8c5f3afcf9b831d3870b76dff9548978459dbb61c18392d58b7224e99bb660c5d329c91b0e554e58d8458d12dc3b50a61a9438d4eb132548c56e563856e1cfd1b2e8c5f3a55d996645d9f364cbd78b160c1b8d4a353a4448d2b1c2974c1df1f5c31f1c1c78d5ab52ad3882e48b91266bd42af8f9c30d8a0b367a9d3af5e4a9cab7d1270bd3a344bb16eccbe3c7ca91374899ab5160dfbd51a14386da9d6e7db93225638534d8f174c1d30e2c889221480082)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,536870942,24,0x102b56ac9aacf6e7e28d2a9c2a71e1e42e18b852e1e3831e2f4e9cab52254791e5b3182e15a3448517183ae1e31f1c6c18f0e55264c89f1c000000000001d0831856e54fac39183ae0cb8f2e1e30699e6b6ca270b9332c7891d22f517066a1538b3ce9e30ac2fcf8d7871b063d1d2cf6e7cadebe6616170bb32dca9f58706858c1d7065c7870c562558f162a8dcbd239d32309c3ce994aae15a1568f1a25d0a1cdc3b73e31c1c2ae0cba3c68b9b67574cb1553c254dd54b6ad4a952242d182458ebe3cf1b9f3e45e5c7961c196d59b526568c122c7485a316891e29b9f1a15b876e54bd2344cb3028c0930224274e9c9a6d75e7e2951a9c2a72e1e83628d89362e5831e1f2e5d2b542947a1e6b3282e16a5488527183b62e51f1c5c18f1665468d0af1c0000000001d000831855e34fb439183b60cd8f362e50a99e736d2470b9334cb912d42f49706660d38d3ce9e512c2fcf9578717063d1d2c9c663ce170bb3ed0e192b7979f98706858c1db066c78b146645997264a4dcbd439b2a511c3cd954a6e16a15a972a45d122cbc3af3e51c1c1ae0cba3c6879b5736caa934bc234dcd4b6ad52a5428352844996be5cf1baf5e85e6c79a1c296d99b6265a94224cb506a51a912e4979f2a157875e347ca342c72818a05281280808),(1,536871194,14,0x40a142852a52e5a9b6bcf8d726448facccbba3c6e50b26a851a8f1ea856a54bc7ae96baf3e349b52a162dab55ccdae8e1664cd8ad6a99a0b0ffad530584daa146978b5e7c6d50ad8f352a5c7c60e9831630508d6b57975ead69f9b2e7e60d1ef061c3052854ad5285b7c7e99b664c8952ef061c3162d58a15df1fa65d9932264dbc1871a38a7e74c2896137e62c289e1f3ac585309b271fcd9e614c2fcf8fda6958530876a14bf9830a25858936a5c8992b7063c3860a1e976eb5696a68d00000000080b0c000c76d4a184e118d42b83860ad4ba889385a9522644af1a517872ef8f1f1f5a83a314c8977478db2272859a8f5ed5a8e96851000000008b00c000c76ccc182e118e44b43864a36c2c88b85c996a508950abc6985e2cdbe3c7c7daa0d8a53226db1e2ec89c60ec8d164429106240a142a55ae4fad353852e1e60d38c0c14542cd5ab93ed4d5624d8b9834e3028627dcb8c0c1498706aa16693072cb862e3cb878a0d5a146ad727cd9b6ece3638c8b84cb72a4d59b12145cc1af8f9c5c30b875c3dd1a147ad5c78b861c152ad5c9f36bd5d31b1c57095269cb850f306be3e7170c362d70f5c28f5cad668bcb3c699b84e112b06ae1e30aba146ec192e72e2e18f8e2e1479913341ad5cb5568bcabc699b82e10ab06ae1e30cb60c5ea153670542b8b863e3829b063cc89b2345981860518112480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,536871196,20,0x1028506556bd1695df6544d2c2ecd9f7878e251a844990e16cdb716df6154d2c27de1e38a468b42144e2c289a586f5e7f5b17d3486c2197871e38f9cc585134b0bc3878cb8bd7ab49e6c612270899835d8b783030e3ef0f1cbd8bcc289617870f3b3eec5b91264d95a2d2f5eb5175b14485c21660d6e1de0c1438fbc3c70cdeb78bcc289617870c9e6e7db876a14ab3365c9d1bd4da5e97532a240e10000000080b0c000c76d4a246611954ea243610ca46891f285b70ed429f2a5c7383866cd1befeb2695f5531b087a9f5531b0af0e3830f3f6ef4a1c2db9f2e84295137a5cbbcd2a7d5513c2dcb95421548d3e3c4ca1639c1c324dd0a746dd1e3546f53717a3c7000000008b00c000c76ccc24661195ccc2456114946af16844851f1839f326c7343856ad1befed2aa5f6532b08b99f6532b0af16bc38e143cfd7bd18707767cda112642de8f1ef3899f6584f0bb36650894a34f8f0b1838e6870a93a6e8db22669b066c79b172c6094d8b35650bd7a4f0ca891985893766ccaf167cd4e556959b175fe99f307c2e8d9f644cd0a6c19b172c49e187878e49acd2f50ce65d44b0b12648d2f3ef0c1c2eb8f462cb83195e2c70c0e3ec58b342bd7af2be89a3e15e3c39f6c78b532ecc9923668e34714ebd7e65614470873e6efe4fb0a2784ff3930a1b86bf394ac298438f767cd938f7adaf16dc9bf367edf3accc2984daf16bcf8e1facd2b0a610ed8317af83ec288e13ee8db226d8b92a7e64c289e126e8db62ed891e34596ce9cc286943614d64aa1a3610e695594b0695845d3bf958fa66e13e4dd1b34d89362e5850678787cc1cf061c312edd7b72f5a5750ac34276b4a8615846360ce0e186c48b0a34fcf2f1c5d7873e3e857af5f3a65347c2bc79f0e5a99724e4c1b624e48b32369579b26baf3e2c7c51a1c958714e4cbaf1e7732b060d846065e38fc50e3c6de9439d9f16e853a3c6eddb7f1db065e1c78b3ed8f3a3648d186870b3126d4bb13255089421488183068d1675dd9f376ad4f9f3ed7fad7315845270c38687be3dd8b767cf1be35c994f0bb3668bdab55e52a15187360cec587767da1c6c5cf1ba468b13334eb33ad62bbeb4b850e0eecf99aea528d762d38f0eecfbb326831b3cd0e136a5da162ac0c3024242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(1,536936728,30,0x408d3ab4eacb1a792a860f852852a35e1c2830ba2242ab4eacb20ad12b428d7870a0c4428941836edc5b73ab7fae55a984a0a5a30c8d6e54d33244e2dbb7396587060e0c3269b932abc6ab142c889be6d3857e7cb8f0f3a74ab5064da79828587fb66302c21dd9332b46855626f977e7cddb58bc6be38bc39faf06bffa5b31984a855e355890efcf9b6c519136c5c90b59056895a146be38c891a183e7479f3e3cf82c75a512c5c265a9522b448d0adc98b7e6cf974f3d63e387e0cf9726644c287c2f8e3b2664d9fa75d8bb327cde532658f866791307c394cb223e17850e3b32ecf9b262c8a52ab448d0b3e7db8307fd73991c294a910aac49b6e4c68b6e7cb87191ebd7b6cedb132445ff9567958558b36549d36769c25c984ca170af1635c896254c987c708937e6cf85b76e0c1ff5ca7170b52a442ab124c5df36fcf97b74e0b39394cca62e199e613170e532c98b85e147830e186254c915e342ab124c5c1935ffcab98ac24d2951a16589562cdd3df29932b0935e2df9b3f6db93be6db9f2e1c7db7c7e913542dd1b348890a2d6a552b4e27567852f971ef061c30eccbb3e4c59b9d3e7cf571e2c1a9130b1b0be38a4c916e4ca975a144bb367c68bacb1a792a860f852852a35e1c29060cf8b3db9f2a2e7cb7e6cfdb62dca9fa9e44c2f0e553489785e187850e372adcf93ff9cea470bb3ecc99b526458d22253852e1c657a6cebd683172513246c2f8e2f16344b50a518992a449bf367e2c18b06dff94e78d849d53ae88d87fcaa9c6c24d49916d4a2d1844a891b1c2df36fcf978306b45aebcf8d534d893726ccd7b7ce55ca4e136c4c935e7c6d3a9e513270e553499385e187830e31324d59b5e7d78d1654a11129c2a72e1c79ab52ad4f70eccbe38ec99faf06bffce993184a91766558926fcf8f302cdd77c7e91334d8a260ed8b96444910a0d5a95a8306b51b4e4c196a54a090acc8df1efcf9b265e3c79f3d5db52644ff9d4ba58599336345cb5769c25a9848b170b72655c915234c987c7048b7e6cf852e9eb5768f8e1f833e5a99944891f0be38ec999367ea9922c7c35efaa6487c27cdd532658f866794247c354c7123e17830e3b32ecf9b262c4b5229469528165db576e0d533258b8667982c5c354c7162e17830e186e5548d0a65991124c5c1a33ffcea992c22d28d2a16991664cdcbbea9922f0b7262df9b3e5c3d7af1e4a5538da9922e16244c9512bc68526bc5bf367eddb8b07fb6a9c5c2259910abc693177cdbf3e5e4dbae66d2270c1fedae62708566449df2e6d79f12bc6af161d70c1e4a5d69f2e7d6fea9940b0941a243977448dcbb76eb56ff2a940b0942ec89133226b5f2ee891b5c307be3ef8e4a166ab52ad6da372af8e370e7e7cffec99e530cc38343bf3e6ca2e184cbaa16b87a224a8d0a8f1e7cfb56bfaa6602c260daa142db141a15b122f1ebd7b56bfca6602c260db2244ca85b57cdb6245d70c5c287be3ef8e460ef8d16b54ad5770eccbe38ec59f9f3ffb2a798c330e0d16fcf97304cdcf7c7e50b34b86260eb87a224885262c187028d0a146549eaa12294a85b76f1a594cac2c48995e3558926acdaf3e3db14161db17746890a2c9afcfaf2a944f2450d8490a766898b372a14a5765d184245499523448b746c91aa512450e36125499d974610896265895224dd1b7448d0a9f5d5b389f4cb1b09214ecd93424529516844a51a14fcf9eb6994d2c6c3fd329a3613724c8c52245c52a3693294aead628848a91a245ba146893726fcdb72a7d3852f5ebb5c655531b0ff8caa8d84dd13251891271469594aa9339b3862112449ba246852f16fcdaf1a7d3854e5c7878549533aa842b12a467cfa6534a1f0a50a355890eac7bb3e6c593a77d9d54215895223c9ba36f8fbe3869b146c5c536245834285199279a844a51a16ddbc696522f0a91265b9566445b336dcf97261e3df4f350894a3429b0ed8bbe3ef8e165c31d1a24b878a852992b9a842a91a26bd7c655521f0a50a559910eccbbb3e6c98b977d5cd421548d125c5ba36f8fbe386970c6c5892e1eb85061c80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(1,8421398,24,0x1029d3472645290aa3260c38616706851995464298a9428d1855c19352c5090f2158a562459b0756aa5936c69922e1130c5d6936ccb122e1128c5964e1818790b462d1234e859126cd9bdfe98c69e1397cf1d767e1877469583362c556ac9b18d3246c30c5e32aa48d8518b4e1418790b862e1438f0691a658b09e1959631b09e1560c59b19962c144e1cb18d84f0ab062c5543948d161344c9526c0a3024c0890972e4cd7274cca9ce8f1a46b68d92a26878489d8a568d9322707848a52a9c3050f4199266449cc383869b07366cc9cf0f1ca142a946a548a5aa348b170c32754c91c2e1464d386061e83528d48952528d0e3a1674ea142b146c58926a6344b1b0c3274ca89a361464d385061e83628d89162278350a16554b05e1b2aa584b0d54c6c1785983266ca12a16554b05e1b2aa58470d54c6c1785983266ca554b092386aa6360bc2cc193244661c946874932345a818a05281280808),(1,8421638,20,0x102cd9b2a622d18b428db54dd9334ac52b062c49d376ad5a551170c5c18753560dd93562458a367a9b3e32c544f0d22d44a83274d1dcb97cf1db976ef18caa878528574286b42c54f5ebdc6532c1e14c19c891cd0a96be78e8c767c383762dd933760e1a32c0c3024c08909b354cc9cf0f1ca146851712950a34d0e13685891531175991247c21da9522385d07261c91726cc893b3a72aa14a852712548932d0e136854896311b6952287c21db16242e83a30e893a366851eb172858d6ca4e370eb652a1b85f163d245b93669c8922f4a9d331e838b2b9d0a7478e9ab8b51dbb1f60d0f09f26a45893d652c1a1e1922dc893ab9d0a7478d1924e2e5d7c7cf31d6c6113b0f9ad8c2384f33244da953a696b912e4e9922e173a14e8f1a5ae44b93a64d834f64d2a83e18c5a295061cc4c38386a418903240a80804),(1,8487170,6,0x102e5cb8e213a24e853a366a6d57a546b922e44b93664c1e3b366a9aac62c2849225123e18dc4491f0ba30e8f1a24acd8a460d3164c38393235a952850958a06689df367addb8579d1e54385698cea9385991461d58a064cd5e84ac52b06ec99abe78d927a7ea162a2eab922f4a9912756d5d2c9553709513558ce952a142664819a177cd9eb76e15e7479916256533a26e15625187664818b357a13324cc1bb166af9e3629e9f2645e997a54ecc1c34e2428906240a12d5ab4e223c28f063c3a725d3764c5b922e44b93a64c1e372e5a9a6c61c488a226123e195a4491f0bc30f0f1c28b4e8c4a153164c38395235aa54891168c0a70adf3a7aedd8979e1e58386658ce99385a914a1d68c0a54e5e88b462d0af4a9cbe78e94767e91626369b922ec999126d5d3caa8d32f093134d8ce99322446a5029c1b7ce9ebb7625e7879a16295533a25e15a252876a5028d397a23528d42bd1a72f9e3a31d9f2a45d99764cdca1c2cd2224885220680202),(9,246,11,0x14e9c0a7418d2ba892385b165224cb52a52dd962d4a9d7070d4d9235c9d7071c1a32a062814a04982e218102446450a142c58b2c5a953a70d589b246b93a71d9a32509119b3acaa938dc23a4991aa0618563d01010ac52b126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(9,2166,25,0x102448910e9d3a76155faac0a372a7d38f583571e1ce4e9c7468d922f4dc9b6048887ab1e68f5a34edaef2c595f0e58dab938568d3b48b5b3e6999b6648bd12a8c3b1224c50c134ead5a96a44854b870a18e44b73e7999b2c74bd12ac0a38388c3936049c1a6044c10a1421d0a7366d8b4f0f1cbee8f3b3e6940a1e3248d7275c8937b6aa248e16c59a952e503b326488cd9936850a76a979448fc2d8b332e8c3bf3e789b93650939223c71d923540c707140a70694093080808),(9,2406,20,0x40a75ed58aeecf996870dd2345acdaef8cb1530d83948b1a32ccd97b362bbb3e69a1c665cdd132d0b15606118726c093022421d08f42bd1ab5e65a00000000a300c400c629c891cf46b63c7ceb438c8d192d5ecd95225e8d3bde2c2a961b669e9d327da1c6858ab336607b32e4a3d0af5eeb8ef5c984709a3b764b91235c9d327da1c2d4abd6bb6400000003140288031ba142578e1a78fb53ad0e1a6265a162accd981eccbb324449d0a34e851b958f353a64c3438d0b172a4a953a0c69b93664c3438d0a972cc6bd3b8e4eb438e4c1b2d376d5244dc23538faa75b162e66e32a6e8d9a30d4eb438d0b352e54911464c3a41880804),(9,524646,10,0x43972d4bb54d9c6944e1b17b6c144e13031b38d289c2b061cbdb34a270ae18f8e1ebdb38a270ad18f4e3f3c7471fa15ab59bdae4dae4e16854e3f3e758114010b94a45883a24e8f3a30686d0ab5555abbb62dae5616858e3f3e7875db071d9f34c0920085ca512a41c917261c9d3224daabf7a83a314883a2458ddbbf2eeb4f289c2b46897460e99746cf1abf7ef3baf43171b58ac2d0a107244b3d2ae44b93064e5ca15a91620e891c7460d2e18bc69d36b8f0e552d4ccb5f30a2708cef87ca270b8307264d18f4e1d32264a912eccbf3a6e64e18f8e3f3ae8d9e5e34d2f1c7d3971e1e3cfb36e7aa1c68ec93236cd9b2c5a9560408987e78ecd9f36d5eb541b1460409392259e953031e9c1cfcf1d9236d9a327d589566cba30eac78b),(9,694,23,0x438142850d57512470b52ad8b142446753a7399362ce8d1e244559b1f499466c18b12946872818a051811229d360488ab362a9b024c0898402080b972e85ab769f9e3e62cb9913568d18fcf9da254cdbb2fce9f7064c522c6900820cc933223c533368c593),(9,2614,24,0x10274e9c9a1d06c51b126c5c9964e1c30f3d4a95aa11db06461db1728f8e1e2c4d9438c983072d1e85a8eb831e666ca33223d187665c992946872814a0608a75ab26ad2170a5c30f333638317ab56d5a551d7065c3c70a3cccdb73e74be9962c2b85b97a266a1c2b48d16461c9b028c09302280410),(9,524854,15,0x10e440916accd5a34eb838e0c9a6049811304065ab4cad476c5db063c5940c304a750a1423476c5cb142249418189a84ea0d8a1e5030c4ea0d8a283031b1e245834a1c6901010acdab142eb5680cab4b746dd0a3c68430205094a9d2e54ea0a0c2020e891e346c60880aa932246884ea141b1424a0c20207940c102a30e2c9cba70c8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(9,590374,12,0x102d5ab4ca23628d83362e5891b3d2e1c4971ab2e3c3a94eb934eac38b068e6c7891636513864e5c38f8c9a94eb9c5b5343615836c1938d8bb628acd8f6c789160d287230e2cd2830a0508ad5ab3290e8c3a14e8d9a245cf4787223cab4b8f0ea53ae4d3ab0e2c1a39b1e2468b98562959b163e52aa53ae696ccb158560da854e3a36e8c272e3dd1e24685461c8c5872c90a240c80404),(9,1206,23,0x10e050a14355d4491c2d4ab62c50911a2c6ccd5aac78d36d4e9523369b922e4d9d9235c1c32a06281260448a74d81222acd89a6c09302261008202e5cba166dd97e74f98b4ea45ad2e7938568d18fcf9ea458d5bb4fcf1f7068c512a6500820cc933223c4b3368c593),(9,3126,23,0x438149950a0c5a71aa892384e196a54a119cb940c1ce8f18344a7506c51b123d187373e58453acc0a11ad229d877574c5b552c255e1d3271d1a7e7cd8c3cc0a3022c0c129d3a7d3a722ead3ae4c8936dcab028c0c111a31b123d187373e59008209c3271e1e859b4ebbcb1697c344adb3e78d19ad593485366a62f3048d8701a2afcfbc38746d4a255c1c322570f5c3071e0cc0a18b56ed558f231b5d3ccc2b468c72247b60c75c1c6050f193148d372adcf96666d00820cc933228c393),(9,525366,7,0x1025d09742c319b3e7587c68f1f98386b53a54e393244d945031418135ab56652e858b2f0e9cb97df1f38e4ea91a648a81825d1b7460d1e24528509d2e85892b069cb97f03b34d0aac1a7ce393a6489b50246363c48a4e96ee65333cd9b846b93ae0e197469f9f367940c5024c461c593864e5c788972e429b13ec4eb35b7d1f709c259814229cb867c78d1f583969d3836ad5ad75f9f7870f58a469a1c2cc09270c5ca512ae4eb922646297755ab72e56e2d18fcf3d3874fd6747a91634c093028c088d7264c1b135ab30245244852b34b66309c2d0a4d3a70cad1a304b6ab96332cae12ac08d234798126050c461c593864e5c7a0104118b),(9,590886,15,0x10e0488f224c6ab6bab9e6617e7de1c3b44addbb6b0127069e1e3e72eb73f50e157274896badf1b66757c25a8957244eaf3eb0e0e331af38caea5e63099a469b123cbcfac385960e1a60ba4289030c091a2448d1ed283148d36245cb14583460e991264db36971eb069e9532f0c1d38507594d6b8ba9686c26a71e2c654185c38659b3118d96a74a945030c11926578e1a1900410acdab122e044892e4c6ab6baa1e6617e7de1c3b44addbbc6f92c8e1c049d9a7878f9cbb5cfb43855c9d225aeb4c6d99d53096a255c913abcfac3838cc6bcef2ba979bc26691a6c48f2f3eb0e16583869b5060a281230449915a44997568957244d995870c16485160e18354d5995d79f8c587241852895915aae96cca9384ab93b187164851c9b18e4c11332265fbb5b6a922616850ab9326d79f5a74e185e3968c1a25008089cba70c8c587),(9,4278,27,0x10e856ad2242aacb830e74685096060a1e94aa35a97571a1654ac2544ae1ec0a185c7830e1548d1640208332ecc933224e44e9c9a83628d89160c7a9328d6a831a9b4913b0df52489d84f957265b1722d8a186c783162528d0e404042b1eac52b128c98b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(9,6198,23,0x43a156b54ad66d658ae80d84d197861f9f3c7035ab76a42af32c662b08e14e44b60c79c1c326291a6e7cb1db36a448ef2c595f0f7ae58af84edb3e284d22c68cb03052cd6b366dd6f32c491b09e7070d373e744866050c5132dcb15666d00820cc933224e74e554dd1b7448d50a0c9d1a6c5891150610101078552a759814224203294a851a1122b58a7d4cda456136f8f9c7468f0a60610086051811204a3161c9c7a70c8c987),(9,528438,11,0x408f1d352644a51a54287506c49b142c18bd9b5dd549e461923650eb67cd19b3658c7a0c934a1c6ad5fef7a911b0af1c7cd363c589066a5da942a748da656a3b60cd8bb838d8a1e2c4a48d7068c98566d58a56247888f1d348915ad5df32a971b09d7071c197c7cd2b36798126050498bd6ad30246159b3ea8d2e3c2875ab56959b1461b1ea469b126c50b062f2158a56247a01041187),(9,4518,27,0x43a15ab564d2d70a5c3d8181c783148955aef962dab86b9fa264e950d56d5a5563ccb198ac2b83191c28f3030d0e1d6854a52345900420ccbb324cc8939d39350a1526ad1af0e9c304521440402536c5db126c50b063d4a95aa711b064011b142ef8f9e2c419408c983042d4ed44b3376aa9486c2d8b1d9234c863cc0c1760450046050812946872b14ac4ab1e8c98b),(9,69798,18,0x43814e9b29122dcebea4913b08e563cfba3ce4c981321d185625d1e146a74e563c5461cd8f360cd8a16225e42b14ac49b094e9b28c9834a1ca851a88d83362858897656a2360cd8a1e9cbafcda77d49227612276aa5238dc234fb62ed8a061d11b066c50f189b6a7d37245b171c79c983b246bb3e64b599d2873a3c75d9f7461d9934ac7ab14ac49b401040b972e04bb765d1835566ad1a7689532cc8b32e3c22810284b3368c593),(9,6438,7,0x14e9c0a75abb2ace8f1a2a528316d8491130ba3455c9930c6c57767cd3438e4c196854a461c5aa32a0e8c1a2a90a262c18d84604091181129b024c0894213954ea0e8c3a2478d0aa4ca556a1acc9227616a548ba3051d1e14689462c39010089c7a70c5d193),(9,528678,15,0x10eb56acca05096e853a3645d1808698102478a40896ad5a54b870a3c6d818687291a6048a10a142831b7bccda2261375cf9596e44b936e4e992444c5dbabc69fa0c6c4b7225c9b34648ce557bcded98ac2bc69f342ae1e3075a156870a461c808042c9cba70c1ecd9b2c60508f5993a347ad5fef7b6a470af1a7cd363c5994a3498b0e0cd4b9208d4a1560408983b6ad5a65023b62ed83046c50b30206091e8f3a346eeaa4f130b62810b1e2f7fbb6aa4fc277baa99cfc25c34a1d6cf9a9234cab14ac4ab368c38b),(9,71718,23,0x43b366029b31ea567878e4f4c39b9f2ce2b79962c1384f1a6e7de9c6e58aa4281968f3a3422810604dab50155a8eb87ae0c787045020c0a8d5a3d68dde58d4be15c2871e1e50277962b8d86ad6a9de58ae3617c38e1e3a90a040d6cfd22c6a89532ccdb324cc893811234e6c78b2ea4c89362c7a51a9b4d9362c4aa916a54ed962d4a9192646aa34a0c281228714113954ea6e8dba2478d0aa75a9b190e4c391264db52a508b25d21d183d5a45fa77cc92276122dca9f746c4ba3051d1e14689462c39008089c7a70c8c987)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(9,593958,7,0x4b972e029b1436c144e13162b5648503522ce891c7479d183436ad59f7f199b5cac2e8d1e8c587566449f9e7669b963e5d2062944ab922e4eb9306421b5020509ad5ab3296e8dba14689143d7efde9d49d12146a249812ef718db33785c916854e2830a8d0a10666895e34a460838e9b952e93a246cd5b54ee26573cd95878cae6cac271b1228802283065409106e93a246854b952dddd5235f1c7275418322441b7c6970a1c7aadd9d024cbabc6ee22561226ec1a5060ca8122053408f8f1c292df9b9a25f9e3abc6d72abc71f2c9cba70c3d18b),(9,16777398,11,0x53a7029b29d3a75baa95d23f0c91a65f9f1ea048c3c9834a1ca851a9d3940c15187360cd8f362858b886040911913a74e4d41b146c48b063c329328d42fb1defa92470957664fb62e45b146c783162528d0e404158f10ac52b126d193),(9,16779318,23,0x10e8595366447549a916357eb6b7a848d85e9c28dcb372a7d71e1c1968f14b461d1a26d2ab51d70f5c18f0e155a3d68d963534be15c2871e1e53bcb15c6c21ad9fa458d512a6599b402083324cc8939d3a02a9d4dd1b7448f1a20a040c154a9d6605089080ca52a1468453ad21dc8ab8ccdaa9612ae4e8c3225f9fb429d1a3c6d0086051811204a3161c9c7a70c8c987),(9,16777638,27,0x10e856abbe58aa8612a5ab26ad2d70a5c3d70c3c38355bd7a5cbe77c8a270891439f8f7664fc46c1ae0c7e7cf34387691a6854b14665d00420cc933224e04e9c9a7536c5db126c50f160c32d52a711b066c50bbe3e58f44894ef4d7e7678d3ed8b175c7833022318142528d0e213a7240c329328c983162528d0e404022b14ac4ab1e8c98b),(9,16779558,20,0x1029c64d5eb475c3cf15b4eafd9ef5c9a1b09db664fae1eb860a356a51a5c2970f5c30f59a265a9d6e7cab3365c7068f7aad78f6970a1e7ce8e6c7835a666db1e2ed0e5234d0a96461c9b024c0890871e83324cc897273a9d39d5e9bf367db163c488a72e3e932955afcdd6f9923b0b52a7678d3ee8da71e5dd1e14689462c391930e906240c80804),(9,17301798,6,0x1021c74d127cf9d6959ba46851f6c7868c6c49b142d6ad449f552b9a36156246945c31f9f6c58f1b8952f5a9aac4bf3ab069b3e7171e18c0a362c4a51a896959b5c7951a6049b1628b860a1c5d3445969d32246ad3624f8d1e396569d926468cb548d302450b5a5c7a51a5e3570c1cacdab14ac48f172e5cb9f3d54ead48b3a2431d1e3434fc4acb8f302498b145c3071b142538f462d3970e42850a95195678d4e97973abd53ae90d84bbe3e3d18716e8dba14f871e3470ac78739b1e562858f4c39b174c1cb122290a202090604),(9,536871094,24,0x1029d6ad2e5aaacb830e7468509666cb9e94aa35aaad4ab32e6d71e0c38552345918b26c0a3024c0890973a753a6ca7360c59d1a244559b1e7a9328d6a6ad1aac79b6c783162528d0e464c5a818a05281280808),(9,536873014,24,0x40a75ab26ad2170a5c30f333638317aad4adab4aa3ae0cb878e147999b6e7db952f48d16461c9b028c0930224274e9c9a1d06c51b126c5c9964e1c30f3d4a95aa11db06461db1728f8e1e2c4d9438c983072d1e85a8eb831e666ca33223d187665c992946872814a04a81880808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(9,536873254,20,0x40871e83324cc897273a9d39d5e9bf367db163c488a72e3e932955ae5933891d84e3a309c797747851a2518b0e464c3a41890304a719357ad1d70f3c56d59e32c591b09934ccd971c1ad476c19b173d48d16606118726c09302280210),(9,537395494,20,0x409d3a72a8741d1274613970e6958b14787c38f1ed5ab4c9b162478c2b36bcf97946958a1e2e5cb9749912ace893a3c68509375ab3296b853a366891e4e5d79f1f18b23161c7241890304b56ad2a871170c5c1970f0e3958b146cf468d5a24b5c2970f18f8e1e1c8c587869a52a14385cbad2e5ba146cf272e2538f462c386a458d3024c08b03080210),(9,1073742006,8,0x50a10e831b36558936d4e95a6caea248e16c5aa9d6a54bcd563dc9d5629d9a37246a91264a0b664c91197458dba7669b52e7491a9ab67554a271b8471d1aac79b2a466d37245c9b3b24699503119316a05281261010),(9,1073743926,19,0x11e3a6a142050b5332aa9686c235c1c7064d3336a04a818a051810508ca542a91a40208506c519916440916914a850b4ccd91305a8599b42aa54486c2d8b143ae0e491a65409666cc33224a51a404042e18b850e1e1a855ad51348916e42912f46ae1e7c53834e0c9890b853c303071c0d6adc890ab2c6658ac2b830e1829c897070c98a469b9f2c76d5990ebbcb1697c36cf8a126691634c0c14b36ecd6b2a5348c02872d1eb460d1219c1c3a698143144cb73edcb15666d00820cc933225d187),(9,1073744166,20,0x1021c78f41992664599b2e3c9cea74e9ce54e8d0a36488a72e3e93295429eb32489d85a954e3cbba3645d1814689462c391930e906240c129d9b31e3d952b46891e1999736763c6b548d16666cbd7b55dd9f3748d16b5df1962d6134ccd970d44a99461c9b030c09302280210),(9,1074266406,20,0x1021c78f3ad5a64d8b125e34c4a343958a562559b2e3c5ce9caab5096a6670e2451385c9d3866fad3abcf8d12e8d91746094cbb2e83a24e8c1b5a24eaf3e35a1c6854b1a4e5c50f972d729b164cc1c4e13130e0da0e48b930e4e991424dd6655eed096e853a3661a913ad0e155e34d124e5d79f1f18b0e462c3a41890304b366ca9872e22a99c645123613948b1aaf7b6a144e1c069e9c3f6303d3e69a1c2a98b0e4e5c32d182968f0e3558b126cedab50d54bab12ecfc07da1639770372c7d61c1a313862ee4e8988b86270cbcf8f1c1d58b362a344ad1a5f1962ba985d9f363938f462cb8c0fc658a8361ab2e5b9126d38f462cea72e1c3583948b1aa254cb024c08b03080210),(9,37014,16,0x122443b1614d9b6f4f9dacccbba3c6c69ca459912356aab32ec0a12ab56a658b8d21878cb15d0c2f4f9e3874bd5af962fb49e1ef2c544f0bc3878f9daa972c59505c3c658b22e138342e58b4ba987bcb1694c27fccb15d4c2fcf9ee32c5a5f0bd3ef0f1c3a5ca522cc891aaaccbb93acc93b346e8956244c93562c509a7565cbab6ea383948b1a7264e8a12ccd9792a62d9ada658aa4e12cccb9b5a7428d1344c95605118b26c09302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(9,38934,24,0x40874e9d362c9deefb692387addb491c27b9ddb491c274f962ae8d39326c911a2c6932a8e0e36285893834648d26546a3838d4a117064d126e58aa70c9c2970f1e3d74b4685acaaa511709a666ca3324464991a5a8504d671aa9486c26599b94687362c50959666da9d62648950c1683324cc897461c9a814a0488a756ad54b66a5af32c691709e2ce0e38346599b5a2469d0a5eb478fa658b0ae1d32c585b0f9a658b184f1d0c16a1ca468b59b75a3ffe6588d843350ae0e1e34dcf9d666db962f44c95605118726c09302280410),(9,561174,24,0x40ab552c3ab22cb7cb1a57170967a7dc1c7068cab36296893a2c6a70e5c2c9916559b142d4c38a942871b6ab564d8d4d1c361cb1a971b0be3ee0e1e1c5d1870d48b1a566d58a16268992ac0a3024c0890971e3c59b41a946a44e955b4683528558b52a44ec93234b864b42847649a50e34d8b066a5ca12a11ea327068e5cd1c491170b834e0c9c6c78b353a19a9724d4a112b42cd0a365a9d2a51d1a36498d08f65952c2489b86971244dc271b1e2ce8d1b0cd4b926a51a9d2a464991a1518716a05281280808),(9,626694,8,0x4389162478ab54891ad4eb62c5ca150d1a2478cb950a1cd8f352a5ca164b66cddbb66b3225a3ee222e17c78b352ed4a113ee0d1c36628d4a5c206170b83072e694b840b84e5cb4d89393679c1a7070c166a5da942266cd9a959e1e396badb02e1df1b581709ff31b581709ed31b5b170bd3ef0f1ca4e891a2c6cc5132d48b52ed4a1d2b66cd96352b3224e0d1cb94b6c226e1de96113709f3da52e226e1d296d1370be3e78e527448d166a5da942a44d98b366a54ab69b122ef0f16394c8c282e17870a54aa9914170947070d1b30c48d4b366f798d2db184f527448d1b30d48bd3e59e9c6a5da942a764991a9ad2b36a0c2a3538f165438525b2acda830a4ccd3a5548d50284860a2e244ab16ab196e4da9126488d3b2e5d9b2d489da33568d6a7489936a0c0a9769912b372eddde55113708d3e7aff1bbee2384fdde256d13708d7c7cf1c237b7c6d509c2f469fffcc5b530bf3e7b8c6d6c9c2f46bd3ef0f1c6a44e9aa2e489936a0c281426f261d5cfb438d8f162a9cb940d12b34af19f0e3ef0e9c3d2e5d96246adcbb777a5444dc234f9ebfc6efb88e13f778a5b44dc235f1f3c708dedf1b54170bd1a7fff316d4c2fcf9ee31b5b170bd1af4fbc3c71c913b49d123464da8302a5d59ab469d6246ab922e4e9936a0c281424b49b2a0c09a265a914a35a9d2a9cb944e182a3161d004),(9,1052822,27,0x10e8489322ab93a62895322a548ace8f18a458d554b5569d1a154c5b38d0a944e17468c2d3a146d13254509665d00820cc933224e44d4b369b52ed489d2a168b18b669e14a489b85d1a24d4b986a742952324c8d404158f10ac52b128c98b),(9,1054742,8,0x438f1e3a55e9acd95024c77b9e30b84cef69e30b84eeea9e30b859917e79f9d3658fdab56999b246171e946970a1c56cd9b2ccd9130b4ec932b448d0c14793a74e9b176cac6f83692384c163f61e552b8da385e9f6a14e9c9439d1e7461d0a34566cd4e147c91ae4eb912e4c1936488a3261e1d06649991666c9cd9b4284e6518b4a343940a244541812768b192a44992314a8d4e193854e3d1930e5d010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(9,1053062,27,0x10e8554b565ad1eb449d1a15ac44d5a5ae14b87bf3e7876f962dab8691aae7cb063b26ccb5a3ce8d537eb6322a48d843572c7d68f5a746890b44c95665d00420cc933224e04d4b369b52ed489d2a169d9606095a9c9a7536c5cf160d2871a60618122324c8d21367526518b1294687240c168b18a942952324c8d404022b1eac52b128c98b),(9,1054982,23,0x10e859b3654c75a3d6851a24c1d8a964c7bfde320c2e16e5ad9a3e1968f5a7448d0b44a99401083336cc933224e24d9aa683930e489912768b19342fdf2a268984fb93649c9872744992314a8d40402271e9c3270a8c987),(9,1577222,15,0x43b366cb1811da976a1421560408983b6ad5a65023b62ed83042cc0818247a3c79b17bc6aa4fc2d48953a5c3479d1bbcaaa4fc2d89163c5e990f185c2902060b2875b3e6a48d32ac52b12acd8b89558d5a12dc89726c9393074c91accab4b7429d1b7460f1a25bcd29e2618c3ab9f2d1469540402272e9c3270a8c587),(9,8392854,27,0x43a1224c89355814a2546b93a60c8a952255660529161ce8f1834a6c58b35a7e534a713870065a1472d1eecfb42a50e9ca459d1e34aaad55a14ec5c6854a270ad3a14a8e74698143036c55556a7d5c0b83051ab87bb3ed0b1e1c50e512ae4ebb34e4c19142500820cc933224e44d9a9683528d48950a768b18b668674a489b85d1a24d4a186a742952324c8d404042b1eac52b128c98b),(9,8394774,24,0x1029d54b563c8b2aab64c2c50b874c96285c270b2e3c39d1a37532c69285c2e0d167070c8a0cb47ad12746856b1e3c95226cd6cb195657096be79e9f36f4e2d12347863b26cd98f3e45e5c79d1a143833d3e6d68f7a70e8d53663a6ad8b0a92361d315491b09c5c29d1a3c3b4cb1549c25831b5a3d69d1a242d13255814461c9b024c0890a342cb336489c363366d09d526958491c2e8d167870f5534a923863161c9c3126a5079d8a366a71ed4ea51a14a87b542cf9ad4a2385a953ae0e14943918734ccdb3244c8cdbb36ec3ef1a59170bb36c48933e9c38f2a16850b570f3936509392275c1c9235c1a32a05281280808),(9,8917014,18,0x102850b0c6c59b32e1cae248938628d4e1438f747958b36d0b281424e353a54d32b16ad4b8736571244dc2353850e3dc9d562cdb42aa048a38d8f16972dd1b153fbaa93c8c36cf8f943a48d461dd9b54285cb726d40a522c49a3244a4b651e75a8f418d492270b86949138dc235a9d2ae4c910a6db141cd8f06b51e831b2d4e954b7702f1c7dc1c6a74ac91a648856c19b143cacd8f2d66cb1a93af47c019a855e34f8f9438b3a3ce0e352854e91746dc19348c38b502940930224488762cba366aacbaa9c28f726ced12a6581160503ab16284a010c0c10),(9,8395014,20,0x408f46851a0ca9ba3668c1968589156336ed2bb35977c2489384d3936e4c095e38f926858e0f93419586870b5cda55124709ee25712470f1b4a92384f1cb8d8f343858d393649c98123684d65ad33248e12dad2a248e1e35a524709ca667513f0f7ad332384fc61cd8f343858d0f9235c89726c9393074cd26536eddbd37bda5489c225d183cbc73b367ccb4383e28d6a74d126858a91464c3a40c90284a766cd9531d68f5a146893a6e2a5931d36322830b878c64185c27075c6c79a1c2c1968f5a7448d0b44a99606118726c09302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(9,8917254,15,0x43b366031b31e832a984911b0d492278d85e9f7478e1ab553ac227e1c07f03d3e70d363c5994a3498b0e9584911b0b8aa99584709a2cf4e2f1c349066a51a853a5423020608c58f166d0a0e4c1140412147a7ce950c112c0a2c48902b42850a952ef74a488b84fb83470b469d4bcc247e1c07f03e3e71d1a3c599554ccc25874aa9992c27179f2d28d0e2ae4e9824452144041206081648d32acdab14ac48b892e5c99b41c987244e99557b29a558ac2e89167478d2f3ebc70d36294d0a12d5328c5873a3429c9b304a84ba17595def84912709f34d0b1c6571d1e6870d342c55c9d2829c9b24e4c113356ab1a12d55f747979f3429c9b24e4c19284569d8a5578e1a25010089c3270a8c587),(9,8460294,25,0x1022c49a9c7860f0d2d16244a939b129d3d69512170ced6998e1708e6c78b127260dd522d4a943a8c9a71e9c3070b246c589369b936e489d464d38f0c1e1a5a2c4895273ad5364ba2362878b127244dca348c98e4e3d3860e1548d50294181222448871eaa4281aac7c6d3ca170d6c6d996170965c7872d1a3dc9b3a90a240c16895556a3ae1eb831e1d76d9f7070d393ac4ab324ccd91274e9aa6518b260c3893a346e9aa6518b260c39d1a24e4d91464c38a31221c7aa90a06ab1e68f5a34ea42890305a256d5dbf1eaa428196851e36d9f727589534cc93336449d3a6a99462c9830e746891ba762dda54f871e3e72e5f7fdf0fb84e15e3479f38e8f1a727493936451930e2a9d5aa90a057276895461c9b936e48981280404),(9,536875158,27,0x43a15ab4890aab2e0c39d1a1425818287a52a8d6a5d5c685952b09512b87b0286171e0c38552345900820ccbb324cc893913a726a0d8a36245831ea4ca35aa1cd49227617265b1722d8a186c783162528d0e404042b1eac52b128c98b),(9,536877078,23,0x10e85ab5695475c1970f605071e1462448b3de58b2be1b67e89532284d95359356f32a891b0b838b852e1e7870660506897064c522c6900820ccdb324cc8939d39550a1626ad1aa049c28454184040453746dd127460d0a3d4a956a721d0a4021d1836f8f9e344194094a850835229d691554e334aa9384cc51a5451e6050db0222500860608128c587270c9c2a71e8c987),(9,537399318,15,0x10e45ab3dd54b2461326ad32b51db066c5db143c58959637a726dea7d11b0b72e5831fa0e895c2879c1c2a4650e7064d18566d01010ac52b122e056accab4b746dd0a7460f1a245274a9741d127460dbe3e68f50a12ef6f3369158686f324895848af1a66b953ee8d1b6c7891450254181518716115ab30245252aa4c891a151871640208270c9c2a72e8c587),(9,536940678,18,0x10e053a6ca3260d2872a146a2360cd8a16225d94e5d7efa9f48ec27db176c5030e88d83362878b4e747a50e34ac7ab14ac49b114e9b29122dcea9f4913b08e563cfba3ce4c981321d185625d1e146a74e563c5461cd8f360cd8a16225e42b14ac49b402020b972e04bb76d55aab552052944a985c7871f337eb564818a1f747991634cc8b32e3c22810284b3368c593),(9,537464838,7,0x4b97025aaad5ab4f9a56cd2b08d7e7cba40a50f322518b260c3ab5648503522ce893a3ce8c1a36114081426256ad599487461d0a3448f1494aa948bf6ccf944e15e34fba3625d18747891a15187164e5d008089c3270a3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(9,1610612886,8,0x50a10e853d57512470b62cd4a97b13ac4f767d60d383250e3536c4f767d60e383248d7668cab1eac52b126ca0b664c911974e9d3b73adcc707178d3e3e50e3536dcc707178e3e3e48d7068c9724466ceb2aa4e3708e1aac79b503119316a05281261010),(9,1610614806,10,0x1021c78f1e6485a246ce18b87060a3ed2aaa96447a963850c2e1396f0383865b9f2c1968f131d7065a3c60d0b6db9fa265b962ac0a0e3167bcb1699c266b26a9323c8c02428d6e7d70f2ae0e2e183833028e0c98a458d3336cc933225c9d3a6c09119caa429593f87cc289c2ecd9f38669d56050956ca69562b09660518122314a8d134d8116048c1a194eb30284645590a719a5549c2644c51a558146044630304a3161c9c3270a9c797464c390a1421d0b165d1b35366a70a3e48d32a04940ecc99222a06283080808),(129,126,8,0x50a142bd7b171b1e6a74cb43858aeb9a892385b166a54bc7af69b1e6468b596a758992accd8f665c99424465cb9335c9d332a73a3c6978e1a6d3971f3675549c6978470d993673c3c75c1938bc72f1a3c5a818a05281261010),(129,366,4,0x11e850a16edb16e54f9abf51b966e54fb93a64c5336cc992233e7cfb976fdd5aa449936d0b153d464a91266a916a54e8b1c368dca5ae6a248e1247aa9d22dc9b72cdca9f9b3a7d26e4eb123e7a60e1b3a7d16e4ea913f3068e7878eb42cd0a9c4830a17a142857af5eddbb8e0e3a3c69c9d33254897264daf1cbc6af167cb15b76d78b3f59d1e6458d55727589532ccd9330488d7aed0b1598bc72f1a7ebb42cd0a9c4830a272e3d010),(129,65898,2,0x479f3e7dabf6d5a91264e9e5d7961c191296d52870585b9527589362c52ec95224cd870624995a24eac3830f1b946950a1c345d4694a9b1d5f694470b830648d16245d99366a72e9fb5522876116b068c1c88512a4f8d56247a8b122f4cbf36f0f1d3851b966e55b933e5ebd7af6afdb66c48993a79b5e6870a449595cb181615e345ce14b870cbb458913361c18a265a913ad0e143c6e91a6448b15273164a96a6d7da309c2e0c1913254897664d9aacdabe5748b19849b42a50b22242a53e353851e92a44bd32fcdbc3c74e0c5e3978d5e2cfa72e3d004),(129,33070,4,0x11e850a1519567478d15636ea383869b9f32dca96a66cc3326488c6a542b52bb54ebe38ccd9a6e7cf352a449b25d7286762489d85a152271d1815436cea48ec245d0a7461f1c3c6a851bdb3cc289617870f2e7429d1e34dcfb33664c372acc893243a8506371b1e7274c986871a1522dc9b6245920c285e857a152a56a15ecbec2a91385f61548bc2fb0aa4561142c4bc3ac4cb3367dd1a3078e261c90615224c9272e98b242819010),(129,98350,4,0x47912244c8d3272ab6a4cab36dc9b6242dd1a3cd0a1c2c36da9b76db9f2634d4cb76db9f26e0d1cb76e9ba2469b953f6eeb83869b9f6e5498d7275c91332cddbb6dcf93996ead26449a1628dcabe3c7eeb73edca937245c9d38a4699566d51a1638c0a131ab54917644d127560d6e7cc155c28f2c383aad1a76eddc56e8539126244d52344b830705b63c689487261c893664eb1b76d5c8bce0e3a3c6150e1522ea91ae4eaa1c29c98137e43930e449d6c7891a1776eac1a71c9d36648b73edc9b72a59214185e457995a456eb4b922b0927468c1e38552144c5939714987241819008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(129,98602,2,0x478d12344bb7b2a94382c2a851a3b7560d7874e373e307363cdcab726d89142c5ebd6af5abda94ec59b99748a2666118f8e3b3668fa2149871e2a509a22498b272e19004),(129,33084,1,0x11e8508d428d16579c1c6e7dd1e746cd192b45a5f7879e1d38dcfb33665b9526607362c50952a14295dbee4d99aa75b9f6c78d186a54a16651acdb96ac5ba147dd1e3151a6b9b2a2585c183954e946254c8e356edd0b6add0a34605996e7db956c50b53364a850a566a9d666cd18626589528dcb33244d089225e850af5e857b2e1f6144c1c36bec289e17a344ba3c69e1c3ae1f615481c35bec2a961762c4bc3cf0e9c7468dbfdb17d54f09e7a75d9b327cc1526d8b14255ebd7a14e9509cb0000000000000c00318d18ec5ba14d0e1834d8f353a6ca50b6e337d8552c2f4e9c36fe5ab16e853d3875d1b3461b1e6c5091f4c398992c56bd7a142d38b4a9d8b14f0e9c36ff27d8513c2f0e1d766cd186c78a55a0e2d2a0000000000000c00c6f46bc182c51c30c8d363c7599b6c5091f4c398992cc4a9342248a72e19010),(129,98364,1,0x11e448917ab3a246af5e7eaa4dcfb0695846bb322cdbc3a7ce53746e9137448d163138f2e1c30557af5ecd970cf17d8553c38bec289e128e8f1234f4e183b29d9a9629d8b367e8992a4e5489129659baecf9b7874e291a2c6183561c5e54fe6291af061d566c59f3862ccb562cdd366c8913746cc1a154d9ca54ac58a3748d136c48f4aa6a99b224689cb362948b329871642444869122446bd6ef383865d1b356ee79830ac2f0e1b7468f373edcab7265ab5eacf0a1c746895bbd7560d7874e1bb6a85ba3669b956e4db9f2cb8f0e3030546ad5a8b2b365d1836d4e9a2b6ecb4b2f0c1c3a69b9f666db95265094890e2ccd5a34ebe3ee8d9a7870c0c90e2ccb562cdbe3ef0e9c7468c2e1828f48912aedd6e7cab838e4d9a3134e8c9132ddb6e7c9b93ae0d1c317eddde2dadf670b83071b9534dc99f5c7a69d192cd8a523548b323a8dbbaa46b93a6d48b6e7ccb72adc99642444a70c5d008),(129,98604,1,0x11e3448d12ed1a77bfe35c94c2e4c1a3666a913b7560d7874e3624dc9b73e307363cdca942c5ebd7af66ccc7a7268c7a3449db2d6559718d6fb0ae17878e181d2c5141379e9c7e78ebb16ecd1b3f44cb122549cc895ebda9ca9d8b146e91a6c4899f6854a1cbd7965c7f76e6523ec1985b12764cc157664d94a95e9136c48a3d2af4cad127469a3f56bd5af664bb166de1826f46a112f4c913e76fb57f6747d854cc3a3ec2a6e11ba64facae17448d18422589336c4c913f7ef696aa60386bb12645e18346de999a25e8d7a7ce95af56bbfb4f0c3324ecd1b62649913ef0eb42a50e0c896a55a71752c185e15224cbc386059baef8fd226f8e1a6c4a70a18d8a1e4c38b272e19004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(129,8487178,2,0x112246891ad5a716af66fb0719873a5f60ec235c91644dc89762cfb93a6cc9825954b1c1616448d5a716af56fb0b1986ba5f616c235c91764dc89542cfb93a6cc98444951a1569c5abb752951af8fb93a6cc986c49f1a5c28f5dbafed5a444853c30ecd1b327da15787560d7878e1628386058916245b5b5cf286617870f5e757acf15bed1385d8b127cdd832f0c3c3a736b9a50cc3b5cf28661dae50d330dd5a861385d8b127cdf1b5ca1984cf9b5ca1984c79b5ca1984ebc3878d152898b2224346261c885270a19004),(129,8487192,1,0x479b166c9b365c427449d0a34f0e1836ad6597860e2e1c2a92c4c3aa1c2d4c91b6a51893222d65e7a7d3165c2971e1cf4e3122646153b66cadb375c5d84e893a147dd1e3456ae92aa68d86a162af0a3c3cb071c3030d91b3668d57109d0a7448d3c38509b884e893a14f4fba3c69e9c2a60dd9716de9f397af262c3a5ab177ade4fb0995849d2fb06978697d830bc230596a8d0a262c39d12147e5ab16e851eb6aeca4d2c6c365289a5e1b294cd2f0932ce893c18a870a16f4fbc3c70d18952a153664c90e34aa932664c9262cb8f0eb9756614361bab58c2b0dd5a861584a165c3865ee2cacd2b0ffc5d5958461698b060e7a7ce3a3ce8c3a2468542a6cc992bd79e9c3f7df9f3d4993326493165c7875ebdff19d28e1764cb3a24e8c1c767dd1e5438d0a166eddebc98716be78dbd3ec49b528f4e1522765aab54c491a5615c3131624b8f0e5b7df9f9c7970e196d9e34c498384931224de9c7a7de953a6852d952ae427448c2e3c6875749a6158570e152aeae934ac22960e3832f5ebc98b0e7260d5f3cf4e3d3ef4ab92274dc916646c5b376ecd6b65e182830e1f3765c5b7a7ce5ebc98b0e853160cb78bec264e12753ec1c5e1a9f60c2f08c1698b0e254d993744851f84e893a147addb673aca9338bc239d0a244de0c16f4fbc3c70d18952a15cb6b54c270db5a861384a0ce2cace270ffc5b5938463d3e71d184c59d1e2438d4b150a532bd7cf3b3e4d3161d7af262c3af546850b7fc67525853161c71d1e767dd18764cd12562859b3a56cdb676eccab751a147a55e9c3e39d1e7428c322c689133b2a542b37261c5a30eba3098b3a3c4871a9628da916362d3b76dfca7c39d0a3cf4e9f344a542959e35aa9614c59d1e1c48d4b14e4e9ba24d48b2aa46994244486851a146b326cd1b2e34b1858ec2f0a3c1872d1e304cdaa342cecdbb55cdde2b7d92b0bb167cdd834f0c145c78e0cb57ade2fb0995849d2fb07178697d830bc23059fd2c58e2b0d94ac717845bd3ef0a3c1870c5cb9adaea8661b6b50c2b0bb167ca0ce2cace2b0ffc5b5958467fc674a585d9316f4f9c7260ddcb7d52eb05e116f8fb93661b145c31f1c3d6ee716bec998463a30f4e1f644d50b746dd1e3474c962494aa122385251a844a70c15002),(2147483649,142639126,24,0x17e0556b4d993ad2bad1654ac229f1a7c38b474e1c3030a55814604981121356cb562e752eac48e370927c69f161d1d3870c0c28d503140a5025010107a0566d4d993ab279d16549c225e997a34ac74e1c2830c598146049811213974b562e6d1e6c44e370917a65e951b1d3870a0c30e503140a502501010fcf1d)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(2147483649,142639378,18,0x5f8155ad973738d31655c2728931264295606181460448474e1e5ab173ae5cbb776b1850ec30f1b144cec24d48b32d8b250e35a912a60a3e383aeddbb41e187850e192ab468c121510a4419103404011e8172aa5b2a68de6469916273460b12f4c870af4abd1a71818605181121397474e1e5ab17344ad1a1460e4429106440d01004fcf1d),(2147483649,142704912,1,0x42850af5e870ef5fa3c699a23e142148bd32e8c3d2ad8a1d382c3b22668b6d72450d85d1a6c58f5fbd71b142d362de876569923e126a859a4c583a122264de8764e9962e1269839654685a122844857a65e957a34e2e187571e1c485069b3565ebd0a1498b9d73183e1464c3bd2a6550b242a145939d53985e1464c5bd325530724b850634587557851e953831f9e3b56cd32b2a9b84c95a355a59710b29d8513c2199123460b147e79e9c462d18726f4cbd2a746a122844a10a0d002),(22,2537,12,0x152a41a8c2151dd6553430b72e4ee5caa06158570e3ca46b93ae0d1914619122c258912a420c9a8c4ab120648c295459136440d12a0c28d259540a270967878abc3ae0d383260822242909112b072c1a71214),(22,66025,14,0x10a241932e4cbaebcfd32e6d895624cc8f1b364cdaebcfd52e75895624cc8f579de71a5e1664cdaf1e3459195468cc687148d32c8b15644cd51a331a1c2a4d49952345a12224a54a92a0c962648d15265091122d91a2ac8996587160d4850612a54a0c962648c4a331a1c5234cb42a51b4f6e7cbae3cb87ac1a90a0c424449626a8d2a168890a),(22,524777,28,0x44a34abc9972978e1e366cc5e387ce9e3978f1a2cfcddb5c173708daa74bd03088512685908922d0ab420520c993518956240c8b230a55194c8d105264592a0c28b5a575b9f2ce0d177874ab83260822242909112b072c1a90a0c),(22,33554921,26,0x10a24ca4d0b342070a419352a312a4161c1a46830a951b5e6e7cb952ce8f383860821222521418a872a162a8d4b9326577c7eb171a38f57d73c17470976854e503090614645908922c89b22088512),(22,2147484137,25,0x106954af61a1c6468b376c58bd03090614625510a24c49b1204614a95459136440d0e2512652a4d0b105468714a0c29526751c1c6e54b9626e4db83460824283111214a46a91684889),(22,10473,10,0x14a941a4c224818a04186850b09624499099064d2624d89032468304244848302521418a872a1069112),(22,526569,12,0x54a906a30852052810619122c258912a424caa0c111220848c8302960e12b06ac1071214),(22,2099433,10,0x52a50693089206281061a142c258912642649a9064b1324482c38368304244848302521418a872a1069112),(22,33556713,12,0x54a95184283204a81028c3224598912a424caa0c10912088948302960e12b06ac1071214),(22,268437737,9,0x51a30a8b089206281061a142a29912264264a852a8b226c881a243a8304448848302921418a46a91065091),(22,2147485929,12,0x54a906a30852052810619122c258912a424caa0c11122120c0a583909112b06ac1071214),(22,100663529,12,0x54a906a30852052810619122c258912a424caa0c111220848c8302960e12b06ac1071214),(22,2181038313,10,0x52a50693089206281061a142c2589126424cca0c10912090a48303150e12a85aa1069112),(22,10601,26,0x42a352cd89d9e16547611ce8f1c375f6d73c29c25d8953340c24185191642248b226c881289329342cd081c290695462549d2a966cb6e35cd6430973a6df1e7060e313259895624c811a0c2a51c9640c270932ce8f3838e0c982084889485062a1c8890a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(22,67945,28,0x112bd7ae9e62f1cbc68f0e4cfd183328deb549112147ec38306aebc3af8f9ebae4ebb3e6c98e52344999ab63dda5ae74ae6e124bc731266579f0e3c6a11354e912ed0b342a527cf4f51b966e55b932e1cfc98352ad77a7cec7bb6ec1a726dc983adcf872e59895624c899aad63dda52ac38306910a24dcb372665b9f0e5cacd3a848891eb072c1a90a0c),(22,526697,28,0x1128d299266d77a7ea973a6474a9d5df1fac5cf1a5bae161c6e13b5e3975e1c78e1b40c221449a1642248b42ad08148326a312ac4819230a5546459910344a830a365b550289c26dc1a7874ab83260822242909112b072c1a90a0c),(22,2099561,26,0x10a6449949a1668406943942954a12560d4225c193070b116152f36a6dc9ba365cfba3c59c1c3126a59b36db606e1cbad1e7dd1e3076e3a30e8f1b624cb2c38350896264890485062a1c2a8d4992664d9bc6153476178787bd3ee4d9d386474c9d5df1fac5cf1c5db6151c6e13d5db975e1d79f1e386d0309061442248b22cc89b22088512),(22,33556841,16,0x10a252a4c20d4616553430b72e55b5e6e7cbac1cf0f1c1261891265aa5460daf373e5dd1e30c48952d61c1838a871a194a62a1c906343869a16282a544a8b0e0ca2d0ab02251916644c72214c8d12),(22,268437865,16,0x106151a2c2252616553430b72e599d67479b962ee8d9a1861a142a4e95260ceab93adca97726cc3428589d87060d291a6455195462536ae4e9bb56f8d99550c240014100000000018db8730b87bd3a7cf5ae36cd54309e7261c9d365d91618d0a151ca46a214c8d19644c909934a152894db3a3c6ecdbe35696430a000604000000000636e1cc2d1ef8f1f3b678d73590c275d187478d9718d0a16543851aa8c8b302849895624c6a112c4c91),(22,2147486057,12,0x152a41a8c2151dd6553430b72e4ee3caa06158570e3ce0d291ae4e9914619122c258912a420c9a8c4ab120648c295459136440d12a0c28d259540a270967879c1a2af0eb83260822242909112b072c1a71214),(22,33620329,26,0x10abd7ae9e52f1cbc5af1a3c3953f522589d7a5475e1c5ba367d60d1eb073a3c6061c9cba3deb16d78b746cc342a7179f0e3c7563c906142ec8b32264a7cf9e9e9372cdc9b72a5c38d3f32258ad7a9476e1c9ba367da152ed0b3a3c60a1cacda3deb16db93746cc2c1a71b9f0e5cb4e3c90a0c1ea872a168890a),(22,2147549545,28,0x1120d1a33214a64689525469112143948b5234c93130a949a4a8d0b626498aaedd9932f5d3c992bc68b62647939bb6b9ae6e11b54eb3265c3a2144908922d0b342a520c9935214a6468952546911214598936254c8b230a55194c8d1352645929ebd58b1f3d3d1a2dca935264b8bab75b5aa7e12b34eab163c3a2242909112b072c1a90a0c),(22,2621801,14,0x10a241a32a62ee1c6993b0dfdad6973b0977a7cedfdab7173b097767dc9d363df1e7060e322c6948d522cc89932e4ca977f6c1738dc25d79f7479c9d6458d9a323c6cd93326dfdb05ce2f0975e7de1e726da163a70c8f56b7044e34bc2e4c9d36bc78d1740c2112460d894a4599687191a60604b22cc08902952a322c4161c485160d184a952896ad36bd71f9d3e5cc2c386d71e18d0a1620a8d2224a858a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(22,34079081,28,0x449f3e7a7a8dcb372a5c38b3f2a14aa8c8b32202c91aacda3dea995cb207e170608372aa859a6e7c3972d38f2224287ac1cb068ca5464ca972a5f1858da384daf3e6878e1b326cdaf54baf3e7478ec2944d2f0ca9dc6d8528e13c6978e1e345d0308449144289342cd0ab42090614),(22,268960105,25,0x41a90a949a52d6b93a6efdf6c5cf7def739b857877c78fdfaf803b9307aa977a7cedf8f803b9305dd1e767dc9d363cb2a1c3550b342a55a95356af1e35c9d1c6c5cb92b6571858a1b8473b3e3dc9d1a6fbe3050bc2ecd8b6458d5030885124830a312ac4811852a551a92e6b93a6efdfac5cf7def739d857877c78fdfaf803b93079a977a7cedf8f803b9305dd1e767dc9d363d20c28c8b151cc881a2512652a4d0b105468714a0c2955b7ee98aa8613e55c9d2ce4db83460824283111214a46a91684889),(22,2148008297,28,0x44a34aba7932978e1b3178e5e3458f0ede6edae0b9b846d53a1cba21540c12685908922d0ab420524c193518956240c91172a15194c8d10526490ba0c2cbb562cdb834f0eb83260822242909112b072c1a90a0c),(22,100663657,16,0x44a951841854d85954d0c24e9bb562cdb73edc9971424c3224598912b627cd9f3aab59edc3972a8488a1624fdd6b7a3b70e58bb12256ab58edc3972b56a476e1cb17625489f1ef0f2c1cf0eac1a60e0c99320d1855d387bb73bda74cdc2dc3bf3678fde9fb6af3a3e10e7bbd674cec2dc3bf36fcf1f3a5ee2e3cb4e8f14c8913522c4d2624d81222d0b342a386a418d0e14),(22,2181038441,26,0x10a24ca4d0b342070a419352a312a4161c1a46830a951b53746db932e54b3a3ce0e182084889485062a1ca858aa352e4c995ee353a56b171a38f57d73c17470976854e503090614645908922c89b22088512),(22,26729,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(22,534633,12,0x152a41a8c214814a04186448b096244a9095064d4625589032468304244848302511214b072c1071214),(22,4204649,8,0x41851145030c0814955161c6440d2428b070c254a931264151a4448511a346144a2d0a945030532244c8293284889),(22,33564777,26,0x429942950a94aa312a4d0893860b116106409314aa36bfc66dac86137c5cb207e11ff713ac8616e1cfb8305df1e38c4a96624d089224121418a872a102aa5190a10891140c114830a322cc89b22088512),(22,67119209,12,0x152a41a8c214814a04186448b096244a9095064d2624d89032468304244848302511214b072c1071214),(22,2147493993,10,0x14a941a4c224818a04186850b09624499099064d2624d89032468304244848302521418a872a1069112),(22,34080873,12,0x54a95184283204a81028c3224598912a424caa0c10912088948302960e12b06ac1071214),(22,268961897,25,0x106a42a53150e5420d0a90a281810885124830a312ac4811990a5546459910344a8309060822242921418a46a91084889),(22,2148010089,12,0x54a906a30852052810619122c258912a424caa0c111220848c8302960e12b06ac1071214),(22,35653737,10,0x14a941a4c224818a04186850b0962449909926a41a572e53ba7757430e00e5d68f7c7ceba367ae5e6d81b872eb479f3ae8dba3c60b31264482c38368304244848302521418a872a1069112),(22,69208169,28,0x44a5068cc52354883226428a060421124510a24d0b3420524caa0c2418208890a583909112b06ac1090a0c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(22,2149582953,10,0x52a50693089206281061a142c258912642650612508962648909351c107070cc8126121418a872a1069112),(22,100665449,28,0x1128d290a28181088512685908922d0ab420524caa0c2418208890a583909112b06ac1090a0c),(22,301992041,10,0x14a941a4c224818a04186850b09624499099260d0a5518952662936bfabad2c8613bdf0d2c8613fc66dac861fb8cd64309f365e9dfe35b9d4309d9c3df1f2ee8d9e6d7efad1e77eee89d6c2dc39f746cbba3c60b312ac499022368304244848302521418a872a1069112),(22,2181040233,12,0x54a95184283204a81028c3224598912a424caa0c10912088948302960e12b06ac1071214),(22,2415921257,9,0x51a30a8b089206281061a142a29912264264a852a8b226c881a243a8304448848302921418a46a91065091),(22,369098857,12,0x1064c99541c18a55d3879fef739a5e1ef59d62f0bf3c77dce758dc2fcf3f3a6cfdfd5d58b1f0dcf3a58f84f1dcdb58d1f0dcf3668f84f6b9bad8f84e9b6e7c397a71d7872eacd8f2cc4ab1264111214b070b1b26154a8ae7a70f4cb9bafef73aa5e1eed9d62f0bf3c77dce7595c2fcf3f3a6cfdfb5d58b1f0daf3a58f84f1dcdb5951f0dcf36a8f84f676bad8f84e9b5e7c3c76e1cb8f2cc4995b0c0c1024b072a142d60d104654a8541c18a35d3879fef73aa5e1eed9ce2f0bf3c77dce754ec2fcf3f3a6cfdfb5d38b1f0daf3a58f84f1dcdb54e1f0e6f36a8f84f676bad8f84e9b6e7c397a71d7872eacd8f6458ab2264090e52345d06120c10444854a583948b50284212225214),(22,2248147049,12,0x54a906a30852052810619122c258912a424caa0c111220848c8302960e12b06ac1071214),(8201,4790,31,0x4d970ead1b08043030c091028ccbb3224cdd163610086061814204519316f4e3d32f4a9d872a5ca7668d8880aab567e78ba60d48b3b36c891a21428332445418404040a26bc72d3abc58f),(8201,6710,23,0x43a13e6d9a8dcb3028f4e187a65b953a7ecdd7355814307e89532b4e8f666d00820cc933224e6cf9cfcf1fa54eb30284500821468d47a70ca010c0a10a8c085528469d1acedd1a3cc0a107a64db522dcf952518b0e3a9c323269c787),(8201,528950,31,0x4db1610082145891a956d3f3748d3f3c5d8122cc08b0288041030f4e3d32f4a9d86bc5af0eb4e8f),(8201,70310,17,0x439b4d8b7bf4db123c59e9f32d4a97635efcfa762c987a71a9424ac53e3438f166a5de9f2ae4c9b3b6eed3b77eec8b021c1838bc72b1478d172a6579f566d69d1e2e5cbbf6955a506041ead5a7063d48b1a664978e3eccb8a5a747b3368c593),(8201,594470,31,0x4d8f0eccf8f51a240852a2608d8a160c39f9e30fcd8b2f2eacf9759a24081b7994387c3182260c5850e7e78a3f2e6d18b0ef4e3122f4cbd2a761af16bc38f),(8201,536871606,12,0x1025cf9f5ab3024523163eb8f2c38b830e15229b024c0898a74d81222acd8a464c590973a826a0d8916288082830b0e0616a052c1c2168f),(8201,536873526,12,0x4f9f4e9d38162c3b326961c5060430204889b9d4e9b29ce851a60408927e6cf372c9c3173e8c9878122c5ca759706a4589b022c09145c78d0aa71e7d46e55b963e5d18726c093022c0a18587082c103968f),(8201,537395766,7,0x4d9f2e056acc09145c7a3165c1880a582070c993a64ea1428327469b1624453975e7ca1e38a0c0a4e1901010bc72d183d18b),(8201,537461286,12,0x4f9e8c58780b042c083968f),(8201,37046,8,0x50a10e6d0634ea97726ccb52a50ea9122d99324466cba2c6854a7cb6c248e17a7dd1a36d4b9624f4e3528548d37245c9b328c98b5028ea81261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(8201,38966,24,0x40a7266d5a96a47fe65895845360c79c1a6e7d99b2c5dc1c7a54e99ab75ad9666cb9ca264aad3a25814461c9b024c08909b0e859666c95aa1e6b5288e16a54a38386999b6648893a2c69d4a7cb6c248e17468d967a71a9424d4b95228c987a342bbd3eccb92461c9bd2ae48995028ea020a0488),(8201,561206,25,0x10e6d76f02448b5ff9962be13ce0d0a726d81260518113042a506c4aa9128808082c5de9f7a71e953aa448b93365d096e4d9150605202074440ab56ec8bb5953e34f871e3e29a1638c0c270c5d8122944ad5ad75b9f2c9c317605189560488905a75488128c587),(8201,39206,17,0x4087358d0a15266111c4c2983167a70c126a5da942b429b93754bbd3851c987a54c9d6376850bb4d8552449c2e8d1b6e5cf9230d0a1c2b42853bb75977c6a92384d1f38d8b352a5d20628e4d927260cad3a243d08eccba40c51992461c984890e9a72e1ea55a95de9f38759972cc4aa30e4d81860483302880210),(8201,561446,25,0x4d970e854976bff316cac27af522ce8f1a60485144010839301dc91375dbd4a880804bcbaf2a34287360d548b63c52f3b357cf1b2c5d18716f4fbd38f4a9d8702ad5bb76b467c38f1f6049a1638c0c270c5ca512b12aa72e198146254890a1425d064aa30e2ce8d121490314726cc509742c326858e5cadc6ae248e12ed0ab42c71d1e34485240c51c9b72608a020103ad3aa4589),(8201,626726,28,0x13604394ba53e3478756ad5993a3448b9eab75b9f2f50a96bb76b5665df0fb8961746dc183448baa7c39f1a3c7ccb42ad0b14155a54e14793974c393164850307bb76cd9b4c8977a3ee2385f1e3446a16685158a461cc2b367caa9322c259bb0eed9b4c8971bbee2385f1e3446b966e5cfa8141d0042a6d499506148b10264c9b366f5e5d6aab62e49e14461d0040c5873d3e6dc1a787940a30c48bd2a2c42d12f4c9d),(8201,536875190,19,0x12e5ad1e26849973e7d8aad4ab028ccb987665d9a3e3852d1e2500820cc933226d18b),(8201,536877110,7,0x4d814e9b024469d660508d6a7627c8ea66d22b08a1cfcf997468d9e6051811606094f6e7e30e2c9c31721428589d3ec3e387dd1b3d28728146892932454184040409a75e9d3815ef4e7428d7f336aa585b147468f1510c08115e393862458daf3eb44a72e3d193),(8201,537399350,7,0x49972e5c9a14195eba66d22b09e2ce8d1222a0c1936bcfa72ebc70a4e190101e225c09f2e7d6acfcf17ad59f9e2ec0a30224a316ad5981424b8f262c9cb863e6c710502052d1e2518b),(8201,536875430,19,0x12e5ad123e8556a56b564d2d70a5c3c71e0d6ac4fffccb1670ad123dd9f32d0e1e685691a2cc0c14401199720cc933226d18b),(8201,536940710,9,0x10e5cf97639a18289c26140814ecd3322eccb32e7cd93b722dd3a74e75f53e89d8473a3c488973e60d2932acda326ac529102d68f),(8201,536877350,23,0x43a15224fb4d8f52343db9f0c5acdae35cb16709a32c0c14b33db9f5a3c4d1325599b401083324cc8939b02253604981128427d29cca73a1469f9b3c49b963f4994aad42ab52a45d1828e8f0a344a3161c808044e184a3269c787),(8201,537399590,7,0x12e5cb555a83a31488167449d1e346d79f4e5d3865e3850f973e5cf8112d587c70f56747a916356ab3f2ef8b3e3879d9a32c0c3024c0894215ab3f3c5d93a344a3164040256815981220513165c793974c1031f363852d1e2518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(8201,536942630,18,0x439b029d3b121d0a3564c393244db29cbab5fbe67d23b09f746dd1828287487429d183c6a7363d187164e18b84b4eed32b0f8e167e5cf1f373a9ce7478da72e1a50e34a052932a0c2008204d7a74ebc099b551130c87260cb4281225e6871b1e28802082a44daf1c9c3165e7d6894e5c7878f1ecd7aad8a16a254cb322ccd865a247b32e8c393),(8201,537464870,7,0x49972e2469726f7f95cd9585b123d49d1234a0c1936bcfa72e58a2f1c29386401078897027cb9f5ab32746891eacc9d1a24fcf178c58f9b4c18704502052d1e2518b),(8201,536907926,16,0x48910ec55b55599736c0914a2558913366b332ec0a11ab56b658b4c8d84379962ca9878cb1657c2f8f9c3c5ca512ac4899acccbba3ccc8bb326e9166448d2d0a4d58b14269c9aad6db73eccdb72c5e8992ab42b0282518b26c09302261008),(8201,536909846,18,0x1021cda1618d0a7639aa5491c2d0b1c5028db52e50a9a52648a830269d7634e857d69992470bb347d38628e4c1b3259295229cbad12143c7a142cdab879c1c5029c1a32ccd9430cc8ad1215997461c9889155ac3ad4ef9b6e7cf270cdcb07664cb9560518115a144b03080410),(8201,537432086,24,0x4093266c8ab52d79962c8b84f162eacdb83429187a2542b8382ccd56b0ed474d96352a3611c1a91634acdab142eb270cdcb23161cbd1325568512c0a3024c08909b2e8d0b31e8327469b162418db52e50ab18f419269438d5ae584911b0e8e2488d84e7352489d8471bbcfcfba36e0e4a1c69b1e2c483352ed4a15236ad328ed8bb60c5ae143c4a8506579d9f6c78b1424e489b7071c1a328c38b50282a020a0488),(8201,537497606,4,0x1361c58f223da644ab5ed1c5d21b0e8fb890d84f9ca985d23b0d4fb091d84fe953891d84e0e25e65730361d32b971b0be3e73ccaa617c2f8fbe3839d123c6af373f50e261cd8f16566cb9856292140ca4c95172a52e912dd1b3078d462c3ab56accacb1237b871748ac3c3ee245613e7265d448ec333ea247613fc4ce247613838cde6e7da1c2ae8dba306891728aa95c7872fbf3ed8b94746dd18246a30e2caab56b57df9f3771e1c305ca322518b0ead5acb123e65728561e32b972b0be3e73cca65d4c2f8fbe3838cd8a2d48996870a972948b3a24e8dba3068f0aad2a70a3c9cba428987262c1918b0e261c88f224d68d51bbe3e7071eb57b471748ac3a3ee245613e72661748ec333ec247613fa4ce24761383897995cc15874cae5cac2f8f9cf329985f0be3ef8e0e6c48f527448d1632acd8a4a54ba40c6121416b44a50e15008),(268435465,17830038,31,0x17252a872e5bf1e6d4092620552652a9b022acd8a4020812464c5be349833e2cf871e92a61cb96fc79b502898813458c9a6c092b3625008204519316f4ca50af4abd1af0f1d),(268435465,17831958,31,0x1723260d4994a542900820491930ef8d3e2cf871e8a942d163254894020811464c3bd32f4abd1af0f1d),(268435465,537923734,26,0x172440ad4e5ff95c795847a3164dd1b2ee8910154274ba7fed52e9612e8c98b746c7ba144901010f8fa60cf8b3e1c7a03820e0418),(268435465,537925654,24,0x5ebd7a3c7876ad33364970a26187c64c183c36e4db872e7cb0e80e08381069e1e),(268435465,537923974,4,0x58b942c50874e77fb54ba5847ba14f87560cf8f9716cc99132e8dbe2c48f1abd7a3260c58743b72e5cba15b7c9f589c25999722e890a123cf93a34edd39d7a7360c587ca1ce85173e488a3262e843a54ef464c1872b1eecf972c2d99322e891b7064d3c3c61010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(268435465,537925894,19,0x478f1e026bd6950a7860f5234c8916b96970a6049c1a30b8f0e203d2040c1685ab4f0f18b3c658b286132e0c1a401199b20cc933225d187),(268435465,538448134,15,0x43b572f409d7a3c56e54b965e352050c10fb833287382060d5ab3dd54b27e19235f1f32f871a7860f2b14ac4ab362e25cb1425ba14e8d927c7df167c38d1ead7af4ede658a1308a347e30e2cf0f184e5d010089c3270a8c587),(268435465,1610616982,8,0x50a1525d0b6ca6f5ca488b842f34a489b846ab1e58db8344919316a051522e0ca81262858a1621d54b4c9185d9b5429489166999324648bc3051010),(268435465,1610618902,8,0x50a162858874f6d54491c2d8b352a5e7ff552791847bb3f287491ae8539126c39a664c9192252854a152df5cb692384db8345999324a04b832548bc2861010),(268435465,1611141142,8,0x142c50b1425cb746c5554b4c9185d9b54285cb726d40a522c4923444c94a0c65d0651edc7b5f491170af1a14fab363e3b60cd4297461cb1270685a814548b832a04bc2861010),(268435465,1610682502,27,0x10ead580965cbb3fe34b22e1767dd9a323c55896b47a8146949912344240815e182926ccb5028c0880a62a50a3425cad625a6cb1a9a1b08e1ea051a0cd0b20085141810268992acc93322ccb939172a5489129d3eb9491170f34a489b84692234db126a44b860a58ab834e0c989a969b522d4bb42c542d962b5a852a464991af0c14401042b1eac52b128c98b),(268435465,1611206662,15,0x10e45c8912a54b775af8c2e15e3978d6e5cf962a182b834e0c98b36aaa5a648c268cbc305159b401042b14ac48b8972ad69a5595130962a62448b162bdd6be5138578e5e35d9b3e68c8a12d0b342af0c144e5d008089c3270a8c587)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31)
end Cert26
namespace Cert26
open Q6TwoAxis.Pair26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = (labels26 ++ Extra.labels26) ∧
    (labels26 ++ Extra.labels26).all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ (labels26 ++ Extra.labels26)) :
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
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 28) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 28 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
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

theorem massPair (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
theorem reject (u : Nat) (x : X) (hu : u = 13) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ labels26 ++ Extra.labels26) (G : N ≃ W)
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
  case isFalse => contradiction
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
        split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega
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
namespace Cert26
def tips (m : Nat) := (bits m).filter fun i => deg m i == 1
def donors : List Nat := [6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075, 9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555, 11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619]
def route (p : Nat × Nat × Nat × Nat) : Bool :=
  let (m,a,t,r) := p
  if a = 0 then (tips m).length < 4
  else donors.contains a && CheckMap t m a && CheckMap r a m && InvMap t r
def rm0 : List (Nat × Nat × Nat × Nat) := [(1434000767392507593,14059830324736848075,0x418c38459c7949acba4dbcfb00882804986908a8aa0cb8eb51cd3c55dd7d59edbe5dfdff10c92c14d96d18e9ae1cf9ef,0x41461cc34e3c45565dc75e7d00420c824a2c04524d865a6d49669ecb6ebe4d76dfcf7eff08628e8a6aae0c72cf8e7aef),(2695026529826592393,9917834937763153035,0x9459048418009c79868c3882b4db0ca49a08bcfb8eacba8ad55d14c51c10dd7d96cd3c92f5df1ce59e18fdff9eedbe9a,0x1c53cd0c12c95d57dd4d16d99e5bed8e1ae9df5ffdcf1ef918438c08028859479c4906989a4bac8a0aa8db4fbccb0eb8),(3847912849792923273,14059830324736848075,0xf1cd14f5dd55b0c904b4d945f9ed96fdfdd7b8e986bcf9c7e18c10e59c51a08800a49841e9ac92edbcd3a8a882acb8c3,0xaefeff2cf6dfa6de7d24d65d8e7cf70c74d7865c75045455aaeebe28e69ea2ce3c20c61c8a6cb6086496824c34004414),(4328353733632493625,13946279653250748555,0x8e70c78a6086aef2cfaae28e865045824004a6d24da2c20ccf74d7cb6496eff6dfebe69ec75455c34414e7d65de3c61c,0x5921825d31c379a38a7db3cbdb29a2df39e3fbabaaffbbeb510100551141718308759349d30920d71961f38b28f79b69),(4328353733632493865,6416268772469163147,0x10592500182130db2d209a291879a70838a338fbaf28baab515d35411c3171df3d619e39597db7493cb379ffbf69bebb,0x10551500141130d71d209619925d35821c31b2df3da29e3918759708349338f79f28b69b9a7db78a3cb3baffbfaabebb),(6349164626479100950,15099456244289684619,0x822c32002412863c73043453926d36106516967d77147557a2ae3a20a61aa6be7b24b65bb2ef3e30e71eb6ff7f34f75f,0x10c14d51c55d92c96dd3cd7d18e1cf59e5df9ae9efdbedff008049418459828869c38c7908a0cb49a4db8aa8ebcbacfb),(6490081416828061785,13946279653250748555,0x8c39c7882986acbbcfa8ab8e841945800904a49b4da08b0ccd3dd7c92d96edbfdfe9af9ec51d55c10d14e59f5de18f1c,0x5511415d31c37593497db3cbd71961df39e3f79b69ffbbeb51010059218271830879a38ad30920db29a2f38b28fbabaa),(6490081416828062025,6416268772469163147,0x12416502006132c36d2282691a61e70a20e33ae3ef2aa2eb53457543047173c77d6386795b65f74b24f37be7ff6ba6fb,0x10651600241230e71e20a61a926d36822c32b2ef3ea2ae3a14755704345334f75f24b65b967d77863c73b6ff7fa6be7b),(6493278715043329046,0,0x0,0x0),(7322969927178424713,11640446539105882251,0xa20e32aa2eb0200612282691a61e73ae3ef12416532c36d4b24f36ba6fb4304716386795b65f77be7ff53457573c77d,0x20a00261a41230e10671e516a2a822e3ac32b2e926f3ed3624b04365b45334f14775f557a6b863e7bc73b6f967f7fd77),(7323251333435658633,11640448600690184331,0xa20e32aa2eb0200612282691a61e73ae3ef12416532c36d4b24f36ba6fb4304716386795b65f77be7ff53457573c77d,0x20a00261a41230e10671e516a2a822e3ac32b2e926f3ed3624b04365b45334f14775f557a6b863e7bc73b6f967f7fd77),(7795840672397170713,11640446539105882251,0x8e20c2aea2ca860040a682489e61c6bee3ce964144b6c34ccf24d2efa6dac70450e78658df65d6ffe7ded74554f7c75c,0x2ca0c26da4d23ce1c67de5d6aea8e2efacf2bee9e6ffedf624804065845034c14475c554a68860e78c70b6c964f7cd74)]
set_option maxHeartbeats 20000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm12 : List (Nat × Nat × Nat × Nat) := [(9918432806605857942,11640447621437640843,0xa08a49e18e59a8aacbe9aedb800841c10c518828c3c92cd3b0cb4df1cf5db8ebcff9efdf904945d14d559869c7d96dd7,0x45365bc73e7b04324b863a6b55775fd77f7f14734f967b6f41261ac32e3a00220a822a2a51671ed36f3e10630e926b2e),(9926844070556385942,11640447621437640843,0xa29209e39619aab28bebb69b821001c314118a3083cb3493b2d30df3d71dbaf38ffbf79f925105d355159a7187db7597,0x49369bcb3ebb08328b8a3aab59779fdb7fbf18738f9a7baf411619c31e39001209821a2951571dd35f3d10530d925b2d),(10648365602847155913,9917834937763153035,0x515d35411c3171df3d619e39597db7493cb379ffbf69bebb10592500182130db2d209a291879a70838a338fbaf28baab,0x925d35821c31b2df3da29e3910551500141130d71d2096199a7db78a3cb3baffbfaabebb18759708349338f79f28b69b),(11032907688098083990,15099456244289684619,0xa2a20ae3a61ab2e30ef3e71ea6b24be7b65bb6f34ff7f75f822002c32412926106d36516863043c73453967147d77557,0x8b28f3abaafb0920d329a2db9b69f7bbebff1961d739e3df830871a38a79010051218259934975b3cb7d11415531c35d),(11121236347529553513,13882094425029526667,0xd55f5ddd7fdfd14f1cd96f9ec51e59cd3edbc10e18c92e9a945b4d9c7bcf904b0c986b8e841a498c3acb800a08882a8a,0xe71f75a61b65ef3ff7ae3be76517552413456d37d72c33c7e30f34a20b24eb2fb6aa2ba6610714200304692796282386),(11121236348066424393,13878729919447748747,0x6fb4f36ba4b27ff5f77be5b667947163843077d57573c5342eb0e32aa0a23ef1e73ae1a626906122802036d16532c124,0xdb29a2fbabaad30920f38b2859218279a38a510100718308df39e3ffbbebd71961f79b695d31c37db3cb551141759349),(11121236349140165193,13878737616029143179,0xcd3edbdd7fdfc92e9ad96f9ec51e59d55f5dc10e18d14f1c8c3acb9c7bcf882a8a986b8e841a49945b4d800a08904b0c,0xe71a61f75b65ef3ae3ff7be76512417553456d32c37d73c7e30a20f34b24eb2aa2fb6ba6610200714304692282796386),(11256344336319211113,13882094425029526667,0xd7d55ddff5dfd3c51cdbe59ec79459cfb4dbc38418cba49a96d14d9ef1cf92c10c9ae18e8690498eb0cb8280088aa08a,0xeb2fb6aa2ba6ef3ff7ae3be76927962823866d37d72c33c7e30f34a20b24e71f75a61b65610714200304651755241345),(11918364412019828265,13946281851738181771,0xcd3dd7c92d96edbfdfe9af9ec51d55c10d14e59f5de18f1c8c39c7882986acbbcfa8ab8e841945800904a49b4da08b0c,0xd71961df39e3f79b69ffbbeb5511415d31c37593497db3cbd30920db29a2f38b28fbabaa51010059218271830879a38a),(12398804264001374265,14059829242421604555,0xe30610e71651a20200a61241eb2692ef36d3aa2282ae32c3f34714f75755b24304b65345fb6796ff77d7ba6386be73c7,0x2cf6dfaefeff28e69eaaeebe0c74d78e7cf70864968a6cb624d65da6de7d20c61ca2ce3c045455865c75004414824c34),(14080092095215396425,13946281851738181771,0xcf74d7cb6496eff6dfebe69ec75455c34414e7d65de3c61c8e70c78a6086aef2cfaae28e865045824004a6d24da2c20c,0xdb29a2df39e3fbabaaffbbeb5921825d31c379a38a7db3cbd30920d71961f38b28f79b69510100551141718308759349),(14560531947196942425,14059829242421604555,0xe18c10e59c51a08800a49841e9ac92edbcd3a8a882acb8c3f1cd14f5dd55b0c904b4d945f9ed96fdfdd7b8e986bcf9c7,0x2cf6dfaefeff24d65da6de7d0c74d78e7cf7045455865c7528e69eaaeebe20c61ca2ce3c0864968a6cb6004414824c34)]
set_option maxHeartbeats 20000000 in
theorem okrm12 : rm12.all route := by decide +kernel
def rm24 : List (Nat × Nat × Nat × Nat) := [(16223472283456545942,13946323616000159883,0xc70458e78650860048a68242cf24daefa6d28e20caaea2c4d7455cf7c75496414cb6c346df65deffe7d69e61cebee3c,0x2822002c32416926106d3651aa2a20ae3a61eb2e30ef3e713863043c73457967147d7755ba6b24be7b65fb6f34ff7f75),(16231883547407073942,13946323616000159883,0xc11c58e19e50801848a09a42c93cdae9bed28838caa8bac4d15d5cf1df5490594cb0db46d97ddef9ffd69879ceb8fbc,0x2412002c32826516106d3692a61a20ae3aa2e71e30ef3eb23453043c73867557147d7796b65b24be7ba6f75f34ff7fb6)]
set_option maxHeartbeats 20000000 in
theorem okrm24 : rm24.all route := by decide +kernel
def mapped : List (Nat × Nat × Nat × Nat) := rm0 ++ rm12 ++ rm24
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR (mergeR okrm0 okrm12) okrm24)
set_option maxRecDepth 5000 in
theorem routeEq : mapped.map Prod.fst = archive := by decide +kernel

theorem toDonor (m : Nat) (h : saved m) (count : 4 ≤ (tips m).length) :
    ∃ a ∈ donors, ∃ f, Move f m a := by
  unfold saved at h
  rw [←routeEq] at h
  obtain ⟨⟨b,a,t,r⟩,u,rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp routeAll _ u
  change 4 ≤ (tips b).length at count
  unfold route at p
  dsimp only at p
  split at p
  · exact False.elim (Nat.not_lt_of_ge count (of_decide_eq_true p))
  · simp only [Bool.and_eq_true] at p
    exact ⟨a,List.contains_iff_mem.mp p.1.1.1,_,moveOf p.1.1.2 p.1.2 p.2⟩
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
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

def ends : List (Fin 28) := [0,13,14,27]
theorem fourTips (z : X) (hz : ordered 13 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (hm : ∀ a, m.testBit (f a) = true ↔ ∃ i, z i = a)
    (bound : ∀ a, m.testBit a → ∃ i, f (z i) = a) :
    4 ≤ (tips m).length := by
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  have sub : ends.map (f ∘ z) ⊆ tips m := by
    intro x h
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have hit (j) : m.testBit (f (z j)) := (hm _).mpr ⟨j,rfl⟩
    have ex : ∃ j, ∀ k, seq 13 i k ↔ k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨1,by intro k; unfold seq; omega⟩
      · exact ⟨12,by intro k; unfold seq; omega⟩
      · exact ⟨15,by intro k; unfold seq; omega⟩
      · exact ⟨26,by intro k; unfold seq; omega⟩
    obtain ⟨j,hj⟩ := ex
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩,?_⟩
    have one : (Cert26.adj (f (z i))).filter m.testBit = [f (z j)] := by
      have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
      have mem : f (z j) ∈ (Cert26.adj (f (z i))).filter m.testBit :=
        List.mem_filter.mpr ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr ((hj _).mpr rfl)),hit j⟩
      have sub : (Cert26.adj (f (z i))).filter m.testBit ⊆ [f (z j)] := by
        intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        obtain ⟨k,rfl⟩ := bound x b
        rw [(hj k).mp ((hz.2 _ _).mp ((hf.link _ _).mp a))]
        simp
      have le := ((n ⟨_,hf.bd (z i)⟩).filter m.testBit).length_le_of_subset sub
      revert mem le
      generalize List.filter _ _ = l
      cases l with
      | nil => simp
      | cons a l =>
        intro h b
        have : l = [] := by simpa using b
        subst l; simp at h; rw [h]
    change (deg m (f (z i)) == 1) = true
    rw [deg,one]; rfl
  exact nd.length_le_of_subset sub

end Q6TwoAxis.Pair26
end
open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj link fr
  obtain ⟨D,sub,p,E,lo,hi,hd,hE,db⟩ := fr
  have hx : ordered 13 z := ⟨inj,link⟩
  let y : Pair26.X := fun i j => z i (p j)
  have hy : ordered 13 y := by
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
  obtain ⟨D',H,lab,G,hG,hm⟩ := cover 13 y (by decide) hy lo hi D sub hd E hE db
  have hz := hx
  let x := y
  obtain ⟨r,m,s,e⟩ := reject 13 x rfl hy D' H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have occ (i) : m.testBit i = true ↔ ∃ j, t (z j) = i := by
    have u : m.testBit i = true ↔ present (physical x G r) i := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    rfl
  have hit (b) : m.testBit (t b) = true ↔ ∃ j, z j = b := by simp only [occ,ht.inj.eq_iff]
  obtain ⟨a,ha,f,h⟩ := Cert26.toDonor m s (fourTips z hz t ht m hit (fun i => (occ i).mp))
  exact ⟨a,ha,f ∘ t,fun _ => h.bd _,fun {i j} e => ht.inj (h.inj _ _ (ht.bd i) (ht.bd j) e),
    fun i j => (h.adj' _ _ (ht.bd i) (ht.bd j)).trans (ht.link i j),
    fun b => by simp only [Function.comp_apply,h.bit _ (ht.bd b),hit]⟩
