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

def zones : List Nat := [105, 32790, 24585, 2105353]
def labels26 : List (Nat × Nat) := [(105, 38550), (105, 136854), (105, 8394390), (105, 16782998), (105, 134223510), (105, 394902), (105, 1181334), (105, 16909974), (105, 537003670), (105, 1073874582), (105, 9438870), (105, 17827478), (105, 135267990), (105, 537921174), (105, 150996630), (105, 553649814), (105, 1610614422), (105, 151126678), (105, 1090650774), (105, 151257750), (105, 553910934), (105, 1610875542), (105, 687866518), (105, 1224737430), (105, 1761607830), (32790, 10729), (32790, 2147486185), (32790, 26857), (32790, 76009), (32790, 534761), (32790, 4204777), (32790, 33564905), (32790, 67119337), (32790, 2147494121), (32790, 2147551465), (32790, 2148010217), (32790, 2149583081), (32790, 2181040361), (32790, 2415921385), (32790, 26985), (32790, 2147494249), (32790, 92265), (32790, 551017), (32790, 33581161), (32790, 2147510377), (32790, 2147559529), (32790, 2148018281), (32790, 2151688297), (32790, 2181048425), (32790, 2214602857), (24585, 37110), (24585, 39030), (24585, 561270), (24585, 39270), (24585, 561510), (24585, 626790), (24585, 39990), (24585, 562230), (24585, 627750), (24585, 1074303030), (24585, 1074303270), (24585, 1074368550), (24585, 1611239430), (2105353, 537002678), (2105353, 537004598), (2105353, 537004838), (2105353, 537527078), (2105353, 537922102), (2105353, 538444342), (2105353, 537985702), (2105353, 537922342), (2105353, 538444582), (2105353, 537987622), (2105353, 538509862), (2105353, 537925926), (2105353, 538448166), (2105353, 545788198), (2105353, 545331238)]
end Q6TwoAxis.Pair26
namespace Q6TwoAxis.Pair26
open Area

set_option maxHeartbeats 14000000 in
theorem case105 (f : N → ℤ) (h : Shape 4 105 f) :
    ∃ l ∈ family 105, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e5,t5⟩ := h.port 5 (by decide)
  rw [show neighbors 5 = [1,4,7,13,21] from by decide +kernel] at t5
  obtain ⟨e6,t6⟩ := h.port 6 (by decide)
  rw [show neighbors 6 = [2,4,7,14,22] from by decide +kernel] at t6
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (4 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 4 s0
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6,8,11,13,14,16,19,21,22,25,26,28,31]
  let extra : List N := [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case32790 (f : N → ℤ) (h : Shape 4 32790 f) :
    ∃ l ∈ family 32790, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e15,t15⟩ := h.port 15 (by decide)
  rw [show neighbors 15 = [7,11,13,14,31] from by decide +kernel] at t15
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t15
  by_cases branch : score f [7,11,13,14,31] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,9,10,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ score f [8,16,19,21,22,25,26,28] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 3 s0
    have p1 := pick f h.bit [8,16,19,21,22,25,26,28] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,31] ++ [8,16,19,21,22,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case24585 (f : N → ℤ) (h : Shape 4 24585 f) :
    ∃ l ∈ family 24585, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e14,t14⟩ := h.port 14 (by decide)
  rw [show neighbors 14 = [6,10,12,15,30] from by decide +kernel] at t14
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t14
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 12 = 1 ∧ f 15 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,29] = (1 : Nat) ∧ score f [6,10,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b12,b15,s0,s1,s2,s3,z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,29] 1 s2
  have p3 := pick f h.bit [6,10,30] 1 s3
  let yes : List N := [1,2,12,15]
  let no : List N := [0,3,13,14,17,18,20,21,22,23,24,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,29] ++ [6,10,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b12,b15⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket24585
  unfold bucket24585
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2105353 (f : N → ℤ) (h : Shape 4 2105353 f) :
    ∃ l ∈ family 2105353, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e21,t21⟩ := h.port 21 (by decide)
  rw [show neighbors 21 = [5,17,20,23,29] from by decide +kernel] at t21
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t21
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 5 = 1 ∧ f 29 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [9,12,15] = (1 : Nat) ∧ score f [17,20,23] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b5,b29,s0,s1,s2,s3,z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [9,12,15] 1 s2
  have p3 := pick f h.bit [17,20,23] 1 s3
  let yes : List N := [1,2,5,29]
  let no : List N := [0,3,6,10,13,14,18,21,22,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [9,12,15] ++ [17,20,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b5,b29⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2105353
  unfold bucket2105353
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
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

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1387233643014898192800282554312399730683396617917747235,
   1385783832008018416201096534951902764123875563907109123,
   1239072453166691687663198714621033403236091381055801414,
   1291359138463186742573932033239149445504235234697724453,
   1287009705442547412776373975157658545825672072665811461,
   1386992730740607671193722261636351151081392236312184899,
   1286720610713398786848501623946400250303266814739140869,
   1238831540892401166056638421944984823634086999450243110,
   1385494737278869790273224183740644468601470305980434947,
   1241827527815876927897634577736398188593930860113740326,
   1530900852477531365737186836795318132733217603450245376,
   1286720610713039097409816300425072372345548354404946181,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740247981755036938115023273123673775977990211,
   1291214591098612429609995857633520297743032605734388037,
   1239072453166331998224513391099705525278372920721606726,
   1241972075180451240861570753342027336355133489077076294,
   1238831540892041476617953098423656945676368539116048422,
   1530804487567815157094562719724898700892415850808019456,
   1291359138462827053135246709717821567546516774363529765,
   1291214591098252740171310534112192419785314145400193349,
   1234482107871402146820395040342166045997805377084133638,
   1526455054547175827297004661643407801213852688776102432,
   1526406872092317722975692603108198085293451812454990144,
   1287009705442187723337688651636330667867953612331616773,
   1529451041470651589138000817434821166173696549439606816,
   1385783832007658726762411211430574886166157103572914435,
   1529306494106077276174064641829192018412493920476268608,
   1385494737278510100834538860219316590643751845646240259,
   1241972075180091551422885429820699458397415028742881606,
   1241827527815517238458949254215070310636212399779545638,
   1234482107871761836259080363863493923955523837418328326,
   1282515725057333770014879741470538498385906281670559813,
   1282371177692759457050943565864909350624703652707225637,
   1378245682244470907277294086938159635803865035927241251,
   1234578472781478044901704480933913355796325590060550662,
   1526406872092677412414377926629525963251170272789184832,
   1282515725056974080576194417949210620428187821336365125,
   1378293864699329011598606145473369351724265912248353091,
   1282371177692399767612258242343581472666985192373030949,
   1378293864698969322159920821952041473766547451914158403,
   1378245682244111217838608763416831757846146575593046563,
   1234578472781118355463019157412585477838607129726355974]
def refs105 : List Nat :=
  [0,0,1,2,0,0,0,3,4,5,6,6,7,6,6,8,9,0,0,5,0,5,0,0,1,
   6,1,6,6,6,0,0,0,0,1,6,6,5,6,0,0,1,5,6,0,10,11,11,12,13,
   14,11,11,15,3,10,3,3,10,3,2,3,3,3,3,2,16,2,13,13,13,13,10,13,13,
   3,3,2,10,3,13,17,18,8,8,8,19,8,8,20,8,8,8,21,22,19,14,14,14,14,
   21,14,14,8,19,8,8,21,14,15,17,15,17,15,15,18,23,23,18,23,24,24,25,24,0,
   3,0,8,5,10,26,27,27,28,27,29,29,20,29,0,0,30,5,31,0,16,22,16,16,3,
   3,32,10,3,33,8,19,8,8,34,35,0,0,3,8,36,37,38,36,39,40,36,36,30,32,
   4,4,4,41,4,4,42,4,4,4,43,44,41,39,39,39,39,43,39,39,4,41,4,4,43,
   39,31,9,7,9,9,7,9,37,9,9,9,9,37,26,37,40,40,40,40,7,40,40,9,9,
   37,7,9,40,30,31,30,31,31,31,16,23,23,23,32,24,24,24,34,6,15,1,17,6,6,
   42,27,27,27,45,29,29,29,42,6,1,4,6,9,37,44,26,26,26,4,28,4,4,43,46,
   9,9,37,20,9,47,6,6,4,9,11,11,12,11,12,11,11,38,36,38,36,36,36,11,11,
   11,11,38,36,36,12,36,11,11,38,12,36,11,32,31,15,15,15,30,16,32,33,33,33,25,
   35,35,35,23,13,2,18,13,13,44,28,46,46,46,42,47,47,47,27,41,39,39,45,39,16,
   16,16,44,2,13,39,11,38,11,11,11,38,22,26,11,13,39,11,11,15,20,31,31,17,31,
   22,33,18,33,33,35,34,35,35,24,25,14,14,21,14,26,46,45,46,46,47,20,47,47,29,
   40,42,7,40,40,26,26,22,26,36,16,44,12,36,36,7,12,36,14,40,36,14,40,36,36,
   15,15,15,23,27,31,31,24,29,15,15,30,17,31,15,33,35,16,16,23,23,32,18,23,33,
   24,25,24,24,34,35,15,15,23,24,46,47,26,26,27,28,27,27,45,46,29,29,42,20,29,
   47,31,31,27,29,16,16,44,22,26,16,33,46,16,16,35,47,26,26,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok105 : Cert 105 rules105 refs105 := by decide +kernel

def rules32790 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529451041471011278576686140956149044131415009773801504,
   1529306494106436965612749965350519896370212380810463296,
   1530804487568174846533248043246226578850134311142214144,
   1526455054547535516735689985164735679171571149110297120,
   1526406872092677412414377926629525963251170272789184832]
def refs32790 : List Nat :=
  [0,0,1,2,0,0,0,0,3,0,0,0,3,1,1,1,1,4,1,1,4,0,0,0,0,
   1,0,1,0,2,2,2,2,5,2,5,2,3,3,3,3,2,3,3,2,4,4,4,5,4,
   4,4,5,0,0,0,3,4,0,1,2,0,0,0,3,0,0,0,3,1,1,1,1,4,1,
   1,4,2,2,2,2,5,2,5,2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

def rules24585 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   891238079071159716998858192005836405392464526754486541,
   838999576229522766409436931922930079044721549433673998,
   1530900663897394314649119918822676262572675626300905728,
   1529451041471011278576686140956149044131415009773801504,
   1385783643427521675674344293457933016005615126423574787,
   843348820669665355680242748510451230605024273982083118,
   886888646050520387201300133924345505713901364722571309,
   838999387649026025882684690428960330926461111950168334,
   1529450852890514538049933899462179296013154572290267168,
   1385783832008018416201096534951902764123875563907109123,
   1387233643014898192800282554312399730683396617917747235,
   843349009250162096206994990004420978723284711465588782,
   891237890490662976472105950511866657274204089270980877,
   886888457470023646674547892430375757595640927239065645,
   1387233454434401452273530312818429982565136180434212899]
def refs24585 : List Nat :=
  [0,1,1,2,3,1,2,2,1,0,0,1,4,5,6,7,8,8,0,0,0,4,3,3,4,
   9,1,10,11,12,10,3,13,2,14,13,0,8,13,13,13,13,8,8,13,0,9,0,3,3,
   13,4,14,13,10,11,11,10,5,15,10,5,2,10,5,11,15,5,6,10,8,8,0,0,0,
   10,3,3,10,5,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok24585 : Cert 24585 rules24585 refs24585 := by decide +kernel

def rules2105353 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   901048960338315929977707937512106566115082261916423277,
   517936401770334963642802321500783152761643739605128309,
   901048960338181046438200941191608611880937839291143053,
   517936401770200080103295325180285198527499316979848085,
   1530900852477531365737186836795318132733217603450245376,
   1387233643014538503361597230791071852725678157583552547,
   1387233643014898192800282554312399730683396617917747235]
def refs2105353 : List Nat :=
  [0,1,2,3,1,1,4,3,2,0,0,1,5,1,1,6,1,1,5,0,7,5,3,3,3,
   3,3,7,2,7,5,2,2,6,2,2,0,0,7,5,0,1,6,2,7,0,0,7,5,0,
   0,6,5,6,6,0,7,4,4,4,6,4,4,5,0,7,5,5,0,6,5,7,5,0,7,
   5,5,4,6,3,6]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem ok2105353 : Cert 2105353 rules2105353 refs2105353 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok32790⟩
  · exact ⟨_,_,ok24585⟩
  · exact ⟨_,_,ok2105353⟩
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

def zones : List Nat := [105, 278, 32790]
def labels26 : List (Nat × Nat) := [(105, 6038), (105, 7830), (105, 71318), (105, 530070), (105, 33560214), (105, 2147489430), (105, 133014), (105, 140950), (105, 149142), (105, 198294), (105, 2229910), (105, 4327062), (105, 33687190), (105, 67241622), (105, 268568214), (105, 1050518), (105, 1052310), (105, 1058454), (105, 1115798), (105, 1574550), (105, 3147414), (105, 34604694), (105, 269485718), (105, 2148533910), (105, 16779158), (105, 16780950), (105, 16787094), (105, 16844438), (105, 17303190), (105, 18876054), (105, 50333334), (105, 285214358), (105, 2164262550), (105, 536872854), (105, 536880790), (105, 536888982), (105, 536938134), (105, 538969750), (105, 541066902), (105, 570427030), (105, 603981462), (105, 805308054), (105, 16909206), (105, 16910998), (105, 16925334), (105, 50463382), (105, 84017814), (105, 2164392598), (105, 1073873814), (105, 1073889942), (105, 1107427990), (105, 1140982422), (105, 17040278), (105, 17042070), (105, 17048214), (105, 17056406), (105, 50594454), (105, 285475478), (105, 2164523670), (105, 537133974), (105, 537141910), (105, 537150102), (105, 537199254), (105, 539230870), (105, 541328022), (105, 570688150), (105, 604242582), (105, 805569174), (105, 150995862), (105, 151003798), (105, 151011990), (105, 151061142), (105, 153092758), (105, 155189910), (105, 184550038), (105, 218104470), (105, 419431062), (105, 1090519958), (105, 1090521750), (105, 1090536086), (105, 1090585238), (105, 1091043990), (105, 1094714006), (105, 1124074134), (105, 1157628566), (105, 3238003350), (105, 687866262), (105, 687882390), (105, 721420438), (105, 754974870), (278, 15529), (278, 72873), (278, 531625), (278, 2104489), (278, 4201641), (278, 268442793), (278, 2147490985), (278, 87209), (278, 545961), (278, 4215977), (278, 33576105), (278, 2147505321), (278, 595113), (278, 4265129), (278, 33625257), (278, 67179689), (278, 2147554473), (278, 2626729), (278, 4723881), (278, 34084009), (278, 67638441), (278, 268965033), (278, 2148013225), (278, 37754025), (278, 71308457), (278, 2151683241), (278, 100668585), (278, 2181043369), (278, 335549609), (278, 2214597801), (278, 2692137), (278, 4789289), (278, 269030441), (278, 2148078633), (278, 37819433), (278, 2151748649), (278, 6820905), (278, 36181033), (278, 69735465), (278, 2150110249), (278, 38278185), (278, 273159209), (278, 2152207401), (278, 2416448553), (278, 2185237545), (32790, 10985), (32790, 19177), (32790, 2147486441), (32790, 2147500777), (32790, 27241), (32790, 2147494505), (32790, 2147502697), (32790, 141545), (32790, 149737), (32790, 2147617001), (32790, 2147631337), (32790, 157801), (32790, 2147625065), (32790, 2147633257), (32790, 8399081), (32790, 2155874537), (32790, 8415337), (32790, 2155882601), (32790, 16787689), (32790, 2164263145), (32790, 16803945), (32790, 2164271209), (32790, 134228201), (32790, 2281703657), (32790, 134242537), (32790, 2281709801), (32790, 134244457), (32790, 2281711721), (32790, 2281726057), (32790, 15529), (32790, 23721), (32790, 2147490985), (32790, 2147505321), (32790, 31785), (32790, 2147499049), (32790, 2147507241), (32790, 1060009), (32790, 1068201), (32790, 2148535465), (32790, 1074345), (32790, 2148541609), (32790, 2148549801), (32790, 1076265), (32790, 2148543529), (32790, 2148551721), (32790, 2148557865), (32790, 1321129), (32790, 1329321), (32790, 2148796585), (32790, 2148810921), (32790, 1337385), (32790, 2148804649), (32790, 2148812841)]
end Q6TwoAxis.Pair26.Extra
namespace Q6TwoAxis.Pair26
open Area
namespace Extra
set_option maxHeartbeats 50000000 in
theorem case105 (f : N → ℤ) (h : Wide.Shape 4 105 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 105, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e5,t5⟩ := h.port 5 (by decide)
  rw [show neighbors 5 = [1,4,7,13,21] from by decide +kernel] at t5
  obtain ⟨e6,t6⟩ := h.port 6 (by decide)
  rw [show neighbors 6 = [2,4,7,14,22] from by decide +kernel] at t6
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [8,11,13,14,16,19,21,22,25,26,28,31] = (1 : Nat) ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,s1,z0,z3,z5,z6⟩ := core
  have p0 := pick f h.bit [8,11,13,14,16,19,21,22,25,26,28,31] 1 s0
  have p1 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 3 s1
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6]
  let extra : List N := [8,11,13,14,16,19,21,22,25,26,28,31] ++ [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case278 (f : N → ℤ) (h : Wide.Shape 4 278 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 278, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e8,t8⟩ := h.port 8 (by decide)
  rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t8
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1) := by omega
  rcases choice with c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b10,b12,s0,z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,5,10,12]
    let no : List N := [1,2,4,6,8,9,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b10,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,b9,b12,s0,z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,6,9,12]
    let no : List N := [1,2,4,5,8,10,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6,b9,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,b9,b10,s0,z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,5,6,9,10]
    let no : List N := [1,2,3,4,8,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6,b9,b10⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
set_option maxHeartbeats 50000000 in
theorem case32790 (f : N → ℤ) (h : Wide.Shape 4 32790 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 32790, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e15,t15⟩ := h.port 15 (by decide)
  rw [show neighbors 15 = [7,11,13,14,31] from by decide +kernel] at t15
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t15
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,17,18,20,23,24,27,29,30] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩ := core
    have p0 := pick f h.bit [9,10,12,17,18,20,23,24,27,29,30] 1 s0
    have p1 := pick f h.bit [7,11,13,14,31] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,15,16,19,21,22,25,26,28]
    let extra : List N := [9,10,12,17,18,20,23,24,27,29,30] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,8,12,15,16,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [10,18] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,8,10,15,16,18,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,8,9,15,16,17,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [10,18] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case24585 (f : N → ℤ) (h : Wide.Shape 4 24585 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  obtain ⟨e14,t14⟩ := h.port 14 (by decide)
  rw [show neighbors 14 = [6,10,12,15,30] from by decide +kernel] at t14
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t14
  omega
set_option maxHeartbeats 50000000 in
theorem case2105353 (f : N → ℤ) (h : Wide.Shape 4 2105353 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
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
  obtain ⟨e21,t21⟩ := h.port 21 (by decide)
  rw [show neighbors 21 = [5,17,20,23,29] from by decide +kernel] at t21
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t21
  omega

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

def rules105 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1385783832008018416201096534951902764123875563907109123,
   1529451041471011278576686140956149044131415009773801504,
   1385494737278869790273224183740644468601470305980434947,
   1530804487568174846533248043246226578850134311142214144,
   1529306494106436965612749965350519896370212380810463296,
   1291359138463186742573932033239149445504235234697724453,
   1291214591098612429609995857633520297743032605734388037,
   1241827527815876927897634577736398188593930860113740326,
   1530900852477531365737186836795318132733217603450245376,
   1530804487567815157094562719724898700892415850808019456,
   1291359138462827053135246709717821567546516774363529765,
   1387233643014898192800282554312399730683396617917747235,
   1386992730740607671193722261636351151081392236312184899,
   1526455054547175827297004661643407801213852688776102432,
   1287009705442187723337688651636330667867953612331616773,
   1529451041470651589138000817434821166173696549439606816,
   1286720610713039097409816300425072372345548354404946181,
   1529306494106077276174064641829192018412493920476268608,
   1241827527815517238458949254215070310636212399779545638,
   1378245682244470907277294086938159635803865035927241251,
   1526455054547535516735689985164735679171571149110297120,
   1526406872092677412414377926629525963251170272789184832,
   1287009705442547412776373975157658545825672072665811461,
   1282515725057333770014879741470538498385906281670559813,
   1234578472781478044901704480933913355796325590060550662,
   1378293864699329011598606145473369351724265912248353091,
   1282371177692399767612258242343581472666985192373030949,
   1526406872092317722975692603108198085293451812454990144,
   1234578472781118355463019157412585477838607129726355974,
   1286720610713398786848501623946400250303266814739140869,
   1282371177692759457050943565864909350624703652707225637,
   1234482107871761836259080363863493923955523837418328326,
   1291214591098252740171310534112192419785314145400193349,
   1282515725056974080576194417949210620428187821336365125,
   1234482107871402146820395040342166045997805377084133638,
   1385783832007658726762411211430574886166157103572914435,
   1385494737278510100834538860219316590643751845646240259,
   1241972075180451240861570753342027336355133489077076294,
   1378245682244111217838608763416831757846146575593046563,
   1239072453166691687663198714621033403236091381055801414,
   1238831540892401166056638421944984823634086999450243110,
   1387233643014538503361597230791071852725678157583552547,
   1386992730740247981755036938115023273123673775977990211,
   1378293864698969322159920821952041473766547451914158403,
   1239072453166331998224513391099705525278372920721606726,
   1238831540892041476617953098423656945676368539116048422,
   1241972075180091551422885429820699458397415028742881606]
def refs105 : List Nat :=
  [0,1,0,2,0,1,0,1,0,2,3,4,4,5,3,4,4,3,5,6,6,7,8,6,6,
   7,8,9,10,11,0,12,13,0,14,15,0,12,0,16,17,4,4,13,18,6,6,7,19,0,
   4,0,6,12,13,20,21,21,22,20,21,21,22,20,23,23,24,25,23,23,25,24,16,10,11,
   2,1,9,2,14,15,2,1,2,26,27,21,21,28,26,23,23,29,24,2,2,21,1,23,26,
   30,31,30,32,30,32,30,31,9,18,33,5,10,3,5,28,34,22,14,22,20,17,5,5,3,
   20,30,35,30,31,5,5,22,3,20,30,36,37,19,11,38,8,8,39,29,15,40,25,25,35,
   17,32,41,32,32,40,41,32,40,41,32,8,25,32,9,36,9,36,9,16,37,10,10,37,18,
   11,11,33,19,9,10,9,11,42,43,39,14,14,28,39,15,15,29,34,16,16,14,36,15,44,
   17,35,17,27,18,18,28,37,39,17,45,46,35,19,29,35,0,2,5,32,0,1,12,1,0,
   1,0,1,12,1,8,4,4,3,13,4,4,13,3,6,6,8,38,6,6,8,38,42,10,11,
   0,12,7,12,14,15,0,12,12,36,46,4,4,13,37,6,6,7,47,12,4,0,6,12,7,
   25,21,21,20,26,21,21,20,26,23,23,25,40,23,23,40,25,36,10,11,2,1,42,1,14,
   15,2,1,1,24,35,21,21,39,26,23,23,45,24,1,2,21,1,23,24,41,32,30,32,30,
   32,41,32,9,37,19,5,10,3,3,39,29,22,14,20,20,17,5,30,30,31,30,35,30,31,
   5,3,20,30,31,30,36,43,47,11,38,8,38,44,45,15,40,40,25,35,17,32,41,32,40,
   40,8,25,40,8,25,38,40,32,9,36,9,36,42,36,19,10,10,43,37,11,11,19,47,42,
   10,9,11,42,33,29,14,14,39,44,15,15,45,29,36,16,14,36,15,34,17,35,46,35,18,
   37,39,17,27,17,45,19,29,47,45,35,12,1,30,40,4,6,0,1,0,12,0,12,0,1,
   30,13,4,3,3,4,13,3,3,7,6,8,8,7,6,8,8,9,43,33,4,6,13,13,28,
   45,0,12,0,36,17,4,13,13,37,7,6,7,19,0,13,4,7,6,13,32,22,21,20,20,
   22,21,20,20,40,23,25,25,23,40,25,25,36,10,11,2,1,9,1,14,15,2,1,1,24,
   35,21,21,39,26,23,23,29,24,1,2,21,1,23,24,30,32,30,41,30,41,30,32,9,37,
   19,5,43,3,3,39,29,22,14,20,20,17,5,30,30,31,30,46,30,31,5,3,20,30,31,
   30,42,37,19,33,38,8,8,39,29,15,40,25,25,46,17,41,41,32,41,38,41,32,38,41,
   32,8,25,41,10,11,9,42,9,36,17,10,43,37,37,33,11,19,19,9,43,10,33,11,43,
   35,28,14,39,39,15,45,29,29,36,16,14,36,15,34,17,46,17,35,18,37,39,17,27,17,
   47,46,35,19,29,46,13,1,30,41,21,23,0,1,2,1,2,1,0,1,30,4,5,3,3,
   5,4,3,3,6,38,8,8,6,38,8,8,9,10,11,0,12,13,0,14,15,0,12,0,36,
   17,4,4,13,37,6,6,7,19,0,4,0,6,12,13,32,21,26,20,20,21,26,20,20,23,
   24,25,25,24,23,25,25,36,18,47,2,1,9,1,44,34,21,23,24,24,35,21,26,39,26,
   24,23,29,24,1,21,26,23,24,24,30,32,31,32,31,32,30,32,16,37,19,5,10,3,3,
   39,29,22,44,20,20,27,22,31,30,31,31,35,30,31,22,3,20,30,31,31,36,37,19,11,
   38,8,8,39,29,34,40,25,25,35,27,32,41,32,32,40,41,32,40,41,32,8,25,32,14,
   15,16,36,9,36,17,18,10,37,37,11,47,19,19,9,10,9,11,42,43,35,14,44,39,39,
   34,15,29,29,36,14,44,15,34,34,27,35,17,35,28,37,39,17,27,27,45,46,35,19,29,
   35,0,24,31,32,0,1,0,2,0,1,0,1,0,2,3,4,4,5,3,4,4,3,5,6,
   6,7,8,6,6,7,8,9,10,11,9,42,43,9,14,15,16,36,0,16,17,18,4,37,18,
   6,47,19,19,0,4,0,6,12,13,20,21,21,22,20,21,21,22,20,23,23,24,25,23,23,
   25,24,16,10,11,9,42,9,2,14,15,16,36,16,44,27,28,21,28,39,23,45,29,29,2,
   2,21,1,23,26,30,31,30,32,30,32,30,31,9,18,33,10,10,43,5,28,34,14,14,22,
   44,17,18,18,37,39,30,35,46,35,5,5,22,3,20,30,36,37,19,11,11,33,8,39,29,
   15,15,25,34,35,17,32,17,27,35,45,46,35,40,41,32,8,25,32,9,36,9,36,9,16,
   37,10,10,37,18,11,11,33,19,9,10,9,11,42,43,39,14,14,28,39,15,15,29,34,16,
   16,14,36,15,44,17,35,17,27,18,18,28,37,39,17,45,46,35,19,29,35,9,16,18,35,
   0,1,12,1,0,1,0,1,12,1,8,4,4,3,13,4,4,13,3,6,6,8,38,6,6,
   8,38,42,10,11,9,42,33,42,14,15,16,36,12,36,46,18,4,37,37,6,47,19,47,12,
   4,0,6,12,7,25,21,21,20,26,21,21,20,26,23,23,25,40,23,23,40,25,36,10,11,
   9,42,42,1,14,15,16,36,36,34,35,28,21,39,39,23,45,45,29,1,2,21,1,23,24,
   41,32,30,32,30,32,41,32,9,37,19,10,10,43,3,39,29,14,14,20,44,17,18,17,17,
   27,30,35,46,35,5,3,20,30,31,30,36,43,47,11,11,33,38,44,45,15,15,40,34,35,
   17,32,17,27,45,45,19,29,40,8,25,38,40,32,9,36,9,36,42,36,19,10,10,43,37,
   11,11,19,47,42,10,9,11,42,33,29,14,14,39,44,15,15,45,29,36,16,14,36,15,34,
   17,35,46,35,18,37,39,17,27,17,45,19,29,47,45,35,42,36,17,45,4,6,0,1,0,
   12,0,12,0,1,30,13,4,3,3,4,13,3,3,7,6,8,8,7,6,8,8,9,43,33,
   10,11,43,43,28,45,16,36,0,36,17,18,13,37,37,7,47,19,19,0,13,4,7,6,13,
   32,22,21,20,20,22,21,20,20,40,23,25,25,23,40,25,25,36,10,11,9,42,9,1,14,
   15,16,36,36,34,35,28,21,39,39,23,45,29,29,1,2,21,1,23,24,30,32,30,41,30,
   41,30,32,9,37,19,10,43,43,3,39,29,14,14,20,44,17,18,17,17,27,30,46,46,35,
   5,3,20,30,31,30,42,37,19,33,11,33,8,39,29,15,15,25,34,46,17,41,17,27,46,
   47,46,35,38,41,32,8,25,41,10,11,9,42,9,36,17,10,43,37,37,33,11,19,19,9,
   43,10,33,11,43,35,28,14,39,39,15,45,29,29,36,16,14,36,15,34,17,46,17,35,18,
   37,39,17,27,17,47,46,35,19,29,46,43,36,17,46,21,23,0,1,2,1,2,1,0,1,
   30,4,5,3,3,5,4,3,3,6,38,8,8,6,38,8,8,9,10,11,9,42,43,9,14,
   15,16,36,0,36,17,18,4,37,37,6,47,19,19,0,4,0,6,12,13,32,21,26,20,20,
   21,26,20,20,23,24,25,25,24,23,25,25,36,18,47,9,42,9,1,44,34,14,15,34,34,
   35,28,26,39,39,24,45,29,29,1,21,26,23,24,24,30,32,31,32,31,32,30,32,16,37,
   19,10,10,43,3,39,29,14,44,20,44,27,28,27,17,27,31,35,46,35,22,3,20,30,31,
   31,36,37,19,11,11,33,8,39,29,34,15,25,34,35,27,32,17,27,35,45,46,35,40,41,
   32,8,25,32,14,15,16,36,9,36,17,18,10,37,37,11,47,19,19,9,10,9,11,42,43,
   35,14,44,39,39,34,15,29,29,36,14,44,15,34,34,27,35,17,35,28,37,39,17,27,27,
   45,46,35,19,29,35,9,34,27,35,0,12,0,1,0,12,0,12,0,1,13,4,4,3,13,
   4,4,13,3,6,6,7,8,6,6,7,8,9,10,11,0,12,13,0,14,15,0,12,0,36,
   17,4,4,13,37,6,6,7,19,0,4,0,6,12,13,32,21,21,22,20,21,21,22,20,23,
   23,25,40,23,23,40,25,36,10,11,9,42,9,1,14,15,2,1,1,24,35,21,21,28,39,
   23,23,45,29,1,2,21,1,23,24,30,32,30,41,30,41,30,32,9,37,33,10,10,43,3,
   28,29,14,14,22,20,17,5,3,3,31,30,46,30,35,5,3,22,3,31,30,42,43,19,11,
   11,33,8,39,45,15,15,40,25,46,17,41,17,32,8,38,8,32,38,8,32,8,40,41,9,
   42,9,42,9,36,43,10,10,43,37,11,11,33,19,9,10,9,11,42,43,35,14,14,28,39,
   15,15,45,29,36,16,14,36,15,34,17,46,17,35,18,37,28,37,27,17,47,19,35,19,45,
   46,0,1,3,8,2,1,0,1,2,1,2,1,0,1,30,4,4,5,3,4,4,3,5,6,
   6,8,38,6,6,8,38,9,10,11,0,12,13,0,14,15,16,36,0,36,17,4,4,37,18,
   6,6,19,47,0,4,0,6,12,13,24,21,21,20,26,21,21,20,26,23,23,24,25,23,23,
   25,24,36,10,11,2,1,9,1,14,15,2,1,1,24,35,21,21,39,26,23,23,29,24,1,
   2,21,1,23,24,30,32,31,32,31,32,30,32,16,18,19,10,10,3,5,39,34,14,14,20,
   44,27,22,20,30,20,31,35,30,35,22,5,20,30,20,31,36,37,47,11,11,8,38,44,29,
   15,15,25,34,35,27,32,17,32,25,40,41,25,40,41,25,38,25,32,16,36,16,36,9,36,
   17,10,10,37,18,11,11,19,47,9,10,9,11,42,43,34,14,14,39,44,15,15,29,34,36,
   16,14,36,15,34,27,35,17,35,28,18,39,17,39,27,45,46,29,47,29,35,0,1,20,25,
   5,1,0,2,0,1,0,1,0,2,30,4,5,3,3,5,4,3,3,7,6,8,8,7,6,
   8,8,9,10,33,4,12,13,4,28,15,0,36,0,16,17,18,4,37,37,7,6,19,19,0,
   4,4,7,12,13,31,22,21,20,20,22,21,20,20,23,24,25,25,24,23,25,25,16,18,11,
   9,1,9,2,14,34,21,1,21,26,27,28,21,39,39,24,23,29,29,2,21,21,1,24,26,
   30,31,30,32,30,32,30,31,9,37,19,5,10,3,3,39,29,22,14,20,20,17,5,30,30,
   31,30,35,30,31,5,3,20,30,31,30,36,37,19,33,11,8,8,39,29,34,15,25,25,35,
   17,32,17,27,32,40,41,32,40,41,32,8,25,32,18,36,9,36,9,16,17,18,10,37,37,
   33,11,19,19,9,10,10,33,42,43,27,28,14,39,39,34,15,29,29,16,14,14,36,34,44,
   17,35,17,27,18,37,39,17,27,17,45,46,35,19,29,35,4,21,30,32,0,40,12,1,0,
   1,0,1,12,1,41,13,4,3,3,4,13,3,3,6,38,8,8,6,38,8,8,42,43,11,
   0,6,7,6,14,45,0,36,12,36,46,4,13,37,37,6,47,19,19,12,13,0,6,6,7,
   32,21,26,20,20,21,26,20,20,40,23,25,25,23,40,25,25,36,10,47,9,1,42,1,44,
   15,2,23,23,24,35,21,26,39,39,23,45,29,29,1,2,26,23,23,24,41,32,30,32,30,
   32,41,32,9,37,19,10,43,3,3,39,29,14,44,20,20,17,5,30,30,31,30,35,46,35,
   5,3,20,30,31,30,36,37,19,11,38,8,8,39,29,15,40,25,25,35,17,32,41,32,32,
   40,41,32,40,41,32,8,25,32,9,45,9,36,42,36,46,10,43,37,37,11,47,19,19,42,
   43,9,11,11,33,35,14,44,39,39,15,45,29,29,36,16,44,15,15,34,17,35,46,35,18,
   37,39,17,27,17,45,46,35,19,29,35,6,23,30,32]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok105 : Cert 105 rules105 refs105 := by decide +kernel

def rules278 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1529450852890514538049933899462179296013154572290267168,
   1529113575706507807800749489715711284570348438042466368,
   1530804487568174846533248043246226578850134311142214144,
   1520414568229856592810569192432252174124526785865978208,
   1520318203320140384167945075361832742283725033223752288,
   1526454771676790405945561622923781056994180492885000992,
   1526117494492783675696377213177313045551374358637200192,
   1530900663897394314649119918822676262572675626300905728,
   1529451041471011278576686140956149044131415009773801504,
   1520414709665229148205633373552729485213222113978620224,
   1526455054547535516735689985164735679171571149110297120,
   1529113434271135252405685308595233973481653109929824352,
   1526117447347659490564689152803820608521809249266319968,
   1530804204697429735743119681005271956672743654916918016,
   1520318250465264569299633135735325179313290142594632512,
   1530611569168245688721247567611417967050270368374217216,
   1520462892120087252526945432087939201133622990299732512,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832,
   1529306164090567669690933542736072837163256615214286944,
   1526406542076808116492561504015078904044214507193008480,
   1530611474877997318457871446864433092991140149632455424,
   1520462797829838882263569311340954327074492771557970720]
def refs278 : List Nat :=
  [0,1,0,0,0,0,1,1,0,0,2,3,3,3,3,2,3,2,3,0,0,3,0,0,4,
   5,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,3,3,3,3,0,0,3,0,0,
   3,0,0,0,3,4,1,1,2,1,1,6,7,1,6,6,6,4,6,6,4,6,1,1,1,
   1,6,6,1,1,1,1,1,1,1,1,1,6,1,1,1,6,6,1,6,6,1,6,6,6,
   7,7,7,5,7,5,7,7,2,2,2,2,7,7,2,2,2,2,2,7,2,2,2,2,2,
   2,2,7,7,2,7,7,2,7,7,7,4,5,4,4,4,5,4,4,4,4,4,5,4,5,
   5,4,5,5,4,4,5,4,4,5,4,4,4,5,0,0,1,1,0,0,3,2,3,2,3,
   0,4,5,0,6,7,1,4,6,7,0,0,0,3,0,0,1,0,0,1,1,1,6,1,0,
   3,3,2,3,2,2,2,7,3,2,6,7,0,4,4,5,4,6,7,4,8,9,8,8,9,
   9,8,8,8,8,10,9,9,9,11,12,9,13,9,11,11,11,11,11,10,10,11,9,9,11,
   9,9,11,9,9,9,9,9,9,9,11,9,9,11,9,11,11,11,11,9,9,9,11,9,11,
   12,14,14,12,14,14,14,12,14,8,8,8,10,14,8,15,8,8,8,8,14,8,14,8,8,
   8,8,8,8,8,8,14,8,14,8,14,8,8,8,14,14,14,14,8,14,13,13,13,15,13,
   15,13,13,12,12,13,12,12,13,12,12,12,12,12,13,12,13,12,12,13,12,12,13,13,13,
   12,12,12,13,12,13,10,10,10,15,10,15,10,10,10,10,10,15,10,10,15,10,15,10,10,
   10,10,10,15,15,15,15,10,15,9,9,8,8,8,8,11,12,8,13,9,14,10,10,11,14,
   12,14,15,8,13,9,8,8,9,9,8,9,11,9,8,14,8,8,8,8,12,11,10,11,14,
   12,12,13,8,13,14,13,14,10,10,10,12,14,12,15,16,17,18,18,18,19,20,21,18,18,
   18,16,18,16,18,16,16,16,16,19,19,19,19,19,17,17,19,18,18,19,18,19,18,18,18,
   19,18,19,18,18,18,18,18,18,18,19,19,19,19,18,18,18,19,19,18,20,22,20,22,22,
   22,20,22,22,21,21,21,23,21,21,23,21,20,20,21,20,21,20,20,20,21,20,21,20,20,
   20,20,21,20,20,20,21,21,21,20,20,20,21,21,20,16,16,16,17,22,23,16,16,16,16,
   16,22,22,16,16,16,16,22,22,16,16,16,16,16,16,16,22,16,16,16,22,22,22,22,22,
   16,17,17,17,23,23,17,17,17,17,23,23,17,17,17,17,23,17,17,17,17,17,17,23,23,
   23,23,23,17,18,19,20,21,16,18,18,16,16,16,16,22,17,17,19,20,22,22,23,21,16,
   18,16,18,16,18,20,17,19,19,20,22,20,21,21,16,16,19,18,18,22,16,16,16,16,16,
   21,22,22,17,17,17,20,20,22,23]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok278 : Cert 278 rules278 refs278 := by decide +kernel

def rules32790 : List Nat :=
  [1530900852477891055175872160316646010690936063784440064,
   1530804487568174846533248043246226578850134311142214144,
   1529451041471011278576686140956149044131415009773801504,
   1526455054547535516735689985164735679171571149110297120,
   1529306494106436965612749965350519896370212380810463296,
   1526406872092677412414377926629525963251170272789184832]
def refs32790 : List Nat :=
  [0,0,0,1,1,0,0,0,0,1,2,2,2,3,2,3,2,2,2,3,4,5,4,4,4,
   5,4,4,5,4,0,0,0,1,1,0,0,0,0,1,2,2,2,3,2,3,2,2,2,3,
   4,5,4,4,4,5,4,4,5,4,0,2,0,4,1,3,0,0,2,4,0,2,0,4,1,
   3,0,0,2,4,0,2,0,0,0,2,0,0,2,0,1,1,1,4,1,4,1,1,1,4,
   3,3,3,5,5,3,3,3,3,5,4,5,4,4,4,5,4,4,5,4,4,4,4,4,4,
   4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,4,5,4,4,4,5,4,4,5,4,
   2,2,2,3,2,3,2,2,2,3,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   3,3,3,3,3,2,2,2,3,2,3,2,2,2,3,0,0,0,1,1,0,0,0,0,1,
   0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,1,1,
   0,0,0,0,1]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem ok32790 : Cert 32790 rules32790 refs32790 := by decide +kernel

theorem certified (D : Nat) (hD : D ∈ zones) : ∃ rules refs, Cert D rules refs := by
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl
  · exact ⟨_,_,ok105⟩
  · exact ⟨_,_,ok278⟩
  · exact ⟨_,_,ok32790⟩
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
    (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (sub : D ∈ ([278, 105, 32790, 24585, 2105353] : List Nat)) (E : N ≃ W)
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
      · exact False.elim ((by decide : 1 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
    · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact False.elim ((by decide : 9 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 129 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 2147483649 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
    · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · exact False.elim ((by decide : 22 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 8201 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 268435465 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
    · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact case105 _ shape
      · exact case32790 _ shape
      · exact False.elim ((by decide : 16777238 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 134217750 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact case24585 _ shape
      · exact case2105353 _ shape
      · exact False.elim ((by decide : 268443657 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 2415919113 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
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
    (D : Nat) (sub : D ∈ ([278, 105, 32790, 24585, 2105353] : List Nat)) (hd : D ∈ charts (count u x))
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
      · exact ⟨by decide,Extra.case278 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case105 _ hw hExcess⟩
      · exact ⟨by decide,Extra.case32790 _ hw hExcess⟩
      · exact False.elim ((by decide : 16777238 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 134217750 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim (Extra.case24585 _ hw hExcess)
      · exact False.elim (Extra.case2105353 _ hw hExcess)
      · exact False.elim ((by decide : 268443657 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
      · exact False.elim ((by decide : 2415919113 ∉ ([278, 105, 32790, 24585, 2105353] : List Nat)) sub)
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
def archive : List Nat := [447658022865496425, 456665222118140265, 457860185099163753, 479183220249749865, 487299608926011753, 488190419502393705, 2064153215490498921, 2694957191874504345, 3199360350022559385, 3790170966804568425, 10101968454042429465, 10633111527745808745, 10777226715788110185, 11137514685893863785, 11137796092687968585, 11281629873936165225, 11860621497173449065, 11902100573463459945, 14072237459025254505, 14569539008475867225]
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
def b0 : List Entry := [(105,38550,23,0x438ade353a751751244bc2518102446ab1acc091076648bf3cfce9b1c7e9d3a156d73934ba384d363cc0c3f3ee4c9d20d8a1136d89161b4e9d0b3734c5c652c271d9a32c0c106a51b1624946b53a6da912a2e855b369cbacb1699530bc3878e9a32c0c362c52b3528dcb15402083324cc8a316ccd93),(105,136854,14,0x15ab40acc9a37f975122309f7060e1a6a559932e21810284a1cbacccbb3246c9c59b59a946a5ce95aedd2952f3cf8d464c5ae1e79316),(105,8394390,28,0x40ab562d69d61f1a3c987166049e9f5a3de991a748d6ad1ac53c5c6554b0bd3a6e89332f8d0e3cc0892a858ad3ab59e1e3a4d81268598116854a55acc09542c558116050c10a1422d062cb8512448c269e9d32d8b3326486b52a44a50a36d18b666c992a56d18b666c9dbeb9cd24709b664c9117069c193080808),(105,16782998,11,0x53a7029d45d4491230946c59a952e2181024462cda6d4bb52274ac69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,134223510,23,0x1163436f3cfaf1e2ead0ab5ac798b2ba984ca010c0c3c38fcf9e2841992462d68f3acc8931d3aab628b4e8f6c7930e2c366d08d5971e1d4db126e4cb201041a946a447b53a94695),(105,394902,13,0x55ab19a40982160c3922e2e3cb0e0c60610082039b162e527409152b3c3c718143042a344040a4c38213161cb47ad1875295),(105,1181334,15,0x1163435f5cfb72e4e9d36c48bab368c98b2d36b352e7570c5c793161c56ac69cd8f166f599925c789af3e98b0e2eb462d3a94a8d),(105,16909974,30,0x11a6c39759992665cd93aede79f2e8c98b4a546ae1eb860ea14eaccd32a103308c4a34a936c5d00820d8a362498716),(105,537003670,14,0x56ad02b3268e2ea244615831c1838699936a54b886040a129b0245660498143042a344040a4c38212951ab87ae1879316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(105,1073874582,29,0x45ad0284c9abe9ab368c98b7a7c79c5030c0898b2a1c18804104c38b352ed4a159d0245660498143042a349870a2020213161cb47ad1894a8d),(105,9438870,12,0x1022c6593e6ce7878e8b8796281e661cb1a0f33098a46a8996449891274e9b0244559b464c58f385a6d6b179e9f33621d3c0ecf9b16c899a7a64e30304971e6a44ea62cb878e2b561cb666c9d3b175d9f354ac4ec0ecf9e38987167668c9b464c5b030c09115a7568f4a54690a1421c58d39b1e2cb47ac1c366c6b36ae70e34c9f8787dc699c27ce1a6c78cab365970e1ed4ea51a545b326488a83080808),(105,17827478,15,0x1163435f5cfb72e4e9d36a44bab368c98b2d36b352e7570c5c793161c56ad5871a7363c5978e16cc99722b462d3a94a8d),(105,135267990,23,0x438b19bcf3ebc78e9d3968c1ed8f261c586cd9b1a9b6245970e18d488f6a7528d2a2e845ab22756ffce5d5f0f9d62f2f85c1a32fcfbc38793161cb47985a30e8d8d366ae1e31a9d1c946b72c5500820cc933228c593),(105,537921174,15,0x4687157d73edcb959d56050b76f0383864fdb7065f1f3460448606100820ccd916c5d2956c48f2d18349d3a6d8b92566d193165ab5687169b522acdaf3e5578d16cc99724b862e3c98b0e),(105,150996630,29,0x116853ada658a68616448b136a5d00820d4a3522567408756ad6f39757530f98b2ba984cbf3ef0e1e2ec0914b2c4c91275dba3265e79f1642a344040a4c38213161cb47ad1894a8d),(105,553649814,30,0x469b0e5d56645997364ebb79e7cba3262d2951ab87ae183a853aba658aa8616244a936c5d00820d8a362498716),(105,1610614422,20,0x408b19a4c38b060ea13a853b7ce4d288e17070d5b00a000208000a020c67dc1c7068cb3368c5936c5c88f5030c3624987161b426d08d4eddb1000302000300020c67dc1c35d62ca89617071c1a32ccda3164da971cd8b121ea06186a4528d2a224538b2eab32e6d68f1b59a976858aa3164d81260446303080410),(105,151126678,14,0x56ad5b3c17512c2cc9b52a5d810284a44d977d9516461163570f10b862e1479316),(105,1090650774,27,0x10eb45ab3968c5a3ce8d9ebeb9f1e946954c38b332ecc9139d166d66a51a973a56bb79e7cba52a353161cac7ab148c98b),(105,151257750,21,0x1366c65902a106850e4ea1761ddc0f8d19175c99f5f7703e346519316f8f9c6a5c8a020d8a1e50284165c3878ca14eb6fa629a184b136a5d00820d4a35227528d),(105,553910934,30,0x11aac3a73958a563cd8b9ebeb9f1e8c5934a34ab62ed8a16912e6df6546918468b5c3d01010b862e1498b0e),(105,1610875542,24,0x102ad68d0e9c8f3ae58330f5ce8daf8701f39e7352e661767dc1c35e758ae661767dc1c7068cab1e3158a362edb73eccda31744c931c5e62c4c38654385928d2ac0a30224274d8b0e5d0f3ae58530f5cd8d9f8701f39e735287e1767dc1c35e758a87e1767dc1c7068cb32e51991364edaf3eacda32728d0b2a3ea344a54a4c38353161ca06281480808),(105,687866518,14,0x15ab56a382ea248e122d4ab3265d810284a44b9b6546964611a2d70f10b862e1479316),(105,1224737430,13,0x156ac0ab4b05d4491c249b16664cb886040a119d22043ab57ce5d5d4c3e62caea6133d737a8561e72bda5309a7a64ff5cd8b95879cac697c269e997a7ce176048a596264893aedd1932f3cf8b202aa344040a4c38213161cb47ad1875295)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(105,1761607830,13,0x102448971a8b9334fae5130ac3ce8e2256139ce4d22661d3271a4709c35d52c98561d297192b09cca9699330e54b8d3384e1a325d8146048896464c5ad1eb870a1922743ab57ae54289c3cd8e144e139ce4d284e1cac71a2709c35d62ca8561c6c7192b09ccb1699530e3638d3384e1a325d81229658992298b131cb47ab162968c12425cb871a8b93343ae5444ac3cd8e2256139ce4d288e1cac71a4709c35d52ca8561b297192b09cca9699530d94b8d3384e1a32ccb94664889626b870f50305516324c91464c5cb5a3d40a522c4a02021295),(32790,10729,30,0x13e144af7e8d8eb6c1e630986870ab220cc89b64689d62ed8b1424b862e143a5429d519104851f1c1848d5367650896264893444853f3afcdbf2ebc71f),(32790,2147486185,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,26857,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(32790,76009,30,0x13e144af7ebdf9507679d6c8c3b3ceb6c6130a4c891075a1c2acc89b64689d62ed8b1424b862e143a74a85519164851f1c246865367650896264893444853f3afcdbf2ebc71f),(32790,534761,28,0x1128d290a28181088512685908922d0ab4205254f8326a312ac481923418483041091127d11214b042428b070c),(32790,4204777,9,0x4a852a8b226c881a243a644a531a1c20a8d141d4184830412145c38622242a8d185128b42a5150e5030532244c8293221091),(32790,33564905,12,0x152a54610a0c812a040a30c89166244a909f2ab36a54bbe1a590c2e0c107e6cd37265cb527c59f1a3c8890a5820fac1c71214),(32790,67119337,28,0x1128d290a28181088512685908922d0ab4205254f832693126c481923418212242418127d11214b042428b070c),(32790,2147494121,26,0x42a352428a060424185191642248b226c881299064d2624d89032468304244848302521418a842224a870a),(32790,2147551465,12,0x4f85525546458d2c105561c24b850e83524d46254cac105961c22b072d1235214),(32790,2148010217,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,2149583081,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2181040361,12,0x152a54610a0c812a040a30c89166244a909eb072c1a71214),(32790,2415921385,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,26985,16,0x106151a54e7b73edc3972cd0a1588c2a559edcfb70e5cb569edcfb70e5d9acaa681385c9936dcb962a60651a572e70f3a9a185f9f726cf1d6871c183465a16685520c284c5518946a5ab5c3cdaa8617e7dc9d3c6dc1838c8d19645863428559134428909854a252a966cf0eb6b2185f9f7478e9b7060e1a18d0a161551916605093132c4ab12684491),(32790,2147494249,10,0x52a5498449eb268143e16e5c3ae1c30c34285989126427ceacda951a9678cdb590c26d0896265c183845b9520dc9972c90a0cb365089234e9312046d9332e8dba30783aa1c69112),(32790,92265,31,0x1068d1b2ced2214fcf322cc8d123ad6e2418fcf342cd0e147e74d95274e9ca4429d9a246d9ca442991a24ecd935220c89935ebc4b366e3f3c6cc53b6c8d127e6ceac3831a142c56bc2b366d3f3c74c55bad0e147e74daa34299122cc4a93115d895624cca11246cd942248dab488512a746a5c4830a5d38c8b15254aa5c4830a5e385aa6dae73af84a322c4908962548db2668cbf3cfcebf365d787)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(32790,551017,12,0x54a906a30852052810619122c258912a420c9a8c4ab120648c295519166440d12a0c11122120c0a42444ac1071214),(32790,33581161,8,0x42890545030c0811a346c5e7db60f309e17e6d7876e5cf9e6458c34385591a2745a15644da1c606191a20848892952a322c4161c4850612a54a0c4a4d0b1450304b1224c82a348890a),(32790,2147510377,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(32790,2147559529,26,0x10a74ea9296083879214195dbc4b8d4eb43958f352252a2c3890a0c2a5d7871cc8b32264a7ccad52956a8dca9726e8c1c3cdaa6f72c60f84abe387aa5193f77c34b61f78cdc5b0b93a6df1e7060ca11244e372adc9972c90a0c0ea842224a870a),(32790,2148018281,28,0x1128d290a28181088512685908922d0ab420527ca8326a312ac481923418483041091128890a58203a428b070c),(32790,2151688297,10,0x13e24c9949a10546841c29420b0906140812424d2624d890334a931264151a10844914850607893293420715085468a2e1839112),(32790,2181048425,16,0x10a54a8945a156044a2c18217871cc8d322cc8992893262a1039a1c6854a4f82c242810604d2a949b77c34b21878cdb590c26cbbe3ce0c2a1058e312a6989342248875c39214188890a),(32790,2214602857,28,0x1128d290a28181088512685908922d0ab420527ca832693126c481923418212242418128890a58203a428b070c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(24585,37110,9,0x176edd9d01e6943851385c1a30d0a10562d40814f8f1f38565408756edacb171a670bb36698125c78e303052895624499014a45a9106569d),(24585,39030,25,0x136f48a943cd69508c246e1828808085c28f3d3ef4e3d2a7604894e0d18b8f2f53cb171a670bb364d81234d0b342ac089439718147070c2e3c2882d3aa4409),(24585,561270,9,0x176edd9d01e6943851385c1a30d0a10562d40814f8f1f38565408771e5eab778c5f719c2ecd9f2e69a166045a152872f3838e0d180eb8f1014a45a9106569d),(24585,39270,24,0x102850874d84911c4c2e8d39326ea319ae44b93a64b329ce853a3c69b962a5c3b326488ddbb3685e65e6d8b096126e8d1e68589392224a99bd7af5163ae4c2c8e164489d52e45e993ed0a963570f1dbb79a167068cb42af0f3c3a70a04a756b356de658acae13cf4e1da264b15b3656893b51c1ca255c1a32ccd97461c9b024c08a008c0a10),(24585,561510,9,0x5dbb767437fbd6f923e136dcb87562c53e3c7ce15872efbfbd75e50e357dc47091b040a383070d372cdca973eb8f0aa156ecae31adc2b0ae3c2ac1a385289520e48b9306c3a9166569d),(24585,626790,26,0x4ebb225d4f2a914230dc305100416216893af8fbe38f8b1e93021dc7976ebfe317dc670f1abee2384897766cfb42c65a152872fbfbb75c1c32dca973ee8d985a743845c784aa16a840a),(24585,39990,30,0x11a9d7a6ca9b02240dbe347c952a7598142241950a1b6aa248e16a54a117460d48b356e698b8aa585f1a3854cad3a25008606181460448122e8c987bb1e9d3ffa99b1f09b248c987a14ed5b1032000000000000c6804230edcab02264c13be6c83628d89175a24ebe3ef8e3e3459706),(24585,562230,31,0x4d9d0e059b2c0898566d49920a440b7f7aed6bb0286f5bee23848a83021a103850abb3268da72e98b23161c346bb02ed16244a905220cbe388c5877c597063c264c9a2c48bd2a8c3a0202c43d32b449d),(24585,627750,22,0x13aec681125ffe3640f84ddc30d8b94462c407931e47fe3058986f9b30d8a17461c5a010116893af8fbe38f8d1e810e6d4bcf4f95af66f3834618917a64bbd3ef4a9cbd69e183948d3624d8b943aa448b10b8f260e98206),(24585,1074303030,24,0x4d8155ad98775b9f0eac59ba264b9560498116050828102674b9142831af6f96d8491c26f03a3669e9c2cf4fb52e55c992446e3c3851010108c38b0d024c78d27ccb15d6c2f4fb838a8d3d2a64b3024c08ab365d814461c590502170614b449d),(24585,1074303270,17,0x1027439b265b93664eb1bb75e50551247130b72e48c34287ce15a142ebfbbabee248e16858e173f7df9f6a5cab93648a39306569d121e6c68f418b93262a946a5559b2ea8d163aac4a30e2c543a141954a976a7dc491c27de9d7064e15746cd262c48c2428b850b4c1c304896aa3ca8f4a9d3948b1a604970a606032008c0a10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(24585,1074368550,25,0x13644893023f98b0b8984ba30eb835c2811c91546959b1628c54691a74bffc6d41f0aa357cb9b462c507aed8ba60e18b5c305100410f4abd3ef4e1d95021dcbb46ebf726cfb52ed0b112a51e5d7f8d6fb83e17244dda644b8c5f719c3c6afb88e1226b03224e48bb346cb9f6859a152872ed5b6ff03224d0b173ee0d143944ab922e4d980eb83045a7452916a4409),(24585,1611239430,5,0x408d3a246932f2c59594c3962e32b6139d62ca8961e317194b09c25ae4b288e1d727164709ceb5512470f1ab892384e12226d51a32a0c272e59295288c58a0f0ea547956ccee36b8b8701f6c48d976245c1a7064c1c2d51e56b53b8dae361c07da91365d9127069c193072c59b3534b22461c0ecf92226cd51b56b03b3e48dd2d3259185d9b3444cbc396df9fcb1616570e58b8b2b84e758b0aa5874c5c552c270973930b23874c9c591c273ae58491c3ce8e248e1384889ba56703f3ee0e11746c91aa36b03f3ee0e12726c8b83464c59b37db9f36628996a44b962b5e45d4185c25ed5ab95f01f6245c19386cc5234d89362e5acd9b95f01f6449c1a6858e1b3144cb522d4b95282d70a4e1c308910e34791272c59616c3962e32b6139d62cb0961d317194b09c25ae4c2c8e1d327164709ceb5612470eba3892384e1222acdaa3464c172c94aa4282c52010943a40c11689),(2105353,537002678,20,0x409b0e6579d61c997c69f9b7860f260c7da16395e35cbf7acb83268d985c78334385979f1c4e9ab368c98b1f3ebd39cd83122ca0523262d60e5a3c608af227d6acb831e1cd0e2d1e31818462d81226d0b201041a97),(2105353,537004598,7,0x57a75674e5a307b63d187360cc0814245a7cda8b0e3528dcb270cb040c1cdcfa71e5d193),(2105353,537004838,20,0x57ae8c98780d08340859a97),(2105353,537527078,14,0x1361af16bc38f8152b565c783352ed0b3030c0914587082d1eb020c),(2105353,537922102,7,0x4d814e9d190e5558587073a346c5303065b96249c317a6c09352e448519d4ebce6c78b120cb072814d4b91404040caebcfa72e3d193),(2105353,538444342,7,0x13e5cdad3db9f2f18b2e3cb8328103050e993a757996eb99c6cac26df1a5060e163c2938610b462f1cbcfa72e3d18b),(2105353,537985702,11,0x53a6d48979b3e74aaf4e7360c48b3f2e20f3b347e02c08b040e562862b1e6d193),(2105353,537922342,7,0x136053a71a8b9bdff9b54ce15c28f373e6d61c6060c8e6e589270c5e9b024d4b91213a72aa6e8dba2468f2c382960e481820caebcfa72e3d193),(2105353,538444582,7,0x13e6cb9f5b799f587c259b973eb8f2e0c29604183a24eaf3954c7c70d0a2c7822d189c32f1cbcfa72e3d18b),(2105353,537987622,12,0x13e7d3a75e9ce813940a10902069ca940814d833a3478916226db973e8c98780b022c103968f),(2105353,538509862,12,0x4f9e8c58780b022c103968f),(2105353,537925926,7,0x1368d3a71a8d3bdb54da4761eb66d22b08a3d29d0a34dcf9b6060c8e6e589270c80217215e9d3b161e1c7478d5930c08127264d9f6a5c889aebcfa72e3d193),(2105353,538448166,27,0x10e5cb555db3a249c3167478d2f1c2979f4e5c7cb9f3ead8a0e891aad94cb123e12d5971e4c583302480210b261c9922dcb9f1c2968f121e6ab1eac48b),(2105353,545788198,4,0x50a942854873e4cb726ccad123e30e4c183c79e98706b56f0196c18f4ec0e0c867478d2f3eacdab14bc72b123d1871670c122c46832a17a8cb942dd0a746cc8e6871d1e30689342c903352251010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(2105353,545331238,15,0x10eac08d1af4a5428d5ab861f1a6c4970a3cbcfb43858726bd48d3438d8f36245af5a6c48b4a34b8f2f3eb850e0c223489322f2f3eb8f343860c8a1cd0b240c804042926254b36940aa468c3336cc9160cd4a200821899224e0448d4ef3438d8f122cd48941122449554dd12746cd19302900808bc7270cbcfa3261d689)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(105,6038,11,0x14e9d3a8ba892206128d8b352a5d81024462cda6d4bb52274ac69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,7830,30,0x11a853abbe99631e16244a936c5d00820d8a36245a2cdacd4bb52874ad76f56af97c6ba985e1c3a51991265d2959e7c6ae1e98b0e),(105,71318,15,0x10e2c65f5cfb72e5ab566648bae3c98b0e2b56ab3225d69d4a54693a74e2b7a6d89165e7c6b52a44bab368c98b),(105,530070,23,0x116337977ae71a1e17e79f9d373c5af1e7c74eaad8a2d3a3db1e4c38b0d9b42ed97e6cfd13241a916a507b53a94695),(105,33560214,11,0x53a6c69b52e5581024466c5a6d4bb52254ec69d4db126c5cf16aedd3162f3cf8e4a546ab1e6d193),(105,2147489430,11,0x53a6de9b62459a95225e6c5a6d48b52e54ece8d4db126c5cb1e9e386ab1e6d193),(105,133014,15,0x458d0d7d73edcb93a74db122eacda3262cb56acd4b945c793161c56ad58cdeb3324b8f135e7c7362c5ca2d3a94a8d),(105,140950,12,0x11a02cab56d64d2060b84d3c3075b126c78bd42ad0a1c214283628494184040416ad5a034acd4b955870430205092e3c98b0e),(105,149142,15,0x1157c3ad5a6d68165c99506043020786353a5199b255cb372e4cfd3a75aedb7335e0c3064e3f3e79a9d6c59a942e49193566c595ab55a409820e48606100820d8b2d185ca252ab4e8d),(105,198294,30,0x11a6c8a8d0a557851e1d3862a342930e084a546ae1eb860ea7567afae7c7a51a55b14a46918b26d89362e98716),(105,2229910,14,0x15ab5664d1bc0b17512230ac18e0c083e70d3326c08122e526c091598126050c10a8d0a202130e081ab87ae1879316),(105,4327062,29,0x116050a1361afbeb8f33363ab9f274d59b464c58f5030c12113165cbfbe944c6613e6171e5c3c70ca87100820d4bb5285674091561cb666c9b79e7d193165d8126050c10a8d0a4c38808081cb47ad1894a8d),(105,33687190,30,0x11a6c091598126050c10a8d261c28808084a546ae1eb860ea14eacc5950e0c4a34a936c5d00820d8a362498716),(105,67241622,14,0x15ab32acccb936040a129b0245660498143042a344040a4c38212951ab87ae1879316),(105,268568214,14,0x15ab34acd4b9560409149b02456604981430426081ab87ae1879316),(105,1050518,11,0x1166d36a5da913b4e9b52e4559b1e56746ab39b1e2eb4e96195dbcf3e5d3161d1a9d36c48bab365968c5e387a52a35193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(105,1052310,23,0x1163379ebc79fa156b48f2f8dd5f0f98df1af84cbc386199b3d3cfad1eb461d402083324cc8931d3a72d183db1e4c38b0d9b3632f6e7cb2e1c307b53a94695),(105,1058454,15,0x4686bead5b5934b1e2e134fcf1d664999b235cab72e7c9d3a6d8b92566d193165ab5686de9b522acd955e7c5b3265c92e3c98b0e),(105,1115798,15,0x438b197d73edcb969b5971e6a5cea62cb860e2b56ab32e4569d4a54693a74e9c58cbc70d6c59a952e488ab368c98b),(105,1574550,23,0x458cde5d5ad7ae9221e160409117e79f9d373c5af1e7c74e9cb478c6c7930e2c366cd8cbefab362db1e6e7cb2e1c3c6353a94695),(105,3147414,23,0x10e3379b5a6d35d244b170b02045f9b3a4971e193c6af1e7c74ea6d892b363db1e4c38b0b9742cdbb2fce9f3144ca0104199166487b3368c593),(105,34604694,27,0x439b166d36a45a973a5464e8d4db126c5cb1eaedcbcf3e98b0e4a546ab1e2e855a25483322ccbb3248c593),(105,269485718,15,0x458d0d7d73edcb93a74da912eacda3262cb569ab86353a5d71e4c58715ab561c6a6d892b36bcf965e385b3265c8ad3a94a8d),(105,2148533910,13,0x156ab79d3968f18d8f261cd8916664cb919d0e5d5665d991364e78b1cb47ad1875295),(105,16779158,29,0x45a14eb69963021859122c4da9720d4a352256754694eacb666cba3164d81260448144c5a61c1cb47ad1894a8d),(105,16780950,13,0x55ab5692ea24887849362ccc9976040a119d5dbd6a157cbe35d4c2f0e14207999266449974c5a79f1cb47ad1875295),(105,16787094,30,0x11a1cbacccbb324cc89b275dbd3a769d1a3649a912a5e79f464c5ae1eb860ea7567af1f5cf95462c9b62ed8a362498716),(105,16844438,29,0x1167439755991665cd93aede79f2e8c98b4c5872d1eb460da75a7afae7c7a61c59a94a26518b26d48b52e94695),(105,17303190,29,0x11674baedcbd67e5df9e3e6ebb72f3cf8b4c5872d1eb460da15a66fa63419846261c59a97a26500820d48b52894695),(105,18876054,30,0x469b0e5d6665d992364ebb72f3cfa3262c6ae1eb860ea131653d32a25330936c5d69d5a3c68c4022a1c20d8a362498716),(105,50333334,29,0x459d0e5d56645997364ebb79e7cba3262d3161cb47ad1836b53a1448136a4530e2cd4bb52894695),(105,285214358,13,0x55aad2ab62e598102252740ab59812234eacb666d18b2e4d8126044a262c426081cb47ad1875295),(105,2164262550,13,0x156ab7aad8a16664c8979d2e1d56645997266e78b1cb462d1e75295),(105,536872854,14,0x15ab56a2ba892206122cc9b52a5d810284a6d4694eacb666d18b2e4d81260448144a5661c1ab87ae1879316),(105,536880790,12,0x4680b2ad5b5938d182e134d8f33265d81260608d42ad0a1c214283628494184040416ad5a034acd4b955870430205092e3c98b0e),(105,536888982,8,0x50a10e8575d44911b0976c59a95282d99324466c55f0eb50add6e91e3617468f333651991255cb372e4cfd3a6d4b91566d19316547d469429dacac99a5309a666d18b6c789b62e45b122c5129598706a81861010),(105,536938134,15,0x11a1c55f5cfb72e567556c51b173cb46252a349d3a6d8917566d193165ab568716b35285578d16cc9922eb862e3c98b0e),(105,538969750,14,0x15ab5664d1bc0717512230ac18e0c083e70d3326c08122e526c091598126050c10a8d0a202130e081ab87ae1879316),(105,541066902,20,0x408ad274ea1414491206c2cc99222f0c1e1f3072c18706d09b429afbeb8f0eae7d99b462c9b52e487a81861a914a34a88914ed58b4f0f1c3748d23164d81260446303080410),(105,570427030,14,0x56ad02b5162459936a54b886040a129b2205560458142062a344040a4c38212951ab87ae1879316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(105,603981462,14,0x15ab32acccb936040a129b2205560458142062a344040a4c38212951ab87ae1879316),(105,805308054,14,0x56acd2b352e5581024526c8815581160508184a566081ab87ae1879316),(105,16909206,30,0x46a7567af1f5cfa51a5518b26d8bb628d89169736bb72f3cfa52a3651a464c5ae18b852e1e98b0e),(105,16910998,14,0x56ad5b05d4483c2d4ab3265d810284a44dbeca9e230cc393cf8d5c3e51a10b852e1879316),(105,16925334,27,0x43ad16ad5b37db1e767ccad1e50e8d9ebc7d73e946952cccbb3244e2cdb35e9df6c78916767ccb52e74ad76f42ac85a310083a41b146c48b179e7d2951aac7ab148c98b),(105,50463382,30,0x11a9d59ebc7d73e94695462c9b62ed8a36245a5cdaedcbcf3e94a8d464c5ae1eb862e1498b0e),(105,84017814,14,0x56accab332e4d810284a44b5c3e50b10b862e1479316),(105,2164392598,14,0x56acdeb352855993245e5cd5c3278d16b852e1e79316),(105,1073873814,11,0x14e9c665698182128d5b9ab864f1a7d58f546850e6c58b929d49956cea8174b0cd6a7528d2ac0c1760508124c5a51a1cac7ab146d193),(105,1073889942,12,0x408ab2b5687226ab1e285b53acc99760609542cd0a1c2b56ac8872d99b274d59b464c5ad1e29b162ec0930305169d4a54690a1421cb666c9b2946919316a05362c509283080808),(105,1107427990,8,0x50a119943942d50a352e5ae1e2999b462d9972639b16284a74b872eb332ecc91b263e932464c94a342d3161ca06281461010),(105,1140982422,8,0x50a0ca5c696b878e14ccda316ccb936c589149d2e1cbacccba62ccc91b263e50b1ca05281861010),(105,17040278,30,0x11aac3a73958a563cd8b9ebeb9f1e8c5934a34ab62ed8a169736bb79e7cba52a3570c946919316b852e1e98b0e),(105,17042070,13,0x55ab5705d4443c2d8b33265d81028467576f56fed7c6ba985e1c3cccd9466449974c5a79f1cb47ad1875295),(105,17048214,23,0x438cde7af1e7e853915971e18ac51b402083528d48951d3a72b143db1e4c38b0b972e32f6e7cb2e1c287b3368c593),(105,17056406,15,0x10e2afad5acb932fcd9e6a45a9d295cb372e7cad5aaccb915a752951a4e9d38adeab628b4e965e7c6b52a5c8ab368c98b),(105,50594454,29,0x459d0e5d6ad2d99b2e5171e144ebb72f3cfa3262d3161cb47ad18369d0a2409b522d4bb52894695),(105,285475478,13,0x156ab4aad8b9660408949d22056aadefb3364e5bf373c59f2ec08945c79316202a6081cb47ad1875295),(105,2164523670,13,0x55aadeab62859993225e74b872eab322ccb9b262a78b1cb462d1e75295),(105,537133974,14,0x56ad15a5c606084c397a5ae153c59f5a3d61c1835a952e526cbbeca9e370cf3f30e4a342c6ae1eb862e1479316),(105,537141910,14,0x15ab34813160c10724485c3052010c0c302241a952e5245469429cb5c3d18b26d4b986a44a94404261c10b862e1479316),(105,537150102,15,0x1161afad5a5a67943018682830237c533c6c24053f3679a91295cb372e7c9d3a6d4b91566d1931656048aac0a3022608546956e4396ccd93c2caa65308b5028c363c45b172c5261c404042d1894a8d),(105,537199254,22,0x13a74eb4f30a030ad1aac58f502060aab3164ed2d80f330d3566d19316a0c0f502840c4a36a1c2ad8a362e7930e),(105,539230870,14,0x15ab348136c714205c37ad3f367dc1a30b850f983560c10724485c3052010c0c102e5244b9b7d954a6e11a2d70f10b862e1479316),(105,541328022,24,0x40ab3164ba74ef697ccc1985d993fa5532e661767cd1b5c78ba3262d70f5c2870ca87128d2ac08b0284274d8b0e5d0bdbd93367e17064e6f54ca1f85c1c355cfb32e51991364ed2b3728d0b5c78a8fa8d0a252b30e0d1ca06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(105,570688150,30,0x11aac0a13940a5030c0898b2a1c18804104a34ab62ed8a16912e6d16245295464c68b5c3d01010b862e1498b0e),(105,604242582,30,0x11a44b5c3e50b10b862e143aad0814272814a0618104662c4020654384128d2ad8bb62898716),(105,805569174,14,0x15ab348b2242e143181840206b02241a952e5244d5c3e60d10b852e1879316),(105,150995862,14,0x56ad5a8aea24881848b326d4a976040a12974997554091784812464e51a16b852e1e79316),(105,151003798,30,0x46a14e52a462c552344db17402083628d8916912efb2a2c8c22c42e14b87ae1898b0e),(105,151011990,23,0x115bc39ebc78b3f56ad0915957992850d85e1c5a3cd1e1480410664968c3a51991462c9d5a156cdc5a31e9c32759932045b146c79b122c36ecdbb59f9e6e58f8f38d4a3932d48a51ad4e95),(105,151061142,14,0x15ab328722a6922c0c2b878c942150a1669993245e44d97655016461163570f10b862e1479316),(105,153092758,30,0x11a85395d6fa645611480452344c83624d8bb6285a44b9b6552964611a2d70f10b862e1498b0e),(105,155189910,13,0x55ab558b46feb2ba88e13e70cb326c08112e52748810ead5ca65d42b0e57cca1584fe564cb9585e9f385e91a6048a596264893bedd1932f3cf8b5c7880aa8d0a202130e081cb47ad1875295),(105,184550038,14,0x56ad5a8b122cc9b52a5d810284a44d977d9516461163570f10b862e1479316),(105,218104470,14,0x56accab332e4d810284a44b5c3e50b10b862e1479316),(105,419431062,14,0x56acd2b352e55810245244d5c3e60d10b852e1879316),(105,1090519958,11,0x14e9d3a8ba892206128d8b352a5d810244675265569cd6a7528d2e5581460448124c5a51a1cac52b1e6d193),(105,1090521750,13,0x55ab5692ea24887849362ccc9976040a119d5dbd0ab22de57c6d2f84d637c6caf84c8a402199b284199266449974c5a79f1cb47ad1875295),(105,1090536086,13,0x156ad5a4ba892236124d8b33265d81028461cbaaccbb3226c9d76f4e9d9726489b6c48b17464e79f16b47ad1875295),(105,1090585238,27,0x439d166d36a45a973a56bb72f3cfa52a353161cac7ab142ead69ebc7d73e987164a34ab324cc8b32e8c593),(105,1091043990,13,0x156ab18155bb4b1c5d4470ac1870fb62c5c41960408949d2e5d76e5eab4aac08907a70a3f2e7cd8aaedcbcf3e2d3161cb47ad1875295),(105,1094714006,19,0x4b96be2d76e5ca9fab5599722b4ea52ab460d5c3878aa12954daaccba52a3570f5c3070a402291a20cc933226d18b),(105,1124074134,27,0x10e7459b369b522d4b9d1856bb72f3cfa52a353161cac7ab142ead0a240ab322ccbb3248c593),(105,1157628566,13,0x55ab5693224d8b33265d810284674b872eab322ccb9b262abb7464cbcf3e2d3161cb47ad1875295),(105,3238003350,11,0x14e9b7a6d89166a548979d366c5a6d48b52e54ea62c3278d1cac52b1e6d193),(105,687866262,30,0x46a14eacfdf4ca03f08f4a34aa3164c8362ed8a36245a5cdaede79f2e94a8d464c5ae18b852e1e98b0e),(105,687882390,10,0x4086aab568b5a4b933ce4512361cb164a1b0995a3d68c12786b52a5d8112948b3224689c89b5dbd3e6f997470df4cccaf84cb63cc0a116c48b179e7d2951aac78c562519316426d469429cbe6c994470d94ccca984cb63c3d18b26d8b916c48b1498712951aa04a81880808),(105,721420438,14,0x15ab40ad458916a559932e21810284a44b9b254891a2d70f10b862e1479316),(105,754974870,14,0x56accab332e4d810284a44b5c3e50b10b862e1479316),(278,15529,9,0x51a309824281991226414995061091),(278,72873,6,0x56a55244f7c7d48d12e0c1c353879e4c59214444930e),(278,531625,6,0x14ab5290c109112e0c1a3c413164449214),(278,2104489,9,0x51a309824281991226414994245418),(278,4201641,9,0x146cd188c11120cd0a153a414995061091),(278,268442793,6,0x52a505828302589126413164851112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(278,2147490985,6,0x52a505828302589126413164851112),(278,87209,9,0x51b3627bb3e6a58f364d499523548b5061091),(278,545961,6,0x52a90582830258912a413164449214),(278,4215977,9,0x146cd184c12140cc891336414995061091),(278,33576105,6,0x52a505828302589126413164851112),(278,2147505321,6,0x52a505828302589126413164851112),(278,595113,9,0x59b146ccfb0f4e1f522cd9535347a91a750915061499),(278,4265129,9,0x59a3627bb3e689cb1e6d4185265091523548b),(278,33625257,6,0x56a55244f522e70f7c7d30e12e0c1c34792144449316),(278,67179689,9,0x59a346ccfb0f4e1f522cd9527347a91a754184245499),(278,2147554473,6,0x52a9067af1ea46a916a0c096244a934c5930e4851112),(278,2626729,9,0x51b109824281991234410915265418),(278,4723881,9,0x146cd188c11120cd0a153a414994245418),(278,34084009,6,0x14ab5290c109112e0c1a3c413164449214),(278,67638441,6,0x52a90582830258912a411124c59214),(278,268965033,6,0x52a90582830258912a413164851112),(278,2148013225,6,0x52a90582830258912a413164449214),(278,37754025,6,0x4191264d2a8c4a93a4e0d31264068b30468305060821222530e4851112),(278,71308457,9,0x146cd188c11120cd0a153a414995061091),(278,2151683241,9,0x51a309824281991226414995061091),(278,100668585,6,0x52a505828302589126413164449214),(278,2181043369,6,0x52a505828302589126413164851112),(278,335549609,6,0x52a505828302589126413164851112),(278,2214597801,6,0x52a505828302589126413164449214),(278,2692137,6,0x15ab37a551f1c347cf471e987174c1d3164851112),(278,4789289,9,0x59b146ccfb0f4e1f522cd9535347a91a750915061499),(278,269030441,6,0x56ad3e7ab7e6d489167e38f3c5d31648511124c39307),(278,2148078633,7,0x11a2424f1a4d850604af1639b1e687191a1ed8b922859306),(278,37819433,6,0x49930642b9f49d9a764cf9baf5d89526bcfc72e3cc111a2e7dd6d739f8548d1ea458948511124c39307),(278,2151748649,9,0x51b36214f5235307963d48b0cc891a364d4184245499),(278,6820905,9,0x51b109824281991234410915265418),(278,36181033,6,0x14ab5290c109112e0c1a3c413164851112),(278,69735465,6,0x52a9218212225c1838411124c59214),(278,2150110249,7,0x10a246aed8b962849306),(278,38278185,6,0x4191264d4a551c1c3456a3838c4a901a2cc11a0c141820848894c393074851112),(278,273159209,9,0x51a3118222419a142a414995061091),(278,2152207401,9,0x51a3118222419a142a414994245418),(278,2416448553,6,0x52a90582830258912a413164851112),(278,2185237545,6,0x106449934a938206aa3120c4a931a2cc11a0c082830848894c393074851112),(32790,10985,12,0x152a54610a4281028c3224598912a427caa0c2952fa8856430967c78d3126448222520c0a5820fac1c71214),(32790,19177,28,0x44a34a4281140c221449a1622d0ab420527c295519106459f1e344a830a54af167c78d3126448222520c0a5820fa428b068c),(32790,2147486441,12,0x54a95184290a040a30c89166244a909eb06ac1c71214),(32790,2147500777,10,0x52a54984490a040c30d0a1662449909f126526859a103852e2d3a90a2c3920c0c1aa842a1669112),(32790,27241,10,0x52a54984490a040c30d0a16624499089329342cd081c2941854a5f510ac8617c78b1c62558932241214906062a1069112),(32790,2147494505,10,0x14a95261124281030c3428598912642650615297d442b2185f1e2c71895624c890485241818a842a1c69112),(32790,2147502697,28,0x1128d290a0450308851268588b42ad08149f0a5546459910344a830a54af3e3c68b3126448222520c0a58203a428b068c),(32790,141545,14,0x17efdfbd12ab42a5160c390a9b2264950a3474d978512bdf9562bb42a72818644041b64689d62ed8b1424b862e147979f),(32790,149737,28,0x1129485136c6b85509184d29327548d122281844289342cd0ab420527c9852aa3220c8b3e3c68950604111290605095820fa428b068c),(32790,2147617001,20,0x13262f1c369489ca2c6154271185f1e34a4ca91a24708442a81824d08342c7120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(32790,2147631337,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,157801,16,0x4261124d2a1030a070b83859c1a33204a81030c4ca4d0b2a342120c6870a0a955ebaf0e7ed5b7064c53365d913645842214c8d12),(32790,2147625065,26,0x10aa4eafb6784ebe12ebc38e4830a322cc89b2204a7cc9341810a8e0e382060cd060424181290a0c54203a224a870a),(32790,2147633257,28,0x11294851375c21748c2a4c9d5234488a06110a24d0b342ad08149f2614aa8c8b3220689506041112906050958203a428b068c),(32790,8399081,26,0x42a35275f5e7c7563d40c5336508b220c8b32264a64facd8b547c71f163c90a1f18a842224a870a),(32790,2155874537,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,8415337,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346130a2d0a945060532244c8293284889),(32790,2155882601,10,0x14a9338349836b26813854087264c34285849b6244990993e83092844b132448566c59d1e301d21418a842a1c69112),(32790,16787689,26,0x42a351916a0508b226c881299260d2624d890226640918a842224a870a),(32790,2164263145,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,16803945,9,0x51a2c28b42a519122642542a2c89b22048d4c8945a156840a1c90305291065091),(32790,2164271209,26,0x4299064d26241893324640918a842a1c2a8d4a0508b220c8b322688512),(32790,134228201,28,0x1128d290a28181088512685908922d0ab4205254f930693126c481133418212242418128891f14b042428b070c),(32790,2281703657,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,134242537,25,0x41a52ebb12b4cbaf3e2d10a24c483126467ca89328b42ad081c29418242842418188890a5220fa122a4589),(32790,2281709801,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,134244457,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346230a2c8992506063428548293284889),(32790,2281711721,26,0x10a7cc832693126c4819234184830410911290a0c54203aa1c2aa4ea35e99722c89af0e3920c28c8b322088512),(32790,2281726057,25,0x41a52ebb12b4cbaf0e2d10a24c483126467ca89328b42ad081c29418242842418188890a52203a122a4589),(32790,15529,6,0x13eb567e5cf1f4c59214444930e),(32790,23721,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2147490985,6,0x14ab52a8c29312645c183868f104851316444930e),(32790,2147505321,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,31785,6,0x13eb567e78b9f4c592144449307),(32790,2147499049,6,0x4f4c39307),(32790,2147507241,6,0x52ad4aa30a551c1c3460ab1224cb9048513164449307),(32790,1060009,18,0x46891af2f3eb0e3234b8f161839106),(32790,1068201,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148535465,6,0x4c9906952624c8262c45489108890d483130e),(32790,1074345,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148541609,6,0x4f9906952624c8262c454891088924182d30e),(32790,2148549801,6,0x52a54984c7071c08306989126411124c5920c),(32790,1076265,6,0x52a50693098e0e381060d09624499044493164831307),(32790,2148543529,6,0x4f4c1d30e),(32790,2148551721,6,0x4fa54a9416131c1c5221499302589120689a62c3520c4449307),(32790,2148557865,6,0x4fa54a9308331c1c5221499126189120689a62c9060b4449307),(32790,1321129,6,0x13920c442930e),(32790,1329321,29,0x13e24190a2857aa5d89520604262c885110cb462d12366c98319b164818899194d99342444bf3cfcdbf2ebc69f),(32790,2148796585,6,0x13910a483130e),(32790,2148810921,11,0x10a4aa10ac48a9b314881290622141978d),(32790,1337385,6,0x13ebd766d5f9d36c4895276ae7db4ee3584e3f3a69f9b7e78b9f4c5920c4429307),(32790,2148804649,6,0x4f4c1d30e),(32790,2148812841,6,0x13e4415142f3e3ce0e3834c4c90304444895328b82070d18526509152204a62c8850d4831307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12)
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
def rm0 : List (Nat × Nat × Nat × Nat) := [(447658022865496425,13878737616029143179,0x545d65441c61504d24400c205c7de74c3ce3586da6482ca274df6d649e6970cf2c608e287cffef6cbeeb78efae68aeaa,0x345755241651b65f75a61e71304714200610b24f34a20e303c77d72c36d3be7ff7ae3ef3386796282692ba6fb6aa2eb2),(456665222118140265,13878737616029143179,0x5751654710615341244300205f71e74f30e35b61a64b20a277d36d67926973c32c6382287ff3ef6fb2eb7be3ae6ba2aa,0x386796282692ba6fb6aa2eb2304714200610b24f34a20e303c77d72c36d3be7ff7ae3ef3345755241651b65f75a61e71),(457860185099163753,11640446539105882251,0xa49a08e59e18841800c51c10acba8aedbe9a8c3882cd3c92b4db0cf5df1c945904d55d14bcfb8efdff9e9c7986dd7d96,0x2c96d9ae9ef90c14d18e1cf13cd7ddbedffd1c55d59e5df5288698aa8eb80804908a0cb038c79cbacfbc1845949a4db4),(479183220249749865,13878737616029143179,0x945d55841c51904d14800c109c7dd78c3cd3986d96882c92b4df5da49e59b0cf1ca08e18bcffdfacbedbb8ef9ea8ae9a,0x345755241651b65f75a61e713c77d72c36d3be7ff7ae3ef3304714200610b24f34a20e30386796282692ba6fb6aa2eb2),(487299608926011753,11640446539105882251,0x209a29619e39001821411c3128baab69bebb0838a3493cb330db2d71df3d105925515d3538fbaf79ffbf1879a7597db7,0x209619a29e39001411821c3130d71db2df3d105515925d3528b69baabebb0834938a3cb338f79fbaffbf1875979a7db7),(488190419502393705,13878737616029143179,0x9751558710519341148300109f71d78f30d39b61968b2092b7d35da79259b3c31ca38218bff3dfafb2dbbbe39eaba29a,0x386796282692ba6fb6aa2eb23c77d72c36d3be7ff7ae3ef3304714200610b24f34a20e30345755241651b65f75a61e71),(2064153215490498921,0,0x0,0x0),(2694957191874504345,13878729919447748747,0xe18a08f1cb0ce59a49f5db4de9aa8af9eb8eedbacbfdfbcfc10800d14904c51841d55945c92882d96986cd38c3dd79c7,0x8ebcfb9efdff0cb4db1cf5df869c7996dd7d04945914d55d8aacba9aedbe08a49a18e59e828c3892cd3c00841810c51c),(3199360350022559385,13878729919447748747,0x218a3831cb3c259a7935db7d29aaba39ebbe2dbafb3dfbff0108301149340518711559750928b21969b60d38f31d79f7,0x828c3892cd3c00841810c51c869c7996dd7d04945914d55d8aacba9aedbe08a49a18e59e8ebcfb9efdff0cb4db1cf5df),(3790170966804568425,13946281851738181771,0x218a38259a7901083005187129aaba2dbafb0928b20d38f331cb3c35db7d11493415597539ebbe3dfbff1969b61d79f7,0x20c61ca2ce3c004414824c3424d65da6de7d045455865c7528e69eaaeebe0864968a6cb62cf6dfaefeff0c74d78e7cf7),(10101968454042429465,14059830324736848075,0x6d37d7692796651755610714ef3ff7eb2fb6e71f75e30f342c33c7282386241345200304ae3be7aa2ba6a61b65a20b24,0xb69961beb9e3b28920baa9a23491413cb1c330810038a182f79d71ffbdf3f38d30fbadb27595517db5d371851079a592),(10633111527745808745,13878737616029143179,0x108301149340518711559750928b21969b60d38f31d79f7218a3831cb3c259a7935db7d29aaba39ebbe2dbafb3dfbff,0x841810c51c828c3892cd3c04945914d55d869c7996dd7d08a49a18e59e8aacba9aedbe0cb4db1cf5df8ebcfb9efdff)]
set_option maxHeartbeats 20000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm12 : List (Nat × Nat × Nat × Nat) := [(10777226715788110185,13878737616029143179,0x204301245340614711655750a24b21a65b60e34f31e75f722863832c73c26967936d77d2aa6ba3ae7be2eb6fb3ef7ff,0x841810c51c828c3892cd3c08a49a18e59e8aacba9aedbe04945914d55d869c7996dd7d0cb4db1cf5df8ebcfb9efdff),(11137514685893863785,13878737616029143179,0xc10800d14904c51841d55945c92882d96986cd38c3dd79c7e18a08f1cb0ce59a49f5db4de9aa8af9eb8eedbacbfdfbcf,0xcb4db1cf5df8ebcfb9efdff04945914d55d869c7996dd7d08a49a18e59e8aacba9aedbe00841810c51c828c3892cd3c),(11137796092687968585,13882094425029526667,0xc10800c92882c51841cd38c3d14904d96986d55945dd79c7e18a08e9aa8ae59a49edbacbf1cb0cf9eb8ef5db4dfdfbcf,0xcb1cf4db5df8eb9efcfbdff04914d45955d86996dc79d7d08a18e49a59e8aa9aecbadbe00810c41851c82892cc38d3c),(11281629873936165225,13878737616029143179,0xc20400d24504c61441d65545ca2482da6586ce34c3de75c7e28608f2c70ce69649f6d74deaa68afae78eeeb6cbfef7cf,0xcb4db1cf5df8ebcfb9efdff08a49a18e59e8aacba9aedbe04945914d55d869c7996dd7d00841810c51c828c3892cd3c),(11860621497173449065,13946281851738181771,0xe18a08e59a49c10800c51841e9aa8aedbacbc92882cd38c3f1cb0cf5db4dd14904d55945f9eb8efdfbcfd96986dd79c7,0x2cf6dfaefeff0c74d78e7cf724d65da6de7d045455865c7528e69eaaeebe0864968a6cb620c61ca2ce3c004414824c34),(11902100573463459945,0,0x0,0x0),(14072237459025254505,0,0x0,0x0),(14569539008475867225,14059830324736848075,0x1c33cb18238a9e3beb9a2baa141349100308961b69920b285d37db59279adf3ffbdb2fba551759510718d71f79d30f38,0x5511415101005d31c3592182d71961d30920df39e3db29a27593497183087db3cb79a38af79b69f38b28ffbbebfbabaa)]
set_option maxHeartbeats 20000000 in
theorem okrm12 : rm12.all route := by decide +kernel
def mapped : List (Nat × Nat × Nat × Nat) := rm0 ++ rm12
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR okrm0 okrm12)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
