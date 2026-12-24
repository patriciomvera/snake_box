import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
namespace Cert26.L
def budget (m i : Nat) : Nat := if m.testBit i then 1 else 2
def low (m l h i : Nat) := l.testBit i && deg h i < budget m i
def out (m l h k t : Nat) : Bool :=
  let i := t % 64
  let j := (t >>> 6) % 64
  if k = 64 then (bits h).length < 25
  else if k = 65 then 25 < (bits l).length
  else if k = 66 then l.testBit i && budget m i < deg l i
  else
    let p := (t >>> 12) % 64
    i ≤ j && j ≤ p && i < p && low m l h i && low m l h j && low m l h p &&
      (i != j || deg h i + 1 < budget m i) && (j != p || deg h j + 1 < budget m j)

def verify : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    let k := c%128
    let t := c >>> 7
    if k < 64 then
      let r := verify fuel m (l ||| (1 <<< k)) h t
      if r = 0 then 0 else
      verify fuel m l (h &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
    else if out m l h k t then
      (t >>> (if k ≤ 65 then 0 else if k ≤ 67 then 6 else 18)) + 1
    else 0

structure Valid (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 25
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem noOut {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (l h k t : Nat) (fit : Fits v l h) (e : out m l h k t) : False := by
  have ge (i : Nat) (hi : l.testBit i) : budget m i ≤ deg h i + (if i = b then 1 else 0) + (if i = z then 1 else 0) :=
    (good.lower i (fit.1 _ hi)).trans (Nat.add_le_add_right (Nat.add_le_add_right (mon _ _ _ fit.2) _) _)
  have eq (i : Nat) (hit : low m l h i) : (i = b ∨ i = z) ∧ (deg h i + 1 < budget m i → i = b ∧ i = z) := by
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
    have w := ge i a
    have y := of_decide_eq_true d
    split_ifs at w <;> omega
  unfold out at e
  dsimp only at e
  split at e
  · have z : 25 ≤ (bits h).length := good.size ▸ mon _ _ _ fit.2
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · have z : (bits l).length ≤ 25 := (mon _ _ _ fit.1).trans good.size.le
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (good.upper _ (fit.1 _ a))) (of_decide_eq_true d)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,d⟩,f⟩,gi⟩,gj⟩,gp⟩,r⟩,s⟩ := e
  have x := eq _ gi
  have y := eq _ gj
  have w := eq _ gp
  omega

theorem impossible {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (fuel l h c : Nat) (fit : Fits v l h) : verify fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    rw [verify]
    dsimp only
    split
    · by_cases a : v (c%128)
      · have inc : Fits v (l ||| (1 <<< (c%128))) h := by
          refine ⟨?_,fit.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact fit.1 _ h'
          · exact (of_decide_eq_true h' : c%128 = i) ▸ a
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨fit.1,?_⟩
        intro i hi
        have ne : c%128 ≠ i := fun e => a (e.symm ▸ hi)
        change (h &&& ((2^64-1) ^^^ (1 <<< (c%128)))).testBit i = true
        rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
          Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,good.bd i hi,fit.2 i hi]
    · split
      next e => exact False.elim (noOut good _ _ _ _ fit e)
      next => rfl
end Cert26.L
namespace Cert26.L.Pair25
def available (l h m i : Nat) : Bool :=
  h.testBit i && (l.testBit i ||
    (deg l i ≤ 2 && (adj i).all fun j => !l.testBit j || deg l j < budget m j))

theorem preserves {v : Nat → Bool} {l h m : Nat}
    (fit : Fits v l h) (bd : ∀ i, v i → i < 64)
    (upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i) :
    ∀ i, v i → available l h m i := by
  intro i vi
  refine Bool.and_eq_true_iff.mpr ⟨fit.2 _ vi, Bool.or_eq_true_iff.mpr ?_⟩
  by_cases hit : l.testBit i
  · exact .inl hit
  have le := (mon _ _ _ fit.1).trans (upper _ vi)
  have cap : budget m i ≤ 2 := by unfold budget; split <;> decide
  refine .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (le.trans cap),List.all_eq_true.mpr ?_⟩)
  intro j hj
  by_cases e : l.testBit j
  · have vj := fit.1 _ e
    have sym : ∀ a b : Fin 64, b.val ∈ adj a.val → a.val ∈ adj b.val := by decide +kernel
    have n : ∀ a : Fin 64, (adj a.val).Nodup := by decide +kernel
    have s : i :: (adj j).filter l.testBit ⊆ (adj j).filter v := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|t
      · exact List.mem_filter.mpr ⟨sym ⟨_,bd _ vi⟩ ⟨_,bd j vj⟩ hj,vi⟩
      obtain ⟨a,b⟩ := List.mem_filter.mp t
      exact List.mem_filter.mpr ⟨a,fit.1 z b⟩
    have nd := List.nodup_cons.mpr ⟨show i ∉ (adj j).filter l.testBit from
      fun u => hit (List.mem_filter.mp u).2,(n ⟨_,bd _ vj⟩).filter _⟩
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (show deg l j < budget m j from
      (nd.length_le_of_subset s).trans (upper _ vj))))
  · simp [e]

theorem quota {v : Nat → Bool} {l h m : Nat}
    (fit : Fits v l h) (bd : ∀ i, v i → i < 64)
    (upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i)
    (color : List Nat) (eq : (color.filter v).length = 13) :
    (color.filter l.testBit).length ≤ 13 ∧ 13 ≤ (color.filter (available l h m)).length := by
  rw [←eq]
  exact ⟨mon _ _ _ fit.1, mon _ _ _ (preserves fit bd upper)⟩
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def shade (i : Nat) := (7608434000728254870 : Nat).testBit i
def track (t : Fin 26 → Nat) (i : Nat) := decide (∃ j, t j = i)
def pool (c : Bool) := (List.range 64).filter fun i => shade i == c

theorem flip : ∀ i : Fin 64, ∀ j ∈ adj i.val, shade i.val = !shade j := by decide +kernel
theorem demand (t : Fin 26 → Nat) (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (steps : ∀ i j : Fin 26, i.val+1 = j.val → shade (t i) = !shade (t j)) (c : Bool) :
    ((pool c).filter (track t)).length = 13 := by
  have alt (i : Fin 26) : shade (t i) = (shade (t 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := steps i.castSucc i.succ rfl
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases a : shade (t 0) <;> cases b : shade (t i.succ) <;> simp [a,b] at h ⊢ <;> omega
  let s := (List.finRange 26).filter fun i => shade (t i) == c
  have same (z) : z ∈ (pool c).filter (track t) ↔ z ∈ s.map t := by
    simp only [pool,track,s,List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq,decide_eq_true_eq,List.mem_finRange,true_and]
    constructor
    · rintro ⟨⟨_,e⟩,i,rfl⟩
      exact ⟨i,e,rfl⟩
    · rintro ⟨i,e,rfl⟩
      exact ⟨⟨bd i,e⟩,i,rfl⟩
  have a : ((pool c).filter (track t)).Nodup := ((List.nodup_range).filter _).filter _
  have b := ((List.nodup_finRange 26).filter (fun i => shade (t i) == c)).map inj
  have eq : ((pool c).filter (track t)).length = (s.map t).length :=
    Nat.le_antisymm (a.length_le_of_subset (fun z hz => (same z).mp hz)) (b.length_le_of_subset (fun z hz => (same z).mpr hz))
  rw [eq,List.length_map]
  have count : ∀ d e : Bool, ((List.finRange 26).filter fun i => (d ^^ decide (i.val % 2 = 1)) == e).length = 13 := by decide +kernel
  unfold s
  have fe : (fun i : Fin 26 => shade (t i) == c) = (fun i : Fin 26 => (shade (t 0) ^^ decide (i.val % 2 = 1)) == c) := funext fun i => congrArg (· == c) (alt i)
  rw [fe]
  exact count _ _
end Cert26.L.Pair25
namespace Cert26.L.Pair25

theorem opposite (x : Fin 26 → Nat) (bd : ∀ i, x i < 64)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i)) :
    shade (x 0) = !shade (x 25) := by
  have alt (i : Fin 26) : shade (x i) = (shade (x 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := flip ⟨_,bd i.castSucc⟩ _ (ord i.castSucc i.succ rfl)
      change shade (x i.castSucc) = !shade (x i.succ) at h
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases a : shade (x 0) <;> cases b : shade (x i.succ) <;> simp [a,b] at h ⊢ <;> omega
  rw [alt 25]; simp

theorem pairedQuota (x y : Fin 26 → Nat) (a : Nat)
    (hx : ∀ i, x i < 64) (hy : ∀ i, y i < 64) (inj : Function.Injective y)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i))
    (outer : ∀ i j : Fin 26, i.val + 1 = j.val → i.val ≠ a → y j ∈ adj (y i))
    (left : ∀ i : Fin 26, i.val = a → y i = x 0)
    (right : ∀ j : Fin 26, j.val = a+1 → y j = x 25)
    {l h m : Nat} (fit : Fits (track y) l h)
    (upper : ∀ i, track y i → ((adj i).filter (track y)).length ≤ budget m i)
    (c : Bool) :
    ((pool c).filter l.testBit).length ≤ 13 ∧ 13 ≤ ((pool c).filter (available l h m)).length := by
  have bd (i) (hit : track y i) : i < 64 := by
    obtain ⟨j,rfl⟩ := of_decide_eq_true hit
    exact hy j
  apply quota fit bd upper
  apply demand y inj hy
  intro i j s
  by_cases e : i.val = a
  · rw [left i e,right j (by omega)]
    exact opposite x hx ord
  exact flip ⟨_,hy i⟩ _ (outer i j s e)
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Cert26.L.Pair25
open Cert26 Cert26.L

def along (b : Nat) (i j : Fin 26) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 26) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 26) := i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 26) : Decidable (mark b i) := by unfold mark; infer_instance
def deg26 (b : Nat) (i : Fin 26) :=
  ((List.finRange 26).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 35000000 in
theorem ranges : ∀ b : Fin 26, b.val ≤ 24 → ∀ i : Fin 26,
    let y := if mark b.val i then 1 else 2
    deg26 b.val i ≤ y ∧ y ≤ deg26 b.val i + (if i = 0 then 1 else 0) + (if i = 25 then 1 else 0) := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

structure Tight (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 26
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem good (t : Fin 26 → Nat) (b m : Nat) (bb : b ≤ 24)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Tight m (track t) (t 0) (t 25) := by
  have nd : ((List.finRange 26).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : track t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 26) :
      ((Cert26.adj (t i)).filter (track t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (track t)).length + (if t i = t 0 then 1 else 0) + (if t i = t 25 then 1 else 0) := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 26).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (track t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,track,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins]
    have w := ranges ⟨b,by omega⟩ bb i
    simpa [l,deg26,inj.eq_iff] using w
  refine ⟨inside,?_,?_,?_⟩
  · rw [lengths ((List.nodup_range).filter _) nd (by
      intro z
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,List.mem_range]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨inside z (decide_eq_true h),decide_eq_true h⟩⟩)]
    simp
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).1
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).2

end Cert26.L.Pair25
end
namespace Cert26.L.Pair25
structure ValidPair (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop extends Tight m v b z where
  ends : shade b = !shade z
  balanced : ∀ c, ((pool c).filter v).length = 13

theorem fromRuns (x y : Fin 26 → Nat) (a m : Nat) (ha : a ≤ 24)
    (hx : ∀ i, x i < 64) (hy : ∀ i, y i < 64) (inj : Function.Injective y)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i))
    (outer : ∀ i j, y j ∈ adj (y i) ↔ along a i j)
    (left : ∀ i : Fin 26, i.val = a → y i = x 0)
    (right : ∀ j : Fin 26, j.val = a+1 → y j = x 25)
    (pins : ∀ i, m.testBit (y i) = true ↔ mark a i) :
    ValidPair m (track y) (y 0) (y 25) := by
  have steps (i j : Fin 26) (s : i.val+1 = j.val) : shade (y i) = !shade (y j) := by
    by_cases e : i.val = a
    · rw [left i e,right j (by omega)]
      exact opposite x hx ord
    exact flip ⟨_,hy i⟩ _ ((outer i j).mpr (.inl ⟨s,e⟩))
  refine ⟨good y a m ha inj hy outer pins,?_,demand y inj hy steps⟩
  have r (i : Fin 26) : shade (y i) = (shade (y 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have h := steps j.castSucc j.succ rfl
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases g : shade (y 0) <;> cases f : shade (y j.succ) <;> simp [g,f] at h ⊢ <;> omega
  rw [r 25]; simp

variable {m l h b z : Nat} {v : Nat → Bool}
theorem sameFull {s : List Nat} (nd : s.Nodup) {a c : Nat → Bool}
    (sub : ∀ i, a i → c i) (eq : (s.filter c).length ≤ (s.filter a).length)
    {i : Nat} (hi : i ∈ s) (ci : c i) : a i := by
  by_contra no
  have dis : i ∉ s.filter a := fun e => no (List.mem_filter.mp e).2
  have t : i :: s.filter a ⊆ s.filter c := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|r
    · exact List.mem_filter.mpr ⟨hi,ci⟩
    obtain ⟨u,w⟩ := List.mem_filter.mp r
    exact List.mem_filter.mpr ⟨u,sub _ w⟩
  have n := (List.nodup_cons.mpr ⟨dis,nd.filter _⟩).length_le_of_subset t
  simp only [List.length_cons] at n
  omega

theorem fullPool (p : ValidPair m v b z) (fit : Fits v l h) (i : Nat) (bi : i < 64)
    (eq : ((pool (shade i)).filter h.testBit).length ≤ 13) (hi : h.testBit i) : v i := by
  refine sameFull (s := pool (shade i)) ((List.nodup_range).filter _) fit.2 ?_ ?_ hi
  · rw [p.balanced]; exact eq
  · simp [pool,bi]

theorem saturatedPool (p : ValidPair m v b z) (fit : Fits v l h) (i : Nat)
    (eq : 13 ≤ ((pool (shade i)).filter l.testBit).length) (vi : v i) : l.testBit i := by
  refine sameFull (s := pool (shade i)) ((List.nodup_range).filter _) fit.1 ?_ ?_ vi
  · rw [p.balanced]; exact eq
  · simp [pool,p.bd i vi]

theorem shortEnd (p : ValidPair m v b z) (fit : Fits v l h) {i : Nat}
    (hit : l.testBit i) (e : deg h i < budget m i) : i = b ∨ i = z := by
  have low := p.lower i (fit.1 _ hit)
  have up : ((adj i).filter v).length ≤ deg h i := mon _ _ _ fit.2
  split_ifs at low <;> omega

theorem deficit (p : ValidPair m v b z) (fit : Fits v l h) {i j : Nat}
    (a : l.testBit i) (c : l.testBit j) (color : shade i = shade j)
    (ei : deg h i < budget m i) (ej : deg h j < budget m j) : i = j := by
  have ne : shade b ≠ shade z := by rw [p.ends]; cases shade z <;> decide
  rcases shortEnd p fit a ei with rfl|rfl <;> rcases shortEnd p fit c ej with u|u <;> grind

theorem forceNeighbor (p : ValidPair m v b z) (fit : Fits v l h) {i j k : Nat}
    (a : l.testBit i) (c : l.testBit j) (color : shade i = shade j) (ne : i ≠ j)
    (ei : deg h i < budget m i) (ej : deg h j ≤ budget m j)
    (adjacent : k ∈ adj j) (avail : h.testBit k) : v k := by
  have diff : shade b ≠ shade z := by rw [p.ends]; cases shade z <;> decide
  have e := shortEnd p fit a ei
  have jb : j ≠ b := by grind
  have jz : j ≠ z := by grind
  have bound := p.lower j (fit.1 j c)
  simp only [if_neg jb,if_neg jz,Nat.add_zero] at bound
  have nd : ∀ x : Fin 64, (adj x.val).Nodup := by decide +kernel
  exact sameFull (nd ⟨_,p.bd _ (fit.1 _ c)⟩) fit.2 (ej.trans bound) adjacent avail
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def dirs : List Nat := [1,2,4,8,16,32]
def stripe (d : Nat) : Nat := (2^64-1) / (2^d+1)
def permute (x d : Nat) := ((x >>> d) &&& stripe d) ||| ((x &&& stripe d) <<< d)
def moveIdx (i d : Nat) := if (stripe d).testBit i then i+d else i-d
theorem moves : ∀ i : Fin 64, ∀ d ∈ dirs,
    (moveIdx i.val d = i.val ^^^ d) ∧
    ((stripe d).testBit i.val = true ↔ ¬ (d ≤ i.val ∧ (stripe d).testBit (i.val-d))) := by
  decide +kernel

theorem shift (x i d : Nat) (hi : i < 64) (hd : d ∈ dirs) :
    (permute x d).testBit i = x.testBit (i ^^^ d) := by
  have t := moves ⟨i,hi⟩ d hd
  change moveIdx i d = i ^^^ d ∧ ((stripe d).testBit i = true ↔ ¬ (d ≤ i ∧ (stripe d).testBit (i-d))) at t
  rw [←t.1]
  simp only [permute,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,moveIdx]
  cases a : (stripe d).testBit i <;> cases b : (stripe d).testBit (i-d) <;>
    by_cases r : d ≤ i <;> simp [a,b,r,Nat.add_comm] at *

def layers : List Nat → Nat × Nat × Nat
  | [] => (0,0,0)
  | x::xs =>
    let (a,b,c) := layers xs
    (x ||| a,(x &&& a) ||| b,(x &&& b) ||| c)

theorem bitLayers (l : List Nat) (i : Nat) :
    let n := (l.filter (fun x => x.testBit i)).length
    ((layers l).1.testBit i ↔ 1 ≤ n) ∧
    ((layers l).2.1.testBit i ↔ 2 ≤ n) ∧
    ((layers l).2.2.testBit i ↔ 3 ≤ n) := by
  induction l with
  | nil => simp [layers]
  | cons x l ih =>
    dsimp only at *
    rw [layers]
    cases h : layers l with
    | mk a bc =>
      cases bc with
      | mk b c =>
        rw [h] at ih
        dsimp only at ih ⊢
        cases e : x.testBit i <;>
          simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
            List.filter_cons,e,↓reduceIte,List.length_cons,ih.1,ih.2.1,ih.2.2] <;> simp ; omega

def counts (x : Nat) := layers (dirs.map (permute x))
theorem counts_ok (x i : Nat) (hi : i < 64) :
    ((counts x).1.testBit i ↔ 1 ≤ deg x i) ∧
    ((counts x).2.1.testBit i ↔ 2 ≤ deg x i) ∧
    ((counts x).2.2.testBit i ↔ 3 ≤ deg x i) := by
  have eq (s : List Nat) (sub : s ⊆ dirs) :
      ((s.map (permute x)).filter (fun y => y.testBit i)).length =
      ((s.map (fun d => i ^^^ d)).filter x.testBit).length := by
    induction s with
    | nil => rfl
    | cons d s ih =>
      have t := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.filter_cons,shift x i d hi (sub (by simp))]
      split <;> simp [t]
  have r := bitLayers (dirs.map (permute x)) i
  dsimp only at r
  rw [eq dirs (fun _ h => h)] at r
  exact r

def mask : Nat := 18446744073709551615
def dropBits (a b : Nat) := (a &&& mask) &&& (mask ^^^ b)
theorem drops {a b i : Nat} (hi : i < 64) :
    (dropBits a b).testBit i ↔ a.testBit i ∧ ¬ b.testBit i := by
  change ((a &&& (2^64-1)) &&& ((2^64-1) ^^^ b)).testBit i = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]; simp [hi]
def reached (m : Nat) (c : Nat × Nat × Nat) := (m &&& c.1) ||| c.2.1
def overCap25 (m : Nat) (c : Nat × Nat × Nat) := (m &&& c.2.1) ||| c.2.2
theorem reached_ok (m x i : Nat) (hi : i < 64) :
    (reached m (counts x)).testBit i ↔ budget m i ≤ deg x i := by
  obtain ⟨a,b,_⟩ := counts_ok x i hi
  simp only [reached,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,a,b,budget]
  cases m.testBit i <;> simp ; omega
theorem over_ok (m x i : Nat) (hi : i < 64) :
    (overCap25 m (counts x)).testBit i ↔ budget m i < deg x i := by
  obtain ⟨_,a,b⟩ := counts_ok x i hi
  simp only [overCap25,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,a,b,budget]
  cases m.testBit i <;> simp <;> omega

def shrink (m l h : Nat) :=
  let c := counts l
  let full := l &&& reached m c
  dropBits h (c.2.2 ||| dropBits (counts full).1 l)

variable {m l h b z : Nat} {v : Nat → Bool}
theorem shrink_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    Fits v l (shrink m l h) := by
  refine ⟨fit.1,?_⟩
  intro i vi
  have hi := p.bd i vi
  have a := preserves fit p.bd p.upper i vi
  have up := (mon _ _ _ fit.1).trans (p.upper i vi)
  change deg l i ≤ budget m i at up
  have ub : budget m i ≤ 2 := by unfold budget; split <;> decide
  refine (drops hi).mpr ⟨fit.2 _ vi,?_⟩
  rw [Nat.testBit_or,Bool.or_eq_true,(counts_ok l i hi).2.2,drops hi]
  rintro (e|⟨e,ne⟩)
  · omega
  rw [(counts_ok _ i hi).1] at e
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos e
  obtain ⟨adjacent,hit⟩ := List.mem_filter.mp hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  have avail := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2).resolve_left ne
  have lt := List.all_eq_true.mp (Bool.and_eq_true_iff.mp avail).2 j adjacent
  have ge := (reached_ok m l j (p.bd j (fit.1 j hit.1))).mp hit.2
  simp [hit.1] at lt
  omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def tint (c : Bool) : Nat := if c then 7608434000728254870 else 10838310072981296745
theorem tint_ok (i : Nat) (hi : i < 64) (c : Bool) : (tint c).testBit i ↔ shade i = c := by
  have t : ∀ i : Fin 64, ∀ c, (tint c).testBit i.val ↔ shade i.val = c := by decide +kernel
  exact t ⟨i,hi⟩ c

def owing (m l h : Nat) := dropBits l (reached m (counts h))
def needy (m l h : Nat) := dropBits l (overCap25 m (counts h))
def bill (q : Nat) (c : Bool) := q &&& tint c
def once (q : Nat) := q &&& (q-1) == 0
def urgent (m l h : Nat) :=
  let a := owing m l h
  let r := (if bill a true == 0 then 0 else tint true) |||
           (if bill a false == 0 then 0 else tint false)
  needy m l h &&& r
def grow (m l h : Nat) := l ||| ((h &&& mask) &&& (counts (urgent m l h)).1)
variable {m l h b z : Nat} {v : Nat → Bool}

theorem existsBit {q : Nat} (ne : q ≠ 0) : ∃ i, q.testBit i := by
  by_contra! e
  apply ne
  exact Nat.eq_of_testBit_eq (fun i => by simp [e i])

theorem boundDrop {x y i : Nat} (e : (dropBits x y).testBit i) : i < 64 := by
  have t := (Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ e : ((x &&& mask).testBit i && (mask ^^^ y).testBit i) = true)).1
  change (x &&& (2^64-1)).testBit i = true at t
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one] at t
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp t).2

theorem owing_ok {i : Nat} {c : Bool} (hit : (bill (owing m l h) c).testBit i) :
    l.testBit i ∧ deg h i < budget m i ∧ shade i = c := by
  rw [bill,Nat.testBit_and,Bool.and_eq_true] at hit
  have hi := boundDrop hit.1
  rw [owing,drops hi,reached_ok m h i hi,tint_ok i hi,not_le] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2⟩

theorem oneDebt (p : ValidPair m v b z) (fit : Fits v l h) (c : Bool) :
    once (bill (owing m l h) c) := by
  generalize eq : bill (owing m l h) c = q
  by_cases e : q = 0
  · simp [once,e]
  obtain ⟨i,hi⟩ := existsBit e
  have be := owing_ok (eq.symm ▸ hi : (bill (owing m l h) c).testBit i)
  have qe : q = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases ij : i = j
    · subst j; simp [hi]
    have hj : ¬ q.testBit j := by
      intro hj
      have r := owing_ok (eq.symm ▸ hj : (bill (owing m l h) c).testBit j)
      exact ij (deficit p fit be.1 r.1 (be.2.2.trans r.2.2.symm) be.2.1 r.2.1)
    simp [ij,hj]
  rw [qe,once,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases eq : i = j <;> simp [eq]

theorem urgent_ok {j : Nat} (hj : (urgent m l h).testBit j) :
    l.testBit j ∧ deg h j ≤ budget m j ∧ ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
  unfold urgent at hj
  dsimp only at hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hj
  have lt := boundDrop hj.1
  rw [needy,drops lt,over_ok m h j lt,not_lt,Nat.testBit_or,Bool.or_eq_true] at hj
  refine ⟨hj.1.1,hj.1.2,?_⟩
  have f (c : Bool) (e : (if bill (owing m l h) c == 0 then 0 else tint c).testBit j) :
      ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
    split at e
    · simp at e
    next n =>
      obtain ⟨i,h⟩ := existsBit (mt (beq_iff_eq.mpr) n)
      have r := owing_ok h
      exact ⟨i,r.1,r.2.2.trans ((tint_ok j lt c).mp e).symm,r.2.1⟩
  exact hj.2.elim (f true) (f false)

theorem grow_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    Fits v (grow m l h) h := by
  refine ⟨?_,fit.2⟩
  intro k hit
  rw [grow,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hit
  rcases hit with a|⟨hh,near⟩
  · exact fit.1 _ a
  change (h &&& (2^64-1)).testBit k = true at hh
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true] at hh
  have kt : k < 64 := of_decide_eq_true hh.2
  have hk := hh.1
  rw [(counts_ok _ k kt).1] at near
  obtain ⟨j,t⟩ := List.exists_mem_of_length_pos near
  obtain ⟨kj,must⟩ := List.mem_filter.mp t
  obtain ⟨jl,degj,i,il,col,lowi⟩ := urgent_ok must
  have jb := p.bd j (fit.1 _ jl)
  have sym : ∀ a b : Fin 64, b.val ∈ adj a.val → a.val ∈ adj b.val := by decide +kernel
  have aj := sym ⟨_,kt⟩ ⟨_,jb⟩ kj
  by_cases eq : i = j
  · subst i
    have diff : b ≠ z := by
      intro e
      have w := p.ends
      rw [e] at w
      cases shade z <;> simp_all
    have low := p.lower j (fit.1 _ jl)
    have nd : ∀ x : Fin 64, (adj x.val).Nodup := by decide +kernel
    have ge : deg h j ≤ ((adj j).filter v).length := by split_ifs at low <;> omega
    exact sameFull (nd ⟨_,jb⟩) fit.2 ge aj hk
  exact forceNeighbor p fit il jl col eq lowi degj aj hk
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def sparse : Nat → Nat
  | 0 => 0
  | n+1 => 1+256*sparse n

def lane (n x : Nat) := (x &&& sparse n) % 255
theorem lane_ok (n x : Nat) (le : n ≤ 8) :
    lane n x = ((List.range n).filter fun j => x.testBit (j*8)).length := by
  induction n generalizing x with
  | zero => simp [lane,sparse]
  | succ n ih =>
    have q := ih (x / 256) (by omega)
    have b := List.length_filter_le (fun j => (x / 256).testBit (j*8)) (List.range n)
    rw [List.length_range] at b
    have lo : (x &&& sparse (n+1)) % 256 = x%2 := by
      change (x &&& sparse (n+1)) % 2^8 = _
      rw [Nat.and_mod_two_pow]
      change x%256 &&& ((1+256*sparse n)%256) = _
      rw [show (1+256*sparse n)%256 = 1 by omega,Nat.and_one_is_mod]
      omega
    have hi : (x &&& sparse (n+1)) / 256 = (x/256 &&& sparse n) := by
      change (x &&& sparse (n+1)) / 2^8 = _
      rw [Nat.and_div_two_pow]
      change (x/256 &&& ((1+256*sparse n)/256)) = _
      rw [show (1+256*sparse n)/256 = sparse n by omega]
    have tt : (fun j : Nat => x.testBit ((j+1)*8)) = fun j => (x/256).testBit (j*8) := by
      funext j
      rw [show x/256 = x >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
      rw [Nat.testBit_shiftRight,show (j+1)*8 = 8+j*8 by omega]
    rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
    simp only [Function.comp_def,Nat.succ_eq_add_one,tt,Nat.zero_mul,Nat.testBit_zero]
    unfold lane at *
    split <;> simp_all only [List.length_cons,List.length_map,decide_eq_true_eq] <;> omega

def cells (j : Nat) := (List.range 8).map fun i => j + i*8
def rows := cells 0 ++ cells 1 ++ cells 2 ++ cells 3 ++ cells 4 ++ cells 5 ++ cells 6 ++ cells 7
def pop (x : Nat) :=
  (x &&& 72340172838076673) % 255 +
  ((x >>> 1) &&& 72340172838076673) % 255 +
  ((x >>> 2) &&& 72340172838076673) % 255 +
  ((x >>> 3) &&& 72340172838076673) % 255 +
  ((x >>> 4) &&& 72340172838076673) % 255 +
  ((x >>> 5) &&& 72340172838076673) % 255 +
  ((x >>> 6) &&& 72340172838076673) % 255 +
  ((x >>> 7) &&& 72340172838076673) % 255

theorem pop_ok (x : Nat) : pop x = (rows.filter x.testBit).length := by
  have t (j : Nat) : ((x >>> j) &&& 72340172838076673) % 255 = ((cells j).filter x.testBit).length := by
    change lane 8 (x >>> j) = _
    rw [lane_ok _ _ (by decide),cells,List.filter_map,List.length_map]
    simp only [Function.comp_def,Nat.testBit_shiftRight]
  have z := t 0
  rw [Nat.shiftRight_zero] at z
  simp only [pop,rows,List.filter_append,List.length_append,z,t]

def fast (c : Bool) (x : Nat) := pop (x &&& tint c)
theorem fast_ok (c : Bool) (x : Nat) :
    fast c x = ((pool c).filter x.testBit).length := by
  rw [fast,pop_ok]
  have nd : rows.Nodup := by decide +kernel
  have r : ∀ i ∈ rows, i < 64 := by decide +kernel
  have u : ∀ i : Fin 64, i.val ∈ rows := by decide +kernel
  apply lengths (nd.filter _) (((List.nodup_range).filter _).filter _)
  intro i
  simp only [List.mem_filter,List.mem_range,Nat.testBit_and,Bool.and_eq_true,beq_iff_eq]
  by_cases h : i < 64
  · rw [tint_ok i h]
    have m : i ∈ rows := u ⟨i,h⟩
    tauto
  · have n : i ∉ rows := fun a => h (r _ a)
    tauto
end Cert26.L.Pair25
namespace Cert26.L.Pair25
variable {m l h b z : Nat} {v : Nat → Bool}
def tintCount (c : Bool) (x : Nat) := fast c x
def raise (c : Bool) (l h : Nat) :=
  if tintCount c h == 13 then l ||| (h &&& tint c) else l
def lower (c : Bool) (l h : Nat) :=
  if tintCount c l == 13 then dropBits h (dropBits (tint c) l) else h
def enough (c : Bool) (l h : Nat) := tintCount c l ≤ 13 && 13 ≤ tintCount c h

theorem quotaRound (p : ValidPair m v b z) (fit : Fits v l h) (c : Bool) :
    enough c l h ∧ Fits v (raise c l h) (lower c l h) := by
  unfold enough raise lower tintCount
  simp only [fast_ok]
  constructor
  · have a := mon (pool c) _ _ fit.1
    have d := mon (pool c) _ _ fit.2
    rw [p.balanced] at a d
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,decide_eq_true d⟩
  constructor
  · intro i hi
    split at hi
    next e =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hi
      rcases hi with u|⟨u,t⟩
      · exact fit.1 _ u
      have lt : i < 64 := by
        have cst : ∀ c, tint c < 2^64 := by decide
        by_contra! g
        have bb := Nat.testBit_lt_two_pow (show tint c < 2^i from
          (cst c).trans_le (Nat.pow_le_pow_right (by decide) g))
        simp [bb] at t
      have eq := (tint_ok i lt c).mp t
      exact fullPool p fit i lt (by rw [eq]; exact (beq_iff_eq.mp e).le) u
    exact fit.1 _ hi
  · intro i vi
    split
    next e =>
      have lt := p.bd i vi
      rw [drops lt,drops lt,tint_ok i lt]
      exact ⟨fit.2 _ vi,fun t => t.2 (saturatedPool p fit i (by rw [t.1]; exact (beq_iff_eq.mp e).ge) vi)⟩
    exact fit.2 _ vi

def safe (m l h : Nat) : Bool :=
  let q := owing m l h
  once (bill q true) && once (bill q false) &&
    (l &&& overCap25 m (counts l)) == 0 &&
    dropBits (dropBits l m) (counts h).1 == 0

theorem safe_ok (p : ValidPair m v b z) (fit : Fits v l h) : safe m l h := by
  simp only [safe,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨oneDebt p fit true,oneDebt p fit false⟩,?_⟩,?_⟩
  · by_contra n
    obtain ⟨i,t⟩ := existsBit n
    rw [Nat.testBit_and,Bool.and_eq_true] at t
    have vi := fit.1 i t.1
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (p.upper i vi)) ((over_ok _ _ _ (p.bd i vi)).mp t.2)
  · by_contra n
    obtain ⟨i,t⟩ := existsBit n
    have lt := boundDrop t
    rw [drops lt,drops lt,(counts_ok _ _ lt).1] at t
    have a := p.lower i (fit.1 _ t.1.1)
    rw [budget,if_neg t.1.2] at a
    have ge : ((adj i).filter v).length ≤ deg h i := mon _ _ _ fit.2
    have ne : b ≠ z := by
      intro e
      have w := p.ends
      rw [e] at w
      cases shade z <;> simp_all
    split_ifs at a <;> omega

def step (m l h : Nat) : Option (Nat × Nat) :=
  let r := shrink m l h
  if !enough false l r then none else
  let u := raise false l r
  let w := lower false l r
  if !enough true u w then none else
  let a := raise true u w
  let c := lower true u w
  if safe m a c then some (grow m a c,c) else none

theorem step_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    ∃ a c, step m l h = some (a,c) ∧ Fits v a c := by
  have e := quotaRound p (shrink_ok p fit) false
  have f := quotaRound p e.2 true
  unfold step
  simp only [e.1,f.1,Bool.not_true,Bool.false_eq_true,↓reduceIte,safe_ok p f.2]
  exact ⟨_,_,rfl,grow_ok p f.2⟩
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def hosts25 : List (Nat × Nat) := [
  (80646784714829861,140737488355329),
  (80654481296224293,72057594037927937),
  (80670767686375941,4503599627370497),
  (80670784865982981,4503599627370497),
  (80670784899529221,4503599627370497),
  (84825365158077125,72057594037927937),
  (89656173338588195,140737488355329),
  (89656173573454883,140737488355329),
  (89662718886310947,72057594037927937),
  (89662719305737251,16385),
  (89678112468511779,17592186044417),
  (156860144140007433,33554433),
  (161103075553655841,33554433),
  (161384533366159461,2049),
  (168486527996093985,140737488355329),
  (169616993529903145,2147483649),
  (233156495332675265,1125899906842625),
  (240564540131657185,72057594037927937),
  (240565639643283937,16385),
  (241691767116401889,2147483649),
  (241709218375928515,129),
  (256067809273972193,36028797018963969),
  (9240425018132022371,268435457),
  (9304018674500399685,1125899906842625),
  (9304018691680268805,16385),
  (9308267738096480781,4398046511105),
  (9308267738096481797,524289),
  (9312486495490817061,1125899906842625),
  (9312486512670685221,2049),
  (9313028141700365411,4503599627370497),
  (9326561549992612525,72057594037927937),
  (9384806460756069433,274877906945),
  (9384806460756069465,2097153),
  (9387354724963262177,140737488355329),
  (9391858564842481185,2097153),
  (9392968650379842729,140737488355329),
  (9392980234291656745,2049),
  (9392984078268577481,140737488355329),
  (9392984112627791561,140737488355329),
  (9392984490538253353,4503599627370497),
  (9392984628043198509,4398046511105),
  (9392992874380406829,274877906945),
  (9393001709110830793,2097153),
  (9394110390426688045,4398046511105),
  (9456581222574198481,4503599627370497),
  (9463893063826307593,16385),
  (9465024045394515113,140737488355329),
  (9465028619599088865,137438953473),
  (9465046070051212515,17592186044417),
  (9470104854017432137,140737488355329),
  (9470113650177492043,17592186044417)]
end Cert26.L.Pair25
namespace Q6TwoAxis.Pair26
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j
end Q6TwoAxis.Pair26
open Q6TwoAxis.Pair26
namespace Cert26.L.Pair25
def upperMask (h markBits : Nat) := ((2^64-1) ^^^ h) ||| markBits
theorem link :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 25 → a ≤ c →
    ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) →
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) →
      ord a l → ord b m → ord c r →
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
    ∀ (f : Word → Nat), Iso f → ∀ (host pins : Nat),
      (∀ t, host.testBit t = true ↔ ∃ j, f (m j) = t) →
      (∀ t, pins.testBit t = true ↔ t = f (m 0) ∨ t = f (m (Fin.last b))) →
      ∃ v first last, ValidPair pins v first last ∧ Fits v pins (upperMask host pins) := by
  intro edge ord a b c sum hb ha l m r _ _ hl hm hr lm mr sep f hf host pins occ pin
  subst b
  have el (i j) : edge6 (l i) (l j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hl.2 i j
  have er (i j) : edge6 (r i) (r j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hr.2 i j
  let z := fun i : Fin 26 => if h : i.val ≤ a then l ⟨i.val,by omega⟩ else r ⟨i.val-(a+1),by omega⟩
  have both (i j : Fin 26) : (z i = z j → i = j) ∧ (edge6 (z i) (z j) ↔ along a i j) := by
    dsimp only [z,along]
    split_ifs
    · rw [el]; refine ⟨fun e => Fin.ext (congrArg (@Fin.val (a+1)) (hl.1 e)),?_⟩; dsimp; omega
    · have e := sep ⟨i.val,by omega⟩ ⟨j.val-(a+1),by omega⟩
      exact ⟨fun t => False.elim (e.1 t),iff_of_false e.2 (by omega)⟩
    · have e := sep ⟨j.val,by omega⟩ ⟨i.val-(a+1),by omega⟩
      refine ⟨fun t => False.elim (e.1 t.symm),iff_of_false ?_ (by omega)⟩
      rintro ⟨a,n,t⟩
      exact e.2 ⟨a,n.symm,fun j ne => (t j ne).symm⟩
    · rw [er]
      exact ⟨fun e => by have := congrArg Fin.val (hr.1 e); dsimp at this; omega,by dsimp; omega⟩
  let x := f ∘ m
  let y := f ∘ z
  have touch (i j : Fin 26) : y i = x j ↔ (i.val = a ∧ j.val = 0) ∨ (i.val = a+1 ∧ j.val = 25) := by
    simp only [x,y,Function.comp_apply,hf.inj.eq_iff,z]
    split
    · rw [lm]; dsimp; omega
    · rw [eq_comm,mr]; dsimp; omega
  have left (i : Fin 26) (hi : i.val = a) : y i = x 0 := (touch _ _).mpr (by omega)
  have right (i : Fin 26) (hi : i.val = a+1) : y i = x 25 := (touch _ _).mpr (by omega)
  have ends (t) : pins.testBit t = true ↔ t = x 0 ∨ t = x 25 := pin t
  have selected (i) : pins.testBit (y i) = true ↔ mark a i := by
    rw [ends,touch,touch]
    unfold mark; omega
  have path (i j : Fin 26) (h : i.val+1 = j.val) : x j ∈ adj (x i) :=
    (hf.link _ _).mpr ((hm.2 _ _).mpr (.inl h))
  refine ⟨track y,y 0,y 25,fromRuns x y a pins (by omega) (fun i => hf.bd _) (fun i => hf.bd _)
    (hf.inj.comp (show Function.Injective z from fun {i j} => (both i j).1))
    path (fun i j => (hf.link _ _).trans (both i j).2) left right selected,?_,?_⟩
  · intro t ht
    apply decide_eq_true
    rcases (ends t).mp ht with h|h
    · exact ⟨⟨a,by omega⟩,(left _ rfl).trans h.symm⟩
    · exact ⟨⟨a+1,by omega⟩,(right _ rfl).trans h.symm⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := of_decide_eq_true ht
    rw [upperMask,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (show y i < 64 from hf.bd _)]
    cases h : host.testBit (y i)
    · rfl
    obtain ⟨j,e⟩ := (occ _).mp h
    have k := (touch i j).mp e.symm
    exact Bool.or_eq_true_iff.mpr (.inr ((selected _).mpr (by unfold mark; omega)))
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

abbrev Word := Fin 6 → Bool
abbrev X := Fin 26 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 26) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 26) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 26) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 26) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 25 then 1 else 0)

def push (x : X) (f : Fin 26 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 25, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem adjPush (x : X) (f : Fin 26 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 26) :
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

theorem degree (u : Nat) (hu : u = 26) (i : Fin 26) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 26, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 26) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 26 := ⟨i.val-1,by omega⟩
      have e (j : Fin 26) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 26, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 25 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 25 ∨ i.val = u
    · have no (j : Fin 26) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 26 := ⟨i.val+1,by omega⟩
      have e (j : Fin 26) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 26) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 26) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 25) :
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
  by_cases two : ∃ i : Fin 25, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 26) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 26 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 26) : (if q x j = v then f j else 0) =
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
  have notBoth (i : Fin 25) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 25 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 25 := ⟨i.val,by omega⟩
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

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 6 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 6 + k)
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

end Q6TwoAxis.Mid25.Wide
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 25, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 25, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 26) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 26 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 26) : (if q x j = v then f j else 0) =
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

    have row (j : Fin 25) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 25) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 25) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 25 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 25 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 25) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 25, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 25, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 26 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 26, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 6 + count u x := by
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

theorem charge (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    tone (q x 0) + tone (q x 25) = -2 * ∑ v, hole x v * tone v := by
  have alt (i : Fin 25) : tone (q x i.castSucc) + tone (q x i.succ) =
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
  have b := finS (fun i : Fin 26 => tone (q x i))
  have c := finE (fun i : Fin 26 => tone (q x i))
  rw [show Fin.last 25 = 25 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 25) _ => alt i)
  rw [Finset.sum_add_distrib,← sumL] at d
  have e : 2 * (∑ i : Fin 26, tone (q x i)) =
      2 * (∑ i : Fin 25, if crossed x i then tone (q x i.castSucc) else 0) +
      tone (q x 0) + tone (q x 25) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega
end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem massNear (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 25, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 25) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 26 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 26) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 25, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 25) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 26) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 26) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      6 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    -1 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 1 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q3 := l (q x 25)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 6 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
theorem neighbor (x : X) (hx : ordered 26 x) (v : W) (d : doubl x v = 1) :
    ∃ w, edge v w ∧ hole x w = 0 := by
  obtain ⟨j,a,b⟩ := stepOfDouble 26 x rfl hx v d
  have key (i t z : Fin 26) (gi : q x i = v) (gz : q x z = v)
      (s : seq 26 i t) (n : ¬(t = z ∨ seq 26 t z)) : edge v (q x t) := by
    rcases (adj 26 x hx i t).mp s with ⟨_,e⟩|⟨_,eq⟩
    · exact gi ▸ e
    exact False.elim (n (atMostTwo 26 x hx t z (eq.symm.trans (gi.trans gz.symm))))
  have hole0 (i : Fin 26) : hole x (q x i) = 0 := by
    unfold hole occ
    rw [if_pos (show ∃ k, q x k = q x i from ⟨i,rfl⟩)]; decide
  by_cases h : j.val = 0
  · exact ⟨_,key j.succ 2 j.castSucc b a (by unfold seq; simp [h]) (by simp [seq,h,Fin.ext_iff]),hole0 _⟩
  let t : Fin 26 := ⟨j.val-1,by omega⟩
  exact ⟨_,key j.castSucc t j.succ a b (by unfold seq; dsimp [t]; omega)
    (by simp [seq,t,Fin.ext_iff]; omega),hole0 _⟩

theorem four (x : X) (hx : ordered 26 x) (v : W) (d : doubl x v = 1) :
    A (hole x) v ≤ 4 := by
  obtain ⟨w,e,h⟩ := neighbor x hx v d
  by_contra! bad
  have t := five v
  unfold A at bad t
  have r := sharpZ (fun y => if edge v y then hole x y else 0) (fun y => if edge v y then 1 else 0)
    (by intro i; have := columnTypes 26 x hx i; unfold hole; split <;> omega)
    (by rw [t];omega)
  have q := r w
  simp [e,h] at q
end Q6TwoAxis.Mid25
end
namespace Q6TwoAxis.Mid25
open Area
def perColor (k : ℤ) : ℤ := if k ≤ 2 then 4 else 5
theorem atChart (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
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
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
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
  if k=1 then options d 3 4 ++ options d 4 3 else if k=2 then options d 4 4 else
  if k=3 then options d 4 5 ++ options d 5 4 else options d 5 5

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

theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    ∃ l ∈ menu d k, ∀ i, i ∈ l ↔ f i = 1 := by
  let a := takeH f (side false)
  let b := takeH f (side true)
  have r (c) := take_len f hw.bit (side c)
  have tot : score f (side false) + score f (side true) = 6 + k := by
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
  · unfold menu
    unfold perColor at t u
    have h : (k=1 ∧ ((a.length=3 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=3))) ∨
        (k=2 ∧ a.length=4 ∧ b.length=4) ∨
        (k=3 ∧ ((a.length=4 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=4))) ∨
        (k=4 ∧ a.length=5 ∧ b.length=5) := by split_ifs at * <;> omega
    rcases h with ⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩ <;>
      rw [i,j] at ok <;> simp [ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
end Q6TwoAxis.Mid25

namespace Cert26.P25
open Cert26
open Q6TwoAxis.Mid25
structure Graph (u : Nat) (w : Fin 26 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 26
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 26 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 26) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

end Cert26.P25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 26) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 26 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.P25.Graph u (physical x G r) (present (physical x G r)) := by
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

theorem massPair (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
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

def embed (p : Fin 6 ≃ Fin 6) (G : N ≃ W) (r : Bool) (x : Word) :=
  site (G.symm (fun i => x (p i.succ))) (x (p 0) ^^ r)

theorem fullIso (p : Fin 6 ≃ Fin 6) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Q6TwoAxis.Pair26.Iso (embed p G r) := by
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

end Q6TwoAxis.Mid25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26

def HasChart (x : Fin 26 → Word) :=
  ∃ (f : Word → Nat), Iso f ∧ ∃ entry ∈ hosts25,
    (∀ t, entry.1.testBit t = true ↔ ∃ j, f (x j) = t) ∧
    (∀ t, entry.2.testBit t = true ↔ t = f (x 0) ∨ t = f (x 25))

end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
set_option maxHeartbeats 8000000 in
theorem endTable : ∀ t ∈ hosts25, (bits t.2).length = 2 ∧ t.2 < 2^64 ∧
    ∀ i : Fin 64, t.1.testBit i.val → deg t.1 i.val = 1 → t.2.testBit i.val := by decide +kernel

theorem markEnds (x : Fin 26 → Word)
    (inj : Function.Injective x)
    (ind : ∀ i j, edge6 (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (f : Word → Nat) (hf : Iso f) (t : Nat × Nat) (mem : t ∈ hosts25)
    (occ : ∀ a, t.1.testBit a = true ↔ ∃ j, f (x j) = a) : HasChart x := by
  refine ⟨f,hf,t,mem,occ,?_⟩
  obtain ⟨sz,bd,info⟩ := endTable _ mem
  let w := f ∘ x
  have nd : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
  have tip (i j : Fin 26) (e : ∀ k : Fin 26, (i.val+1=k.val ∨ k.val+1=i.val) ↔ k = j) :
      w i ∈ bits t.2 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),info ⟨_,hf.bd _⟩ ((occ _).mpr ⟨i,rfl⟩) ?_⟩
    refine lengths ((nd ⟨_,hf.bd _⟩).filter t.1.testBit) (List.nodup_singleton (w j)) ?_
    intro a
    rw [List.mem_filter,occ,List.mem_singleton]
    constructor
    · rintro ⟨ad,k,rfl⟩
      have h := (e k).mp ((ind i k).mp ((hf.link _ _).mp ad))
      subst k
      rfl
    · rintro rfl
      exact ⟨(hf.link _ _).mpr ((ind _ _).mpr ((e j).mpr rfl)),j,rfl⟩
  have l := tip 0 1 (by intro k; omega)
  have r := tip 25 24 (by intro k; omega)
  have ne : w 0 ≠ w 25 := (hf.inj.comp inj).ne (by decide)
  intro a
  constructor
  · intro hit
    have lt : a < 64 := by
      by_contra! h
      have g := Nat.testBit_lt_two_pow (bd.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [g] at hit
    have u : a ∈ bits t.2 := List.mem_filter.mpr ⟨List.mem_range.mpr lt,hit⟩
    change a = w 0 ∨ a = w 25
    by_contra! h
    have n : [a,w 0,w 25].Nodup := by simp [ne,h.1,h.2]
    have sub : [a,w 0,w 25] ⊆ bits t.2 := by simp [List.cons_subset,u,l,r]
    have big := n.length_le_of_subset sub
    rw [sz] at big
    contradiction
  · rintro (rfl|rfl)
    · exact (List.mem_filter.mp l).2
    · exact (List.mem_filter.mp r).2
end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Mid25

theorem middleValid (x : Fin 26 → Nat) (bd : ∀ i, x i < 64) (inj : Function.Injective x)
    (links : ∀ i j, x j ∈ adj (x i) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ValidPair 0 (track x) (x 0) (x 25) := by
  have al (i j : Fin 26) (s : i.val+1 = j.val) : shade (x i) = !shade (x j) :=
    flip ⟨_,bd _⟩ _ ((links i j).mpr (.inl s))
  have sz : ((List.range 64).filter (track x)).length = 26 := by
    have eq : ((List.range 64).filter (track x)).length = ((List.finRange 26).map x).length := by
      refine lengths ((List.nodup_range).filter _) ((List.nodup_finRange 26).map inj) ?_
      intro a
      simp only [List.mem_filter,List.mem_range,track,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
      exact ⟨And.right,fun h => ⟨by obtain ⟨j,rfl⟩ := h; exact bd _,h⟩⟩
    simpa using eq
  have val (i : Fin 26) :
      ((adj (x i)).filter (track x)).length =
        (if i = 0 ∨ i = 25 then 1 else 2) := by
    let neighbors := fun i : Fin 26 => (List.finRange 26).filter
      fun j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    have sizes : ∀ j, (neighbors j).length = (if j = 0 ∨ j = 25 then 1 else 2) := by
      unfold neighbors
      decide +kernel
    have nd : ∀ a : Fin 64, (adj a.val).Nodup := by decide +kernel
    rw [←sizes i,←List.length_map (f := x)]
    refine lengths ((nd ⟨_,bd i⟩).filter _) (((List.nodup_finRange 26).filter _).map inj) ?_
    intro a
    simp only [neighbors,List.mem_map,List.mem_filter,List.mem_finRange,true_and,track,decide_eq_true_eq]
    constructor
    · rintro ⟨e,j,rfl⟩; exact ⟨j,(links i j).mp e,rfl⟩
    · rintro ⟨j,e,rfl⟩; exact ⟨(links i j).mpr e,j,rfl⟩
  refine ⟨⟨?_,sz,?_,?_⟩,opposite x bd (fun i j e => (links i j).mpr (.inl e)),demand x inj bd al⟩
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h; exact bd _
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h; rw [val]; simp [budget]; split <;> omega
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h
    rw [val]
    simp only [budget,Nat.zero_testBit,Bool.false_eq_true,↓reduceIte,inj.eq_iff]
    split_ifs <;> omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def swap32 (x : Nat) := ((x &&& 4294967295) <<< 32) ||| ((x >>> 32) &&& 4294967295)
def mate (i : Nat) := if i < 32 then i+32 else i-32
theorem swap32_ok (x i : Nat) (hi : i < 64) :
    (swap32 x).testBit i = x.testBit (mate i) := by
  unfold swap32
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  by_cases a : i < 32
  · simp [mate,a,show ¬32 ≤ i by omega,Nat.add_comm]
  · simp [mate,a,show 32 ≤ i by omega,show i-32 < 32 by omega]
def single (s : Nat) := (s &&& 4294967295) ||| ((s &&& 4294967295) <<< 32)
theorem paired {v : Nat → Bool} {s i : Nat} (g : oriented v s) (hit : (single s).testBit i) :
    i < 64 ∧ mate i < 64 ∧ v i = !v (mate i) := by
  unfold single at hit
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one] at hit
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with ⟨a,b⟩|⟨a,b,c⟩
  · simp only [mate,if_pos b]
    exact ⟨by omega,by omega,by rcases g i b a with h|h <;> simp [h]⟩
  · have j := g (i-32) c b
    rw [Nat.sub_add_cancel a] at j
    simp only [mate,if_neg (Nat.not_lt.mpr a)]
    exact ⟨by omega,by omega,by rcases j with h|h <;> simp [h]⟩

def assign (s l h : Nat) :=
  let r := dropBits h (swap32 l &&& single s)
  (l ||| dropBits (single s) (swap32 r),r)

variable {v : Nat → Bool} {s l h b z : Nat}
theorem assign_ok (p : ValidPair 0 v b z) (fit : Fits v l h) (g : oriented v s) :
    Fits v (assign s l h).1 (assign s l h).2 := by
  let r := dropBits h (swap32 l &&& single s)
  have u (i : Nat) (a : v i) : r.testBit i := by
    have hi := p.bd _ a
    unfold r; rw [drops hi,Nat.testBit_and,swap32_ok _ _ hi,Bool.and_eq_true]
    refine ⟨fit.2 i a,fun t => ?_⟩
    have eq := (paired g t.2).2.2
    simp [a,fit.1 _ t.1] at eq
  refine ⟨?_,u⟩
  intro i hit
  change (l ||| dropBits (single s) (swap32 r)).testBit i = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with a|a
  · exact fit.1 _ a
  have hi := boundDrop a
  rw [drops hi,swap32_ok _ _ hi] at a
  rw [(paired g a.1).2.2]
  have n := mt (u (mate i)) a.2
  simpa using n
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def scan (s l h : Nat) : Option (Nat × Nat) :=
  match step 0 l h with
  | none => none
  | some (a,r) =>
    let (x,y) := assign s a r
    if dropBits x y == 0 then some (x,y) else none

variable {v : Nat → Bool} {s l h b z : Nat}
theorem scan_ok (p : ValidPair 0 v b z) (fit : Fits v l h) (g : oriented v s) :
    ∃ a r, scan s l h = some (a,r) ∧ Fits v a r := by
  obtain ⟨x,y,e,f⟩ := step_ok p fit
  have u := assign_ok p f g
  have noneLeft : dropBits (assign s x y).1 (assign s x y).2 = 0 := by
    by_contra ne
    obtain ⟨i,h⟩ := existsBit ne
    rw [drops (boundDrop h)] at h
    exact h.2 (u.2 _ (u.1 _ h.1))
  simp only [scan,e,noneLeft,beq_self_eq_true,↓reduceIte]
  exact ⟨_,_,rfl,u⟩
def read25 : Nat → List Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_ => 0
  | fuel+1,bank,s,l,h,c =>
    match scan s l h with
    | none => c+1
    | some (a,r) =>
      if a != l || r != h then read25 fuel bank s a r c else
      if a == r then (if bank.contains a then c+1 else 0) else
      let k := c%32
      if s.testBit k then
        let n := read25 fuel bank s (a ||| (1 <<< k))
          (r &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) (c >>> 5)
        if n = 0 then 0 else
        read25 fuel bank s (a ||| (1 <<< (k+32)))
          (r &&& (18446744073709551615 ^^^ (1 <<< k))) (n-1)
      else 0

def reaches (bank : List Nat) (v : Nat → Bool) := ∃ x ∈ bank, Fits v x x
theorem read_ok (p : ValidPair 0 v b z) (g : oriented v s)
    (bank : List Nat) (avoid : ¬ reaches bank v)
    (fuel l h c : Nat) (fit : Fits v l h) : read25 fuel bank s l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨a,r,e,f⟩ := scan_ok p fit g
    rw [read25,e]
    dsimp only
    split
    · exact ih _ _ _ f
    split
    next eq =>
      split
      next h =>
        exact False.elim (avoid ⟨a,List.contains_iff_mem.mp h,by rwa [beq_iff_eq.mp eq] at f ⊢⟩)
      next => rfl
    split
    next bit =>
      rcases g _ (Nat.mod_lt _ (by decide)) bit with ⟨u,t⟩|⟨u,t⟩
      · rw [ih _ _ _ (up f p.bd _ _ u t),if_pos rfl]
      · split
        · rfl
        · exact ih _ _ _ (up f p.bd _ _ u t)
    next => rfl
def singles (d h : Nat) := 4294967295 ^^^ (d ||| h)
def baseLow (d i : Nat) := (d ||| (d <<< 32)) ||| (1 <<< i)
def baseHigh (h i : Nat) :=
  let y := 4294967295 ^^^ h
  (y ||| (y <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))
def verify25 (d h i c : Nat) (bank : List Nat) : Bool :=
  let s := singles d h
  s.testBit i && read25 72 bank s (baseLow d i) (baseHigh h i) c == 1
theorem certify (d h i c : Nat) (bank : List Nat) (ok : verify25 d h i c bank)
    (p : ValidPair 0 v b z) (g : oriented v (singles d h))
    (f : Fits v (baseLow d i) (baseHigh h i)) : reaches bank v := by
  by_contra n
  have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  rw [read_ok p g _ n _ _ _ _ f] at e
  contradiction
end Cert26.L.Pair25
namespace Cert26.L.Pair25
abbrev Item := Nat × Nat × Nat × List Nat
def passes (d : Nat) (r : Item) := (r.1 < 2^32 && (d &&& r.1) == 0) &&
  verify25 d r.1 r.2.1 r.2.2.1 r.2.2.2
theorem unpack {d : Nat} {xs : List Item} (h : xs.all (passes d))
    (r : Item) (hr : r ∈ xs) : r.1 < 2^32 ∧ d &&& r.1 = 0 ∧
    verify25 d r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨of_decide_eq_true a,beq_iff_eq.mp b,c⟩
theorem first {d h i code : Nat} {bank : List Nat} (yes : verify25 d h i code bank) :
    (singles d h).testBit i := (Bool.and_eq_true_iff.mp yes).1
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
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
def cell25 (D H : Nat) (i : N) : ℤ :=
  if D.testBit i.val then 2 else if H.testBit i.val then 0 else 1

set_option maxRecDepth 2048 in
theorem layerRoot (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (D H : Nat) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, cell25 D H i = mass x (G i))
    (d : D < 2^32) (h : H < 2^32) (dis : D &&& H = 0)
    (i code : Nat) (bank : List Nat) (yes : Cert26.L.Pair25.verify25 D H i code bank) :
    ∃ r, Cert26.L.Pair25.reaches bank (present (physical x G r)) := by
  let S := 4294967295 ^^^ (D ||| H)
  let U := 4294967295 ^^^ H
  have hit := Cert26.L.Pair25.first yes
  change S.testBit i = true at hit
  have short : i < 32 := by
    by_contra! e
    unfold S at hit; rw [show (4294967295:Nat) = 2^32-1 by decide] at hit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,bitBound _ _ d e,bitBound _ _ h e] at hit
    simp [Nat.not_lt.mpr e] at hit
  have mono (a : N) (ha : S.testBit a.val) : mass x (G a) = 1 := by
    rw [←hm,cell25]
    simp only [S,show (4294967295:Nat) = 2^32-1 by decide,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt] at ha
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
        have t : cell25 D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [cell25,if_pos da] at t
        split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega
      · have alive (a : N) (hv : v a.val = true ∨ v (a.val+32) = true) : U.testBit a.val := by
          have t : cell25 D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
            (hm a).trans (both a)
          have no := congrArg (fun z : Nat => z.testBit a.val) dis
          simp only [Nat.testBit_and,Nat.zero_testBit] at no
          simp only [U,show (4294967295:Nat) = 2^32-1 by decide,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
          unfold cell25 at t
          cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at no t ⊢
          rcases hv with hv|hv <;> rw [if_pos hv] at t <;> split_ifs at t <;> omega
        intro z hz
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases l : z < 32
        · exact Bool.or_eq_true_iff.mpr (.inl (alive ⟨z,l⟩ (.inl hz)))
        have b := g.bd z hz
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),alive ⟨z-32,by omega⟩ (.inr ?_)⟩))
        simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using hz
    have ok := Cert26.L.Pair25.middleValid _ g.bound g.inj (by
      intro a b
      rw [g.link,seq]
      omega)
    exact ⟨r,Cert26.L.Pair25.certify _ _ _ _ _ yes ok one (Cert26.up fit g.bd i (i+32) ha hb)⟩
end Q6TwoAxis.Mid25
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
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
abbrev Direction := Nat × Nat × Nat × Nat
def moveTest (a : Direction) : Bool :=
  let (x,y,t,r) := a
  CheckMap t x y && CheckMap r y x && InvMap t r &&
    hosts25.any (fun p => p.1 == y) && InvMap r t && y < 2^64
def sepTest (q : Nat × Nat) : Bool :=
  sep q.1 q.2 && (bits q.1).any q.2.testBit && (bits q.1).any fun i => !q.2.testBit i
def cycleTest (m : Nat) : Bool := (bits m).all fun i => deg m i == 2
end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
def Middle (x : Fin 26 → Word) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val
def Lands (m : Nat) :=
  ∀ x, Middle x → ∀ f, Iso f → (∀ i, m.testBit i ↔ ∃ j, f (x j) = i) → HasChart x

theorem transfer (a : Direction) (ok : moveTest a) : Lands a.1 := by
  obtain ⟨m,n,t,r⟩ := a
  simp only [moveTest,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨u,w⟩,iv⟩,p,mem,rfl⟩,rev⟩,bd⟩ := ok
  have g := moveOf u w iv
  intro x hx f hf occ
  let F := act t ∘ f
  have hF : Iso F :=
    ⟨fun i => g.bd _,fun i j h => hf.inj (g.inj _ _ (hf.bd i) (hf.bd j) h),
     fun i j => (g.adj' _ _ (hf.bd i) (hf.bd j)).trans (hf.link i j)⟩
  refine markEnds x hx.1 hx.2 F hF p mem ?_
  intro i
  constructor
  · intro e
    have le : i < 64 := by
      by_contra! h
      have ne := Nat.testBit_lt_two_pow (bd.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [ne] at e
    have eq := beq_iff_eq.mp (List.all_eq_true.mp rev i (List.mem_range.mpr le))
    have h := g.bit (act r i) (Nat.mod_lt _ (by decide))
    rw [eq,e] at h
    obtain ⟨j,hj⟩ := (occ _).mp h.symm
    exact ⟨j,(congrArg (act t) hj).trans eq⟩
  · rintro ⟨j,rfl⟩
    exact (g.bit _ (hf.bd _)).trans ((occ _).mpr ⟨j,rfl⟩)

theorem broken (a : Nat × Nat) (ok : sepTest a) : Lands a.1 := by
  obtain ⟨m,t⟩ := a
  simp only [sepTest,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨div,i,hi,hit⟩,j,hj,miss⟩ := ok
  intro x hx f hf occ
  have fixed (k : Fin 26) : t.testBit (f (x k)) = t.testBit (f (x 0)) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have s := (hf.link _ _).mpr ((hx.2 _ _).mpr (.inl (show k.castSucc.val+1=k.succ.val by rfl)))
      have e := List.all_eq_true.mp (List.all_eq_true.mp div _ (List.mem_filter.mpr
        ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨k.castSucc,rfl⟩⟩)) _ s
      have h := (occ _).mpr ⟨k.succ,rfl⟩
      simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at e
      exact e.symm.trans ih
  obtain ⟨k,rfl⟩ := (occ _).mp (List.mem_filter.mp hi).2
  obtain ⟨l,rfl⟩ := (occ _).mp (List.mem_filter.mp hj).2
  rw [fixed k,←fixed l,miss] at hit
  contradiction

theorem circuit (m : Nat) (ok : cycleTest m) : Lands m := by
  intro x hx f hf occ
  have h := beq_iff_eq.mp (List.all_eq_true.mp ok (f (x 0))
      (List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨0,rfl⟩⟩))
  have n : ∀ i : Fin 64, (adj i.val).Nodup := by decide +kernel
  have sub : (adj (f (x 0))).filter m.testBit ⊆ [f (x 1)] := by
    intro i hi
    obtain ⟨e,t⟩ := List.mem_filter.mp hi
    obtain ⟨j,rfl⟩ := (occ _).mp t
    have ne := (hx.2 _ _).mp ((hf.link _ _).mp e)
    have eq : j = 1 := by omega
    simp [eq]
  have le := ((n ⟨_,hf.bd _⟩).filter m.testBit).length_le_of_subset sub
  unfold deg at h
  simp only [List.length_singleton] at le
  omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def broken25 : List (Nat × Nat) := [
(5670438757431411137, 5620617679283945472),
(5526332365448577473, 5476511287301111808),
(3299291630027573765, 3526527488),
(3306047029467056645, 2369016824177098752),
(3288033180713388549, 2351002975423430656),
(3281277781273905669, 3526527488),
(8101567817445372609, 155035435597825),
(8110259456860918209, 39687976011174145),
(10002905995982831825, 1949171712),
(8371770394793768453, 8371628757328330752),
(14353676546798804483, 13369344),
(1058757137050534337, 1008936058903068672),
(10002905994925867217, 892207104),
(1855829124843488273, 54044020162166784),
(13046506805858956805, 15728640),
(3832141970404308485, 3832000332938870784),
(1058757137050534083, 1008936058903068672),
(772778560779092163, 3041165504),
(2507482522283311299, 57420895248973824),
(2498475323030667459, 2639298752),
(14501919421873701905, 14429580347656110080),
(6431468891504821265, 2785985536),
(14587201134298841283, 49344),
(5984897588245055043, 176609055211520),
(6675243401158115649, 6629362423163781120),
(8371782145840083009, 8371628757328330752),
(14089918258839193795, 205818048),
(6070442736253759553, 6070289347742007296),
(14073362911727737539, 279990464),
(15072000979388953737, 771781632),
(12792831023284138377, 74766790688768),
(7190401466651280777, 271712256),
(11584801996157387145, 1580335104),
(6540132697933399065, 5818703495120814080),
(12792831022210658697, 74766790688768),
(12790588018489995657, 242614272),
(2698967935413867657, 268456960),
(12737688315989500569, 1140850688),
(15033923792065053849, 570425344),
(14587728229865152601, 14587722143006457856),
(5630257689117412425, 5630062484166541312),
(13260925283833395225, 1205993472),
(12808602692945621145, 1310851072),
(13258674033775523865, 13258597302978740224),
(2713950980362342857, 2315386880),
(11255205242809708617, 1166995253442379776),
(11111103248906937417, 536879104),
(1023075270317395017, 1022880065366523904),
(6098776086144663881, 6052895073790590976),
(3793531211793211721, 3225460800),
(1019697570596867145, 1019502365645996032),
(13260925282759915545, 132513792),
(12808602691872141465, 237371392),
(13258674032702044185, 13258597302978740224),
(6492468868888789449, 2686582784),
(11918215428194230809, 11538785195276632064),
(6675232440384799561, 6629351428047503360),
(6098773887121408329, 6052892874767335424),
(5963665898331750729, 2686500928),
(15169023534533232969, 538968064),
(11278476405869037897, 1152976480188235776),
(11137738917546477897, 2228224),
(6492468868872013257, 2686582784),
(6492468868872014937, 2686582784),
(11846162232202813977, 11538785195276632064),
(6067654409511455817, 6067474597974900736),
(5816648549332814937, 2718040064),
(12808602691738968729, 67371008),
(3373605696786301313, 3014656),
(3085384116727611777, 3014656),
(4234892737041301649, 4179441609269575680),
(3082006416806543505, 3026555289034817536),
(5522392265514583425, 5476511287301111808),
(8109697056696996225, 8070571478526984192),
(10129005136218852225, 1886257152),
(12719674432981476225, 1283063808),
(3658434181731098769, 3602983055989407744),
(6098787044872208529, 6052906068906868736),
(3658434183761133713, 3602983055989407744),
(6092031645315285125, 6052906068906868736),
(14353676323586325699, 805318656),
(5130374655475727555, 805318656),
(5670439307187192003, 2969567232),
(5526332915204358339, 2969567232),
(12057403464115436229, 1479162368),
(16432547421861600387, 16432546523763441664),
(4330954409346683414, 3463444107257466896),
(11926433508812964374, 11565296689708318736),
(16217855977993967766, 76842737361489936),
(14485082827627078806, 73464986101351428),
(11944447907322413590, 11583311088217767952),
(11079730390757564950, 9853889197147176964),
(6493137427794965654, 5769181562818015376),
(4330813671858328214, 3463303369769111696),
(7084835212034906774, 2450556342495087234),
(11900217853079996054, 11538785204043252354),
(11032135830966915734, 9802647548096152194),
(14557131625870304406, 1407392130532356),
(12394807869933666966, 844433553621506),
(16145798384224475286, 4785143591997456),
(15571764254215623318, 5514738335748),
(16169630298485147286, 18760418263056),
(14436857148118258326, 5514738335748),
(10780109074111681046, 9262391514663748098),
(7233401223080886806, 4917935210471669764),
(10503410375976043030, 9277569182332108804),
(10503410375942496790, 9277569182332108804),
(7089881968193217686, 2458967604166566018),
(7233401220933403286, 4917935208324186244),
(7364583953212349590, 4901112680422608004),
(7220503949508582550, 4901112680422608004),
(14318071409787185494, 14173954013141139540),
(15176007138601511254, 15031889742155219028),
(5952846759880499286, 144117398591709186),
(5094911031068197206, 144117398793486594),
(5952846759882522966, 144117398593732866),
(5808732671316271190, 3310027481090),
(14269286078873143894, 14124607931286552660),
(13999070101230914134, 13854391953644322900),
(7396127294814914646, 2281736192),
(6505054484507460438, 2694840320),
(6492332526771022089, 722865157948090376),
(425213072464438809, 184752481509896),
(4945909556985503755, 4899991161369788416),
(6044578409379620041, 4296081409),
(6787664101385530441, 4311810049),
(7386858355963765065, 4899991161369788416),
(5900464320815391945, 5900279565616480257),
(4891658004284400841, 4891473249085489153),
(5900464318701462729, 5900279565616480257),
(11943876380320784397, 360582677960589325),
(11655716372980342797, 1580335104),
(281097885763855561, 280913130564943873),
(14169234862180458825, 52776563433536),
(914640334368710985, 864818675029418048),
(6067093658161739849, 6066917149891428353),
(14169234862448369739, 52777016418368),
(15033925990702178379, 251658240),
(425213072464503369, 184752481509896),
(425213074343027401, 425028318640799745),
(5089743270051357001, 4899991161369788416),
(14304319211736457545, 14159322210749644808),
(5081017545773326665, 4899991161369788416),
(4945909556952211785, 4899991161369788416),
(5900464318164592329, 5900279565616480257),
(4945909556985241675, 4899991161369788416),
(321626434781586009, 321449925256675409),
(11584784403971350921, 1580335104),
(9278958986943701385, 9278822611561742593),
(11049758746965337753, 1140868096),
(10474423894568756889, 1140868096),
(12394298465358882841, 281479271677969),
(11854992135094970457, 11565279611575117832),
(11818963612962301977, 1407320064),
(10124501570463901785, 281480670609489),
(2041436340240927833, 2041256531435061248),
(1880783122915007513, 1157706583774334993),
(15710000984763796569, 1407379193331793),
(1887647923777579577, 1887571194186825728),
(2041295740191525977, 2041256531435061248),
(1464975590084987993, 1464795781279121408),
(11111019960623966777, 11110943231033212928),
(11264667777037913177, 11264628568281448448),
(7360359988295410025, 2458965570625249320),
(6348211156618086761, 578747910974375976),
(7216253596312576361, 2314859178642415656),
(5807779201333627241, 38315955689916456),
(9478318448995211625, 216454399631823137),
(11830041879913904233, 291608114694916105),
(14000178765475698793, 146929976699324425),
(4333967427634897257, 866107338087072009),
(9463893600546325334, 9223512774343131136),
(240591932435727190, 211106232532992),
(14173957321222957398, 14173954013141139540),
(15031893050037283158, 15031889742155219028),
(13885797313815423318, 13885794005733605460),
(5808591381926685014, 5808588074044620884),
(4950655653112359254, 4950652345030541396),
(13877071589337639254, 13871157221045305344),
(14074458116039413910, 216741255596736518),
(10503401579883053590, 9277560386239119364),
(1282008663958274582, 153949948919812),
(1280038339121299990, 54043195528445952),
(7364724690700702870, 4901253417910961284),
(14074458115905196694, 216741255462519302),
(11904283846948066454, 361417194434855942),
(11904283846914577558, 361417194401367046),
(262847147283226710, 45035996273704960),
(2514365485404555606, 1358954752),
(16241687892774667414, 72076354741338128),
(16241687892506297494, 72076354472968208),
(14508914742139408534, 72063108793040900),
(1866205582136010262, 576469548396445696),
(16217855977979255062, 134219776),
(1289885567320942102, 149533581377536),
(115376251419889942, 38280596832649216),
(16217855978111408278, 76842737646702608),
(16241687892372080278, 72076354472968208),
(14101968996417579094, 13885794005733605460),
(13957854907853350998, 13885794005733605460),
(14071127695268776534, 13854391953644322900),
(14071101306788389462, 13854365565365256276),
(14071127695000406614, 13854391953644322900),
(14071093060451181142, 13854357319028047956),
(14071093060652501590, 13854357319028047956),
(4847756208169814614, 4631020466545360980),
(6504904399156520342, 721138899602677890),
(5352053263293851030, 721138899602677890),
(6490324874972993942, 721138899604244610),
(5355417768875628950, 721138899604244610),
(6348461486710823318, 579275511342073986),
(5213554380613458326, 579275511342073986),
(5352159366435308374, 4631020466545360980),
(1856358354036776990, 54043195528445952),
(6404712501645271070, 536928256),
(1838344505251651614, 36029346774777856),
(1838344505283108894, 36029346774777856),
(7155200601894250121, 2522052079775719937),
(7657641131786659481, 3026462966573703816),
(14087649450686572873, 216491645319913729),
(3045955388237178521, 3026462966573703816),
(9558111794782331145, 9268460810767753216),
(5467783404873098505, 4674859560663556096),
(408107971955274121, 360820138112463105),
(408107971955273881, 360820138112462865),
(15034484542544601417, 1416209816355081),
(15005045118717753417, 3378838071478281),
(15034484542611185739, 251658240),
(5884480719717544393, 5837192886948475137),
(5019789591262409161, 4972501758493339905),
(5884480717637169609, 5837192886948475137),
(10134629721823160409, 123179662092296),
(1037571504883687449, 53881723740177),
(14427672871199746137, 14413880592921831432),
(1272799100410147273, 1225511266567598337),
(1272799098329772489, 1225511266567598337),
(14583273282832229401, 53880448672785),
(14997897193692651595, 251658240),
(14999982967250513995, 251658240),
(6530894049082386521, 766210655094089736),
(1887683110297182219, 76729590743051),
(11137721325628860505, 2228224),
(6530894049082354265, 766210655094057480),
(1289341249959061193, 64176294690029568),
(1416494617868935179, 47362945130168331),
(5828406724395099849, 5828221971846987777),
(2166625910573410329, 1157706584862883857),
(1288778300005639881, 63613344736608256),
(2175983578100361801, 12599360),
(2175983580247763545, 176505976007176),
(1246618901977114265, 1224980203860657169),
(10791796827816609225, 46218143090121),
(11264632457382743129, 3886945422425),
(11111019962779830809, 76729590745625),
(10823983381310688329, 289356276058554368)]
def cycles25 : List Nat := [3793531211777483289, 5963665898316022809, 5828566155879301209, 3770820799110466137, 12403833430185091641, 14575093879191258201, 6357477116954816657, 5821637089404683030, 5670421747213295945, 12125212235709571737, 12125212234635830937, 6099334635504329033, 6008549955430544395, 334801880467286105, 10402368500845923417]
set_option maxHeartbeats 80000000 in
theorem disc25 : broken25.all sepTest := by decide +kernel
theorem circ25 : cycles25.all cycleTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves0 : List Direction := [
(6948681497479041729,168486527996093985,0x800904882986c10d14c92d96a08b0ca8ab8ee18f1ce9af9e8419458c39c7c51d55cd3dd7a49b4dacbbcfe59f5dedbfdf,0x611650e31e74715754f35f726936d2eb3ef67977d6fb7ff0201240a21a64305344b25b622832c2aa3ae63873c6ba7be),
(6966345151775150529,168486527996093985,0x800904882986a08b0ca8ab8ec10d14c92d96e18f1ce9af9e8419458c39c7a49b4dacbbcfc51d55cd3dd7e59f5dedbfdf,0x611650e31e726936d2eb3ef4715754f35f767977d6fb7ff0201240a21a622832c2aa3ae4305344b25b663873c6ba7be),
(7218884074827437573,80646784714829861,0x8008418828c3c10c51c92cd3a08a49a8aacbe18e59e9aedb9049459869c7d14d55d96dd7b0cb4db8ebcff1cf5df9efdf,0x43147863967453557c73d7724b34fa6bb6f65b75fe7bf7f002106822926412516c32d3620a30ea2ab2e61a71ee3af3e),
(6966345151775150275,9391858564842481185,0x800904882986a08b0ca8ab8ec10d14c92d96e18f1ce9af9e8419458c39c7a49b4dacbbcfc51d55cd3dd7e59f5dedbfdf,0x611650e31e726936d2eb3ef4715754f35f767977d6fb7ff0201240a21a622832c2aa3ae4305344b25b663873c6ba7be),
(7218884074827437571,9304018691680268805,0x4004414824c3c20c61ca2ce35045455865c7d24d65da6de760864968a6cbe28e69eaaeeb70c74d78e7cff2cf6dfaefef,0x43147453557863967c73d77002106412516822926c32d3624b34f65b75fa6bb6fe7bf7f20a30e61a71ea2ab2ee3af3e),
(1840066526151361553,256067809273972193,0xebe69ee3c61ccb6496c34414eff6dfe7d65dcf74d7c75455aae28ea2c20c8a6086824004aef2cfa6d24d8e70c7865045,0xbbeababffafb9b68b29f78f339e29a3df2db1960921d70d3b3ca38b7da7993483097587131c21835d259114010155051),
(2679255650437977605,89662718886310947,0x2c32822412003c73863453046d36926516107d7796755714ae3aa2a61a20be7ba6b65b24ef3eb2e71e30ff7fb6f75f34,0x1c50c13cd2c918408038c2885d54d17dd6d959449079c6989e58e1bedae99a48a0bacaa8df5cf1ffdef9db4cb0fbceb8),
(2711499859706695683,9392984490538253353,0x5d57dd1c53cd59479c18438cdf5ffd9e5beddb4fbc9a4bac4d16d90c12c9490698080288cf1ef98e1ae9cb0eb88a0aa8,0xb65b24345304be7ba63c7386a61a20241200ae3aa22c3282f75f34755714ff7fb67d7796e71e30651610ef3eb26d3692),
(2679255650437977603,240564540131657185,0x3491413081003cb1c338a182b69961b28920beb9e3baa9a27595517185107db5d379a592f79d71f38d30ffbdf3fbadb2,0x1c33cb18238a1413491003089e3beb9a2baa961b69920b285d37db59279a551759510718df3ffbdb2fbad71f79d30f38),
(7218816384012127397,9326561549992612525,0x4c3ce35c7de7441c61545d65482ca2586da6400c20504d246cbeeb7cffef649e6974df6d68aeaa78efae608e2870cf2c,0x64944174d545e69c61f6dd6560840070c504e28c20f2cd246cb4c37cf5c7eebce3fefde768a48278e586eaaca2faeda6),
(7083710456806771397,9326561549992612525,0x6df65d2cf24deffe7daefa6d69e61c28e20cebee3caaea2c4d74550c7045cf7c758e7865496414086004cb6c348a6824,0xda6d24de7d655865045c7545ca2c20ce3c614824004c3441faef2cfeff6d78e70c7cf74deaae28eebe6968a6086cb649),
(13046506806924305957,9465028619599088865,0x516d36106926557d7714796771ef3e30eb2e75ff7f34fb6f412c32002822453c7304386361ae3a20aa2a65be7b24ba6b,0x92c96d10c14dd3cd7d51c55d828869008049c38c794184599ae9ef18e1cfdbedff59e5df8aa8eb08a0cbcbacfb49a4db),
(5363899468335710403,241691767116401889,0x412c32002822453c7304386361ae3a20aa2a65be7b24ba6b516d36106926557d7714796771ef3e30eb2e75ff7f34fb6f,0x10c14d92c96d51c55dd3cd7d008049828869418459c38c7918e1cf9ae9ef59e5dfdbedff08a0cb8aa8eb49a4dbcbacfb),
(15208234438580266563,241691767116401889,0x5345b61241a65755f71651e773c7be32c3ae77d7ff36d3ef4304b20200a24714f30610e36386ba2282aa6796fb2692eb,0x92c9ae10c18ed3cdbe51c59e8288aa00808ac38cba41849a96d9ef14d1cfd7ddff55d5df8698eb0490cbc79cfb4594db),
(8658816528151785489,9392984078268577481,0x39e29a31c218bbeabab3ca383df2db35d259bffafbb7da791960921140109b68b29348301d70d31550519f78f3975871,0x9b68b29348301960921140109f78f39758711d70d3155051bbeabab3ca3839e29a31c218bffafbb7da793df2db35d259),
(14018986564724623555,9387354724963262177,0x1a60a21240201e70e31650615b64b25344305f74f35754713ae2aa32c2283ef2eb36d2697be6ba73c6387ff6fb77d679,0x18e08a10c0089ae8aa92c82859e49a51c418dbecbad3cc381cf0cb14d0499ef8eb96d8695df4db55d459dffcfbd7dc79),
(14001321879636298435,9392984112627791561,0x1a60a21240205b64b25344301e70e31650615f74f35754713ae2aa32c2287be6ba73c6383ef2eb36d2697ff6fb77d679,0x1960921140109b68b293483039e29a31c218bbeabab3ca381d70d31550519f78f39758713df2db35d259bffafbb7da79),
(6357477118565462033,9470104854017432137,0x35d15531c114b7d975b3c9343df1d739e196bff9f7bbe9b6259051218010a79871a388302db0d329a092afb8f3aba8b2,0x9a2db2182592920d301005109e3df31c35d3961d71141551baafba38a79ab28f38308718bebffb3cb7dbb69f79349759),
(14001322909892627139,9392968650379842729,0x38cbac3cdbed79cfbc7ddffd288aa82c9ae9698eb86d9ef91849a41c59e5594db45d5df50808a00c18e1490cb04d1cf1,0xc75c34865824455414045004e7de3ca6da2c65d61c24d20ccf7cb68e78a64d74960c7086effebeaefaae6df69e2cf28e),
(14001321879100476099,9465024045394515113,0x38cbac3cdbed79cfbc7ddffd288aa82c9ae9698eb86d9ef91849a41c59e5594db45d5df50808a00c18e1490cb04d1cf1,0xc75c34865824455414045004e7de3ca6da2c65d61c24d20ccf7cb68e78a64d74960c7086effebeaefaae6df69e2cf28e)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso0 : moves0.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves1 : List Direction := [
(10002901596862581969,84825365158077125,0xaa88a0ae98e1bac9a4bed9e5eb8cb0ef9cf1fbcdb4ffddf52880802c90c138c1843cd1c56984906d94d179c5947dd5d5,0x8e78a6aefaae865824a6da2ccf7cb6effebec75c34e7de3c0c70862cf28e04500424d20c4d74966df69e45541465d61c),
(11564334587211624585,9304018674500399685,0x619e3971df3d209a2930db2d69bebb79ffbf28baab38fbaf411c31515d35001821105925493cb3597db70838a31879a7,0xa29e39b2df3d20961930d71d821c31925d35001411105515aabebbbaffbf28b69b38f79f8a3cb39a7db7083493187597),
(5395938017382548505,80670784899529221,0x800c10841c51882c928c3cd3904d14945d55986d969c7dd7a08e18a49e59a8ae9aacbedbb0cf1cb4df5db8ef9ebcffdf,0x4524d45565d865a6dc75e7d0c72cf4d76df8e7aefcf7eff00420c41461c824a2cc34e3c08628e49669e8a6aaecb6ebe),
(6540124451596190745,9312486495490817061,0x41149300108361969b20928bc31cb38218a3e39ebba29aab51559710518771d79f30d38fd35db79259a7f3dfbfb2dbaf,0x1051879259a730d38fb2dbaf0010838218a320928ba29aab515597d35db771d79ff3dfbf411493c31cb361969be39ebb),
(12737688316123717785,80670767686375941,0x608e2868aeaa649e696cbeeb70cf2c78efae74df6d7cffef400c20482ca2441c614c3ce3504d24586da6545d655c7de7,0x86996dc79d7d04914d45955d82892cc38d3c00810c41851c8eb9efcfbdff0cb1cf4db5df8aa9aecbadbe08a18e49a59e),
(12708248892297326745,80670784865982981,0xa08e18a8ae9aa49e59acbedbb0cf1cb8ef9eb4df5dbcffdf800c10882c92841c518c3cd3904d14986d96945d559c7dd7,0x86996dc79d7d04914d45955d8eb9efcfbdff0cb1cf4db5df82892cc38d3c00810c41851c8aa9aecbadbe08a18e49a59e),
(6499470009168051225,9312486512670685221,0x411493001083c31cb38218a361969b20928be39ebba29aab515597105187d35db79259a771d79f30d38ff3dfbfb2dbaf,0x1051879259a7515597d35db70010838218a3411493c31cb330d38fb2dbaf71d79ff3dfbf20928ba29aab61969be39ebb),
(11564334587077407369,161103075553655841,0x4d25d60c21c66da7de2ca3cecf2df68e29e6efaffeaeabee45055404014465875c24834cc70d74860964e78f7ca68b6c,0x9641449e61c6b6c34cbee3ce8600408e20c2a68248aea2cad74554df65d6f7c75cffe7dec70450cf24d2e78658efa6da),
(13869577262405604489,161103075553655841,0x4d74960c70866df69e2cf28ecf7cb68e78a6effebeaefaae45541404500465d61c24d20cc75c34865824e7de3ca6da2c,0x9a41849e51c5bac38cbed3cd8a00808e10c1aa8288ae92c9db4594df55d5fbc79cffd7ddcb0490cf14d1eb8698ef96d9),
(4891658004552828105,80654481296224293,0x400c20441c61482ca24c3ce3608e28649e6968aeaa6cbeeb504d24545d65586da65c7de770cf2c74df6d78efae7cffef,0x4524d865a6d45565dc75e7d00420c824a2c41461cc34e3c0c72cf8e7aef4d76dfcf7eff08628e8a6aae49669ecb6ebe),
(14569784200103503961,9393001709110830793,0x1875979a7db7105515925d350834938a3cb3001411821c3138f79fbaffbf30d71db2df3d28b69baabebb209619a29e39,0x619411209001e39c31a2982169b49328b083ebbcb3aab8a371d51530d105f3dd35b2d92579f59738f187fbfdb7baf9a7),
(281097886032282825,89656173338588195,0x1c33cb18238a1413491003089e3beb9a2baa961b69920b285d37db59279a551759510718df3ffbdb2fbad71f79d30f38,0x3491413081003cb1c338a182b69961b28920beb9e3baa9a27595517185107db5d379a592f79d71f38d30ffbdf3fbadb2),
(6098784332481872201,9456581222574198481,0x411515493597001105083187c31d35cb3db78219258a39a761971d69b79f20930d28b38fe39f3debbfbfa29b2daabbaf,0x20930d28b38fa29b2daabbaf0011050831878219258a39a761971d69b79fe39f3debbfbf411515493597c31d35cb3db7),
(5828568354902556761,240565639643283937,0x3453c72412c3b65be7a61ae3304386200282b24ba6a20aa27557d76516d3f75ff7e71ef3714796610692f34fb6e30eb2,0x5455c74414c3504586400482d65de7c61ce3d24da6c20ca274d7cf6496cb70c78e60868af6dfefe69eebf2cfaee28eaa),
(3523323480551104601,240565639643283937,0x5d57dddf5ffd4d16d9cf1ef959479cdb4fbc490698cb0eb81c53cd9e5bed0c12c98e1ae918438c9a4bac0802888a0aa8,0xe69e28c61c20eebeaace3ca26496084414006cb68a4c3482f6df2cd65d24feffaede7da674d70c5455047cf78e5c7586),
(3552461913069853721,9313028141700365411,0xe9ae18f9ef1cedbe59fdff5da8aa08b8eb0cacba49bcfb4dc92c10d96d14cd3c51dd7d558828009869048c38419c7945,0xcfbc79dffd7d4db4595df55d8eb8699ef96d0cb0491cf14dcbac38dbed3c49a41859e51c8aa8289ae92c08a00818e10c),
(12775798762465539225,89662719305737251,0x9e3beb961b69df3ffbd71f799a2baa920b28db2fbad30f381c33cb1413495d37db55175918238a10030859279a510718,0xd65c61d24c20de7ce3da6ca2f6de69f2ce28fefeebfaeeaa5454415044005c74c358648274d64970c6087cf6cb78e68a),
(12413085820538505241,9308267738096480781,0x5345b65755f71241a61651e773c7be77d7ff32c3ae36d3ef4304b24714f30200a20610e36386ba6796fb2282aa2692eb,0xa2caae20c28ee3cebe61c69e8248a6004086c34cb6414496a6daef24d2cfe7deff65d6df8658e70450c7c75cf74554d7),
(6675240686722007881,9308267738096481797,0x4304b26386ba0200a22282aa4714f36796fb0610e32692eb5345b673c7be1241a632c3ae5755f777d7ff1651e736d3ef,0x21829aa38aba31c39eb3cbbe0100928308b21141969349b62592dba79afb35d3dfb7dbff0510d38718f31551d79759f7),
(6098782133458616649,156860144140007433,0x450c70040860658e78248a684d2cf20c28e26daefa2caaea554d7414496475cf7c34cb6c5d6df61c69e67deffe3cebee,0x144554964d7434c75cb6cf7c040450860c70248658a68e781c65d69e6df63ce7debeeffe0c24d28e2cf22ca6daaeaefa)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso1 : moves1.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves2 : List Direction := [
(3552461913069853209,161384533366159461,0x59279a510718db2fbad30f385d37db551759df3ffbd71f7918238a1003089a2baa920b281c33cb1413499e3beb961b69,0x9758719348309f78f39b68b21550511140101d70d3196092b7da79b3ca38bffafbbbeaba35d25931c2183df2db39e29a),
(12413085820538473497,9384806460756069433,0x63873c67977d22832c26936d6ba7be6fb7ff2aa3ae2eb3ef4305344715750201240611654b25b64f35f70a21a60e31e7,0xa2ce3caaeebe20c61c28e69e824c348a6cb6004414086496a6de7daefeff24d65d2cf6df865c758e7cf70454550c74d7),
(6069905659569327177,9384806460756069465,0x4305344b25b64715754f35f70201240a21a60611650e31e763873c6ba7be67977d6fb7ff22832c2aa3ae26936d2eb3ef,0x41851c49a59ec38d3ccbadbe00810c08a18e82892c8aa9ae45955d4db5dfc79d7dcfbdff04914d0cb1cf86996d8eb9ef),
(3484912041827895897,233156495332675265,0x714755304345f34f75b24b657967d73863c7fb6ff7ba6be7610651200241e30e71a20a616926d32822c3eb2ef3aa2ae3,0x967d77147557926d36106516863c73043453822c32002412b6ff7f34f75fb2ef3e30e71ea6be7b24b65ba2ae3a20a61a),
(6357477116954816643,9394110390426688045,0x5d51c57dd3cddf59e5ffdbed59418479c38cdb49a4fbcbac4d10c16d92c9cf18e1ef9ae9490080698288cb08a0eb8aa8,0xce3ca24c3482de7da65c7586c61c20441400d65d24545504eebeaa6cb68afeffae7cf78ee69e28649608f6df2c74d70c),
(7796129809583476881,9463893063826307593,0x41245361a65b51655771e75fc32c73e3ae7bd36d77f3ef7f00204320a24b10614730e34f822863a2aa6b926967b2eb6f,0x822863a2aa6b926967b2eb6f00204320a24b10614730e34fc32c73e3ae7bd36d77f3ef7f41245361a65b51655771e75f),
(6362243499851825297,9392980234291656745,0x945d559c7dd7b4df5dbcffdf904d14986d96b0cf1cb8ef9e841c518c3cd3a49e59acbedb800c10882c92a08e18a8ae9a,0xc61d65441545e69f6d64974dce3de74c35c7eebfef6cb7cfc20d24400504e28f2c60870cca2da6482586eaafae68a78e),
(7796129807440187537,9463893063826307593,0x1c35d39e3df3141551961d713cb7dbbebffb349759b69f791825929a2db2100510920d3038a79abaafba308718b28f38,0xa49841a08800e59c51e18c10acb8c3a8a882edbcd3e9ac92b4d945b0c904f5dd55f1cd14bcf9c7b8e986fdfdd7f9ed96),
(12479546866009021073,9240425018132022371,0x554144d74964450040c7086075c34cf7cb6c658248e78a685d61c6df69e64d20c2cf28e27de3ceffebee6da2caefaaea,0x2caaea0c28e26daefa4d2cf2248a68040860658e78450c703cebee1c69e67deffe5d6df634cb6c14496475cf7c554d74),
(6357477119093936273,9240425018132022371,0x986d969c7dd7882c928c3cd3b8ef9ebcffdfa8ae9aacbedb904d14945d55800c10841c51b0cf1cb4df5da08e18a49e59,0xa6d24d865045e7d65dc75455aef2cf8e70c7eff6dfcf74d7a2c20c824004e3c61cc34414aae28e8a6086ebe69ecb6496),
(7796129809583476869,241709218375928515,0x5d54d17dd6d9df5cf1ffdef959449079c698db4cb0fbceb81c50c13cd2c99e58e1bedae918408038c2889a48a0bacaa8,0xce3ca2c61c20de7da6d65d244c34824414005c7586545504eebeaae69e28feffaef6df2c6cb68a6496087cf78e74d70c),
(12180390642877631109,241709218375928515,0x24d2cf0450c720c28e004086a6daef8658e7a2caae8248a665d6df4554d761c69e414496e7deffc75cf7e3cebec34cb6,0x3043863453c72002822412c3b24ba6b65be7a20aa2a61ae37147967557d76106926516d3f34fb6f75ff7e30eb2e71ef3),
(6362243499851825285,9313028141700365411,0x5d61c67de3ce4d20c26da2cadf69e6ffebeecf28e2efaaea55414475c34c450040658248d74964f7cb6cc70860e78a68,0xaea2ca8e20c2bee3ce9e61c6a68248860040b6c34c964144efa6dacf24d2ffe7dedf65d6e78658c70450f7c75cd74554),
(6357477116938040465,9392992874380406829,0xe9af9ea8ab8eedbfdfacbbcfe18f1ca08b0ce59f5da49b4dc92d96882986cd3dd78c39c7c10d14800904c51d55841945,0xd7d96ddff9ef55d14d5df1cfc79869cfb8eb4590494db0cbd3c92cdbe9ae51c10c59e18ec38828cba8aa41800849a08a),
(3198736341724188305,9392992874380406829,0x1960929b68b21140109348301d70d39f78f315505197587139e29abbeaba31c218b3ca383df2dbbffafb35d259b7da79,0x29a092218010aba8b2a388302db0d3259051afb8f3a7987139e19631c114bbe9b6b3c9343df1d735d155bff9f7b7d975),
(5952156245090906307,9392984628043198509,0x5d51c5df59e57dd3cdffdbed594184db49a479c38cfbcbac4d10c1cf18e16d92c9ef9ae9490080cb08a0698288eb8aa8,0xce3ca24c3482eebeaa6cb68ac61c20441400e69e28649608de7da65c7586feffae7cf78ed65d24545504f6df2c74d70c),
(7220642490255350806,80646784714829861,0x69879ceb8fbc28838caa8bac6d97ddef9ffd2c93cdae9bed490594cb0db40801848a09a44d15d5cf1df50c11c58e19e5,0xa79a38afbaba2592182db29a8718308f38b20510100d3092b7db3cbffbbe35d31c3df39e9759349f79b61551141d7196),
(14629187020884976790,89656173338588195,0xe18e9aa08a8af1cf9eb0cb8ee59edba49acbf5dfdfb4dbcfc10c92800882d14d96904986c51cd38418c3d55dd79459c7,0x9759f7b7dbff1551d735d3df8718f3a79afb0510d32592db9349b6b3cbbe11419631c39e8308b2a38aba01009221829a),
(16434519142578821270,9384806460756069433,0xbff9f73df1d7b7d97535d155bbe9b639e196b3c93431c114afb8f32db0d3a79871259051aba8b229a092a38830218010,0xfaeda678e586f2cd2470c504fefde77cf5c7f6dd6574d545eaaca268a482e28c20608400eebce36cb4c3e69c61649441),
(15566437120465740950,9384806460756069433,0xbff3df9f71d7b7d35d975155bbe39e9b6196b3c31c934114afb2db8f30d3a79259871051aba29a8b2092a38218830010,0xfaeda678e586eaaca268a482fefde77cf5c7eebce36cb4c3f2cd2470c504e28c20608400f6dd6574d545e69c61649441)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso2 : moves2.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves3 : List Direction := [
(16146359135171287190,9393001709110830793,0xa2a822e3ac32b2e926f3ed3620a00261a41230e10671e516a6b863e7bc73b6f967f7fd7724b04365b45334f14775f557,0x4b24f36ba6fb4304716386795b65f77be7ff53457573c77d0a20e32aa2eb0200612282691a61e73ae3ef12416532c36d),
(7220642490251156630,89662718886310947,0x557d7775ff7f453c7365be7b516d3671ef3e412c3261ae3a14796734fb6f04386324ba6b10692630eb2e00282220aa2a,0xe28e69c20c61f2cf6dd24d6560864940044170c74d504545eaaeebca2ce3faefefda6de768a6cb4824c378e7cf5865c7),
(16439846276412523670,9384806460756069465,0xbff9f73df1d7bbe9b639e196b7d97535d155b3c93431c114afb8f32db0d3aba8b229a092a79871259051a38830218010,0xfb6ba6796386f34b24714304ff7be77d73c7f75b65755345eb2aa2692282e30a20610200ef3ae36d32c3e71a61651241),
(15571764254299443350,9384806460756069465,0xbff3df9f71d7bbe39e9b6196b7d35d975155b3c31c934114afb2db8f30d3aba29a8b2092a79259871051a38218830010,0xfb6ba6796386eb2aa2692282ff7be77d73c7ef3ae36d32c3f34b24714304e30a20610200f75b65755345e71a61651241),
(16169630298770293910,9456581222574198481,0xbff9f7bbe9b63df1d739e196b7d975b3c93435d15531c114afb8f3aba8b22db0d329a092a79871a38830259051218010,0xfbabaa79a38af38b28718308ffbbeb7db3cbf79b69759349db29a2592182d30920510100df39e35d31c3d71961551141),
(15571764254232400022,9308267738096481797,0xbff3dfafb2dbbbe39eaba29a9f71d78f30d39b61968b2092b7d35da79259b3c31ca38218975155871051934114830010,0xfb6796eb2692ba6386aa2282ff77d7ef36d3be73c7ae32c3f34714e30610b24304a20200f75755e71651b65345a61241),
(16169630298501923990,9312486495490817061,0xbffafbbbeaba3df2db39e29a9f78f39b68b21d70d3196092b7da79b3ca3835d25931c218975871934830155051114010,0xfba79af38718baa38ab28308ffb7dbf79759beb3cbb69349db2592d305109a2182920100df35d3d715519e31c3961141),
(14436857148135035030,9312486495490817061,0xbffbbeafbaba3df39e2db29a9f79b68f38b21d71960d3092b7db3ca79a3835d31c259218975934871830155114051010,0xfbc79ceb8698bac38caa8288ffd7ddef96d9bed3cdae92c9db4594cb04909a41848a0080df55d5cf14d19e51c58e10c1),
(14070952872969282710,256067809273972193,0x8418828c3808a49a8aacba049459869c790cb4db8ebcfb10c51c92cd3c18e59e9aedbe14d55d96dd7d1cf5df9efdff,0x10218830a38051259871a7909229a8b2aba0d32db8f3afb11431c934b3c15535d975b7d19639e9b6bbe1d73df9f7bff),
(14646850675185198230,89656173573454883,0xe18e9aa08a8af1cf9eb0cb8ee59edba49acbf5dfdfb4dbcfc10c92800882d14d96904986c51cd38418c3d55dd79459c7,0x9759f7b7dbff1551d735d3df8718f3a79afb0510d32592db9349b6b3cbbe11419631c39e8308b2a38aba01009221829a),
(14629187020817868182,80654481296224293,0xbe7b65ae3a61ff7f75ef3e71ba6b24aa2a20fb6f34eb2e303c73452c32417d77556d3651386304282200796714692610,0xde7d65ce3c61da6d24ca2c20feff6deebe69faef2ceaae285c75454c34415865044824007cf74d6cb64978e70c68a608),
(15566437120398632342,9308267738096480781,0xbff3dfafb2db9f71d78f30d3bbe39eaba29a9b61968b2092b7d35da79259975155871051b3c31ca38218934114830010,0xfae78eeaa68ada6586ca2482fef7cfeeb6cbde75c7ce34c3f2c70ce28608d24504c20400f6d74de69649d65545c61441),
(14413585984535963030,9312486512670685221,0xbffbbeafbaba9f79b68f38b23df39e2db29a1d71960d3092b7db3ca79a3897593487183035d31c259218155114051010,0xfbc79ceb8698db4594cb0490ffd7ddef96d9df55d5cf14d1bac38caa82889a41848a0080bed3cdae92c99e51c58e10c1),
(16146359134902851990,9312486512670685221,0xbffafbbbeaba9f78f39b68b23df2db39e29a1d70d3196092b7da79b3ca3897587193483035d25931c218155051114010,0xfba79af38718db2592d30510ffb7dbf79759df35d3d71551baa38ab283089a2182920100beb3cbb693499e31c3961141),
(11944447907154676246,9304018691680268805,0x8a0cb0aa8eb80804902886988e1cf1ae9ef90c14d12c96d99a4db4bacfbc18459438c79c9e5df5bedffd1c55d53cd7dd,0x259218a79a3835d31cb7db3c2db29aafbaba3df39ebffbbe0510108718301551149759340d30928f38b21d71969f79b6),
(16286513882260481174,9392968650379842729,0xe71a61e30a20651241610200ef3ae3eb2aa26d32c3692282f75b65f34b24755345714304ff7be7fb6ba67d73c7796386,0x3cb7dbbebffb38a79abaafba349759b69f79308718b28f381c35d39e3df31825929a2db2141551961d71100510920d30),
(14052728467604808854,89662718886310947,0xe28eaa60868af2cfae70c78ee69eeb6496cbf6dfef74d7cfc20ca2400482d24da6504586c61ce34414c3d65de75455c7,0x9759f7b7dbff1551d735d3df9349b6b3cbbe11419631c39e8718f3a79afb0510d32592db8308b2a38aba01009221829a),
(16430033135000666774,9392968650379842729,0xe69c61e28c20649441608400eebce3eaaca26cb4c368a482f6dd65f2cd2474d54570c504fefde7faeda67cf5c778e586,0x3cb7dbbebffb349759b69f7938a79abaafba308718b28f381c35d39e3df3141551961d711825929a2db2100510920d30),
(11890404711668171414,89662718886310947,0xe3aa2a61a20af3eb2e71e30ee7ba6b65b24bf7fb6f75f34fc32822412002d36926516106c73863453043d77967557147,0x9b69f7bbebff1961d739e3df934975b3cb7d11415531c35d8b28f3abaafb0920d329a2db830871a38a79010051218259),
(16289878387842259094,9465024045394515113,0xe71e30a61a20651610241200ef3eb2ae3aa26d36922c3282f75f34b65b24755714345304ff7fb6be7ba67d77963c7386,0x3cd7ddbedffd38c79cbacfbc2c96d9ae9ef9288698aa8eb81c55d59e5df51845949a4db40c14d18e1cf10804908a0cb0)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso3 : moves3.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves4 : List Direction := [
(16146919885967105174,9240425018132022371,0x6586dae78efa2482caa68aea75c7def7cffe34c3ceb6cbee4504d2c70cf20400c28608e25545d6d74df61441c69649e6,0xa68aeae78efa2482ca6586da8608e2c70cf20400c24504d2b6cbeef7cffe34c3ce75c7de9649e6d74df61441c65545d6),
(16145798384107034774,9470104854017432137,0xcb3db78a39a7ebbfbfaabbaf49359708318769b79f28b38fc31d35821925e39f3da29b2d41151500110561971d20930d,0xd35515db7597f3d71dfbf79fc31411cb3493e39619ebb69b9251059a7187b2d30dbaf38f8210018a3083a29209aab28b),
(5772711020997063830,240564540131657185,0xaabbafebbfbfa29b2de39f3d8a39a7cb3db7821925c31d3528b38f69b79f20930d61971d083187493597001105411515,0xe39c31ebbcb3a29821aab8a3f3dd35fbfdb7b2d925baf9a761941169b49320900128b08371d51579f59730d10538f187),
(16439846276009936534,9392984112627791561,0xc73e7b863a6b45365b04324bd77f7f967b6f55775f14734fc32e3a822a2a41261a00220ad36f3e926b2e51671e10630e,0xb0cb4df1cf5db8ebcff9efdfa08a49e18e59a8aacbe9aedb904945d14d559869c7d96dd7800841c10c518828c3c92cd3),
(16169630298367706774,9392984078268577481,0xc73e7b863a6b45365b04324bd77f7f967b6f55775f14734fc32e3a822a2a41261a00220ad36f3e926b2e51671e10630e,0xb0cb4df1cf5db8ebcff9efdfa08a49e18e59a8aacbe9aedb904945d14d559869c7d96dd7800841c10c518828c3c92cd3),
(16430033134967112598,9387354724963262177,0xc61e69d65f6dce3eebde7fef44164954574d4c36cb5c77cfc20e28d24f2cca2eaada6fae40060850470c48268a58678e,0xc51e59d55f5dcd3edbdd7fdfc10e18d14f1cc92e9ad96f9e841a49945b4d8c3acb9c7bcf800a08904b0c882a8a986b8e),
(11890404711634617238,80646784714829861,0xbed9e5ae98e1ffddf5ef9cf1bac9a4aa88a0fbcdb4eb8cb03cd1c52c90c17dd5d56d94d138c18428808079c594698490,0xde7da6ce3ca2d65d24c61c20feffaeeebeaaf6df2ce69e285c75864c34825455044414007cf78e6cb68a74d70c649608),
(9486219184137969750,80670767686375941,0x49341169b61908300128b209cb3c31ebbe398a3821aaba2959751579f71d18710538f30ddb7d35fbff3d9a7925bafb2d,0x28b209aaba2938f30dbafb2d0830018a38211871059a792569b619ebbe3979f71dfbff3d493411cb3c31597515db7d35),
(14097764463936186454,80654481296224293,0x4b24305b65340a20201a61244f34715f75750e30611e71656ba6387be73c2aa2283ae32c6fb6797ff77d2eb2693ef36d,0x29a21839e31cabaa38bbeb3c0920101961148b28309b69342db2593df35dafba79bffb7d0d30511d71558f38719f7975),
(262847697039007830,80670784865982981,0x49341169b61908300128b209cb3c31ebbe398a3821aaba2959751579f71d18710538f30ddb7d35fbff3d9a7925bafb2d,0x28b209aaba2938f30dbafb2d0830018a38211871059a792569b619ebbe3979f71dfbff3d493411cb3c31597515db7d35),
(2784582014949591126,89678112468511779,0xc10c92800882c51cd38418c3d14d96904986d55dd79459c7e18e9aa08a8ae59edba49acbf1cf9eb0cb8ef5dfdfb4dbcf,0x14d1cf55d5df96d9efd7ddff0490cb4594db8698ebc79cfb10c18e51c59e92c9aed3cdbe00808a41849a8288aac38cba),
(1929397264229409366,89662719305737251,0xc10800c92882d14904d96986c51841cd38c3d55945dd79c7e18a08e9aa8af1cb0cf9eb8ee59a49edbacbf5db4dfdfbcf,0xd31d72db3df8f39f7afbbff05115525935d871975a79b7d09219629a39e8b29b6ababbe01011421831c830934a38b3c),
(14088757814237505622,89656173573454883,0x14d55d1cf5df0494590cb4db10c51c18e59e00841808a49a96dd7d9efdff869c798ebcfb92cd3c9aedbe828c388aacba,0x60870c40050464974d44154568a78e4825866cb7cf4c35c7e28f2cc20d24e69f6dc61d65eaafaeca2da6eebfefce3de7),
(14088757814437259350,89656173338588195,0x14d1cf55d5df0490cb4594db10c18e51c59e00808a41849a96d9efd7ddff8698ebc79cfb92c9aed3cdbe8288aac38cba,0x60868a4004826496cb4414c370c78e50458674d7cf5455c7e28eaac20ca2e69eebc61ce3f2cfaed24da6f6dfefd65de7),
(2496633113775046998,80670784899529221,0x3c73453863042c3241282200be7b65ba6b24ae3a61aa2a207d77557967146d3651692610ff7f75fb6f34ef3e71eb2e30,0x3cb3491c314138a308182100bebb699e3961baab289a29207db7595d355179a718592510ffbf79df3d71fbaf38db2d30),
(4891658002405876809,240565639643283937,0x800c10841c51a08e18a49e59882c928c3cd3a8ae9aacbedb904d14945d55b0cf1cb4df5d986d969c7dd7b8ef9ebcffdf,0x45455865c7524d65da6de7d0c74d78e7cf72cf6dfaefeff004414824c3420c61ca2ce3c0864968a6cb628e69eaaeebe),
(4891658002405352649,233156495332675265,0x8b29b60921968f39f70d31d7ababbe29a39eafbbff2db3df830934010114871975051155a38b3c21831ca79b7d25935d,0x92c10c9ae18ed3c51cdbe59e96d14d9ef1cfd7d55ddff5df8280088aa08ac38418cba49a8690498eb0cbc79459cfb4db),
(12416465719282294797,241709218375928515,0x4d1490cf1cb00c10808e18a06d9698ef9eb82c9288ae9aa85d5594df5db41c51849e59a47dd79cffdfbc3cd38cbedbac,0x2c9288ae9aa86d9698ef9eb80c10808e18a04d1490cf1cb03cd38cbedbac7dd79cffdfbc1c51849e59a45d5594df5db4),
(281097883885331529,9304018674500399685,0x1c33cb14134918238a1003089e3beb961b699a2baa920b285d37db55175959279a510718df3ffbd71f79db2fbad30f38,0x3452413042003c72c3386282b65a61b24a20be7ae3ba6aa27556517146107d76d3796692f75e71f34e30ff7ef3fb6eb2),
(281097883884807369,161103075553655841,0xa38aba21829aa79afb2592dbb3cbbe31c39eb7dbff35d3df8308b20100928718f30510d39349b61141969759f71551d7,0x92c9aed3cdbe10c18e51c59e96d9efd7ddff14d1cf55d5df8288aac38cba00808a41849a8698ebc79cfb0490cb4594db)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso4 : moves4.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves5 : List Direction := [
(14169234862448894025,9465046070051212515,0x4d24506da658cf2c70efae780c20402ca2488e2860aeaa685d65547de75cdf6d74ffef7c1c61443ce34c9e6964beeb6c,0x4d2450cf2c705d6554df6d740c20408e28601c61449e69646da658efae787de75cffef7c2ca248aeaa683ce34cbeeb6c),
(15004486566842300489,168486527996093985,0x3457553047143c77d73867962416512006102c36d3282692b65f75b24f34be7ff7ba6fb6a61e71a20e30ae3ef3aa2eb2,0x5517591413495107181003085d37db1c33cb59279a18238ad71f79961b69d30f38920b28df3ffb9e3bebdb2fba9a2baa),
(6069344908219611209,169616993529903145,0x5d55941c5184df5db49e59a47dd79c3cd38cffdfbcbedbac4d14900c1080cf1cb08e18a06d96982c9288ef9eb8ae9aa8,0x9e59a41c5184df5db45d55948e18a00c1080cf1cb04d1490bedbac3cd38cffdfbc7dd79cae9aa82c9288ef9eb86d9698),
(15033925990669148489,168486527996093985,0x54574d50470c5c77cf58678e4416494006084c36cb48268ad65f6dd24f2cde7fefda6faec61e69c20e28ce3eebca2eaa,0x5517591413495d37db1c33cb51071810030859279a18238ad71f79961b69df3ffb9e3bebd30f38920b28db2fba9a2baa),
(14169234862415339849,169616993529903145,0x515597105187d35db79259a771d79f30d38ff3dfbfb2dbaf411493001083c31cb38218a361969b20928be39ebba29aab,0x9259a7105187d35db75155978218a3001083c31cb3411493b2dbaf30d38ff3dfbf71d79fa29aab20928be39ebb61969b),
(15004486566808746057,241691767116401889,0x1c59e50c18e13cdbed2c9ae91849a40808a038cbac288aa85d5df54d1cf17ddffd6d9ef9594db4490cb079cfbc698eb8,0x54550444140074d70c649608d65d24c61c20f6df2ce69e285c75864c34827cf78e6cb68ade7da6ce3ca2feffaeeebeaa),
(15033925990635594057,241691767116401889,0x9459c78418c3b4dbcfa49acb904986800882b0cb8ea08a8ad55dd7c51cd3f5dfdfe59edbd14d96c10c92f1cf9ee18e9a,0x5455c74414c374d7cf6496cbd65de7c61ce3f6dfefe69eeb50458640048270c78e60868ad24da6c20ca2f2cfaee28eaa),
(14139795438353610825,9392984628043198509,0x61ae3a71ef3e20aa2a30eb2e65be7b75ff7f24ba6b34fb6f412c32516d36002822106926453c73557d77043863147967,0xa38a79b3cb7d21825931c35d830871934975010051114155abaafbbbebff29a2db39e3df8b28f39b69f70920d31961d7),
(1565251601210421705,9470113650177492043,0x6fb6792eb2696ba6382aa2287ff77d3ef36d7be73c3ae32c4f34710e30614b24300a20205f75751e71655b65341a6124,0xba6b24fb6f34386304796714aa2a20eb2e30282200692610be7b65ff7f753c73457d7755ae3a61ef3e712c32416d3651),
(6067093656047810633,9470113650177492043,0x515d3571df3d10592530db2d597db779ffbf1879a738fbaf411c31619e39001821209a29493cb369bebb0838a328baab,0xa29e39209619b2df3d30d71d821c31001411925d35105515aabebb28b69bbaffbf38f79f8a3cb30834939a7db7187597),
(6067093658195226699,9392992874380406829,0x5d55941c5184df5db49e59a47dd79c3cd38cffdfbcbedbac4d14900c1080cf1cb08e18a06d96982c9288ef9eb8ae9aa8,0x9e59a41c5184df5db45d55948e18a00c1080cf1cb04d1490bedbac3cd38cffdfbc7dd79cae9aa82c9288ef9eb86d9698),
(14574266083846448139,9392992874380406829,0x515597d35db71051879259a771d79ff3dfbf30d38fb2dbaf411493c31cb30010838218a361969be39ebb20928ba29aab,0xa29aab20928be39ebb61969b8218a3001083c31cb3411493b2dbaf30d38ff3dfbf71d79f9259a7105187d35db7515597),
(425213074611446473,89656173573454883,0x55d45951c41814d04910c008d7dc79d3cc3896d86992c8285df4db59e49a1cf0cb18e08adffcfbdbecba9ef8eb9ae8aa,0x38abaa308b283cbbeb349b691829a21009201c39e314196179afba718f387dbffb759f79592db2510d305d3df3551d71),
(425213072463979209,161384533366159461,0xa38aba21829aa79afb2592dbb3cbbe31c39eb7dbff35d3df8308b20100928718f30510d39349b61141969759f71551d7,0x92c9aed3cdbe10c18e51c59e96d9efd7ddff14d1cf55d5df8288aac38cba00808a41849a8698ebc79cfb0490cb4594db),
(14016159204666515785,9384806460756069433,0x54574d441649d65f6dc61e6950470c400608d24f2cc20e285c77cf4c36cbde7fefce3eeb58678e48268ada6faeca2eaa,0x545d65441c615c7de74c3ce3504d24400c20586da6482ca274df6d649e697cffef6cbeeb70cf2c608e2878efae68aeaa),
(14016159204665993545,9308267738096480781,0x4c35c7441545ce3de7c61d65482586400504ca2da6c20d246cb7cf64974deebfefe69f6d68a78e60870ceaafaee28f2c,0x5454415c74c3d65c61de7ce3504400586482d24c20da6ca274d6497cf6cbf6de69fefeeb70c60878e68af2ce28faeeaa),
(14089905098790938713,9387354724963262177,0x79f59738f18771d51530d105fbfdb7baf9a7f3dd35b2d92569b49328b083619411209001ebbcb3aab8a3e39c31a29821,0xbaf9a738f187b2d92530d105aab8a328b083a29821209001fbfdb779f597f3dd3571d515ebbcb369b493e39c31619411),
(14087653848733067353,9392968650379842729,0x59279a18238adb2fba9a2baa510718100308d30f38920b285d37db1c33cbdf3ffb9e3beb551759141349d71f79961b69,0x5751655341245f71e75b61a64710614300204f30e34b20a277d36d73c32c7ff3ef7be3ae6792696382286fb2eb6ba2aa),
(321626434513232457,169616993529903145,0xf38fbaf79ffb71879a7597dbd30db2d71df35105925515d3b28baab69beb30838a3493cb9209a29619e31001821411c3,0xe7deffe3cebea6daefa2caae65d6df61c69e24d2cf20c28ec75cf7c34cb68658e78248a64554d74144960450c7004086),
(321626434513166937,9465046070051212515,0x8e78658a68240c7045086004cf7c75cb6c344d7455496414aefa6daaea2c2cf24d28e20ceffe7debee3c6df65d69e61c,0x38a3083cb349baab28bebb6979a7187db759fbaf38ffbf791821001c31419a29209e39615925105d3551db2d30df3d71)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso5 : moves5.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves6 : List Direction := [
(321626432634118745,9394110390426688045,0x61ce3c69eebe20ca2c28eaae65de7d6dfeff24da6d2cfaef414c34496cb60048240868a6455c754d7cf70458650c78e7,0xa38b3ca79b7d21831c25935d830934871975010114051155ababbeafbbff29a39e2db3df8b29b68f39f70921960d31d7),
(14016159204129644905,9393001709110830793,0xdb4fbcdf5ffd9a4bac9e5bed59479c5d57dd18438c1c53cdcb0eb8cf1ef98a0aa88e1ae94906984d16d90802880c12c9,0xe7de3c65d61ceffebe6df69ec75c34455414cf7cb64d7496a6da2c24d20caefaae2cf28e8658240450048e78a60c7086),
(14016159204129122665,9312486512670685221,0xca2da6c20d24ce3de7c61d654825864005044c35c7441545eaafaee28f2ceebfefe69f6d68a78e60870c6cb7cf64974d,0x55d4595df4dbd7dc79dffcfb51c41859e49ad3cc38dbecba14d0491cf0cb96d8699ef8eb10c00818e08a92c8289ae8aa),
(15072036163761038473,9392984078268577481,0x30d20971d619105001515411b2da29f3de39925821d35c3138f28b79f69b187083597493bafaabfbfebb9a78a3db7cb3,0x28baab209a290838a300182138fbaf30db2d1879a710592569bebb619e39493cb3411c3179ffbf71df3d597db7515d35),
(15072036163760972953,9392984112627791561,0x30d20971d619105001515411b2da29f3de39925821d35c3138f28b79f69b187083597493bafaabfbfebb9a78a3db7cb3,0x28baab209a290838a300182138fbaf30db2d1879a710592569bebb619e39493cb3411c3179ffbf71df3d597db7515d35),
(15072036163224171657,84825365158077125,0x69e61c496414ebee3ccb6c346df65d4d7455effe7dcf7c7528e20c086004aaea2c8a68242cf24d0c7045aefa6d8e7865,0x9b69349f79758b28308f38711961141d71550920100d3051bbeb3cbffb7dabaa38afba7939e31c3df35d29a2182db259),
(9855415341066397065,169616993529903145,0x2cf28e0c7086aefaae8e78a66df69e4d7496effebecf7cb624d20c045004a6da2c86582465d61c455414e7de3cc75c34,0x9a41849e51c58a00808e10c1db4594df55d5cb0490cf14d1bac38cbed3cdaa8288ae92c9fbc79cffd7ddeb8698ef96d9),
(15072036163224168073,9470104854017432137,0x30e10671e51620a00261a412b2e926f3ed36a2a822e3ac3234f14775f55724b04365b453b6f967f7fd77a6b863e7bc73,0x2aa2eb0a20e32282690200613ae3ef1a61e732c36d1241656ba6fb4b24f36386794304717be7ff5b65f773c77d534575),
(15072036163224102553,9465024045394515113,0x1c39e35d3df33cbbeb7dbffb141961551d71349b69759f791829a2592db238abaa79afba100920510d30308b28718f38,0xc51841c10800e59a49e18a08d55945d14904f5db4df1cb0ccd38c3c92882edbacbe9aa8add79c7d96986fdfbcff9eb8e),
(1246618903856167961,9392980234291656745,0x38f28b187083bafaab9a78a379f69b597493fbfebbdb7cb330d209105001b2da2992582171d619515411f3de39d35c31,0x9a71879251058a3083821001db7597d35515cb3493c31411baf38fb2d30daab28ba29209fbf79ff3d71debb69be39619),
(15169005942482690377,9312486495490817061,0x2822003863042c32413c7345aa2a20ba6b24ae3a61be7b656926107967146d36517d7755eb2e30fb6f34ef3e71ff7f75,0xcb0491cf14d08a00818e10c8eb8699ef96d8aa8289ae92c4db4595df55d49a41859e51ccfbc79dffd7dcbac38dbed3c),
(15169005942482168137,9308267738096481797,0x282200386304aa2a20ba6b242c32413c7345ae3a61be7b65692610796714eb2e30fb6f346d36517d7755ef3e71ff7f75,0xd30511d71550920101961148f38719f79758b28309b69342db2593df35d29a21839e31cafba79bffb7dabaa38bbeb3c),
(15169005941945852233,156860144140007433,0xa79259b7d35da38218b3c31cafb2dbbff3dfaba29abbe39e8710519751558300109341148f30d39f71d78b20929b6196,0xaa2eb2ba6fb6282692386796ae3ef3be7ff72c36d33c77d7a20e30b24f34200610304714a61e71b65f75241651345755),
(1067747328769270057,9456581222574198481,0x4144964554d761c69e65d6dfc34cb6c75cf7e3cebee7deff0040860450c720c28e24d2cf8248a68658e7a2caaea6daef,0x8248a68658e7a2caaea6daef0040860450c720c28e24d2cfc34cb6c75cf7e3cebee7deff4144964554d761c69e65d6df),
(15574336093067175577,9384806460756069465,0x1840809a48a038c288bacaa81c50c19e58e13cd2c9bedae9594490db4cb079c698fbceb85d54d1df5cf17dd6d9ffdef9,0xd30920510102db29a2592188f38b2871830afbabaa79a381d71961551143df39e35d31c9f79b6975934bffbbeb7db3c),
(12737108048054887065,89678112468511779,0x9e3beb961b699a2baa920b28df3ffbd71f79db2fbad30f381c33cb14134918238a1003085d37db55175959279a510718,0xb65a61b24a20be7ae3ba6aa2f75e71f34e30ff7ef3fb6eb23452413042003c72c33862827556517146107d76d3796692),
(11264807827339889753,9392984490538253353,0xb2dbaf30d38f9259a7105187a29aab20928b8218a3001083f3dfbf71d79fd35db7515597e39ebb61969bc31cb3411493,0x71d79f30d38f515597105187f3dfbfb2dbafd35db79259a761969b20928b411493001083e39ebba29aabc31cb38218a3),
(11264773192723614809,256067809273972193,0x55d45951c4185df4db59e49a14d04910c0081cf0cb18e08ad7dc79d3cc38dffcfbdbecba96d86992c8289ef8eb9ae8aa,0x59279a5107185d37db55175918238a1003081c33cb141349db2fbad30f38df3ffbd71f799a2baa920b289e3beb961b69),
(9478283264623122793,256067809273972193,0x1c35d39e3df31825929a2db2141551961d71100510920d303cb7dbbebffb38a79abaafba349759b69f79308718b28f38,0x651241610200e71a61e30a206d32c3692282ef3ae3eb2aa2755345714304f75b65f34b247d73c7796386ff7be7fb6ba6),
(4333967424472260969,9392984490538253353,0x863c73967d77a6be7bb6ff7f04345314755724b65b34f75f822c32926d36a2ae3ab2ef3e00241210651620a61a30e71e,0xc10c51d14d55e18e59f1cf5dc92cd3d96dd7e9aedbf9efdf800841904945a08a49b0cb4d8828c39869c7a8aacbb8ebcf)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso6 : moves6.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves7 : List Direction := [
(254981596512524649,9392984490538253353,0x822926c32d36002106412516a2ab2ee3af3e20a30e61a71e863967c73d77043147453557a6bb6fe7bf7f24b34f65b75f,0x2282692aa2eb6386796ba6fb32c36d3ae3ef73c77d7be7ff0200610a20e34304714b24f31241651a61e75345755b65f7),
(4366420256408113430,9392984490538253353,0x20930d61971d001105411515a29b2de39f3d821925c31d3528b38f69b79f083187493597aabbafebbfbf8a39a7cb3db7,0x209a2928baab0018210838a330db2d38fbaf1059251879a7619e3969bebb411c31493cb371df3d79ffbf515d35597db7),
(5963500477666853654,240564540131657185,0xc31411821001e39619a29209cb34938a3083ebb69baab28bd35515925105f3d71db2d30ddb75979a7187fbf79fbaf38f,0x1875979a7db738f79fbaffbf0834938a3cb328b69baabebb105515925d3530d71db2df3d001411821c31209619a29e39),
(3793326208709723414,240564540131657185,0xc10c51800841e18e59a08a49c92cd38828c3e9aedba8aacbd14d55904945f1cf5db0cb4dd96dd79869c7f9efdfb8ebcf,0x147557967d7734f75fb6ff7f043453863c7324b65ba6be7b106516926d3630e71eb2ef3e002412822c3220a61aa2ae3a),
(5819666764567708438,9304018691680268805,0x3cd2c91c50c138c288184080bedae99e58e1bacaa89a48a07dd6d95d54d179c698594490ffdef9df5cf1fbceb8db4cb0,0x3c73863453042c3282241200be7ba6b65b24ae3aa2a61a207d77967557146d3692651610ff7fb6f75f34ef3eb2e71e30),
(5821637087257215766,9304018674500399685,0x9a4db4bacfbc9e5df5bedffd18459438c79c1c55d53cd7dd8a0cb0aa8eb88e1cf1ae9ef90804902886980c14d12c96d9,0xc79c38459418d7dd3c55d51ccfbcba4db49adffdbe5df59e86982804900896d92c14d10c8eb8aa0cb08a9ef9ae1cf18e),
(5821637087257199510,240565639643283937,0xaabbafebbfbf8a39a7cb3db7a29b2de39f3d821925c31d3528b38f69b79f08318749359720930d61971d001105411515,0xe39a29ebbaabc31821cb38a3f3db2dfbfbafd35925db79a761920969b28b41100149308371d30d79f38f515105597187),
(9486148815393824854,80670784865982981,0x8a6824aaea2c08600428e20ccb6c34ebee3c49641469e61c8e7865aefa6d0c70452cf24dcf7c75effe7d4d74556df65d,0x2aa2282eb2693ae32c3ef36d6ba6386fb6797be73c7ff77d0a20200e30611a61241e71654b24304f34715b65345f7575),
(280580070815998038,89678112468511779,0x865824a6da2c04500424d20cc75c34e7de3c45541465d61c8e78a6aefaae0c70862cf28ecf7cb6effebe4d74966df69e,0x288aa82c9ae938cbac3cdbed698eb86d9ef979cfbc7ddffd0808a00c18e11849a41c59e5490cb04d1cf1594db45d5df5),
(262777328294862934,80670767686375941,0x8a6824aaea2c08600428e20ccb6c34ebee3c49641469e61c8e7865aefa6d0c70452cf24dcf7c75effe7d4d74556df65d,0x2aa2282eb2693ae32c3ef36d6ba6386fb6797be73c7ff77d0a20200e30611a61241e71654b24304f34715b65345f7575),
(16241687892539786390,156860144140007433,0xba6aa2be7ae3b24a20b65a61fb6eb2ff7ef3f34e30f75e713862823c72c33042003452417966927d76d3714610755651,0xaef8e7a6d865aae8a6a2c824effcf7e7dc75ebecb6e3cc342cf0c724d04528e08620c0046df4d765d45569e49661c414),
(14508914742172897430,156860144140007433,0xba6be7aa2ae3b24b65a20a61fb6ff7eb2ef3f34f75e30e713863c72822c33043452002417967d76926d3714755610651,0xb6f967a6b863b2e926a2a822f7fd77e7bc73f3ed36e3ac3234f14724b04330e10620a00275f55765b45371e51661a412),
(16223463487178968214,9391858564842481185,0x4b24304f34710a20200e30615b65345f75751a61241e71656ba6386fb6792aa2282eb2697be73c7ff77d3ae32c3ef36d,0x28e20c69e61caaea2cebee3c0860044964148a6824cb6c342cf24d6df65daefa6deffe7d0c70454d74558e7865cf7c75),
(16223463487410179222,241709218375928515,0x9b61968b20929f71d78f30d3934114830010975155871051bbe39eaba29abff3dfafb2dbb3c31ca38218b7d35da79259,0x59e18e49a08adbe9aecba8aa5df1cf4db0cbdff9efcfb8eb51c10c418008d3c92cc3882855d14d459049d7d96dc79869),
(16217855977876527254,84825365158077125,0xd65545f6d74dde75c7fef7cfd24504f2c70cda6586fae78ec61441e69649ce34c3eeb6cbc20400e28608ca2482eaa68a,0xce3eeb4c36cbde7fef5c77cfca2eaa48268ada6fae58678ec61e69441649d65f6d54574dc20e28400608d24f2c50470c),
(13953649275877107798,233156495332675265,0x8e78a6865824cf7cb6c75c340c70860450044d7496455414aefaaea6da2ceffebee7de3c2cf28e24d20c6df69e65d61c,0x5944905d54d1db4cb0df5cf179c6987dd6d9fbceb8ffdef91840801c50c19a48a09e58e138c2883cd2c9bacaa8bedae9),
(13944642626178426966,161384533366159461,0xa79a38871830afbaba8f38b22592180510102db29a0d3092b7db3c975934bffbbe9f79b635d31c1551143df39e1d7196,0x59479cdb4fbc490698cb0eb85d57dddf5ffd4d16d9cf1ef918438c9a4bac0802888a0aa81c53cd9e5bed0c12c98e1ae9),
(13944642626378180694,161103075553655841,0xa6ba2a863822e7be3ac73c3224b20a04300265b61a453412b6fb2e967926f7ff3ed77d3634f30e14710675f71e557516,0x5945d5db4df54904d1cb0cf179c7ddfbcffd6986d9eb8ef91841c59a49e50800c18a08e138c3cdbacbed2882c9aa8ae9),
(11079721594798530590,80670784899529221,0x8a0aa8cb0eb80802884906989a4bacdb4fbc18438c59479c8e1ae9cf1ef90c12c94d16d99e5beddf5ffd1c53cd5d57dd,0x2692286796382eb2aa6fb6ba36d32c77d73c3ef3ae7ff7be0610204714300e30a24f34b21651245755341e71a65f75b6),
(1808974350693445662,89656173573454883,0xc78e72cfaef0868a628eaae04586524da6d00482420ca2c4d7cf76dfeff496cb669eebe455c7565de7d414c3461ce3c,0x610200651241714304755345e30a20e71a61f34b24f75b656922826d32c37963867d73c7eb2aa2ef3ae3fb6ba6ff7be7)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso7 : moves7.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves8 : List Direction := [
(11061707746013405214,89678112468511779,0x1651e736d3ef0610e32692eb1241a632c3ae0200a22282aa5755f777d7ff4714f36796fb5345b673c7be4304b26386ba,0x60868a40048270c78e504586e28eaac20ca2f2cfaed24da66496cb4414c374d7cf5455c7e69eebc61ce3f6dfefd65de7),
(11061707746044862494,89662719305737251,0x14796734fb6f04386324ba6b10692630eb2e00282220aa2a557d7775ff7f453c7365be7b516d3671ef3e412c3261ae3a,0x60864940044170c74d504545e28e69c20c61f2cf6dd24d6568a6cb4824c378e7cf5865c7eaaeebca2ce3faefefda6de7),
(5670421749092344137,9312486512670685221,0x41849a4594db51c59e55d5dfc38cbac79cfbd3cdbed7ddff00808a0490cb10c18e14d1cf8288aa8698eb92c9ae96d9ef,0x8248a6a2caae8658e7a6daef00408620c28e0450c724d2cfc34cb6e3cebec75cf7e7deff41449661c69e4554d765d6df),
(14016717756573442377,9312486512670685221,0x3453c72412c3304386200282b65be7a61ae3b24ba6a20aa27557d76516d3714796610692f75ff7e71ef3f34fb6e30eb2,0x3453c72412c3304386200282b65be7a61ae3b24ba6a20aa27557d76516d3714796610692f75ff7e71ef3f34fb6e30eb2),
(14016717756572920137,9393001709110830793,0x24d20c04500465d61c455414a6da2c865824e7de3cc75c342cf28e0c70866df69e4d7496aefaae8e78a6effebecf7cb6,0x1849a41c59e50808a00c18e138cbac3cdbed288aa82c9ae9594db45d5df5490cb04d1cf179cfbc7ddffd698eb86d9ef9),
(5670421747212773705,9384806460756069465,0x8f3afb0d32db9f7bff1d73df8b2aba09229a9b6bbe19639e871a79051259975b7d15535d830a38010218934b3c11431c,0xd24504f2c70cda6586fae78ed65545f6d74dde75c7fef7cfc20400e28608ca2482eaa68ac61441e69649ce34c3eeb6cb),
(4054761703461642905,9308267738096480781,0x288080aa88a038c184bac9a42c90c1ae98e13cd1c5bed9e5698490eb8cb079c594fbcdb46d94d1ef9cf17dd5d5ffddf5,0xd30922db29a0510102592188f38b2afbaba871830a79a381d71963df39e15511435d31c9f79b6bffbbe975934b7db3c),
(12124931860244488857,9456581222574198481,0xe71a61e30a20f75b65f34b24651241610200755345714304ef3ae3eb2aa2ff7be7fb6ba66d32c36922827d73c7796386,0x5d3df37dbffb592db279afba551d71759f79510d30718f381c39e33cbbeb1829a238abaa141961349b69100920308b28),
(1058740126831896905,9308267738096481797,0xa79b7d25935dafbbff2db3dfa38b3c21831cababbe29a39e8719750511558f39f70d31d78309340101148b29b6092196,0xd24f2cda6fae50470c58678ed65f6dde7fef54574d5c77cfc20e28ca2eaa40060848268ac61e69ce3eeb4416494c36cb),
(4054761702387902105,9384806460756069433,0x1821009a292038a308baab281c31419e39613cb349bebb69592510db2d3079a718fbaf385d3551df3d717db759ffbf79,0xd30510920102db25929a2188f38718b2830afba79abaa381d71551961143df35d39e31c9f79759b6934bffb7dbbeb3c),
(12124931859170748057,9312486495490817061,0xd71961d30920df39e3db29a25511415101005d31c3592182f79b69f38b28ffbbebfbabaa7593497183087db3cb79a38a,0x5d37db59279adf3ffbdb2fba551759510718d71f79d30f381c33cb18238a9e3beb9a2baa141349100308961b69920b28),
(5438343979167200393,9391858564842481185,0x9a48a09e58e1bacaa8bedae9db4cb0df5cf1fbceb8ffdef91840801c50c138c2883cd2c95944905d54d179c6987dd6d9,0x8e78a6865824aefaaea6da2ccf7cb6c75c34effebee7de3c0c70860450042cf28e24d20c4d74964554146df69e65d61c),
(6009675580459480075,9465028619599088865,0x5c7586de7da6545504d65d244c3482ce3ca2441400c61c207cf78efeffae74d70cf6df2c6cb68aeebeaa649608e69e28,0x6d94d12c90c1ef9cf1ae98e1698490288080eb8cb0aa88a07dd5d53cd1c5ffddf5bed9e579c59438c184fbcdb4bac9a4),
(6009667334122271755,9391858564842481185,0xb4da49f5de59945841d55c51b0ca08f1ce18904800d14c10bcfacbfdfedb9c78c3dd7cd3b8ea8af9ee9a986882d96c92,0x6cbeeb649e694c3ce3441c617cffef74df6d5c7de7545d6568aeaa608e28482ca2400c2078efae70cf2c586da6504d24),
(14140353990262618185,9326561549992612525,0x9a48a0bacaa818408038c288db4cb0fbceb859449079c6989e58e1bedae91c50c13cd2c9df5cf1ffdef95d54d17dd6d9,0x2eb2aa2692283ef3ae36d32c6fb6ba6796387ff7be77d73c0e30a20610201e71a61651244f34b24714305f75b6575534),
(14169793414089466185,9326561549992612525,0x32c73c1245343ae7be1a65b62286380204302aa6ba0a24b236d77d1655753ef7ff1e75f72696790614712eb6fb0e34f3,0x53473c12432c4306380202285b67be1a63ae4b26ba0a22aa57577d16536d4716790612695f77ff1e73ef4f36fb0e32eb),
(6067652207956817993,9394110390426688045,0xf2c70ce28608fae78eeaa68ad24504c20400da6586ca2482f6d74de69649fef7cfeeb6cbd65545c61441de75c7ce34c3,0x5f77ff4f36fb1e73ef0e32eb5b67be4b26ba1a63ae0a22aa57577d47167916536d06126953473c43063812432c020228),
(911258234724198489,9465046070051212515,0x308349b28b69718759f38f79100141920961510551d30d7138a3cbbaabeb79a7dbfbaffb1821c39a29e35925d3db2df3,0x453c73412c3204386300282265be7b61ae3a24ba6b20aa2a557d77516d3614796710692675ff7f71ef3e34fb6f30eb2e),
(6008549955430805515,9326561549992612525,0x34c3ce75c7deb6cbeef7cffe1441c65545d69649e6d74df62482ca6586daa68aeae78efa0400c24504d28608e2c70cf2,0xc70cf24504d28608e20400c2d74df65545d69649e61441c6e78efa6586daa68aea2482caf7cffe75c7deb6cbee34c3ce),
(321063482816489561,9240425018132022371,0x34f24bb6fa6b75f65bf7fe7b147043967863557453d77c7330e20ab2ea2a71e61af3ee3a106002926822516412d36c32,0xc92cd3c10c518828c3800841e9aedbe18e59a8aacba08a49d96dd7d14d559869c7904945f9efdff1cf5db8ebcfb0cb4d)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso8 : moves8.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves9 : List Direction := [
(15580243631597332569,9392992874380406829,0xb28baa30838ab69beb3493cb9209a21001829619e31411c3f38fba71879af79ffb7597dbd30db2510592d71df35515d3,0x55d5df51c59e14d1cf10c18ed7ddffd3cdbe96d9ef92c9ae4594db41849a0490cb00808ac79cfbc38cba8698eb8288aa),
(14427392495734663257,9470113650177492043,0x18e10c59e51c9ae92cdbed3c08a00849a4188aa828cbac381cf14d5df55d9ef96ddffd7d0cb0494db4598eb869cfbc79,0x4b24300a20204f34710e30615b65341a61245f75751e71656ba6382aa2286fb6792eb2697be73c3ae32c7ff77d3ef36d),
(1487653015123452233,9465028619599088865,0x2412003453042c32823c7386a61a20b65b24ae3aa2be7ba66516107557146d36927d7796e71e30f75f34ef3eb2ff7fb6,0xc12c91c53cd08028818438c8e1ae99e5bed8a0aa89a4bac4d16d95d57dd49069859479ccf1ef9df5ffdcb0eb8db4fbc),
(6062590056422537289,9465046070051212515,0x241200345304a61a20b65b242c32823c7386ae3aa2be7ba6651610755714e71e30f75f346d36927d7796ef3eb2ff7fb6,0xc14d11c55d50804901845948e1cf19e5df58a0cb09a4db42c96d93cd7dd28869838c79cae9ef9bedffdaa8eb8bacfbc),
(910136732863866969,9470113650177492043,0xf34714b24304e30610a20200f75755b65345e71651a61241fb6796ba6386eb2692aa2282ff77d7be73c7ef36d3ae32c3,0x3dfbff1d79f739ebbe1969b62dbafb0d38f329aaba0928b235db7d15597531cb3c114934259a79051871218a38010830),
(14583273283100140555,9392980234291656745,0x658450e78c706da4d2efacf275c554f7cd747de5d6ffedf6248040a688602ca0c2aea8e234c144b6c9643ce1c6bee9e6,0x8e2aeacf2efa860a68c70e780c22ca4d26da0402484506589e6beedf6ffe964b6cd74f7c1c63ce5d67de14434c55475c),
(6008549955296588811,9392984628043198509,0x418459c38c7949a4dbcbacfb51c55dd3cd7d59e5dfdbedff00804982886908a0cb8aa8eb10c14d92c96d18e1cf9ae9ef,0x822a2ac32e3a863a6bc73e7b00220a41261a04324b45365b926b2ed36f3e967b6fd77f7f10630e51671e14734f55775f),
(1397989836909999115,9394110390426688045,0x8600408e20c2a68248aea2ca9641449e61c6b6c34cbee3cec70450cf24d2e78658efa6dad74554df65d6f7c75cffe7de,0xc21c64d25d62ca3ce6da7de8e29e6cf2df6aeabeeefaffe04014445055424834c65875c860964c70d74a68b6ce78f7c),
(15577990182516205657,9465028619599088865,0x828c38008418869c7904945992cd3c10c51c96dd7d14d55d8aacba08a49a8ebcfb0cb4db9aedbe18e59e9efdff1cf5df,0x10c92c51cd3c14d96d55dd7d18e9ae59edbe1cf9ef5dfdff008828418c38049869459c7908a8aa49acba0cb8eb4dbcfb),
(5954434467276038155,241709218375928515,0x6496cb60868a74d7cf70c78e4414c34004825455c7504586e69eebe28eaaf6dfeff2cfaec61ce3c20ca2d65de7d24da6,0x5515d37597db1411c33493cb51059271879a10018230838ad71df3f79ffb9619e3b69bebd30db2f38fba9209a2b28baa),
(1213971927839154905,9240425018132022371,0xb65f75a61e71b24f34a20e30be7ff7ae3ef3ba6fb6aa2eb23457552416513047142006103c77d72c36d3386796282692,0xb65f75a61e71b24f34a20e30be7ff7ae3ef3ba6fb6aa2eb23457552416513047142006103c77d72c36d3386796282692),
(11255064507192222297,240565639643283937,0x73c63853443032c2281240207be6ba5b64b23ae2aa1a60a277d67957547136d2691650617ff6fb5f74f33ef2eb1e70e3,0x3ae7be32c73c2aa6ba2286381a65b61245340a24b20204303ef7ff36d77d2eb6fb2696791e75f71655750e34f3061471),
(10688347077183949913,240564540131657185,0x882986800904a8ab8ea08b0cc92d96c10d14e9af9ee18f1c8c39c7841945acbbcfa49b4dcd3dd7c51d55edbfdfe59f5d,0x1650611e70e336d2693ef2eb5754715f74f377d6797ff6fb1240201a60a232c2283ae2aa5344305b64b273c6387be6ba),
(10688312442567674969,89662718886310947,0x50470c40060854574d441649d24f2cc20e28d65f6dc61e6958678e48268a5c77cf4c36cbda6faeca2eaade7fefce3eeb,0x14d96d0498691cf9ef0cb8eb10c92c00882818e9ae08a8aa55dd7d459c795dfdff4dbcfb51cd3c418c3859edbe49acba)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso9 : moves9.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxRecDepth 8000 in
def transfers := moves0 ++ moves1 ++ moves2 ++ moves3 ++ moves4 ++ moves5 ++ moves6 ++ moves7 ++ moves8 ++ moves9
theorem moved : transfers.all moveTest := by
  simp only [transfers,List.all_append,iso0,iso1,iso2,iso3,iso4,iso5,iso6,iso7,iso8,iso9,Bool.and_self]
def bank25 := (transfers.map Prod.fst) ++ (broken25.map Prod.fst) ++ cycles25
theorem lands25 : ∀ m ∈ bank25, Lands m := by
  intro m hm
  simp only [bank25,List.mem_append,List.mem_map] at hm
  rcases hm with ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|e)
  · exact transfer t (List.all_eq_true.mp moved _ ht)
  · exact broken t (List.all_eq_true.mp disc25 _ ht)
  · exact circuit m (List.all_eq_true.mp circ25 _ e)

theorem size25 : bank25.length = 464 := by decide +kernel
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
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
end Q6TwoAxis.Mid25
end
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25

def Blocked (D H : Nat) :=
  ∃ i code bank, verify25 D H i code bank ∧ (∀ m ∈ bank, m ∈ bank25)

theorem routed (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6)
    (D H : Nat) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (d : D < 2^32) (h : H < 2^32) (dis : D &&& H = 0)
    (check : Blocked D H) :
    let x : X := fun i j => z i (p j)
    ordered 26 x → (∀ i, cell25 D H i = mass x (G i)) → HasChart z := by
  intro x hx hm
  obtain ⟨i,c,B,ok,sub⟩ := check
  obtain ⟨r,m,mem,fit⟩ := layerRoot 26 x rfl hx D H G hG hm d h dis i c B ok
  have g := graph 26 x rfl hx G hG r
  apply lands25 m (sub m mem) z hz _ (fullIso p G hG r)
  intro j
  exact (Iff.intro (fit.1 j) (fit.2 j)).trans (g.occurs j)

theorem fromMenu (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6)
    (D : Nat) (k : ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (l : List N) (h : l ∈ menu D k)
    (ids ts refs : List Nat) (checked : certified D k ids ts refs)
    (table : ∀ H ∈ ids, D < 2^32 ∧ H < 2^32 ∧ D &&& H = 0 ∧ Blocked D H) :
    let x : X := fun i j => z i (p j)
    ordered 26 x →
    (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) →
    (∀ i, i ∈ l ↔ hole x (E i) = 1) → HasChart z := by
  intro x hx db inl
  obtain ⟨H,hl,F,adj,fix,hit⟩ := resolve _ _ _ _ _ checked l h
  obtain ⟨d,b,dis,t⟩ := table _ hl
  refine routed z hz p D H (F.trans E) (fun i j => ?_) d b dis t hx ?_
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  intro i
  change cell25 D H i = mass x (E (F i))
  have u := columnTypes 26 x hx (E (F i))
  have ind := (hit i).trans (inl (F i))
  unfold hole at ind
  rw [cell25,fix i]
  split
  next a => have := (db _).mp a; omega
  next a =>
    have := mt (db _).mpr a
    split
    next b => have := ind.mp b; omega
    next b => have := mt ind.mpr b; omega
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def routeTest (d : Nat) (r : Item) := passes d r && r.2.2.2.all (fun m => bank25.contains m)
theorem tested (D : Nat) (rows : List Item) (d : D < 2^32) (ok : rows.all (routeTest D)) :
    ∀ H ∈ rows.map Prod.fst, D < 2^32 ∧ H < 2^32 ∧ D &&& H = 0 ∧ Blocked D H := by
  intro H h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have a : rows.all (passes D) :=
    List.all_eq_true.mpr (fun t e => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ e)).1)
  obtain ⟨lt,dis,hit⟩ := unpack a _ hr
  have sub := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)).2
  exact ⟨d,lt,dis,_,_,_,hit,fun m e => List.contains_iff_mem.mp (List.all_eq_true.mp sub m e)⟩

def RoutedChart (D : Nat) (k : ℤ) :=
  ∀ z, Middle z → ∀ p : Fin 6 ≃ Fin 6, ∀ E : N ≃ W,
  (∀ i j, near i j = true ↔ edge (E i) (E j)) →
  ∀ l ∈ menu D k, let x : X := fun i j => z i (p j);
  ordered 26 x → (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) →
  (∀ i, i ∈ l ↔ hole x (E i) = 1) → HasChart z

theorem completeChart (D : Nat) (k : ℤ) (rows : List Item) (ts refs : List Nat)
    (d : D < 2^32) (ok : rows.all (routeTest D))
    (cert : certified D k (rows.map Prod.fst) ts refs) : RoutedChart D k :=
  fun z hz p E hE l h => fromMenu z hz p D k E hE l h _ _ _ cert (tested D rows d ok)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk1_0 : List Item := [
(254,8,0x5ab6acfabdf79bd6f38,[]),
(382,7,0xdcff28e77b5f77fd67789ed7fbf7319ee7b5fe0f,[]),
(494,4,0x13d4f59affdbb6b5dce338f7794,[]),
(638,7,0x31ad3b53c435ceeb7fb56d59eb577637bcf79bd620f,[]),
(702,6,0x6358a4a18f5bdee7b5862b5eb620e,[]),
(830,6,0xf4bfe7dfdffbfd2b439a97a5eb43d29f3badff9affae7fd9ee,[]),
(878,4,0xccf33d5bfdde6b9b7b58d63f7f7794,[]),
(892,1,0xe6abee5b39c577a96b52dde71,[])]
def chunk1_1 : List Item := [
(956,1,0x6ad5f73b9d6a969735696e71,[]),
(1214,6,0xf5bceadbbceef38b538e7378d77b9ecdb10,[]),
(1342,6,0x3d8ffaefe4e5673bf7af295bce57a4ad0,[]),
(1466,2,0x5795e663dacdb3afb94a7ad2,[3299291630027573765,3306047029467056645]),
(2174,7,0x6debdef3daee716adab36f7bcd6708,[]),
(2414,4,0xe6b99afadad7738ce3f7f7794,[]),
(2622,6,0xb7358d6ad8873fec335eb620e,[]),
(3134,6,0x159fede73ab6ef338a4691e65cdd73ed77b9ecdb10,[5670438757431411137])]
def chunk1_2 : List Item := [
(3386,2,0x2bcceaf59cebee5394f5ed2,[]),
(5182,6,0x159d672ace568ce3dde712f4fb5a5773952568e79a9fb5ecdb10,[]),
(8558,4,0x13d67dbd4738bfb94,[]),
(9278,6,0xacedeb79dee6f38fe676a71dae7b9ecdb10,[]),
(9530,2,0x16e5b3abd67ee5394f5ed2,[]),
(16958,6,0x2d2ef37ac52d2d6bdcd5b10,[]),
(17212,1,0x356afb9aad2f695ad2dde71,[]),
(17470,6,0x37ffb7bceef38b4e91e65bcf6b9ecdb10,[])]
def chunk1_3 : List Item := [
(17722,2,0x395e66f59e394a5ed2,[]),
(32894,7,0xef777a8e733c2f7cd6708,[]),
(32958,6,0xf735ecdb1ee6adecbb08,[]),
(33086,6,0xf6f1ff5f9a95b7a757949ea57a4ad0,[]),
(33134,4,0x4f53d66bff6edad7738ce3f7f7794,[]),
(33198,4,0x4f53d675a77b5eef2d4,[]),
(33212,1,0x1cd5a7daf39bd6358eef31,[]),
(33342,6,0x2b3e6adee69d8e6bdcd5b10,[])]
def chunk1_4 : List Item := [
(33596,1,0x6ad5f7355ad2f695ad2dde71,[]),
(33854,6,0x159edbdadbbceef3877a5bdb7bc8e75c77b9ecdb10,[]),
(34106,2,0xaf2bcceaf59cebee5394f5ed2,[]),
(34878,6,0xe6bdcd7b36c567cd3b08,[]),
(35118,4,0xd733a93bdaf779af5ed4,[]),
(35132,1,0x35cd5bbc96b18bf731,[]),
(37022,5,0x15af57bdea75de71497bb58e7336f7bacd710,[]),
(37150,5,0x12cf6d7b6635c4ad3bda979e637a46b0,[])]
def chunk1_5 : List Item := [
(38942,5,0x4eddab751ee71b96b5dac736cf7bacd710,[]),
(41262,4,0x13d675a77b9af5ed4,[]),
(45086,5,0x2dcf2f7bd6712d52b1cdbbacd710,[]),
(49214,6,0x5a925ef51cebdcd7b36c4b9ade708,[]),
(49454,4,0xd4f59d625c95ed4,[]),
(49468,1,0x6759b4fb5e6f58d63f7eef31,[]),
(65902,4,0x1ffbd7ffbdbdcf6f5f779ffde7ffdebdcf5edf778c,[]),
(66026,2,0x67dbd73f9ffa3c6f7e94f72bdf3dfcee6d5dffcf76ffcef52e7f3ff2795efe31ee67be7bf9daeb663ffcf75ffcef4a,[])]
def chunk1_6 : List Item := [
(66110,6,0xf7fef46707eecefffee77ff9af5bc842b5bbfade5ab9dd6ffeb9dee,[]),
(66158,4,0xff9f7a71fd7734efff2ef6b0ff778c,[]),
(66172,1,0x7f6ef6b8fff379c738ec69587ab7ae3d5ed633ddfef8fef9dfdeb8ff75bfde71,[]),
(66222,4,0x1a9ee3b8ed6bf7f5b5eef1cc,[]),
(66236,1,0x1bf69dcc73da677dcd31cacf759dfb7ff5256be3fbf6ff6bf3b5c7fbeefed7d6e71,[]),
(66364,1,0x6fdff6e5ff4ad7b76f5b6ef3,[]),
(66410,2,0x39edeb9ff3f9fb3bef5ef9ff7f779b5dfbf3d7fef52a73f7e52deff3cf77dfcf6f4a,[]),
(66412,1,0x1afdbfdff6bced2b4e33fdf52fc66f94ffb9dff2f5a7fafeff5bfde71,[])]
def chunk1_7 : List Item := [
(66622,6,0xe799ddff9ebbddccb98e6e528ef67b7b9def31b8ce7bbff9e73fef6,[]),
(66734,4,0x55aded39e6f33ffdfd6fbbf6f778c,[]),
(66746,2,0x39ecb3f9672bae79c6fe69c673c6b72bad7b7fbf3fefdf73bfad2,[]),
(66874,2,0x7dfaf9efcbcfd7b7ff7cff7af79eef5ec6,[]),
(66986,2,0xffbb2b55aeb73bbccff577b94be75c9f59ca7ac6,[]),
(67000,1,0x1ceef3cff35fedfd25effc7379eefedb9b9b7ffaffe77fbcc75eff3fb67fd6a53dcaf7dbff3adf79fff3ffceef29,[]),
(67946,2,0xcfaccee6b6e79caeda9c673cad73bfc473be7fdfceef3bfb52,[]),
(68156,1,0x3baef15de694e63fdff4b5dfe9dff5256be37fe77dbfdaf5c7fbadfbbfb5e71,[])]
def chunk1_8 : List Item := [
(68666,2,0x1cf5ecce57fee6bce7bfe7bf31df7ef36bb7fe7bbbfded2c73f7e635ed73ceebffcf5ec6,[]),
(68906,2,0x7fcfdcacfbbadc77ff5fe9dee5394f5ec6,[]),
(70702,4,0x9cffebdbefe7fbf79efdd7bf7ae3fdff9fdfded4fff3adffdbf7cf7da5feddec6,[]),
(70954,2,0xafaefffef5958ffefff7ed36ff5ec6,[]),
(74286,4,0x5bdbf6f86771da57adbd7b9ad79cc,[]),
(74798,4,0x3f6a7b7ab5399ffad3efede76b3fb7b8c,[]),
(74810,2,0x1cf5edfe57fed39eff9efc77bf79bbfbe79fbfded2c73f7e635ed73cedbffcf5ec6,[]),
(75050,2,0x6e57f56f275b9b77ff5fe9dee5394f5ec6,[])]
def chunk1_9 : List Item := [
(75064,1,0x72fee5bb7bca7f5ed36f7ed337f69cbddfbfa5ebfd7be7fdfb6ef3bef31,[]),
(82282,2,0xcf6ffcee9de5db79f6ffced6aaf6b39dff9dab5dffd39ffd29ee57be7fdfceef3bef52,[]),
(82478,4,0x2dea7774e6b5eff6f6b778c,[]),
(82492,1,0x3dfd6b5dfef9dadedadde7ddedfefee5bf67bbfd256be3fbe75fbfdaf5c7fbadbfbfb5e71,[]),
(83002,2,0x1cc7799f6f496e773dfcf737bb9ccd3bfdcd6afb4fdff1bf9efcf7ef3dded2,[]),
(83242,2,0x12bf6b2b735fbfeb9febdca77dced794fdec6,[]),
(98366,6,0x3dcd2bd7578eebdb4cf39ca7255e3dec8,[]),
(98414,4,0x757cd797cd655ff6d3fdeb5dce338f778c,[])]
def chunk1_10 : List Item := [
(98478,4,0x17cd797cd6753bfacef778c,[]),
(98492,1,0x3b8ee697ff755ff739bd6358eef29,[]),
(98606,4,0xbe9dee5b3dbd9dc67fdde3ac6,[]),
(98620,1,0x15e57ba5ef5bbcfbbcd7fee77baecd7beef29,[]),
(98666,2,0xcfb7acf2deff6f14a7b95ef9fffb3bbce9fbf3d7cef5277fbceb39ecfa795eeccf6f4a,[]),
(98730,2,0x1af75cef4aceb73daef3cee7ac6,[]),
(98732,1,0x1aeef3caf5de9295ed2f7cf5b5b9b394e77dcd6f316ffdceb3baecf4bdd7cceef29,[]),
(98862,4,0x339dea71dcd2bd677b8c,[])]
def chunk1_11 : List Item := [
(98876,1,0x4f7677b5cff379c71d8d2bdff6e5ae6bd495af8fef9dddaf5c7fbadfb1ab5e71,[]),
(99374,4,0x6db66f69cf3799ebaeeebbd6f778c,[]),
(99386,2,0xe7af6d78f7e7719ade78fef9edd6f693bfde7ebff6cf3beac6,[]),
(99626,2,0x7ebe959d6e7e7f9d5dee52c6,[]),
(99640,1,0x2dcb7779fdfd2df3fed5b779cbf7bf3b7de62dff9bcfeadfedef6d1bfeb4a7bc7329,[]),
(100398,4,0xd6758f5bcef778c,[]),
(100412,1,0x3b9a67bbce6f58f339ac7729,[]),
(100650,2,0x29cef4aceb733bfdfda77ac6,[])]
def chunk1_12 : List Item := [
(100652,1,0x699ed5ab6e37a9f54de67539e76b896b7cffedadde7bbf731,[]),
(102430,5,0x9cf729ef6d7d29adca51af5a5a4273bfb5b9edb1aa7939dffa73daf5,[]),
(102542,4,0xb6753bfac59dfb3b74b5eed39fea33bdfd6bf6b4,[]),
(102554,2,0x7babed97b96bcbd676ecefd6f6f4a,[]),
(104474,2,0xb4bdd96b35739deb6715b7b4a,[]),
(106542,4,0x145f359f5b5e77b8c,[]),
(106796,1,0x6a9ee7bf795bd79fafa5ed3df5ad3d6d39ad39892b5ff5e5a5ef9ff52dadde7dbef31,[]),
(110606,4,0xae8faaf8e5adedae78f7dea67bdab4f1fd7adec6,[])]
def chunk1_13 : List Item := [
(114734,4,0x517cd5359d76f6b778c,[]),
(114748,1,0xe697d6f39bd6358eef29,[]),
(114986,2,0x35e95fb2b733efdf7aed2c6,[]),
(114988,1,0xd7779d72bdeaafa5ef9fed2dadde74fdf9dbeb798b79deebb35eeb3eef29,[]),
(131646,6,0x338ee71bd7fdfbfdf2ce0fa3f7677ff58beb1eb790ad6d5fbfadaf2b38eeffac7fd73eb12fd9ee,[]),
(131900,1,0x17f6ad6e6f1ce7b54bfb9ad52d2,[]),
(262718,6,0x16f539cc77ece59f6aff5fe611b4215add7f7b5bdcf2b38e777ff5cffe61ee,[]),
(262970,2,0x1fe79eed739eb5e3efadf1df3cf72adce7b5b8fbe77c6fcf3dc6,[])]
def chunk1_14 : List Item := [
(262972,1,0x673dadb9dcdfdbce719ef29cdfb94edeb1,[]),
(328238,4,0xa75f4f71fcd68ce6d6fa55bdaf779af3dcc,[]),
(328250,2,0x1ff5ccedbf4ee37bffdb5ee338cf3dca,[]),
(328252,1,0xcebfe77358f718ff739ae31caf3f1feff73f7adf7f7f3bab7cedeb1,[]),
(328504,1,0x6cfff2deebbd4bff8ef538de79acee71cfff7fb9fadffceeaf6bfb7effcedeb1,[]),
(524654,4,0xd66beb6b5dce338f7794,[]),
(524862,6,0x1cd62d4f735ab6216f735862ad882b3885394673bfbeb1e3eb14fd9ee,[]),
(525116,1,0x5b5ecf3b8e6a57b52dae6396a76b1,[])]
def chunk1_15 : List Item := [
(525374,6,0x1f7f6de7779dce336a71dcde5cde5b10,[]),
(525626,2,0x16af33eaeb35f7295cf31ca7ad2,[]),
(557118,6,0x7356c6adee6adecbb08,[]),
(557358,4,0xd675877bdde7ad4,[]),
(557372,1,0x6ad4f779cdeb16e539ac7731,[]),
(561182,5,0x3b5eb77ed6dbdce29e6f7cbdeb36cd710,[]),
(590382,4,0x53dc33b5a57adaf779af3dcc,[]),
(590396,1,0x6ff7fbfda75b4ee69ed6bfffee39cf699dff7eff7358e5b1cd31ca,[])]
def chunk1_16 : List Item := [
(590894,4,0x3d56b7b4e733ac7ad6f3dd6f778c,[]),
(590906,2,0x39ff62aee7b52c778d773d2b659cc6bdae79ee7fac6,[]),
(591146,2,0xf93bd67b5d6e57fa77b947fac6,[]),
(591160,1,0x39e7ff9de5b4fb3dafff3b58bbdee39ad7ff9d8e7dffd19cfda8ff72bdb7b7fe75ed7f729,[]),
(622638,4,0xd732af5bcef778c,[]),
(622652,1,0x7735de2b58c7729,[]),
(622890,2,0x29deb3adcce77ed3ac6,[]),
(622892,1,0x1aff5d4f6bcde76b16729cec73aaf1bddf729,[])]
def chunk1_17 : List Item := [
(626702,4,0xed2d4af3a7f1ef5afac6e9ef6b76a5,[]),
(626714,2,0x3ddff1de96b59abb29f5b4a,[]),
(1049662,6,0x773c77b9bcb9bfbef7ed4fdab4dbbce379d5bdaee6d3fbfbdf71bee39bdde708,[6675243401158115649,8371782145840083009]),
(1049902,4,0x67bd6b7ff74fbff5edfb9df6ff6fefbdbff5fbf7b997e1effb77adff77ef9dfff3dc6,[]),
(1049916,1,0x5f7fd3f49cfefadeb779e1f7eef31,[14018986564724623555,14089918258839193795]),
(1115182,4,0x7fcd677aff7f39d6f9fc6e67dffafb49df8ca7fdbfbf97b7fefbdcc,[8658816528151785489]),
(1115434,2,0x49f73dbfeffb3d69f3de5fed7b999feeefeb35e9fefff3ddff5ec6,[]),
(1115436,1,0x6b5feef3cff5fcfd5bf7af7dfeef337adfbf5f7fef31fbefe676fbfbbaf699ffeef29,[14001321879636298435])]
def chunk1_18 : List Item := [
(2097518,4,0x393d665bf6b5dce333d4b59c7b94,[]),
(2098238,6,0x3efef9db77b9e76f38a5b8ecb9bae5b10,[]),
(2098490,2,0x1cccfd46bbfbbfad2,[]),
(2130222,4,0x13d664ef6bdcd7ad4,[]),
(2134046,5,0x4ed6e797bdeb79c6e5edf97bd66dbd6710,[]),
(2163246,4,0xa7b86771dad5feff5b9af3dcc,[]),
(2163758,4,0x6df4eb79acfdfeb7ede7bb8c,[]),
(2163770,2,0x2feb73ff79ef7dcdaefeefeb4b9fdf31af6b9e7bb697fac6,[])]
def chunk1_19 : List Item := [
(2164010,2,0xff3dbf7badcfb9dea6eff7fac6,[]),
(2164024,1,0x73bff6e5ee39be7fedb9c71a96bfb8e75edff0ce77ddfeded7ef29,[]),
(2195502,4,0xbe6b3ad5fd6f3b8c,[]),
(2195756,1,0x1af7adadb3dc37adadce3df2f9adc73cf334c9e97beef29,[]),
(2199566,4,0x6b5cf1e9abf95ac7a96d7ae7bfac6,[]),
(2199578,2,0x79765ee5ad672edbbd6f6f4a,[]),
(4194878,6,0x637ac4338f7dec5621bf7f77ffb9ac314ad6207d61ee,[]),
(4195132,1,0xd579ded658d4bfdbee71,[])]
def chunk1_20 : List Item := [
(4195390,6,0x2b37b7aeef3bbce3b9e3b2e6b35cde710,[]),
(4195642,2,0x9d79ccf3bcaeb58de63ccb7198ee72,[3288033180713388549,3281277781273905669]),
(4227134,6,0x2b9ade7159eb7ee6b7ecbb08,[]),
(4227374,4,0x13d6b3ad3a79c7794,[]),
(4227388,1,0xe6a7daf39bd6358eef31,[]),
(4260398,4,0x1bdc73b58571cc,[]),
(4260412,1,0x1fed3b9cc698ff734c72b7ddb9fa73d5ed633ddfef8feefdae3fdbee71,[]),
(4260910,4,0x3746b7bcf3799d7b0f7778c,[])]
def chunk1_21 : List Item := [
(4260922,2,0x79cd6f73c6b9acef30f7779c6b1ad673194fbefee72dc719ccb7b9eb78c6bdc6,[]),
(4261162,2,0x1ff3fadfbddcf7dfdbe754ffb8cefb9feb78cfbdc6,[]),
(4261176,1,0xe7779e7faf73e4bdfb8e6bfbfdcdcdbfeffe77fbcc5fcfeefefbd977f2bdbeffcebda6f3befbbffceef29,[]),
(4292654,4,0x1af2f9aceb0a7778c,[]),
(4292668,1,0x33cce97d5739bd6358eef29,[]),
(4292906,2,0x1af2baa7733cf6f5eeb1c6,[]),
(4292908,1,0xd7779e57b5c295a5ef9feee7e5fefcefb9ade62de77baecf4bdd7cceef29,[]),
(4296730,2,0x1edf64beaf7af2f59cfb0ec6f4a,[])]
def chunk1_22 : List Item := [
(8389182,6,0xe6b16f725ad6ad88298aa4a1ff2b3862b59ff8f6d61ee,[]),
(8389422,4,0x3d3e667ccead695bcef7794,[]),
(8389436,1,0x39addbdc9ce5bd6358eef31,[]),
(8389694,6,0x7dfdb79ce6dbbceef38ee6d4e3bd97379af71decdb10,[]),
(8389934,4,0x3b3e6bd3e6b3277bd6f7794,[]),
(8389946,2,0x375e7abcceb19f729ca7ad2,[]),
(8389948,1,0x7756cdb8dffb7ab375de6398eef31,[]),
(8392862,5,0xed7adde9abaef38ac72d6af3ceb7bacd710,[])]
def chunk1_23 : List Item := [
(8392990,5,0x11eda2b7db31ec7a73bdbdeef5e71eb5d48efdaf3d8e5dd3bdb0,[]),
(8393102,4,0x27a9eb3cee3599ca3eb76b4,[]),
(8393114,2,0xaeab9e67fbfbbd6f6f52,[]),
(8394782,5,0x2bdaf5bed7738e6ab1cb73ceb7bacd710,[]),
(8395022,4,0x5b55ce3599ca3a97ad98f6b4,[]),
(8395034,2,0x395cf33fa7ddef5b52,[]),
(8400926,5,0x3fefaf7bd573874a3acaf33defbacd710,[]),
(8401166,4,0x27acf3d8d66728ea5eb7ab4,[])]
def chunk1_24 : List Item := [
(8401178,2,0x395d673477bd6f6f52,[]),
(8409370,2,0x72baae739e6296c6f52,[]),
(8421438,6,0x1a77b9a77b36c6adee6adecbb08,[]),
(8421534,5,0x1de37bacd71de57bacb708,[]),
(8421662,5,0xe663d8d6bd6ef34976b58c635c75b0,[]),
(8421678,4,0x13e6bd3e6b3277bd6f7794,[]),
(8421692,1,0x5b96e6a7ff765ff739bd6358eef31,[]),
(8421774,4,0x13e6a7cd67b6af794,[])]
def chunk1_25 : List Item := [
(8421786,2,0x2bcaf33ce3bd6f6f52,[]),
(8423454,5,0x65bde37bacd71ccb708,[]),
(8423694,4,0xd67baf5b3daf794,[]),
(8423706,2,0x5799e71def5b52,[]),
(8425502,5,0x15af7abdef53aef38a4bcdeaf7a8e73ceefbacd710,[]),
(8425742,4,0xecf5e9eb3cee3599ca3a97ad98f6b4,[]),
(8425754,2,0x1be5755ce67b77bd6f6f52,[]),
(8429598,5,0x69d9df79beeb35c479bd6708,[])]
def chunk1_26 : List Item := [
(8429838,4,0x4f9acfb5eb5794,[]),
(8429850,2,0xe6b3477bd6f6f52,[]),
(8438042,2,0x72bccf314b6f52,[]),
(8454702,4,0x14f70cee3b5a55bdaf779af3dcc,[]),
(8454716,1,0x1fed3b98e7b4c7fb9ad31caacf7e771f356f58d3d5ed639dd6f31,[]),
(8454954,2,0x12b5bca759dce33dab79c6,[]),
(8454956,1,0x33a7dade772d4f718ff72dc638cf6767ee534feea7bf3bd4eef31,[]),
(8455214,4,0xdd5aded38ff3799d62deff6de7bad9f778c,[])]
def chunk1_27 : List Item := [
(8455226,2,0x19ef39667f8c77bb8e3b9ede92ddf3d69633fdf31af339e77ac6,[]),
(8455228,1,0x6f5f1cbf6dcf1bfd3eadef30feef29,[]),
(8455466,2,0x372b5bceb3b8e63bdca7ac6,[]),
(8455468,1,0x1ceef2dffb94e77ba9ee8deef31fdbeced79d7b5fceef29,[]),
(8455480,1,0xff1ddde5bfb79bcefb8ef6ad3dadbdde63cd7f7ff3d947fb95eef9d7b7cefbdfceef29,[]),
(8458270,5,0x6fafee75bde52dfe7bb5e95a7b579ab528,[]),
(8458382,4,0x2cdde735c775ab3b51ca73da97ba5e339d779eb76b4,[]),
(8458394,2,0x135af72d797acaf7cb793f772d9f6f4a,[])]
def chunk1_28 : List Item := [
(8458510,4,0xe9fddb7bb57e6be3bec67eadd3bea5,[]),
(8458522,2,0x3eef6edadbf96f3b4a3ffdbd59c6,[]),
(8458634,2,0x4bdef59ea5efef72b5e959b56fb5ccf35eb717fd79c6,[]),
(8458648,1,0x3fad397ff694bde55afefeded7edeef315ed7be57aafb795eef29,[]),
(8460302,4,0x7bdda7bb44e73ed67ae6f3a7f3bdc6f6bdf35e7ebf5eb1badef1deb7bae79fcfcf6a5,[]),
(8460314,2,0x7f72f779696b3fb7b96f3b96cfb4a,[]),
(8460554,2,0xe6bc795bcff59fe6d727cefdaf59c6,[13046506806924305957]),
(8460568,1,0x34de1b99dfbe96e7b5358dcd7cdf6f7eded73196b5bee799ed5a5,[5363899468335710403,14587201134298841283,15208234438580266563,5984897588245055043])]
def chunk1_29 : List Item := [
(8466446,4,0x29dbd695c77acad78f8d3b5eb7ab4ce6be3cb4ad7ac6,[]),
(8466458,2,0x12f6f96f497acaf7cc5bdfddbcef6f4a,[]),
(8466698,2,0x25ee79ea7b95af4ad5a9f1bdf69ed7adfd79c6,[]),
(8466712,1,0x7f4bdaf7caa79dd9ed2d2b69ce95fe6b4bfefb5eef31,[]),
(8474650,2,0x1fdf56bdcb5cb357acaf7cb72d9c6f4a,[]),
(8474890,2,0x7f96795b995ea4fb65f26d73cf6f5aed2c6,[]),
(8487182,4,0x2bc6f187e59c6e55a5,[]),
(8487194,2,0x27be3bd6d2f7cb79da577dbd59c6,[])]
def chunk1_30 : List Item := [
(8487210,2,0x16f29d67719ed59c6,[]),
(8487212,1,0xd7779affdced39dd7753db7d4eef316ffdceb39dd774bdd7cceef29,[]),
(8487306,2,0x55ade7b5eb79c6,[]),
(8487320,1,0xdd4b4b52f79d727be37b5e37bbcc75c5ef95eb795eef29,[]),
(8489226,2,0x6d5bcce77ed59c6,[]),
(8489240,1,0x4bc6f65b9e7b896e7b5e1b8def1bdae632d6b7dcd5a5,[]),
(8491022,4,0x15ce53cee95df5687c655af1ebcb1b1a4e7a7b72a5,[]),
(8491034,2,0x3dd5963de2f72d797aceededdbcef6f4a,[])]
def chunk1_31 : List Item := [
(8491274,2,0x3cace56bd2b55d5eedcef6ac6,[]),
(8491288,1,0x34eac74adc733db75baf775eb7bbca5bb6d8cdee6a5,[]),
(8495370,2,0xaf29ed59c6,[]),
(8495384,1,0xd717be553ceee66f2b69cefdac539daef31,[]),
(8503562,2,0xde679edeac6,[]),
(8917022,5,0x7dfbeb7adf6b6dee71bd65bacb57ccd710,[]),
(8917262,4,0x6b3ef779d3fdbdf5beef76b4,[]),
(8917274,2,0x3ab9f679eb7b52,[])]
def chunk1_32 : List Item := [
(8945934,4,0x359efaddaf794,[]),
(8945946,2,0x2bccfb9eb7b52,[]),
(8982542,4,0x769a7696a765696f3a77b7b5f35e74e5feb19eef5bae79d5a7f6a5,[]),
(8982554,2,0x1eebe5b5e9b9abf96f72de7bb4a,[]),
(8982794,2,0xe959b5c9dfed5bfaf3dc6,[]),
(8982808,1,0x56feedaff9d18eb7b6cff3f95ef2bd7b729569fdcd7f9ebda5,[]),
(10489886,5,0xd59ebdb77ade71bd65ad5cf7bd6710,[]),
(10490126,4,0x1d6f727acef93cab5e3cb1a97ad4,[14501919421873701905,6431468891504821265])]
def chunk1_33 : List Item := [
(10490138,2,0x1ace79877bd6f6f52,[]),
(10518798,4,0x64f9acfb5eb7b94,[]),
(10518810,2,0xe679877bd6f6f52,[]),
(10555406,4,0x2ffecad6a76f2b4b4ead6ada4b9e72ab5cd796f71ec6,[]),
(10555418,2,0x7a6b5ee5ad6798b7ade7bad9f6f4a,[]),
(10555658,2,0x73dcf35e795b67dd3daf5bfaf3dc6,[]),
(10555672,1,0x35fdfdb1efdfb6af71cab5ffeb6f5f5edeef29,[]),
(12587290,2,0x27b56b95ae799fefeec6f52,[])]
def chunk1_34 : List Item := [
(12615962,2,0x579ccf38ec6f52,[]),
(12652570,2,0x1edf64b5ef4d5eb3cf61eec6f4a,[]),
(12652810,2,0xfd78efe6f39da9edae7df7ef5fd3dc6,[]),
(16777342,7,0x5ab5b4a53b56715a51a765bdcaf7f8cf6b735ae5296e6ad28d5b35ee67bff695947349ed7d63679af5ae5667b6297ab79cd5a50a4feef,[]),
(16777406,6,0x552546c96a46bfe6ad526291aff9549498a47ace,[]),
(16777534,6,0x1effbef52ce7852bd84a7b3bff7f5a5da757bbfade94f2dee57bfaf7affae7fd9ee,[]),
(16777582,4,0x3f9edaf5f76d59be37fe7efbee2debddff7e7dbd7feff794,[]),
(16777646,4,0x39e359deada7fff1fe77ed4,[])]
def chunk1_35 : List Item := [
(16777660,1,0x1beeb77aced57fa56a55ffedfd25ee5693db7ff7f6dcffdfef31,[]),
(16779326,6,0x39dffbdf7b3dfbb4f447190a57a77fff7d7fd6fd64d6b14c47908631bd7b23fbface,[]),
(16779566,4,0xe9eb735baef7ab69f352e79cef5ed4,[10002905995982831825]),
(16779580,1,0x5fdfe76b5bcfbbaced5f6ebedcbdfddbd6fcaf3ff731,[]),
(16785710,4,0xf1eb735bdeada7f8f3eff3beef5ed4,[]),
(16793662,6,0x24adc9136af7ef777fbf7abdefdface92ef275deab3920f13fef6,[]),
(16793902,4,0x6aded97d6d3d7a5de5ed4,[]),
(16793916,1,0x1bfeb75ade73fd9f2a3ffdbc97b93dbfefedbbcffdfef31,[])]
def chunk1_36 : List Item := [
(16810046,6,0x3b3b3cefe9deb4cf4f5bfab79c95b6758e72bce4d2489663d9effe967fe3feb19baf6,[]),
(16810286,4,0x1d3d6e6b77d5b4f52779deef34ef5ed4,[]),
(16810300,1,0xdff5bad6f3eeeb3b7b97af6fe92f7697d7ff6adbbcefdbef31,[]),
(16843054,4,0xe7fcf75b9ff5ece63ffcf59c6,[]),
(16843068,1,0x7dff7af76feef3de7f7fde7b77f6f5ef29,[]),
(16843114,2,0x2f67bd6bfff4ff7f3f7dfddbfdcdfbd7b7bbeff7f779ffd7fef52bfbf9fddfeebfeffde7bbdbf7f7f6f5ffcffef4a,[]),
(16843178,2,0x2ff5b7927fe75e7edf5399af73d6e79c6,[]),
(16843180,1,0x1cf7ad7ffe5fee558fff7ad73faffaf777b6fff77fb9ffb2e7affde62df728dbffbdadafdbfe7b7deafffbbfdaffd573cffef29,[])]
def chunk1_37 : List Item := [
(16845098,2,0x1b7f3eea95f9eb3affe1ffaf73d7b7dc6,[7218884074827437573,8371770394793768453]),
(16845100,1,0x17abfb7af3d675edfaf29eb32fdaf39eb598e357cf35a95edffbf38ce7b7fdfeef3ff731,[7218884074827437571]),
(16851244,1,0x2afbff9eb3bd7b5fccaf39eb4e9ca5ecc71b5e75a86755f7fb9effaf6e5ffddfeef3fef31,[]),
(16859434,2,0x27cadeebfdf9c95b5f5fffaa77dca5ec6,[]),
(16859436,1,0x2af7ad7ffe5f47ffb77f6effaf747b7efeff779ffafbff798de96fdfbdfd6dfbcf6fbd5ffbff6bff6effef29,[]),
(16875566,4,0x3beef794b78ce5f2fcdab9eb79cc,[]),
(16875580,1,0x72badb57a9cef67357beef29,[]),
(16875818,2,0x294ef3b92b335e77ac6,[])]
def chunk1_38 : List Item := [
(16875820,1,0x17bce7ffe797af6deff3b6bd57b6fddea5b779dfb7de6366bbde732fd9af7daef29,[]),
(17301806,4,0x3ddd7fce3dea6b7f95973ceffad4,[]),
(17301820,1,0x3f7efb9fed6daa756fa5a8f7aeffd3b9e7feddaedd4f7dae72dedff731,[]),
(18874670,4,0x1bd96e9cdff8d69b7fce7f9e77f5f77ad4,[]),
(20971822,4,0x77fa765ffed67fff3dfebdd4,[]),
(20971836,1,0x6fbf76b77acdf2fe9cad7df57c97b9338f6dfefdcffdfef31,[]),
(33554558,7,0xd5dedef73dac566f77bdcf6b08,[]),
(33554798,4,0x9eabec37bfbfb94,[])]
def chunk1_39 : List Item := [
(33555006,6,0x7ecc55a5ad6ad887b9ac314a86bcb5425a92b5bfebfeb9ff2fd9ee,[]),
(33555518,6,0x3959fede71e74b3bdcc52d4e39bcfb5dee5b10,[5526332365448577473]),
(33555770,2,0x15e6af59cebee5394f5ed2,[]),
(33587262,6,0xd7b9ab62b3d5bdcd3b08,[]),
(33587502,4,0x9eb5277bdcf5ed4,[]),
(33587516,1,0xe6b56e6ab5a5ed2e5a9695e71,[]),
(33591326,5,0x159ae4d97b5895bd5a5bcb96a7cb5710,[]),
(33620330,2,0x1bf6adebfdebdeef35eff7f6a4ef3ff79ef6f5b37f7fb4a,[])]
def chunk1_40 : List Item := [
(33620540,1,0x7faff59fa772daf3ed29deff7e39cf699fdbfcfe6ad8e5b1cd31ca,[]),
(33621050,2,0x73d7b73fe7f3fa77de7bf1cffde6d76ffcf6ff7b499cfdd9af73cf725fcf5ec6,[]),
(33621290,2,0x1e7ee56b71dfabbfee536ff5ec6,[]),
(33652782,4,0x2f9a57ade77b8c,[]),
(33652796,1,0x735ee33ccd2d49,[]),
(33653034,2,0x14e77a56e33da77ac6,[]),
(33653036,1,0xec6b5bb9deb5b9dd3af3bf757ab98ef72958d677f738e769cce52c6,[]),
(41947166,5,0x3fefadb26fb586af4de5710,[])]
def chunk1_41 : List Item := [
(41947406,4,0x79d3d77de3cb52f5beef76b4,[]),
(41947418,2,0x3b95a3bdeb7b52,[]),
(41975838,5,0xde5715e3708,[]),
(41976078,4,0xf4f9af7addafb94,[]),
(41976090,2,0x2bca3bdeb7b52,[]),
(42012686,4,0x3d4efa9a4a9cde78fe56b5e7babe6bce97ebd6329eef596a73cfe53ea5,[]),
(42012698,2,0xf3e7b5cb4fc5bdfddbcf77b4a,[]),
(42012938,2,0x38d79e56d5a4f6d4fb3f69ed7adaf3dc6,[])]
def chunk1_42 : List Item := [
(42012952,1,0xb3dbceadb564af7a569eeb2ffe5a5bb73ce63fb4b579c63fdfdabda5,[]),
(42041610,2,0x156f19ed59c6,[]),
(42041624,1,0x2f6ce1ed6f3aced6b4af738939acef519ced5a5,[]),
(50331710,6,0x24a47fcaf7ef2f7dea59d67852bd84a7b3bfffbe8efffadea498a42a3fbfacaf2d48637a852f7fd7fd73fd69fd9ee,[]),
(50331950,4,0xde5e9dee3bfe356d3ff39a973cef5ed4,[]),
(50331964,1,0x5fdfad6f3d72b3b36beeff7ad3bd5a5ed2dffbce3bd65fa9695e71,[]),
(50397482,2,0x6ddef973d6bf14e79cfc66bdcf5edcf3dc6,[]),
(50397484,1,0x1b7abea96e9af7f3d6776c73bff1fdf94e7acc39eff4fdfce79fcb769c6f5b7b31c6,[])]
def chunk1_43 : List Item := [
(67109438,6,0xb730cb620a6321eacdacf473be77dfb9dee,[]),
(67109950,6,0x7b7aeadbbcee713b538eb4f9bcb9b3e5b10,[]),
(67110202,2,0xe663dbce75f7299ac6bca5ed2,[]),
(67141694,6,0x9f2d8e3b08,[]),
(67141934,4,0x4f3d979debf79eeded4,[]),
(67141948,1,0xe5a7dc53fbbf731,[]),
(67174762,2,0x32fdccf3f6b3bc6b1cf6fdac7afefaf7dcff5bc657f6e3ddf4b58dfbd6a,[]),
(67174972,1,0x1fc7655de29ccf3d9eff69d952d77637fe777fb5eb8ff76ffde71,[])]
def chunk1_44 : List Item := [
(67175482,2,0x39df57f767789ee6be7fef3935dee9f957fef2b67d56f9996b1ee7dec6,[]),
(67175722,2,0x3fdacbceb73de733947dec6,[]),
(67207214,4,0x2865f32af5aceb778c,[]),
(67207228,1,0x1dc5f70cdf729,[]),
(67207466,2,0x2bceb579463ac6,[]),
(67207468,1,0xdf734ff3b7aaf7bbce9fddfb98aebc6f6acdf729,[]),
(67211290,2,0x4f7d32f3cabb95f5eca,[]),
(75501850,2,0x3b95cfe9f752d2,[])]
def chunk1_45 : List Item := [
(75530522,2,0xe679c752d2,[]),
(75567130,2,0x3fb7f5bf7af357f5fcb72cd4bdca,[]),
(75567370,2,0xe959efddbcf6d4fd3f7d4b3dc6,[]),
(75596042,2,0x156f394659c6,[]),
(83886142,6,0x2fbefb3dfbd3df7b567ac5399ee14af4effdfd6f328bcfaf6f359e6a6395ed0c6f7dfb9dee,[8101567817445372609,6948681497479041729,8110259456860918209,6966345151775150529]),
(83886382,4,0x1d77f3c77fa6ada72f3f8e75ed4,[]),
(83886396,1,0x3fdbf79fed67673df592f6dfbff6dde6fdeff7ff731,[6966345151775150275]),
(83951914,2,0x6deaf57b9677ff4659c6,[])]
def chunk1_46 : List Item := [
(83951916,1,0x31eb5fff973dfdbfdebdb7fbbccdbfdffdcc6d7bf5ffbcf75fedeb36fefff729,[]),
(134217854,7,0x2f8e5f1cdebbda6f73de627cb4f96af6ded57b9ef308,[]),
(134217918,6,0x3bdcb62dee3b08,[]),
(134218046,6,0xf4bfe7dff4949fe95a1e97ad0f52bceff5cffae73d9ee,[]),
(134218094,4,0x2dcd57998d9b9eebf9edeb8ce3f7f7794,[]),
(134218106,2,0x7b35cd796a7b98bfb52,[]),
(134218158,4,0x1a667baafb99b6beff39deef2d4,[]),
(134218170,2,0xf66d5cdabce69aff3ad2,[])]
def chunk1_47 : List Item := [
(134218172,1,0x1ae5ab4ef31cc7731,[]),
(134219838,6,0x35c77b96c4f95e3b08,[]),
(134220078,4,0x17667bac9ada979cef778ef5ed4,[]),
(134220090,2,0x19b5736af39afbfcef5ed2,[]),
(134220092,1,0x1ae6b96ad3bcc7731,[]),
(134225982,6,0x35cf72d89f2bae3b08,[]),
(134226222,4,0xbeb26b5feff3b8ef5ed4,[]),
(134226234,2,0x336af35ca6bcef5ed2,[])]
def chunk1_48 : List Item := [
(134226236,1,0x39ae5b5eb5398f5f31,[]),
(134234174,6,0x597c6f3daf6796c4b5dcf308,[]),
(134234414,4,0x17cf755f7336d625de5ed4,[]),
(134234426,2,0x1ecdabce629aa5ed2,[]),
(134234428,1,0x6799e5ab4ef312bf731,[]),
(134250558,6,0x6b8ef72d8f4f95e5b5ee3b08,[]),
(134250798,4,0xbb33dd57dcc9ada93bdaf779af5ed4,[]),
(134250810,2,0x3d9b5736af39477bdaf5ed2,[])]
def chunk1_49 : List Item := [
(134250812,1,0x35cd72d5a7798bf731,[]),
(134283566,4,0xff9eee5bfebdb8e67fdde59c6,[]),
(134283578,2,0x13ff9eeb2ffebd9cafbf9af59c6,[]),
(134283580,1,0x3ee77dedef3b7afdfdcfed6fdebde75ed7f729,[]),
(134283626,2,0x63bbce699c6fdfc63bdda71dcf5ecebf3da95395fdf94b7bace5b9e7bacfe7b4a,[]),
(134283640,1,0x35aaf73efe65fc77df7731debfffc7b7b4e7dede76f5f5eede7731bf2dfbbecef3fffe5ebd673f7af3af6f9efe7729,[]),
(134283690,2,0xd7bbaf76ca759dc66bdde7adde79c6,[]),
(134283692,1,0x637dce658efbf8c6f7cea71bced69c6f3b98d2dfbf295efacce579d6d38ce7729,[])]
def chunk1_50 : List Item := [
(134283704,1,0x2bdcd2b997f9ce673ee7aa9ff398cf71bda73ef53fcde76b7e364de7731bfad6a73f6bc99ff5a94f72bd6715e773ad7a955e7729,[]),
(134285610,2,0x152f59d67739cd7b9ebd9c6,[]),
(134285612,1,0x3bfedebeb3b97b569cf5997fdfb5f72d6638cee338c6f69c6f3b7af731,[]),
(134285624,1,0xf3efcbebd675ed7f2bbcceb5eb4b57b29c6f7fce3399cfb98cf71bda72566f3b7af731,[]),
(134291754,2,0x92afe559dce729af7af6e79c6,[]),
(134291756,1,0x33dbfb9ebdafe67af7bd7dcb1e9cbd98e33bb6ed1d6e52f5f5f31,[]),
(134291768,1,0x2ef7de6fbebd675edcacf52f5958a1ef3d6bd6538d4b5fd6f629ced392b73b7adf31,[14353676546798804483]),
(134299946,2,0x1af4afd95b9aa77dca5ec6,[])]
def chunk1_51 : List Item := [
(134299948,1,0x18de732ca7dfc637bea739dbd4d7e7731a5bf7e52bd672bceb6efe7729,[]),
(134299960,1,0x29bcfdf99bbcd2fbfecbbf8ded39f7b79dbd4d77ddbcee637b7eefb2a96f3fffe5af5eb1fcfd7ad7ddf5e7729,[]),
(134316078,4,0xee68de6f32af5bcef778c,[]),
(134316090,2,0x3cdcb73cd699af59ca,[]),
(134316092,1,0xd3b4ee359de6329,[]),
(134316330,2,0x539de959d6e335e77ac6,[]),
(134316332,1,0x14afb9ccb38c6f69c6f3b7abafcee62dabacce5b8ded729,[]),
(134316344,1,0xb395ee5bf7e6696f339ff5e8c67b8ded392b73b7adefcee6376f3de72b8dedb29,[])]
def chunk1_52 : List Item := [
(134742318,4,0x7326b6b1e77bbcd7ad4,[]),
(134742330,2,0x1af1b36ad79ad6bcee7ad2,[]),
(134742332,1,0xd72deb569de629cc7731,[]),
(136315182,4,0x1967326b4bce77b9a77ad4,[]),
(136315194,2,0x19b735ac6bcee7ad2,[]),
(136315196,1,0xe5adeb31bde61cde6331,[]),
(138412334,4,0x339ae6759af5ee77794,[]),
(138412346,2,0x7955e735cf3dd2,[])]
def chunk1_53 : List Item := [
(138412348,1,0x1ae5295ef31cc7731,[]),
(142610462,5,0x78f72fe6abdcb71df75cbf2dadcb79dcd710,[]),
(142610714,2,0x733ccd68ef6ad2,[]),
(142639134,5,0x19e373de5719e573de3708,[]),
(142639254,3,0x9e4f11e2f08,[]),
(142639382,3,0x2d58f25e979c6e47b1eb4a7cf2bca5a53ace30,[]),
(142639386,2,0x66b9af28ef6ad2,[]),
(142639506,2,0x2b9af1def6ad2,[])]
def chunk1_54 : List Item := [
(142641174,3,0x71bdf6793c4759ef308,[]),
(142647318,3,0x1ed77becf278b7b59e2f08,[]),
(142647570,2,0x19af2919bbded7ad2,[]),
(142655762,2,0x66bcad6919ead2,[]),
(142675982,4,0xf769e5b9696f3a77b7b5f35e76bdfeb19eef5bae79dcf7f6a5,[]),
(142675994,2,0xe35eb969faf3db95f716f7b56f3dca,[]),
(142676248,1,0x197673171a3531dedff9ca5b9f5ebebdcd7af6a7fe718ee7e7afcf6b9ebda5,[]),
(142704914,2,0x16728faf59c672ce3,[])]
def chunk1_55 : List Item := [
(142704920,1,0x1ab1bd5e3bd4633998d7adb799472b95edbd9b79a9d799871b99eebd5d79a5,[]),
(142705040,1,0x2ce9c9556a963,[]),
(142713104,1,0x1ab396af18e3,[]),
(143163666,2,0x335af3ded7ad2,[]),
(144736530,2,0xcf3119bbded7ad2,[]),
(146833682,2,0x2bc76352,[]),
(150995006,6,0x39ff2bfebcbfe7b1b0852bdfbce7bf3d6f210a4fefeb7948431bdff3feb9cedfd9ee,[]),
(150995246,4,0x33bdf76b335afce6a5cf3baef5ed4,[])]
def chunk1_56 : List Item := [
(150995258,2,0x9dcd6f4ed5be9fabebcef5ed2,[]),
(150995260,1,0x1d9a9f3bd7b3adafe7d3fdf5a9dbd6f76f731,[]),
(151060778,2,0xdbbdf2e7ad7e29cdaddff7ebdcf5edcf3dc6,[]),
(151060780,1,0x39ce7b72f63bb679bd6a37b6bd6f76f731bd2dd75cde732bd73daf7f729,[]),
(151060792,1,0x5ebf759cf6e5efb49bdf3bd26f6f5bbeedee63772bbeb795d7b5f77f729,[]),
(167772222,6,0x16a2f8de3bcee5b0e64f95e5bd6e3b08,[]),
(167772462,4,0x5d9a35b52f3bdcf5ed4,[]),
(167772474,2,0x15e6b5ca6bcef5ed2,[])]
def chunk1_57 : List Item := [
(167772476,1,0x6b9cb6bde9bb1c9caf6a7a56a5eb1,[]),
(167837994,2,0x4bd653b9c66bdcf5edcf3dc6,[]),
(167837996,1,0x1d4b5aff59cee76df79cf7a739eb32ffb9ceff7396ed397b31c6,[]),
(167838008,1,0xd5f4fbd38c4ad6fd7ace7f2d77ad8dfbce7bea5af594ca57f739dfad7b56e4b57b29c6,[]),
(176193558,3,0x79ded7278f5bdae2f08,[]),
(201326654,6,0x3a7cb62cbe3b08,[]),
(201326894,4,0xaf326b765e73bbc75ed4,[]),
(201326906,2,0x3c6cdabce5dee75ed2,[])]
def chunk1_58 : List Item := [
(201326908,1,0x396a6392bf731,[]),
(201392426,2,0x2bd673794659c6,[]),
(201392428,1,0xe66eefbf8c6f68de76f535fb98bedfbf295eb2bcebda67f729,[]),
(201392440,1,0x7f337e3befb998ef5fffe39edefdede76f535fefee62fe5bf7799de7fffcb5ebd53b9d7b4cf7f729,[]),
(268435822,4,0x1ace96dee63a9ca798deb4,[]),
(268436542,6,0x1ffb5d176f38cb9b5d5b10,[]),
(268436794,2,0x15ceaf4f3bdfdded2,[]),
(268468526,4,0x6b3ad3b3395ed4,[])]
def chunk1_59 : List Item := [
(268472350,5,0xeaf7bd4ebbce372def5bac736cd710,[]),
(268501550,4,0x3f6676b4fbdbda53dcc,[]),
(268502062,4,0x7efff7b73f7dedfb3dcc,[]),
(268502074,2,0x7af6f7deefbcf7f7ef34bbdfdded23ddffce35edfbf77bb697dec6,[]),
(268502314,2,0x7effdd5d2b6ddfbd3df7dec6,[]),
(268502328,1,0x1feef3dfbdf792f72efedbbcccdefefbcc57b7fef5edfbfdbdb7319df7ef29,[]),
(268533806,4,0x78dace937b29cc,[]),
(268534060,1,0x1dde6bd738d79295a5ee96d6ef3f2ffdbef316f7b3d767a5eeb3eef29,[])]
def chunk1_60 : List Item := [
(268537870,4,0x1da6a69a5b33552d549f2755eb6368e9bdaa5,[]),
(276828190,5,0x3d7b6ef5e9fdabaef38d56396d6ced65abcd710,[]),
(276828430,4,0xe6eb328e5da95b4dcc6b4,[]),
(276828442,2,0x5734f3b76f6f52,[]),
(276856862,5,0x66b8cb708,[]),
(276857102,4,0x3596e656d46b4,[]),
(276857114,2,0x5734f3b76f6f52,[]),
(276893710,4,0x656b53b4ed2ddfde5696a4fede7355a5af3bec6eef5ab25cf3bea5,[])]
def chunk1_61 : List Item := [
(276893722,2,0x1fb7b7ef5eb38f5bfedbdde7ef4a,[]),
(276893962,2,0xf7bb32b29edaecf4f69f6d3dc6,[]),
(276893976,1,0x371ce8c75bdaafeb6f5f6bfeededebf794bffbee5f5cbda5,[]),
(276922634,2,0xab59ed59c6,[]),
(276922648,1,0xdc7325ea7bed7316aa7a5efb5db7bbca5c6f697fdf73aae9a5,[]),
(285212974,4,0x56e6b7f4e5fbf9ada7fbbddf75ed4,[]),
(285278508,1,0xabdeb5fff97eacc77df7ed6ff6bbef5ededff7fbbccddfddf7fef31be9d4b7eefeb5ff7dbf79eef5ff7fb7acddfbeeffef29,[]),
(402653246,6,0x6ad8d3b08,[])]
def chunk1_62 : List Item := [
(402653486,4,0x17ae4d6bddee75ed4,[]),
(402653498,2,0xa366d5a7b4e75ed2,[]),
(402653500,1,0x356f5a58edf31,[]),
(402719018,2,0x9594e67b5e7dedebbdc6,[]),
(402719020,1,0x7b7efcdcce637beb37b7abcd7cc5e6b52bdf3aaeebdb733f29,[]),
(402719032,1,0xb395f7e6eff5a53bfdedef6f579af98befe7296ffdebdebdb733f29,[]),
(411074582,3,0x6678caf08,[]),
(411074834,2,0x19ad4f19f9ded7ad2,[])]
def chunk1_63 : List Item := [
(411140368,1,0x1ab6ace5abc6518e3,[]),
(536871998,6,0x3d599e9ee67559dbdcf65d897afbcb76d73b9a9fb5ecdb10,[6070442736253759553]),
(536872238,4,0x56e6b7b369cf5277bdcf5ed4,[]),
(536872250,2,0x2f9dddfc35b55bf3fbade74e7f74f5ed2,[]),
(536872252,1,0x5f9ae6adedea5bbcf14bef31,[]),
(536903838,5,0x9dadbd5711d3708,[]),
(536903966,5,0x8ded38d712b5ed4952b69d630,[]),
(536904090,2,0xd66d6acf7c77b9edead2,[])]
def chunk1_64 : List Item := [
(536904092,1,0x1cd5b98a6b1bceab1,[]),
(536905758,5,0x4ed6f6ab8b7b99d3708,[]),
(536911902,5,0x34eb6f55c2f79deb08,[]),
(536912154,2,0xccee6b5abca3bdcf6f5cf5ed2,[]),
(536912156,1,0x1cd7356e629bcdeb1,[]),
(536920094,5,0x276b6f55c4f79d3708,[]),
(536920346,2,0x6677b4ed5e629bd5ed2,[]),
(536920348,1,0x33ad56dcc5358bef36a5eb1,[])]
def chunk1_65 : List Item := [
(536937518,4,0x6bcb7b69c71adea71facf2fcbef1cf5bf6f3dcc,[6357477118565462033]),
(536937530,2,0x1cf5edcff9fafbbef3df9fdffd79e1dfdedde7eef6963fbfeefcc6bccbebcf769eff5ec6,[]),
(536937532,1,0xd7af1ce6cf7717e7faec7aed3deb0c7ef29,[14001322909892627139,14073362911727737539]),
(536937770,2,0x3eefdf25667dfae7b9e7ba8ff5ec6,[]),
(536937772,1,0x4ffcd3f59ff9cff99d7fbd7b96a96dde66bbefbcc6ec7af4ef79ccb33c6fdef35eee67ef29,[14001321879100476099]),
(536937784,1,0x5b5acffce7dfd25eeda93ffed5b76bccd7bef31ffef396af7d4a76fdef35eee67ef29,[]),
(536969246,5,0x1ad26d7769c939ed7ae74ed29d7679aebb528,[]),
(536969358,4,0x4fcbcaf3ae59cc,[])]
def chunk1_66 : List Item := [
(536969370,2,0x2f72d4bcbd66b5bfacef6f4a,[]),
(536969372,1,0x1dc76b4a66dbac6f29,[]),
(536969498,2,0x13bf1ded5b7ebd9da55fdbd3ac6,[]),
(536969500,1,0xdde6f55eed5db7293df59bb6a5,[]),
(536969624,1,0x4a7ed2973de753db5cad4b5bceab1b5abb6ce5e56f29,[]),
(536971290,2,0x96b3eb5bcee7b4a,[]),
(536971292,1,0x3b5cb72d5637ccd6329,[]),
(536977422,4,0xf73c672f39d739eb79cc,[])]
def chunk1_67 : List Item := [
(536977434,2,0xd6798f5bcef6f4a,[]),
(536977436,1,0xe39dadd97bb555ac6f29,[]),
(536977688,1,0x4a7eb5ab7d6b33578d7a96fa74ad6d5e7bcdeb1,[]),
(536985614,4,0xa538bceb47e4ecc,[]),
(536985626,2,0x5ee5ad66b95eef6b6f4a,[]),
(536985628,1,0x735a662b756dbac6f29,[]),
(536985880,1,0x5677dd633bb57b9deb2db6b3de527bcf7995db99dea5,[]),
(537427998,5,0x2d5c6fd9d3708,[])]
def chunk1_68 : List Item := [
(537428250,2,0x6b568ef73dae7ad2,[]),
(537428252,1,0x1ab6296e5358ceb98b52b1,[]),
(537493518,4,0xf2f3ae2b9eb79cc,[]),
(537493530,2,0x3b9af6b35adfd6f3b4a,[]),
(537493532,1,0x71dad298a63729,[]),
(537493784,1,0x1bd4d56f6338cddfad6aed4dca6fed6b37336a5,[]),
(539000862,5,0xb6f589dbd9d3708,[]),
(539001114,2,0xd64d69ef9877bdbd7ad2,[])]
def chunk1_69 : List Item := [
(539001116,1,0x1cd5b5b6e25ac6f31,[]),
(539066382,4,0xcaf3ab79cc,[]),
(539066394,2,0x2f72d6b2cf5bcef6f4a,[]),
(539066396,1,0xe3b8ed694c6ef29,[]),
(539066648,1,0xde9ed7cb6b1cd58ce6ab5acdd9ed2bc66966eb2b53b697b6ef29,[]),
(541098014,5,0x2e75c6fd9d3708,[]),
(541098266,2,0x1a9d67be3ab9c6f52,[]),
(541098268,1,0x1cd6f8dc6b1bce28bddeb1,[])]
def chunk1_70 : List Item := [
(541163534,4,0xf2f3acad2d571cc,[]),
(541163546,2,0xe2f7a3797acf30c76f4a,[]),
(541163548,1,0x1c73b3ad298adb1bac6f29,[]),
(541163800,1,0x57b7cd6f4a74f6d52f7b9deaadb678f2b794a973de6ed9dea5,[]),
(545263646,5,0xf6af7bcef588e772d374b727d9d5710,[]),
(545263886,4,0x1e9e679d6a338d65a97ad4,[]),
(545292318,5,0x1bf6755c6fd9d3708,[]),
(545292558,4,0x2fd3ccf3a93bdee7ad4,[])]
def chunk1_71 : List Item := [
(545292570,2,0x27b568de9eb3477bd6f6f52,[]),
(545292572,1,0xe5b96d6a54dd2bac6f31,[]),
(545329166,4,0xd7a9e6ae38fef4b53b9e3bdf5f3cf97ebd633ddeb6d4fabce5,[]),
(545329178,2,0x135ee5a7ffcf5eb2fe62defeede7b9f6f6f4a,[]),
(545329418,2,0x3dfaf4ad53e367dd3daf597af3dc6,[]),
(545329420,1,0x371a9f398ef4f75b3af50cfabda5,[]),
(545358090,2,0xf29cd7719ed59c6,[]),
(545358092,1,0xe5b96756c6f31a5,[])]
def chunk1_72 : List Item := [
(545358104,1,0x6f5396d639ab19d3db57badb6d99bcade52a5ef3aae9a5,[]),
(570458142,5,0x73da9dab8f5bdcd3708,[]),
(570523674,2,0xe4b4cf5bcee7b4a,[]),
(570523676,1,0x71daf694c531a9,[]),
(604012574,5,0xbb5ab8cb708,[]),
(604078106,2,0xe1979af3d7b31ca,[]),
(604078108,1,0x71d59f94cdd58d66f29,[]),
(671088702,6,0x12f357a77b56c2bd59eaded3b08,[])]
def chunk1_73 : List Item := [
(671088942,4,0x5d8ce7b46b739a973cef5ed4,[]),
(671088956,1,0x1cd73569fad6b4bd895f31,[]),
(671154474,2,0x95df2e7aca75dfc66bdcf5edcf3dc6,[]),
(671154476,1,0x16733cc75ace673dacf9b77bdb5e7aceb5714f58ef6b2bcf56cc719e6be6376beea6f3d673eed656e77b79cf5acd638d733f29,[]),
(679510038,3,0xae7b53c4b9ed2f08,[]),
(679510292,1,0x1cd7356ad3d2a4a71,[]),
(805339166,5,0x2ed5c4f79d3708,[]),
(805339418,2,0x9dabba79debef5edded2,[])]
def chunk1_74 : List Item := [
(805339420,1,0x1ab5e776c8f7de64bddeb1,[]),
(805404686,4,0x1e36753b29cc,[]),
(805404698,2,0x2465eb2cf5aceb6f4a,[]),
(805404700,1,0x1da6576d56f29,[]),
(805404952,1,0xdeaf634eed5ee77aedb356f293de7bcddb335ea5,[]),
(1073742014,6,0x5673deb79b61ab5ef5bcbb08,[]),
(1073742142,6,0x2b395653a2df7ace52b9e277bb1b9d8f25cac77dad2b47119ce47c3dd0,[]),
(1073742254,4,0x3ba9ea795d7ab7671de76d4,[])]
def chunk1_75 : List Item := [
(1073742268,1,0xd5f5a4e7369557adf35b9e358eef31,[]),
(1073742398,6,0xd72ba9cac7b4b9a763aedbab39ef5bcdb10,[]),
(1073742652,1,0x27a9daf5a5ed6a76f595ad2dde71,[]),
(1073743934,6,0x2b3ef35dcdb156bb08,[1058757137050534337]),
(1073744174,4,0xd4e7ccdf5893b38bf79395ed4,[10002905994925867217]),
(1073744188,1,0x1abeb359dabbabf52e59da95e78bf731,[1058757137050534083,772778560779092163]),
(1073750318,4,0x6a795eeeb72f9395ed4,[]),
(1073758270,6,0xd5ce7bd6f36c2f7ade708,[])]
def chunk1_76 : List Item := [
(1073758510,4,0x1a9ea79d625de5ed4,[]),
(1073758524,1,0x6afad2739b4abadf3fadde78d63f7eef31,[]),
(1073774654,6,0xeeeb39ef5bcdb1acbb08,[]),
(1073774894,4,0x7753d4f3ac4b38bf79395ed4,[]),
(1073774908,1,0x357d6939aced55eb7afeb779e3f7eef31,[]),
(1073807662,4,0x76eb77797b75f3b778f731ff7e78fb3dc6,[]),
(1073807676,1,0xee75eefbd7bd6ef3eef36e76f6fde7bd6debeef29,[]),
(1073807786,2,0xbc9ffb7eca76f3a9556f53b3a549bcffd9d4e75c9f595a5bb1ceb8b6b1c6,[])]
def chunk1_77 : List Item := [
(1073807788,1,0x1aeef2fe33faaf6b56f6bdfb7ef5ef9feaf736af8decb97fe97bcc5bca37fa6f7bae57ad9ef9fecf6bad38ce57aae3ffa9ef29,[]),
(1073807918,4,0x7ff79bd397e19ddcbcced5b6dde2ca7f79d53dcc,[]),
(1073807932,1,0x3b97734b7b379d76bb9b1ca7e739c2b727ffbbce29895af8fef7d7eed7ae3fdd6dfdb5e71,[]),
(1073809706,2,0xb5ebd6d94e53aede6747e9fb465697b5dc6,[2679255650437977605,13046506805858956805,3832141970404308485]),
(1073809708,1,0x1aaf6ccd5f96af5a9b538ce57a9cd75fe37b7aef9fe37fdd6ef3bf731,[2679255650437977603]),
(1073815852,1,0x6a9791cd7d4f7cd53bfbd6f3dad36b4f95bff53da72eb7297abb5f7af7cff7fa5eef3bef31,[2507482522283311299,2498475323030667459]),
(1073824042,2,0x12bdef5be67795af56f0fd8e799d5333ed695edec6,[]),
(1073824044,1,0xd77797f355edebdbffef5ef9fff57bbcd7fbddbd7dd7bcc6f6d7fb735abd6f7f5fde7be7fb3daeb3fbf95ebffa9ef29,[])]
def chunk1_78 : List Item := [
(1073840174,4,0x757a32f59ca549ea9d9c778c,[]),
(1073840188,1,0x35bd6a39ef17bd6358eef29,[]),
(1073840426,2,0x1b539d2b3b33bcad5e6b3d63ac6,[]),
(1073840428,1,0x35dde795efdbcedeabdebffeeb779fef7edf798f19cef66bdd4cceef29,[]),
(1074266414,4,0xd66587671de6bededed4,[]),
(1074266428,1,0x66b6ef356e76b85ef56e539ac7731,[2711499859706695683]),
(1075839278,4,0x2dd3cb71276b336e71cc9f6e9cad4,[1840066526151361553,1855829124843488273]),
(1077936430,4,0x73b5d4e79eaebd5ba39c7794,[])]
def chunk1_79 : List Item := [
(1077936444,1,0xd5f5a4e65cfd57adeb9b9e358eef31,[]),
(1090519102,6,0x6fac56e72b9d795b7bbdc672b9db96ad4e6ae8f7b58c749ef5b95bdb7ab89daf5b928,[]),
(1090519342,4,0x79ad7ae6d59b57feb5fc93a3395ed4,[10002901596862581969]),
(1090519356,1,0x7fefff73bade7ddeeb3b3e4ee9a54ff5f792f66a49edfbfabb6ef3bb7b75ef31,[]),
(1090584874,2,0x6bef5bbeb2b36ca72fb3ed19b7decd63dc6,[]),
(1090584876,1,0x3deb5fff97bbbfebefdbfdbf7af6f6fdfd5eef3bb7afbaf798deddff6efebfeffde7bbd7f7ecf6f5bfb77ef29,[]),
(1107296318,6,0x1357356c2d7cd3b08,[]),
(1107296558,4,0x16776a78938ffedf9395ed4,[])]
def chunk1_80 : List Item := [
(1107296572,1,0xbcf53b569ab36d4bd65cb2e9695e71,[]),
(1107362090,2,0x7b7b595af5eb6ca759cae1fa7ed19b7decd63dc6,[]),
(1107362092,1,0x2a96e9afb3acf7379db76cfba5ed65ce77f3b56adf6fdce7bcfe96b1c6,[]),
(1140850750,6,0x7733b63b95bb08,[]),
(1140850990,4,0x9e63271ff7ef3ededed4,[]),
(1140851004,1,0x56769b7b8daffbbf731,[]),
(1140916522,2,0x5aca73787e9fb4659c6,[]),
(1140916524,1,0x6fb9af6ff7af7bbcccbfeefdcc5bd7fef3dedeb333fb7f729,[])]
def chunk1_81 : List Item := [
(1207959614,6,0x1fb3ad7bcee6d83f56d6f79dcbb08,[]),
(1207959854,4,0x76d59d73ac49d9c5fbc5b9bd95ed4,[]),
(1207959866,2,0x733c366b46d7b8d51d5a5ed2,[]),
(1207959868,1,0xbe6bceceb6a7794edeb8bf731,[]),
(1208025386,2,0x1eded656bd7adb29d57a9cf6f0fd3f68c7decd63dc6,[]),
(1208025388,1,0x39ccb1df7f18def394e37b6bd5b7bb7b98d2dfbf295ef38ce57ae7b6af7f729,[]),
(1208025400,1,0x37977f32f73bee53eeebfffc73dbda73ef6f6f575df76f731bdadfb4aefb3fffe5af5eb39fbd7af6d9f77f729,[]),
(1342177582,4,0xb76a79bdd7bbadcec663395ed4,[])]
def chunk1_82 : List Item := [
(1342243116,1,0x1dde5dafbefdadfedfbd7bff57bbcccd5ffb7de636d7eefeb5ff7fef3dffb3dbd66acffd7ef29,[]),
(1610612894,5,0x5a73def59ae1cb5ef7acb708,[]),
(1610613022,5,0x9d2ee7da71bc6eda39af3de36a4af5ac7587b64ebc5d76bcf0,[]),
(1610613146,2,0x1a9e6756cf6d7671bd6ed2,[]),
(1610614814,5,0xb4e7bd66b873708,[]),
(1610620958,5,0x72e7bdeb35c2f7bd6708,[]),
(1610621210,2,0x6b36af31476707bef55a5ed2,[]),
(1610629402,2,0x353cda75e629bd5ed2,[])]
def chunk1_83 : List Item := [
(1610645534,5,0x2d39ef7acd715cb708,[]),
(1610645786,2,0x17d4f3bb4ebcc5338bef55a5ed2,[]),
(1610678554,2,0x2776bafabd96fad9fa7b9477e74fb3dc6,[]),
(1610678680,1,0x1ad2a6bde5ce6b57a5ef3bac6d6ace5a56a7bceda9,[]),
(1610686744,1,0xb5ababeb32b1ad3bd4b7b4b4bb6ec7d5e7bcdeb1,[]),
(1610711054,4,0x2af465eb2e72b69525ac,[]),
(1610711066,2,0x1b969bace52cdb1d9c6f4a,[]),
(1610711320,1,0x56d634efa55f758ceed5ee77acf6d9995bca4f79ef33bb66a35ea5,[])]
def chunk1_84 : List Item := [
(1611137306,2,0x1c7b571475579c6b27ad2d2,[]),
(1612710170,2,0xbd4f34c3b38de8ebdded2,[]),
(1614807322,2,0x6e75db67b6ba39c6f52,[]),
(1644167198,5,0x1f53ae0fa5b708,[]),
(1879048222,5,0x169d70e5b708,[]),
(1879048474,2,0x9d63472cf7de8ebdded2,[]),
(1879114008,1,0x1c659ded5bcf7a98efde653dbda93bd7bca96fbd653bbda5,[]),
(2147483774,7,0xd5a56ce355a72738ace3b5ce9cacb568e708,[])]
def chunk1_85 : List Item := [
(2147484014,4,0x9ea7accb51ce333ce394,[]),
(2147484222,6,0xe6b1eb4b5ab6216f735862bdab620e,[]),
(2147484476,1,0x1ab57dca6755a5a5cb4a71,[]),
(2147484734,6,0x5674b1dfdb79d3a79dcf3b38ee676a71d69c7997375cf6b9ecdb10,[]),
(2147484986,2,0xaf2bccc6b3c7299e52d2,[]),
(2147516478,6,0x1cd7b9af66d8acf5ee6adecbb08,[]),
(2147516718,4,0x9ea7acea5e74f1cccad4,[]),
(2147516732,1,0x735cd5a9c96b16d6331,[])]
def chunk1_86 : List Item := [
(2147520542,5,0x9dab1af5b2d5ab1ce3b1ad254dcb54ac736cdbbacd710,[]),
(2147549546,2,0x19f6f5cf5389caf7cf318d4af3bbcdcbe7979dea5cf3391ccf7cf3593cedeb9da9c673d3cef4a,[]),
(2147549742,4,0x53dc33b8ed695eb5b9ed29cc,[]),
(2147549756,1,0x3fda77398d31fee6b4c72b5e9695e79b5cd633495afa6731cee19cb5ebc56b1ade15ab5e71,[]),
(2147550254,4,0x57ada71f632fcde6758f5a7db3ddacdb8c,[]),
(2147550266,2,0x39ebdb9ee71ac73cf7e6139ade78773dcaded29eb3ecf99ee658ea719cf5ec6,[]),
(2147550506,2,0xef67b595aaf6badcd7bce67295edfdce52c6,[]),
(2147550520,1,0x73bbcbe95bbbdbe6e57df3cfd6ef6d4a6b935bceeb798db52dd8d4e57b6b3abcebdb3bf0d333ebceef29,[])]
def chunk1_87 : List Item := [
(2147581998,4,0x17cd4fcbe6b2af594ef5b8c,[]),
(2147582012,1,0x1dc7734ce2b58d6329,[]),
(2147582250,2,0x2bce959d6e33da752c6,[]),
(2147582252,1,0x6bbbcf5d4e2b4bdf0d6d6ef36729cef35bcc5b6e76fceeb97ad1bee3a96357cceef29,[]),
(2147586062,4,0x1da653da5b4af52b95a927f1f47ca8f7afaf5b1ba7c9f493deddbdaa5,[]),
(2147586074,2,0x37bab3d7965ee5af2f59db8f55e5d877ad8f5b4a,[7218816384012127397,7083710456806771397]),
(2155876382,5,0x1c3bf75eb7add7a6b8f5b9c6f558e5bd747596af3de37bacd710,[]),
(2155876622,4,0x74eeecf476fa7ace3599ca39d4adacc6b4,[])]
def chunk1_88 : List Item := [
(2155876634,2,0xeedf2baae739a79d4b6352,[]),
(2155905054,5,0x67bc6f759ae33de57bacb708,[]),
(2155905294,4,0x9f353e6b3d6e656d46bdce394,[]),
(2155905306,2,0x15e5799a79d4b6352,[]),
(2155941902,4,0x1857bb4d3b4b53b2b4b5693f97ed674a7572b4b5e79695af58dd5f73aca5b6d25cf3c729cf6a5,[]),
(2155941914,2,0x27b5cb5cb3dabd6798f5b9bb79eee5bdbce34a,[]),
(2155942154,2,0x33cf3b4a3caded494f74ad9579edaf6bd6ace7ed3dad52cbd3dc6,[]),
(2155942168,1,0x6dda56d71ceb463adede6f56d297daeb9baf5ede57bbca6ce59d6bd6fb9e66abcbda5,[])]
def chunk1_89 : List Item := [
(2155970826,2,0x55b56f19ed59c6,[]),
(2155970840,1,0x573c74b4ce76b98b6cad539daf2bd6d7bbca5d8e773aae9a5,[]),
(2164260926,6,0x2bcaf5e5e7e954956723adb3ac8ed5a91af58f392da7ac9ab56a4c5235ea498a42aeb7face,[]),
(2164261166,4,0x1ac71ef5358fdd3bccc9ab69b79a97b8ed3ad4,[]),
(2164261180,1,0xd71aed2f794deb3d6eb3b3bd5db79eb5772d7ba6729de5eef677a9694ece92dbdb3a8d5ef31,[]),
(2164326698,2,0x1a6f2f2d578f5f2569b78a754fa69f5467b97a5bdc7b1c6,[]),
(2164326700,1,0x7398e7af8ccbb96ab9ec6b5cf5ed8d676cbdde6e72dbdb3a8d5ef31b71cd732af75ae6731b3dd2b6619db7aeccaf5d6ad38c9ef29,[]),
(2281701438,6,0x597c6eb9ed7b3cb61d3e575cf6bd9e3b08,[])]
def chunk1_90 : List Item := [
(2281701678,4,0xd772cd57dcc9ada979cee3ad4,[]),
(2281701690,2,0x37d9b5736af35ca7b4ef3ad2,[]),
(2281701692,1,0x6b9ae5bdab5398e6331,[]),
(2281767210,2,0x4bd653acee519ee52dee31c6,[]),
(2281767212,1,0x339cccf4d777b4e5ecee52b46b39dcc57aadbbd671eeb718da718ce7729,[]),
(2281767224,1,0x2b8ae66cc73d56671bda71e6b379dbd5ce6b79dcc5d4729d4e57ace28cee75ede3d55e7729,[]),
(2290122774,3,0x2b5d4fb3c9e25aec7d9e2f08,[]),
(2290123026,2,0x66b9af2919f9d8d52d2,[])]
def chunk1_91 : List Item := [
(2290188560,1,0x1ab6ace5abc6518e3,[]),
(2684387358,5,0x1e6ae76b2b55c47d9d3708,[]),
(2684387610,2,0x35935a76af29e7571acd2d2,[]),
(2684387612,1,0x1cd7356e6296d633ab52b1,[]),
(2684452878,4,0x27e5e579d2bdcb29cc,[]),
(2684452890,2,0x1c968de5eb2cf598ef5b4a,[]),
(2684452892,1,0xe3b8ed7b4a6298dd6329,[]),
(2684453144,1,0x6f6f96d5f9ab19ce337663cef566d4d99bcade53752e7bcb2e66cd5e35ea5,[])]
def chunk1_92 : List Item := [
(3221225534,6,0x72dcdacd49e6939b62d3b55ab5f351cbb08,[]),
(3221225774,4,0xeeeea7a9e6fac49d3ce3999cad4,[]),
(3221225788,1,0xd5f5a4e6b3b557bd4b9a94f16d6331,[]),
(3221291306,2,0x7b7b595af5eb6ca75af55bd4e7b7953f5a7ed195edeb4b37af6b1c6,[]),
(3221291308,1,0xd7779af5d56b9af5ef8e674ce52f779b57c6f74bde62ded5eeb718d9ef96a75cc9edebad38ce57ba9ef29,[]),
(3758096414,5,0x5a6b6a55acd70e5ae5acb708,[]),
(3758096666,2,0x2fa9e7769d6fcc51d5ce359ad2d2,[]),
(3758162200,1,0x39c659ded7a8f6729753cb4ad4f7951dc77b52f32f4e31f2b958d69deb3538ce5bda5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows1 := chunk1_0 ++ chunk1_1 ++ chunk1_2 ++ chunk1_3 ++ chunk1_4 ++ chunk1_5 ++ chunk1_6 ++ chunk1_7 ++ chunk1_8 ++ chunk1_9 ++ chunk1_10 ++ chunk1_11 ++ chunk1_12 ++ chunk1_13 ++ chunk1_14 ++ chunk1_15 ++ chunk1_16 ++ chunk1_17 ++ chunk1_18 ++ chunk1_19 ++ chunk1_20 ++ chunk1_21 ++ chunk1_22 ++ chunk1_23 ++ chunk1_24 ++ chunk1_25 ++ chunk1_26 ++ chunk1_27 ++ chunk1_28 ++ chunk1_29 ++ chunk1_30 ++ chunk1_31 ++ chunk1_32 ++ chunk1_33 ++ chunk1_34 ++ chunk1_35 ++ chunk1_36 ++ chunk1_37 ++ chunk1_38 ++ chunk1_39 ++ chunk1_40 ++ chunk1_41 ++ chunk1_42 ++ chunk1_43 ++ chunk1_44 ++ chunk1_45 ++ chunk1_46 ++ chunk1_47 ++ chunk1_48 ++ chunk1_49 ++ chunk1_50 ++ chunk1_51 ++ chunk1_52 ++ chunk1_53 ++ chunk1_54 ++ chunk1_55 ++ chunk1_56 ++ chunk1_57 ++ chunk1_58 ++ chunk1_59 ++ chunk1_60 ++ chunk1_61 ++ chunk1_62 ++ chunk1_63 ++ chunk1_64 ++ chunk1_65 ++ chunk1_66 ++ chunk1_67 ++ chunk1_68 ++ chunk1_69 ++ chunk1_70 ++ chunk1_71 ++ chunk1_72 ++ chunk1_73 ++ chunk1_74 ++ chunk1_75 ++ chunk1_76 ++ chunk1_77 ++ chunk1_78 ++ chunk1_79 ++ chunk1_80 ++ chunk1_81 ++ chunk1_82 ++ chunk1_83 ++ chunk1_84 ++ chunk1_85 ++ chunk1_86 ++ chunk1_87 ++ chunk1_88 ++ chunk1_89 ++ chunk1_90 ++ chunk1_91 ++ chunk1_92
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_0 : chunk1_0.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_1 : chunk1_1.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_2 : chunk1_2.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_3 : chunk1_3.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_4 : chunk1_4.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_5 : chunk1_5.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_6 : chunk1_6.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_7 : chunk1_7.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_8 : chunk1_8.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_9 : chunk1_9.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_10 : chunk1_10.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_11 : chunk1_11.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_12 : chunk1_12.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_13 : chunk1_13.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_14 : chunk1_14.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_15 : chunk1_15.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_16 : chunk1_16.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_17 : chunk1_17.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_18 : chunk1_18.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_19 : chunk1_19.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_20 : chunk1_20.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_21 : chunk1_21.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_22 : chunk1_22.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_23 : chunk1_23.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_24 : chunk1_24.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_25 : chunk1_25.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_26 : chunk1_26.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_27 : chunk1_27.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_28 : chunk1_28.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_29 : chunk1_29.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_30 : chunk1_30.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_31 : chunk1_31.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_32 : chunk1_32.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_33 : chunk1_33.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_34 : chunk1_34.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_35 : chunk1_35.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_36 : chunk1_36.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_37 : chunk1_37.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_38 : chunk1_38.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_39 : chunk1_39.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_40 : chunk1_40.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_41 : chunk1_41.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_42 : chunk1_42.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_43 : chunk1_43.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_44 : chunk1_44.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_45 : chunk1_45.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_46 : chunk1_46.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_47 : chunk1_47.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_48 : chunk1_48.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_49 : chunk1_49.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_50 : chunk1_50.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_51 : chunk1_51.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_52 : chunk1_52.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_53 : chunk1_53.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_54 : chunk1_54.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_55 : chunk1_55.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_56 : chunk1_56.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_57 : chunk1_57.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_58 : chunk1_58.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_59 : chunk1_59.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_60 : chunk1_60.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_61 : chunk1_61.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_62 : chunk1_62.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_63 : chunk1_63.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_64 : chunk1_64.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_65 : chunk1_65.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_66 : chunk1_66.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_67 : chunk1_67.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_68 : chunk1_68.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_69 : chunk1_69.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_70 : chunk1_70.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_71 : chunk1_71.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_72 : chunk1_72.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_73 : chunk1_73.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_74 : chunk1_74.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_75 : chunk1_75.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_76 : chunk1_76.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_77 : chunk1_77.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_78 : chunk1_78.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_79 : chunk1_79.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_80 : chunk1_80.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_81 : chunk1_81.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_82 : chunk1_82.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_83 : chunk1_83.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_84 : chunk1_84.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_85 : chunk1_85.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_86 : chunk1_86.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_87 : chunk1_87.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_88 : chunk1_88.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_89 : chunk1_89.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_90 : chunk1_90.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_91 : chunk1_91.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok1_92 : chunk1_92.all (routeTest 1) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows1 {l r : List Item}
    (a : l.all (routeTest 1)) (b : r.all (routeTest 1)) :
    (l ++ r).all (routeTest 1) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass1 : rows1.all (routeTest 1) :=
  (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 ok1_0 ok1_1) ok1_2) ok1_3) ok1_4) ok1_5) ok1_6) ok1_7) ok1_8) ok1_9) ok1_10) ok1_11) ok1_12) ok1_13) ok1_14) ok1_15) ok1_16) ok1_17) ok1_18) ok1_19) ok1_20) ok1_21) ok1_22) ok1_23) ok1_24) ok1_25) ok1_26) ok1_27) ok1_28) ok1_29) ok1_30) ok1_31) ok1_32) ok1_33) ok1_34) ok1_35) ok1_36) ok1_37) ok1_38) ok1_39) ok1_40) ok1_41) ok1_42) ok1_43) ok1_44) ok1_45) ok1_46) ok1_47) ok1_48) ok1_49) ok1_50) ok1_51) ok1_52) ok1_53) ok1_54) ok1_55) ok1_56) ok1_57) ok1_58) ok1_59) ok1_60) ok1_61) ok1_62) ok1_63) ok1_64) ok1_65) ok1_66) ok1_67) ok1_68) ok1_69) ok1_70) ok1_71) ok1_72) ok1_73) ok1_74) ok1_75) ok1_76) ok1_77) ok1_78) ok1_79) ok1_80) ok1_81) ok1_82) ok1_83) ok1_84) ok1_85) ok1_86) ok1_87) ok1_88) ok1_89) ok1_90) ok1_91) ok1_92)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
-- Back references and literal blocks reconstruct a packed word.
-- None of the coverage proofs depend on trusting the compressor.
def inflate25 : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, code, x =>
    let n := (code % 256)+1
    let b := 8*n
    let start := code >>> 9
    let back := code.testBit 8
    let source := if back then x >>> (8*(start%65536)) else start
    let rest := start >>> (if back then 16 else b)
    inflate25 k rest ((x <<< b) ||| (source % (1 <<< b)))

def bytes25 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x%256) :: bytes25 n (x >>> 8)

def refs25 (size blocks data : Nat) := bytes25 size (inflate25 blocks data 0)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def Segment (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Segment ids ts l refs) := by
  unfold Segment; infer_instance
def grid (l r : List (List N)) := l.flatMap (fun a => r.map (a ++ ·))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem together {ids ts : List Nat} {l k rhs : List (List N)} {r s : List Nat}
    (a : Segment ids ts (grid l rhs) r) (b : Segment ids ts (grid k rhs) s) :
    Segment ids ts (grid (l ++ k) rhs) (r ++ s) := by
  unfold Segment grid at *
  rw [List.flatMap_append,List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem joinGrid {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Segment ids ts l r) (b : Segment ids ts k s) :
    Segment ids ts (l ++ k) (r ++ s) := by
  unfold Segment at *
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem joinRight {ids ts : List Nat} {l r s : List (List N)} {i j : List Nat}
    (a : Segment ids ts (grid l r) i) (b : Segment ids ts (grid l s) j) (hl : l.length = 1) :
    Segment ids ts (grid l (r ++ s)) (i ++ j) := by
  have e : grid l (r ++ s) = grid l r ++ grid l s := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
    simp [hx,grid]
  rw [e]
  exact joinGrid a b
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer
inductive Keys where
  | tip (v : Nat)
  | fork (p : Nat) (l r : Keys)

def Keys.vals : Keys → List Nat
  | .tip v => [v]
  | .fork _ l r => l.vals ++ r.vals

def Keys.has (n : Nat) : Keys → Bool
  | .tip v => n == v
  | .fork p l r => if n < p then l.has n else r.has n

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem Keys.sound (n : Nat) (t : Keys) (h : t.has n) : n ∈ t.vals := by
  induction t with
  | tip v => simpa [has,vals] using h
  | fork p l r il ir =>
    rw [vals,List.mem_append]
    rw [has] at h
    split at h
    · exact Or.inl (il h)
    · exact Or.inr (ir h)

def indexedRow (t : Keys) (ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some a => t.has (bitmap a l)

def indexedSegment (t : Keys) (ts : List Nat) (ls : List (List N)) (refs : List Nat) : Bool :=
  ls.length == refs.length && (ls.zip refs).all (fun p => indexedRow t ts p.1 p.2)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem fromIndex {t : Keys} {ids ts : List Nat} {ls : List (List N)} {refs : List Nat}
    (eq : t.vals = ids) (ok : indexedSegment t ts ls refs) : Segment ids ts ls refs := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp len,List.all_eq_true.mpr ?_⟩
  intro p hp
  have h := List.all_eq_true.mp all p hp
  change indexedRow t ts p.1 p.2 = true at h
  change rowM ids ts p.1 p.2 = true
  unfold indexedRow at h
  unfold rowM
  cases e : ts[p.2]? with
  | none => simp [e] at h
  | some a =>
    rw [e] at h
    exact List.contains_iff_mem.mpr (eq ▸ Keys.sound (bitmap a p.1) t h)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D1
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso1 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1530900663897394314649119918822676262572675626300905728, 1530900663896854780491091933540684445636097935799656704, 1530900286736041144156930112313408888378436290999556352, 1530900286735861299437587450552744949399577060832502016, 1530804487568174846533248043246226578850134311142214144, 1530804487567815157094562719724898700892415850808019456, 1530804204697429735743119681005271956672743654916918016, 1530804204696800279225420364842948170246736349332147200, 1530803827536076565250929874496004582478504319615568640, 1530803827535806798171915881855008674010215474364992512, 1530611569168245688721247567611417967050270368374217216, 1530611569167706154563219582329426150113692677872968192, 1530611474877997318457871446864433092991140149632455424, 1530611474877367861940172130702109306565132844047684608, 1530610909135967562719586737100532031699781146680517376, 1530610909135877640359915406220200062210351531596995584, 1530225732368027683658561292820472865492824022503856640, 1530225732367847838939218631059808926513964792336802304, 1530225638077779313395185172073487991433693803762094848, 1530225638077509546316171179432492082965404958511518720, 1530225449497102728149090268818854304336574136111506176, 1530225449497012805789418937938522334847144521027984384, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529450852890514538049933899462179296013154572290267168, 1529450852889975003891905914180187479076576881789018144, 1529450475729161367557744092952911921818915236988917792, 1529450475728981522838401431192247982840056006821863456, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1529306164090567669690933542736072837163256615214286944, 1529306164089893251993398561133583065992534502087755904, 1529305786929214499198743736226805462969017279912937568, 1529305786928899770939894078145643569756013627120601216, 1529113575706507807800749489715711284570348438042466368, 1529113575705968273642721504433719467633770747541217344, 1529113434271135252405685308595233973481653109929824352, 1529113434270460834708150326992744202310930996803293312, 1529112868529105496667400598831332912190294106977886304, 1529112868528970613127893602510834957956149684352604288, 1528727738906289802738063214924766183012902092172105792, 1528727738906109958018720553164102244034042862005051456, 1528727597470917247342999033804288871924206764059463776, 1528727597470602519084149375723126978711203111267127424, 1528727408890240662096904130549655184827087096408875104, 1528727408890105778557397134229157230592942673783593088, 1526455054547535516735689985164735679171571149110297120, 1526455054547175827297004661643407801213852688776102432, 1526454771676790405945561622923781056994180492885000992, 1526454771676160949427862306761457270568173187300230176, 1526454394515437235453371816414513682799941157583651616, 1526454394515167468374357823773517774331652312333075488, 1526406872092677412414377926629525963251170272789184832, 1526406872092317722975692603108198085293451812454990144, 1526406542076808116492561504015078904044214507193008480, 1526406542076133698795026522412589132873492394066477440, 1526406164915454946000371697505811529849975171891659104, 1526406164915140217741522039424649636636971519099322752, 1526117494492783675696377213177313045551374358637200192, 1526117494492154219178677897014989259125367053052429376, 1526117447347659490564689152803820608521809249266319968, 1526117447346985072867154171201330837351087136139788928, 1526116787315291442203356991412602703681890412489098336, 1526116787315246481023521325972436718937175604947338112, 1525731657692565670633690938386367943993928012766839616, 1525731657692295903554676945745372035525639167516263488, 1525731610547441485502002878012875506964362903395959392, 1525731610547126757243153219931713613751359250603623040, 1525731327676426607632860523130924976318683401920087136, 1525731327676381646453024857690758991573968594378326912, 1520462892120087252526945432087939201133622990299732512, 1520462892119547718368917446805947384197045299798483488, 1520462797829838882263569311340954327074492771557970720, 1520462797829209425745869995178630540648485465973199904, 1520462232087809126525284601577053265783133768606032672, 1520462232087719204165613270696721296293704153522510880, 1520414709665229148205633373552729485213222113978620224, 1520414709664689614047605388270737668276644423477371200, 1520414568229856592810569192432252174124526785865978208, 1520414568229182175113034210829762402953804672739447168, 1520414002487826837072284482668351112833167782914040160, 1520414002487691953532777486347853158599023360288758144, 1520318250465264569299633135735325179313290142594632512, 1520318250464635112781933819573001392887282837009861696, 1520318203320140384167945075361832742283725033223752288, 1520318203319465966470410093759342971113002920097221248, 1520317543287772335806612913970614837443806196446530656, 1520317543287727374626777248530448852699091388904770432, 1519739495264937561705603723548907526977120623789220672, 1519739495264847639345932392668575557487691008705698880, 1519739448119813376573915663175415089947555514418340448, 1519739448119678493034408666854917135713411091793058432, 1519739353829475083950868211548098246398995680593056864, 1519739353829430122771032546107932261654280873051296640, 1508478567264831034670771002413018367100008212344150560, 1508478567264651189951428340652354428121148982177096224, 1508478472974582664407394881666033493040877993602388768, 1508478472974312897328380889025037584572589148351812640, 1508478284393906079161299978411399805943758325951800096, 1508478284393816156801628647531067836454328710868278304, 1508430384809972930349458943877808651179607336023038272, 1508430384809793085630116282117144712200748105855983936, 1508430243374600374954394762757331340090912007910396256, 1508430243374285646695545104676169446877908355118059904, 1508430054793923789708299859502697652993792340259807584, 1508430054793788906168792863182199698759647917634525568, 1508333925610008351443458706060404345279675364639050560, 1508333925609738584364444713419408436811386519388474432, 1508333878464884166311770645686911908250110255268170336, 1508333878464569438052920987605750015037106602475833984, 1508333595593869288442628290804961377604430753792298080, 1508333595593824327262792625364795392859715946250537856, 1508141007209899348912115568664931794500952191703999296, 1508141007209809426552444237784599825011522576620477504, 1508140960064775163780427508291439357471387082333119072, 1508140960064640280240920511970941403237242659707837056, 1508140865774436871157380056664122513922827248507835488, 1508140865774391909977544391223956529178112440966075264]
def leftIds := rows1.map Prod.fst
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def tree : Keys := (.fork 134218094 (.fork 8393114 (.fork 100398 (.fork 65902 (.fork 17470 (.fork 1466 (.fork 830 (.fork 494 (.fork 382 (.tip 254) (.tip 382)) (.fork 638 (.tip 494) (.fork 702 (.tip 638) (.tip 702)))) (.fork 956 (.fork 878 (.tip 830) (.fork 892 (.tip 878) (.tip 892))) (.fork 1214 (.tip 956) (.fork 1342 (.tip 1214) (.tip 1342))))) (.fork 5182 (.fork 2622 (.fork 2174 (.tip 1466) (.fork 2414 (.tip 2174) (.tip 2414))) (.fork 3134 (.tip 2622) (.fork 3386 (.tip 3134) (.tip 3386)))) (.fork 9530 (.fork 8558 (.tip 5182) (.fork 9278 (.tip 8558) (.tip 9278))) (.fork 16958 (.tip 9530) (.fork 17212 (.tip 16958) (.tip 17212)))))) (.fork 34106 (.fork 33134 (.fork 32894 (.fork 17722 (.tip 17470) (.tip 17722)) (.fork 32958 (.tip 32894) (.fork 33086 (.tip 32958) (.tip 33086)))) (.fork 33342 (.fork 33198 (.tip 33134) (.fork 33212 (.tip 33198) (.tip 33212))) (.fork 33596 (.tip 33342) (.fork 33854 (.tip 33596) (.tip 33854))))) (.fork 38942 (.fork 35132 (.fork 34878 (.tip 34106) (.fork 35118 (.tip 34878) (.tip 35118))) (.fork 37022 (.tip 35132) (.fork 37150 (.tip 37022) (.tip 37150)))) (.fork 49214 (.fork 41262 (.tip 38942) (.fork 45086 (.tip 41262) (.tip 45086))) (.fork 49454 (.tip 49214) (.fork 49468 (.tip 49454) (.tip 49468))))))) (.fork 74798 (.fork 66734 (.fork 66222 (.fork 66110 (.fork 66026 (.tip 65902) (.tip 66026)) (.fork 66158 (.tip 66110) (.fork 66172 (.tip 66158) (.tip 66172)))) (.fork 66410 (.fork 66236 (.tip 66222) (.fork 66364 (.tip 66236) (.tip 66364))) (.fork 66412 (.tip 66410) (.fork 66622 (.tip 66412) (.tip 66622))))) (.fork 68156 (.fork 66986 (.fork 66746 (.tip 66734) (.fork 66874 (.tip 66746) (.tip 66874))) (.fork 67000 (.tip 66986) (.fork 67946 (.tip 67000) (.tip 67946)))) (.fork 70702 (.fork 68666 (.tip 68156) (.fork 68906 (.tip 68666) (.tip 68906))) (.fork 70954 (.tip 70702) (.fork 74286 (.tip 70954) (.tip 74286)))))) (.fork 98492 (.fork 82492 (.fork 75064 (.fork 74810 (.tip 74798) (.fork 75050 (.tip 74810) (.tip 75050))) (.fork 82282 (.tip 75064) (.fork 82478 (.tip 82282) (.tip 82478)))) (.fork 98366 (.fork 83002 (.tip 82492) (.fork 83242 (.tip 83002) (.tip 83242))) (.fork 98414 (.tip 98366) (.fork 98478 (.tip 98414) (.tip 98478))))) (.fork 98862 (.fork 98666 (.fork 98606 (.tip 98492) (.fork 98620 (.tip 98606) (.tip 98620))) (.fork 98730 (.tip 98666) (.fork 98732 (.tip 98730) (.tip 98732)))) (.fork 99386 (.fork 98876 (.tip 98862) (.fork 99374 (.tip 98876) (.tip 99374))) (.fork 99626 (.tip 99386) (.fork 99640 (.tip 99626) (.tip 99640)))))))) (.fork 1049902 (.fork 328504 (.fork 114734 (.fork 102542 (.fork 100650 (.fork 100412 (.tip 100398) (.tip 100412)) (.fork 100652 (.tip 100650) (.fork 102430 (.tip 100652) (.tip 102430)))) (.fork 106542 (.fork 102554 (.tip 102542) (.fork 104474 (.tip 102554) (.tip 104474))) (.fork 106796 (.tip 106542) (.fork 110606 (.tip 106796) (.tip 110606))))) (.fork 262718 (.fork 114988 (.fork 114748 (.tip 114734) (.fork 114986 (.tip 114748) (.tip 114986))) (.fork 131646 (.tip 114988) (.fork 131900 (.tip 131646) (.tip 131900)))) (.fork 328238 (.fork 262970 (.tip 262718) (.fork 262972 (.tip 262970) (.tip 262972))) (.fork 328250 (.tip 328238) (.fork 328252 (.tip 328250) (.tip 328252)))))) (.fork 590396 (.fork 525626 (.fork 524862 (.fork 524654 (.tip 328504) (.tip 524654)) (.fork 525116 (.tip 524862) (.fork 525374 (.tip 525116) (.tip 525374)))) (.fork 557372 (.fork 557118 (.tip 525626) (.fork 557358 (.tip 557118) (.tip 557358))) (.fork 561182 (.tip 557372) (.fork 590382 (.tip 561182) (.tip 590382))))) (.fork 622652 (.fork 591146 (.fork 590894 (.tip 590396) (.fork 590906 (.tip 590894) (.tip 590906))) (.fork 591160 (.tip 591146) (.fork 622638 (.tip 591160) (.tip 622638)))) (.fork 626702 (.fork 622890 (.tip 622652) (.fork 622892 (.tip 622890) (.tip 622892))) (.fork 626714 (.tip 626702) (.fork 1049662 (.tip 626714) (.tip 1049662))))))) (.fork 4227134 (.fork 2163758 (.fork 2097518 (.fork 1115182 (.fork 1049916 (.tip 1049902) (.tip 1049916)) (.fork 1115434 (.tip 1115182) (.fork 1115436 (.tip 1115434) (.tip 1115436)))) (.fork 2130222 (.fork 2098238 (.tip 2097518) (.fork 2098490 (.tip 2098238) (.tip 2098490))) (.fork 2134046 (.tip 2130222) (.fork 2163246 (.tip 2134046) (.tip 2163246))))) (.fork 2199566 (.fork 2164024 (.fork 2163770 (.tip 2163758) (.fork 2164010 (.tip 2163770) (.tip 2164010))) (.fork 2195502 (.tip 2164024) (.fork 2195756 (.tip 2195502) (.tip 2195756)))) (.fork 4195132 (.fork 2199578 (.tip 2199566) (.fork 4194878 (.tip 2199578) (.tip 4194878))) (.fork 4195390 (.tip 4195132) (.fork 4195642 (.tip 4195390) (.tip 4195642)))))) (.fork 4292908 (.fork 4260922 (.fork 4260398 (.fork 4227374 (.tip 4227134) (.fork 4227388 (.tip 4227374) (.tip 4227388))) (.fork 4260412 (.tip 4260398) (.fork 4260910 (.tip 4260412) (.tip 4260910)))) (.fork 4292654 (.fork 4261162 (.tip 4260922) (.fork 4261176 (.tip 4261162) (.tip 4261176))) (.fork 4292668 (.tip 4292654) (.fork 4292906 (.tip 4292668) (.tip 4292906))))) (.fork 8389934 (.fork 8389422 (.fork 4296730 (.tip 4292908) (.fork 8389182 (.tip 4296730) (.tip 8389182))) (.fork 8389436 (.tip 8389422) (.fork 8389694 (.tip 8389436) (.tip 8389694)))) (.fork 8392862 (.fork 8389946 (.tip 8389934) (.fork 8389948 (.tip 8389946) (.tip 8389948))) (.fork 8392990 (.tip 8392862) (.fork 8393102 (.tip 8392990) (.tip 8393102))))))))) (.fork 16777646 (.fork 8466446 (.fork 8429850 (.fork 8421678 (.fork 8401166 (.fork 8395022 (.fork 8394782 (.tip 8393114) (.tip 8394782)) (.fork 8395034 (.tip 8395022) (.fork 8400926 (.tip 8395034) (.tip 8400926)))) (.fork 8421438 (.fork 8401178 (.tip 8401166) (.fork 8409370 (.tip 8401178) (.tip 8409370))) (.fork 8421534 (.tip 8421438) (.fork 8421662 (.tip 8421534) (.tip 8421662))))) (.fork 8423706 (.fork 8421786 (.fork 8421692 (.tip 8421678) (.fork 8421774 (.tip 8421692) (.tip 8421774))) (.fork 8423454 (.tip 8421786) (.fork 8423694 (.tip 8423454) (.tip 8423694)))) (.fork 8425754 (.fork 8425502 (.tip 8423706) (.fork 8425742 (.tip 8425502) (.tip 8425742))) (.fork 8429598 (.tip 8425754) (.fork 8429838 (.tip 8429598) (.tip 8429838)))))) (.fork 8455480 (.fork 8454956 (.fork 8454702 (.fork 8438042 (.tip 8429850) (.tip 8438042)) (.fork 8454716 (.tip 8454702) (.fork 8454954 (.tip 8454716) (.tip 8454954)))) (.fork 8455228 (.fork 8455214 (.tip 8454956) (.fork 8455226 (.tip 8455214) (.tip 8455226))) (.fork 8455466 (.tip 8455228) (.fork 8455468 (.tip 8455466) (.tip 8455468))))) (.fork 8458634 (.fork 8458394 (.fork 8458270 (.tip 8455480) (.fork 8458382 (.tip 8458270) (.tip 8458382))) (.fork 8458510 (.tip 8458394) (.fork 8458522 (.tip 8458510) (.tip 8458522)))) (.fork 8460314 (.fork 8458648 (.tip 8458634) (.fork 8460302 (.tip 8458648) (.tip 8460302))) (.fork 8460554 (.tip 8460314) (.fork 8460568 (.tip 8460554) (.tip 8460568))))))) (.fork 8917274 (.fork 8487320 (.fork 8474890 (.fork 8466698 (.fork 8466458 (.tip 8466446) (.tip 8466458)) (.fork 8466712 (.tip 8466698) (.fork 8474650 (.tip 8466712) (.tip 8474650)))) (.fork 8487210 (.fork 8487182 (.tip 8474890) (.fork 8487194 (.tip 8487182) (.tip 8487194))) (.fork 8487212 (.tip 8487210) (.fork 8487306 (.tip 8487212) (.tip 8487306))))) (.fork 8491288 (.fork 8491022 (.fork 8489226 (.tip 8487320) (.fork 8489240 (.tip 8489226) (.tip 8489240))) (.fork 8491034 (.tip 8491022) (.fork 8491274 (.tip 8491034) (.tip 8491274)))) (.fork 8503562 (.fork 8495370 (.tip 8491288) (.fork 8495384 (.tip 8495370) (.tip 8495384))) (.fork 8917022 (.tip 8503562) (.fork 8917262 (.tip 8917022) (.tip 8917262)))))) (.fork 10555406 (.fork 8982808 (.fork 8982542 (.fork 8945934 (.tip 8917274) (.fork 8945946 (.tip 8945934) (.tip 8945946))) (.fork 8982554 (.tip 8982542) (.fork 8982794 (.tip 8982554) (.tip 8982794)))) (.fork 10490138 (.fork 10489886 (.tip 8982808) (.fork 10490126 (.tip 10489886) (.tip 10490126))) (.fork 10518798 (.tip 10490138) (.fork 10518810 (.tip 10518798) (.tip 10518810))))) (.fork 12652570 (.fork 10555672 (.fork 10555418 (.tip 10555406) (.fork 10555658 (.tip 10555418) (.tip 10555658))) (.fork 12587290 (.tip 10555672) (.fork 12615962 (.tip 12587290) (.tip 12615962)))) (.fork 16777406 (.fork 12652810 (.tip 12652570) (.fork 16777342 (.tip 12652810) (.tip 16777342))) (.fork 16777534 (.tip 16777406) (.fork 16777582 (.tip 16777534) (.tip 16777582)))))))) (.fork 33653034 (.fork 16875580 (.fork 16810300 (.fork 16785710 (.fork 16779326 (.fork 16777660 (.tip 16777646) (.tip 16777660)) (.fork 16779566 (.tip 16779326) (.fork 16779580 (.tip 16779566) (.tip 16779580)))) (.fork 16793916 (.fork 16793662 (.tip 16785710) (.fork 16793902 (.tip 16793662) (.tip 16793902))) (.fork 16810046 (.tip 16793916) (.fork 16810286 (.tip 16810046) (.tip 16810286))))) (.fork 16845098 (.fork 16843114 (.fork 16843054 (.tip 16810300) (.fork 16843068 (.tip 16843054) (.tip 16843068))) (.fork 16843178 (.tip 16843114) (.fork 16843180 (.tip 16843178) (.tip 16843180)))) (.fork 16859434 (.fork 16845100 (.tip 16845098) (.fork 16851244 (.tip 16845100) (.tip 16851244))) (.fork 16859436 (.tip 16859434) (.fork 16875566 (.tip 16859436) (.tip 16875566)))))) (.fork 33555518 (.fork 18874670 (.fork 16875820 (.fork 16875818 (.tip 16875580) (.tip 16875818)) (.fork 17301806 (.tip 16875820) (.fork 17301820 (.tip 17301806) (.tip 17301820)))) (.fork 33554558 (.fork 20971822 (.tip 18874670) (.fork 20971836 (.tip 20971822) (.tip 20971836))) (.fork 33554798 (.tip 33554558) (.fork 33555006 (.tip 33554798) (.tip 33555006))))) (.fork 33620330 (.fork 33587502 (.fork 33555770 (.tip 33555518) (.fork 33587262 (.tip 33555770) (.tip 33587262))) (.fork 33587516 (.tip 33587502) (.fork 33591326 (.tip 33587516) (.tip 33591326)))) (.fork 33621290 (.fork 33620540 (.tip 33620330) (.fork 33621050 (.tip 33620540) (.tip 33621050))) (.fork 33652782 (.tip 33621290) (.fork 33652796 (.tip 33652782) (.tip 33652796))))))) (.fork 67141934 (.fork 42012952 (.fork 41975838 (.fork 41947166 (.fork 33653036 (.tip 33653034) (.tip 33653036)) (.fork 41947406 (.tip 41947166) (.fork 41947418 (.tip 41947406) (.tip 41947418)))) (.fork 42012686 (.fork 41976078 (.tip 41975838) (.fork 41976090 (.tip 41976078) (.tip 41976090))) (.fork 42012698 (.tip 42012686) (.fork 42012938 (.tip 42012698) (.tip 42012938))))) (.fork 50397482 (.fork 50331710 (.fork 42041610 (.tip 42012952) (.fork 42041624 (.tip 42041610) (.tip 42041624))) (.fork 50331950 (.tip 50331710) (.fork 50331964 (.tip 50331950) (.tip 50331964)))) (.fork 67109950 (.fork 50397484 (.tip 50397482) (.fork 67109438 (.tip 50397484) (.tip 67109438))) (.fork 67110202 (.tip 67109950) (.fork 67141694 (.tip 67110202) (.tip 67141694)))))) (.fork 75530522 (.fork 67207214 (.fork 67174972 (.fork 67141948 (.tip 67141934) (.fork 67174762 (.tip 67141948) (.tip 67174762))) (.fork 67175482 (.tip 67174972) (.fork 67175722 (.tip 67175482) (.tip 67175722)))) (.fork 67207468 (.fork 67207228 (.tip 67207214) (.fork 67207466 (.tip 67207228) (.tip 67207466))) (.fork 67211290 (.tip 67207468) (.fork 75501850 (.tip 67211290) (.tip 75501850))))) (.fork 83886396 (.fork 75596042 (.fork 75567130 (.tip 75530522) (.fork 75567370 (.tip 75567130) (.tip 75567370))) (.fork 83886142 (.tip 75596042) (.fork 83886382 (.tip 83886142) (.tip 83886382)))) (.fork 134217854 (.fork 83951914 (.tip 83886396) (.fork 83951916 (.tip 83951914) (.tip 83951916))) (.fork 134217918 (.tip 134217854) (.fork 134218046 (.tip 134217918) (.tip 134218046)))))))))) (.fork 541098266 (.fork 201392426 (.fork 134742332 (.fork 134283580 (.fork 134226234 (.fork 134219838 (.fork 134218158 (.fork 134218106 (.tip 134218094) (.tip 134218106)) (.fork 134218170 (.tip 134218158) (.fork 134218172 (.tip 134218170) (.tip 134218172)))) (.fork 134220092 (.fork 134220078 (.tip 134219838) (.fork 134220090 (.tip 134220078) (.tip 134220090))) (.fork 134225982 (.tip 134220092) (.fork 134226222 (.tip 134225982) (.tip 134226222))))) (.fork 134250558 (.fork 134234414 (.fork 134226236 (.tip 134226234) (.fork 134234174 (.tip 134226236) (.tip 134234174))) (.fork 134234426 (.tip 134234414) (.fork 134234428 (.tip 134234426) (.tip 134234428)))) (.fork 134250812 (.fork 134250798 (.tip 134250558) (.fork 134250810 (.tip 134250798) (.tip 134250810))) (.fork 134283566 (.tip 134250812) (.fork 134283578 (.tip 134283566) (.tip 134283578)))))) (.fork 134291768 (.fork 134283704 (.fork 134283640 (.fork 134283626 (.tip 134283580) (.tip 134283626)) (.fork 134283690 (.tip 134283640) (.fork 134283692 (.tip 134283690) (.tip 134283692)))) (.fork 134285624 (.fork 134285610 (.tip 134283704) (.fork 134285612 (.tip 134285610) (.tip 134285612))) (.fork 134291754 (.tip 134285624) (.fork 134291756 (.tip 134291754) (.tip 134291756))))) (.fork 134316092 (.fork 134299960 (.fork 134299946 (.tip 134291768) (.fork 134299948 (.tip 134299946) (.tip 134299948))) (.fork 134316078 (.tip 134299960) (.fork 134316090 (.tip 134316078) (.tip 134316090)))) (.fork 134316344 (.fork 134316330 (.tip 134316092) (.fork 134316332 (.tip 134316330) (.tip 134316332))) (.fork 134742318 (.tip 134316344) (.fork 134742330 (.tip 134742318) (.tip 134742330))))))) (.fork 142705040 (.fork 142639382 (.fork 138412346 (.fork 136315194 (.fork 136315182 (.tip 134742332) (.tip 136315182)) (.fork 136315196 (.tip 136315194) (.fork 138412334 (.tip 136315196) (.tip 138412334)))) (.fork 142610714 (.fork 138412348 (.tip 138412346) (.fork 142610462 (.tip 138412348) (.tip 142610462))) (.fork 142639134 (.tip 142610714) (.fork 142639254 (.tip 142639134) (.tip 142639254))))) (.fork 142655762 (.fork 142641174 (.fork 142639386 (.tip 142639382) (.fork 142639506 (.tip 142639386) (.tip 142639506))) (.fork 142647318 (.tip 142641174) (.fork 142647570 (.tip 142647318) (.tip 142647570)))) (.fork 142676248 (.fork 142675982 (.tip 142655762) (.fork 142675994 (.tip 142675982) (.tip 142675994))) (.fork 142704914 (.tip 142676248) (.fork 142704920 (.tip 142704914) (.tip 142704920)))))) (.fork 167772222 (.fork 150995246 (.fork 144736530 (.fork 142713104 (.tip 142705040) (.fork 143163666 (.tip 142713104) (.tip 143163666))) (.fork 146833682 (.tip 144736530) (.fork 150995006 (.tip 146833682) (.tip 150995006)))) (.fork 151060778 (.fork 150995258 (.tip 150995246) (.fork 150995260 (.tip 150995258) (.tip 150995260))) (.fork 151060780 (.tip 151060778) (.fork 151060792 (.tip 151060780) (.tip 151060792))))) (.fork 167838008 (.fork 167772476 (.fork 167772462 (.tip 167772222) (.fork 167772474 (.tip 167772462) (.tip 167772474))) (.fork 167837994 (.tip 167772476) (.fork 167837996 (.tip 167837994) (.tip 167837996)))) (.fork 201326894 (.fork 176193558 (.tip 167838008) (.fork 201326654 (.tip 176193558) (.tip 201326654))) (.fork 201326906 (.tip 201326894) (.fork 201326908 (.tip 201326906) (.tip 201326908)))))))) (.fork 536904090 (.fork 276893722 (.fork 268502314 (.fork 268436794 (.fork 201392440 (.fork 201392428 (.tip 201392426) (.tip 201392428)) (.fork 268435822 (.tip 201392440) (.fork 268436542 (.tip 268435822) (.tip 268436542)))) (.fork 268501550 (.fork 268468526 (.tip 268436794) (.fork 268472350 (.tip 268468526) (.tip 268472350))) (.fork 268502062 (.tip 268501550) (.fork 268502074 (.tip 268502062) (.tip 268502074))))) (.fork 276828430 (.fork 268534060 (.fork 268502328 (.tip 268502314) (.fork 268533806 (.tip 268502328) (.tip 268533806))) (.fork 268537870 (.tip 268534060) (.fork 276828190 (.tip 268537870) (.tip 276828190)))) (.fork 276857102 (.fork 276828442 (.tip 276828430) (.fork 276856862 (.tip 276828442) (.tip 276856862))) (.fork 276857114 (.tip 276857102) (.fork 276893710 (.tip 276857114) (.tip 276893710)))))) (.fork 402719018 (.fork 285212974 (.fork 276893976 (.fork 276893962 (.tip 276893722) (.tip 276893962)) (.fork 276922634 (.tip 276893976) (.fork 276922648 (.tip 276922634) (.tip 276922648)))) (.fork 402653486 (.fork 285278508 (.tip 285212974) (.fork 402653246 (.tip 285278508) (.tip 402653246))) (.fork 402653498 (.tip 402653486) (.fork 402653500 (.tip 402653498) (.tip 402653500))))) (.fork 536871998 (.fork 411074582 (.fork 402719020 (.tip 402719018) (.fork 402719032 (.tip 402719020) (.tip 402719032))) (.fork 411074834 (.tip 411074582) (.fork 411140368 (.tip 411074834) (.tip 411140368)))) (.fork 536872252 (.fork 536872238 (.tip 536871998) (.fork 536872250 (.tip 536872238) (.tip 536872250))) (.fork 536903838 (.tip 536872252) (.fork 536903966 (.tip 536903838) (.tip 536903966))))))) (.fork 536971292 (.fork 536937532 (.fork 536912156 (.fork 536905758 (.fork 536904092 (.tip 536904090) (.tip 536904092)) (.fork 536911902 (.tip 536905758) (.fork 536912154 (.tip 536911902) (.tip 536912154)))) (.fork 536920348 (.fork 536920094 (.tip 536912156) (.fork 536920346 (.tip 536920094) (.tip 536920346))) (.fork 536937518 (.tip 536920348) (.fork 536937530 (.tip 536937518) (.tip 536937530))))) (.fork 536969370 (.fork 536937784 (.fork 536937770 (.tip 536937532) (.fork 536937772 (.tip 536937770) (.tip 536937772))) (.fork 536969246 (.tip 536937784) (.fork 536969358 (.tip 536969246) (.tip 536969358)))) (.fork 536969500 (.fork 536969372 (.tip 536969370) (.fork 536969498 (.tip 536969372) (.tip 536969498))) (.fork 536969624 (.tip 536969500) (.fork 536971290 (.tip 536969624) (.tip 536971290)))))) (.fork 537493518 (.fork 536985626 (.fork 536977436 (.fork 536977422 (.tip 536971292) (.fork 536977434 (.tip 536977422) (.tip 536977434))) (.fork 536977688 (.tip 536977436) (.fork 536985614 (.tip 536977688) (.tip 536985614)))) (.fork 537427998 (.fork 536985628 (.tip 536985626) (.fork 536985880 (.tip 536985628) (.tip 536985880))) (.fork 537428250 (.tip 537427998) (.fork 537428252 (.tip 537428250) (.tip 537428252))))) (.fork 539001116 (.fork 537493784 (.fork 537493530 (.tip 537493518) (.fork 537493532 (.tip 537493530) (.tip 537493532))) (.fork 539000862 (.tip 537493784) (.fork 539001114 (.tip 539000862) (.tip 539001114)))) (.fork 539066396 (.fork 539066382 (.tip 539001116) (.fork 539066394 (.tip 539066382) (.tip 539066394))) (.fork 539066648 (.tip 539066396) (.fork 541098014 (.tip 539066648) (.tip 541098014))))))))) (.fork 1207959868 (.fork 1073744174 (.fork 604078106 (.fork 545292572 (.fork 541163800 (.fork 541163534 (.fork 541098268 (.tip 541098266) (.tip 541098268)) (.fork 541163546 (.tip 541163534) (.fork 541163548 (.tip 541163546) (.tip 541163548)))) (.fork 545292318 (.fork 545263646 (.tip 541163800) (.fork 545263886 (.tip 545263646) (.tip 545263886))) (.fork 545292558 (.tip 545292318) (.fork 545292570 (.tip 545292558) (.tip 545292570))))) (.fork 545358092 (.fork 545329418 (.fork 545329166 (.tip 545292572) (.fork 545329178 (.tip 545329166) (.tip 545329178))) (.fork 545329420 (.tip 545329418) (.fork 545358090 (.tip 545329420) (.tip 545358090)))) (.fork 570523674 (.fork 545358104 (.tip 545358092) (.fork 570458142 (.tip 545358104) (.tip 570458142))) (.fork 570523676 (.tip 570523674) (.fork 604012574 (.tip 570523676) (.tip 604012574)))))) (.fork 805339420 (.fork 671154474 (.fork 671088702 (.fork 604078108 (.tip 604078106) (.tip 604078108)) (.fork 671088942 (.tip 671088702) (.fork 671088956 (.tip 671088942) (.tip 671088956)))) (.fork 679510292 (.fork 671154476 (.tip 671154474) (.fork 679510038 (.tip 671154476) (.tip 679510038))) (.fork 805339166 (.tip 679510292) (.fork 805339418 (.tip 805339166) (.tip 805339418))))) (.fork 1073742142 (.fork 805404700 (.fork 805404686 (.tip 805339420) (.fork 805404698 (.tip 805404686) (.tip 805404698))) (.fork 805404952 (.tip 805404700) (.fork 1073742014 (.tip 805404952) (.tip 1073742014)))) (.fork 1073742398 (.fork 1073742254 (.tip 1073742142) (.fork 1073742268 (.tip 1073742254) (.tip 1073742268))) (.fork 1073742652 (.tip 1073742398) (.fork 1073743934 (.tip 1073742652) (.tip 1073743934))))))) (.fork 1073840428 (.fork 1073807786 (.fork 1073758524 (.fork 1073750318 (.fork 1073744188 (.tip 1073744174) (.tip 1073744188)) (.fork 1073758270 (.tip 1073750318) (.fork 1073758510 (.tip 1073758270) (.tip 1073758510)))) (.fork 1073774908 (.fork 1073774654 (.tip 1073758524) (.fork 1073774894 (.tip 1073774654) (.tip 1073774894))) (.fork 1073807662 (.tip 1073774908) (.fork 1073807676 (.tip 1073807662) (.tip 1073807676))))) (.fork 1073815852 (.fork 1073807932 (.fork 1073807788 (.tip 1073807786) (.fork 1073807918 (.tip 1073807788) (.tip 1073807918))) (.fork 1073809706 (.tip 1073807932) (.fork 1073809708 (.tip 1073809706) (.tip 1073809708)))) (.fork 1073840174 (.fork 1073824042 (.tip 1073815852) (.fork 1073824044 (.tip 1073824042) (.tip 1073824044))) (.fork 1073840188 (.tip 1073840174) (.fork 1073840426 (.tip 1073840188) (.tip 1073840426)))))) (.fork 1107296558 (.fork 1090519102 (.fork 1075839278 (.fork 1074266414 (.tip 1073840428) (.fork 1074266428 (.tip 1074266414) (.tip 1074266428))) (.fork 1077936430 (.tip 1075839278) (.fork 1077936444 (.tip 1077936430) (.tip 1077936444)))) (.fork 1090584874 (.fork 1090519342 (.tip 1090519102) (.fork 1090519356 (.tip 1090519342) (.tip 1090519356))) (.fork 1090584876 (.tip 1090584874) (.fork 1107296318 (.tip 1090584876) (.tip 1107296318))))) (.fork 1140851004 (.fork 1107362092 (.fork 1107296572 (.tip 1107296558) (.fork 1107362090 (.tip 1107296572) (.tip 1107362090))) (.fork 1140850750 (.tip 1107362092) (.fork 1140850990 (.tip 1140850750) (.tip 1140850990)))) (.fork 1207959614 (.fork 1140916522 (.tip 1140851004) (.fork 1140916524 (.tip 1140916522) (.tip 1140916524))) (.fork 1207959854 (.tip 1207959614) (.fork 1207959866 (.tip 1207959854) (.tip 1207959866)))))))) (.fork 2147582012 (.fork 1614807322 (.fork 1610621210 (.fork 1342243116 (.fork 1208025388 (.fork 1208025386 (.tip 1207959868) (.tip 1208025386)) (.fork 1208025400 (.tip 1208025388) (.fork 1342177582 (.tip 1208025400) (.tip 1342177582)))) (.fork 1610613146 (.fork 1610612894 (.tip 1342243116) (.fork 1610613022 (.tip 1610612894) (.tip 1610613022))) (.fork 1610614814 (.tip 1610613146) (.fork 1610620958 (.tip 1610614814) (.tip 1610620958))))) (.fork 1610686744 (.fork 1610645786 (.fork 1610629402 (.tip 1610621210) (.fork 1610645534 (.tip 1610629402) (.tip 1610645534))) (.fork 1610678554 (.tip 1610645786) (.fork 1610678680 (.tip 1610678554) (.tip 1610678680)))) (.fork 1610711320 (.fork 1610711054 (.tip 1610686744) (.fork 1610711066 (.tip 1610711054) (.tip 1610711066))) (.fork 1611137306 (.tip 1610711320) (.fork 1612710170 (.tip 1611137306) (.tip 1612710170)))))) (.fork 2147516478 (.fork 2147483774 (.fork 1879048222 (.fork 1644167198 (.tip 1614807322) (.tip 1644167198)) (.fork 1879048474 (.tip 1879048222) (.fork 1879114008 (.tip 1879048474) (.tip 1879114008)))) (.fork 2147484476 (.fork 2147484014 (.tip 2147483774) (.fork 2147484222 (.tip 2147484014) (.tip 2147484222))) (.fork 2147484734 (.tip 2147484476) (.fork 2147484986 (.tip 2147484734) (.tip 2147484986))))) (.fork 2147549756 (.fork 2147520542 (.fork 2147516718 (.tip 2147516478) (.fork 2147516732 (.tip 2147516718) (.tip 2147516732))) (.fork 2147549546 (.tip 2147520542) (.fork 2147549742 (.tip 2147549546) (.tip 2147549742)))) (.fork 2147550506 (.fork 2147550254 (.tip 2147549756) (.fork 2147550266 (.tip 2147550254) (.tip 2147550266))) (.fork 2147550520 (.tip 2147550506) (.fork 2147581998 (.tip 2147550520) (.tip 2147581998))))))) (.fork 2281701678 (.fork 2155941902 (.fork 2155876382 (.fork 2147582252 (.fork 2147582250 (.tip 2147582012) (.tip 2147582250)) (.fork 2147586062 (.tip 2147582252) (.fork 2147586074 (.tip 2147586062) (.tip 2147586074)))) (.fork 2155905054 (.fork 2155876622 (.tip 2155876382) (.fork 2155876634 (.tip 2155876622) (.tip 2155876634))) (.fork 2155905294 (.tip 2155905054) (.fork 2155905306 (.tip 2155905294) (.tip 2155905306))))) (.fork 2164260926 (.fork 2155942168 (.fork 2155941914 (.tip 2155941902) (.fork 2155942154 (.tip 2155941914) (.tip 2155942154))) (.fork 2155970826 (.tip 2155942168) (.fork 2155970840 (.tip 2155970826) (.tip 2155970840)))) (.fork 2164326698 (.fork 2164261166 (.tip 2164260926) (.fork 2164261180 (.tip 2164261166) (.tip 2164261180))) (.fork 2164326700 (.tip 2164326698) (.fork 2281701438 (.tip 2164326700) (.tip 2281701438)))))) (.fork 2684452878 (.fork 2290122774 (.fork 2281767210 (.fork 2281701690 (.tip 2281701678) (.fork 2281701692 (.tip 2281701690) (.tip 2281701692))) (.fork 2281767212 (.tip 2281767210) (.fork 2281767224 (.tip 2281767212) (.tip 2281767224)))) (.fork 2684387358 (.fork 2290123026 (.tip 2290122774) (.fork 2290188560 (.tip 2290123026) (.tip 2290188560))) (.fork 2684387610 (.tip 2684387358) (.fork 2684387612 (.tip 2684387610) (.tip 2684387612))))) (.fork 3221225788 (.fork 2684453144 (.fork 2684452890 (.tip 2684452878) (.fork 2684452892 (.tip 2684452890) (.tip 2684452892))) (.fork 3221225534 (.tip 2684453144) (.fork 3221225774 (.tip 3221225534) (.tip 3221225774)))) (.fork 3758096414 (.fork 3221291306 (.tip 3221225788) (.fork 3221291308 (.tip 3221291306) (.tip 3221291308))) (.fork 3758096666 (.tip 3758096414) (.fork 3758162200 (.tip 3758096666) (.tip 3758162200)))))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem treeOK : tree.vals = leftIds := by decide +kernel
def rightK0 : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 8], [1, 2, 4, 11], [1, 2, 4, 13], [1, 2, 4, 14], [1, 2, 4, 16], [1, 2, 4, 19], [1, 2, 4, 21], [1, 2, 4, 22], [1, 2, 4, 25], [1, 2, 4, 26], [1, 2, 4, 28], [1, 2, 4, 31], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 13], [1, 2, 8, 14], [1, 2, 8, 16], [1, 2, 8, 19], [1, 2, 8, 21], [1, 2, 8, 22], [1, 2, 8, 25], [1, 2, 8, 26], [1, 2, 8, 28], [1, 2, 8, 31], [1, 2, 11, 16], [1, 2, 13, 16], [1, 2, 14, 16], [1, 2, 16, 19], [1, 2, 16, 21], [1, 2, 16, 22], [1, 2, 16, 25], [1, 2, 16, 26], [1, 2, 16, 28], [1, 2, 16, 31], [1, 4, 7, 8], [1, 4, 7, 16], [1, 4, 8, 11], [1, 4, 8, 13], [1, 4, 8, 14], [1, 4, 8, 16], [1, 4, 8, 19], [1, 4, 8, 21], [1, 4, 8, 22], [1, 4, 8, 25], [1, 4, 8, 26], [1, 4, 8, 28], [1, 4, 8, 31], [1, 4, 11, 16], [1, 4, 13, 16], [1, 4, 14, 16], [1, 4, 16, 19], [1, 4, 16, 21], [1, 4, 16, 22], [1, 4, 16, 25], [1, 4, 16, 26], [1, 4, 16, 28], [1, 4, 16, 31], [1, 7, 8, 16], [1, 8, 11, 16], [1, 8, 13, 16], [1, 8, 14, 16], [1, 8, 16, 19], [1, 8, 16, 21], [1, 8, 16, 22], [1, 8, 16, 25], [1, 8, 16, 26], [1, 8, 16, 28], [1, 8, 16, 31], [2, 4, 7, 8], [2, 4, 7, 16], [2, 4, 8, 11], [2, 4, 8, 13], [2, 4, 8, 14], [2, 4, 8, 16], [2, 4, 8, 19], [2, 4, 8, 21], [2, 4, 8, 22], [2, 4, 8, 25], [2, 4, 8, 26], [2, 4, 8, 28], [2, 4, 8, 31], [2, 4, 11, 16], [2, 4, 13, 16], [2, 4, 14, 16], [2, 4, 16, 19], [2, 4, 16, 21], [2, 4, 16, 22], [2, 4, 16, 25], [2, 4, 16, 26], [2, 4, 16, 28], [2, 4, 16, 31], [2, 7, 8, 16], [2, 8, 11, 16], [2, 8, 13, 16], [2, 8, 14, 16], [2, 8, 16, 19], [2, 8, 16, 21], [2, 8, 16, 22], [2, 8, 16, 25], [2, 8, 16, 26], [2, 8, 16, 28], [2, 8, 16, 31], [4, 7, 8, 16], [4, 8, 11, 16], [4, 8, 13, 16], [4, 8, 14, 16], [4, 8, 16, 19], [4, 8, 16, 21], [4, 8, 16, 22], [4, 8, 16, 25], [4, 8, 16, 26], [4, 8, 16, 28], [4, 8, 16, 31]]
def leftK0 : List (List N) := [[3, 5, 6], [3, 5, 9], [3, 5, 10], [3, 5, 12]]
def leftK1 : List (List N) := [[3, 5, 15], [3, 5, 17], [3, 5, 18], [3, 5, 20]]
def leftK2 : List (List N) := [[3, 5, 23], [3, 5, 24], [3, 5, 27], [3, 5, 29]]
def leftK3 : List (List N) := [[3, 5, 30], [3, 6, 9], [3, 6, 10], [3, 6, 12]]
def leftK4 : List (List N) := [[3, 6, 15], [3, 6, 17], [3, 6, 18], [3, 6, 20]]
def leftK5 : List (List N) := [[3, 6, 23], [3, 6, 24], [3, 6, 27], [3, 6, 29]]
def leftK6 : List (List N) := [[3, 6, 30], [3, 9, 10], [3, 9, 12], [3, 9, 15]]
def leftK7 : List (List N) := [[3, 9, 17], [3, 9, 18], [3, 9, 20], [3, 9, 23]]
def leftK8 : List (List N) := [[3, 9, 24], [3, 9, 27], [3, 9, 29], [3, 9, 30]]
def leftK9 : List (List N) := [[3, 10, 12], [3, 10, 15], [3, 10, 17], [3, 10, 18]]
def leftK10 : List (List N) := [[3, 10, 20], [3, 10, 23], [3, 10, 24], [3, 10, 27]]
def leftK11 : List (List N) := [[3, 10, 29], [3, 10, 30], [3, 12, 15], [3, 12, 17]]
def leftK12 : List (List N) := [[3, 12, 18], [3, 12, 20], [3, 12, 23], [3, 12, 24]]
def leftK13 : List (List N) := [[3, 12, 27], [3, 12, 29], [3, 12, 30], [3, 15, 17]]
def leftK14 : List (List N) := [[3, 15, 18], [3, 15, 20], [3, 15, 23], [3, 15, 24]]
def leftK15 : List (List N) := [[3, 15, 27], [3, 15, 29], [3, 15, 30], [3, 17, 18]]
def leftK16 : List (List N) := [[3, 17, 20], [3, 17, 23], [3, 17, 24], [3, 17, 27]]
def leftK17 : List (List N) := [[3, 17, 29], [3, 17, 30], [3, 18, 20], [3, 18, 23]]
def leftK18 : List (List N) := [[3, 18, 24], [3, 18, 27], [3, 18, 29], [3, 18, 30]]
def leftK19 : List (List N) := [[3, 20, 23], [3, 20, 24], [3, 20, 27], [3, 20, 29]]
def leftK20 : List (List N) := [[3, 20, 30], [3, 23, 24], [3, 23, 27], [3, 23, 29]]
def leftK21 : List (List N) := [[3, 23, 30], [3, 24, 27], [3, 24, 29], [3, 24, 30]]
def leftK22 : List (List N) := [[3, 27, 29], [3, 27, 30], [3, 29, 30], [5, 6, 9]]
def leftK23 : List (List N) := [[5, 6, 10], [5, 6, 12], [5, 6, 15], [5, 6, 17]]
def leftK24 : List (List N) := [[5, 6, 18], [5, 6, 20], [5, 6, 23], [5, 6, 24]]
def leftK25 : List (List N) := [[5, 6, 27], [5, 6, 29], [5, 6, 30], [5, 9, 10]]
def leftK26 : List (List N) := [[5, 9, 12], [5, 9, 15], [5, 9, 17], [5, 9, 18]]
def leftK27 : List (List N) := [[5, 9, 20], [5, 9, 23], [5, 9, 24], [5, 9, 27]]
def leftK28 : List (List N) := [[5, 9, 29], [5, 9, 30], [5, 10, 12], [5, 10, 15]]
def leftK29 : List (List N) := [[5, 10, 17], [5, 10, 18], [5, 10, 20], [5, 10, 23]]
def leftK30 : List (List N) := [[5, 10, 24], [5, 10, 27], [5, 10, 29], [5, 10, 30]]
def leftK31 : List (List N) := [[5, 12, 15], [5, 12, 17], [5, 12, 18], [5, 12, 20]]
def leftK32 : List (List N) := [[5, 12, 23], [5, 12, 24], [5, 12, 27], [5, 12, 29]]
def leftK33 : List (List N) := [[5, 12, 30], [5, 15, 17], [5, 15, 18], [5, 15, 20]]
def leftK34 : List (List N) := [[5, 15, 23], [5, 15, 24], [5, 15, 27], [5, 15, 29]]
def leftK35 : List (List N) := [[5, 15, 30], [5, 17, 18], [5, 17, 20], [5, 17, 23]]
def leftK36 : List (List N) := [[5, 17, 24], [5, 17, 27], [5, 17, 29], [5, 17, 30]]
def leftK37 : List (List N) := [[5, 18, 20], [5, 18, 23], [5, 18, 24], [5, 18, 27]]
def leftK38 : List (List N) := [[5, 18, 29], [5, 18, 30], [5, 20, 23], [5, 20, 24]]
def leftK39 : List (List N) := [[5, 20, 27], [5, 20, 29], [5, 20, 30], [5, 23, 24]]
def leftK40 : List (List N) := [[5, 23, 27], [5, 23, 29], [5, 23, 30], [5, 24, 27]]
def leftK41 : List (List N) := [[5, 24, 29], [5, 24, 30], [5, 27, 29], [5, 27, 30]]
def leftK42 : List (List N) := [[5, 29, 30], [6, 9, 10], [6, 9, 12], [6, 9, 15]]
def leftK43 : List (List N) := [[6, 9, 17], [6, 9, 18], [6, 9, 20], [6, 9, 23]]
def leftK44 : List (List N) := [[6, 9, 24], [6, 9, 27], [6, 9, 29], [6, 9, 30]]
def leftK45 : List (List N) := [[6, 10, 12], [6, 10, 15], [6, 10, 17], [6, 10, 18]]
def leftK46 : List (List N) := [[6, 10, 20], [6, 10, 23], [6, 10, 24], [6, 10, 27]]
def leftK47 : List (List N) := [[6, 10, 29], [6, 10, 30], [6, 12, 15], [6, 12, 17]]
def leftK48 : List (List N) := [[6, 12, 18], [6, 12, 20], [6, 12, 23], [6, 12, 24]]
def leftK49 : List (List N) := [[6, 12, 27], [6, 12, 29], [6, 12, 30], [6, 15, 17]]
def leftK50 : List (List N) := [[6, 15, 18], [6, 15, 20], [6, 15, 23], [6, 15, 24]]
def leftK51 : List (List N) := [[6, 15, 27], [6, 15, 29], [6, 15, 30], [6, 17, 18]]
def leftK52 : List (List N) := [[6, 17, 20], [6, 17, 23], [6, 17, 24], [6, 17, 27]]
def leftK53 : List (List N) := [[6, 17, 29], [6, 17, 30], [6, 18, 20], [6, 18, 23]]
def leftK54 : List (List N) := [[6, 18, 24], [6, 18, 27], [6, 18, 29], [6, 18, 30]]
def leftK55 : List (List N) := [[6, 20, 23], [6, 20, 24], [6, 20, 27], [6, 20, 29]]
def leftK56 : List (List N) := [[6, 20, 30], [6, 23, 24], [6, 23, 27], [6, 23, 29]]
def leftK57 : List (List N) := [[6, 23, 30], [6, 24, 27], [6, 24, 29], [6, 24, 30]]
def leftK58 : List (List N) := [[6, 27, 29], [6, 27, 30], [6, 29, 30], [9, 10, 12]]
def leftK59 : List (List N) := [[9, 10, 15], [9, 10, 17], [9, 10, 18], [9, 10, 20]]
def leftK60 : List (List N) := [[9, 10, 23], [9, 10, 24], [9, 10, 27], [9, 10, 29]]
def leftK61 : List (List N) := [[9, 10, 30], [9, 12, 15], [9, 12, 17], [9, 12, 18]]
def leftK62 : List (List N) := [[9, 12, 20], [9, 12, 23], [9, 12, 24], [9, 12, 27]]
def leftK63 : List (List N) := [[9, 12, 29], [9, 12, 30], [9, 15, 17], [9, 15, 18]]
def leftK64 : List (List N) := [[9, 15, 20], [9, 15, 23], [9, 15, 24], [9, 15, 27]]
def leftK65 : List (List N) := [[9, 15, 29], [9, 15, 30], [9, 17, 18], [9, 17, 20]]
def leftK66 : List (List N) := [[9, 17, 23], [9, 17, 24], [9, 17, 27], [9, 17, 29]]
def leftK67 : List (List N) := [[9, 17, 30], [9, 18, 20], [9, 18, 23], [9, 18, 24]]
def leftK68 : List (List N) := [[9, 18, 27], [9, 18, 29], [9, 18, 30], [9, 20, 23]]
def leftK69 : List (List N) := [[9, 20, 24], [9, 20, 27], [9, 20, 29], [9, 20, 30]]
def leftK70 : List (List N) := [[9, 23, 24], [9, 23, 27], [9, 23, 29], [9, 23, 30]]
def leftK71 : List (List N) := [[9, 24, 27], [9, 24, 29], [9, 24, 30], [9, 27, 29]]
def leftK72 : List (List N) := [[9, 27, 30], [9, 29, 30], [10, 12, 15], [10, 12, 17]]
def leftK73 : List (List N) := [[10, 12, 18], [10, 12, 20], [10, 12, 23], [10, 12, 24]]
def leftK74 : List (List N) := [[10, 12, 27], [10, 12, 29], [10, 12, 30], [10, 15, 17]]
def leftK75 : List (List N) := [[10, 15, 18], [10, 15, 20], [10, 15, 23], [10, 15, 24]]
def leftK76 : List (List N) := [[10, 15, 27], [10, 15, 29], [10, 15, 30], [10, 17, 18]]
def leftK77 : List (List N) := [[10, 17, 20], [10, 17, 23], [10, 17, 24], [10, 17, 27]]
def leftK78 : List (List N) := [[10, 17, 29], [10, 17, 30], [10, 18, 20], [10, 18, 23]]
def leftK79 : List (List N) := [[10, 18, 24], [10, 18, 27], [10, 18, 29], [10, 18, 30]]
def leftK80 : List (List N) := [[10, 20, 23], [10, 20, 24], [10, 20, 27], [10, 20, 29]]
def leftK81 : List (List N) := [[10, 20, 30], [10, 23, 24], [10, 23, 27], [10, 23, 29]]
def leftK82 : List (List N) := [[10, 23, 30], [10, 24, 27], [10, 24, 29], [10, 24, 30]]
def leftK83 : List (List N) := [[10, 27, 29], [10, 27, 30], [10, 29, 30], [12, 15, 17]]
def leftK84 : List (List N) := [[12, 15, 18], [12, 15, 20], [12, 15, 23], [12, 15, 24]]
def leftK85 : List (List N) := [[12, 15, 27], [12, 15, 29], [12, 15, 30], [12, 17, 18]]
def leftK86 : List (List N) := [[12, 17, 20], [12, 17, 23], [12, 17, 24], [12, 17, 27]]
def leftK87 : List (List N) := [[12, 17, 29], [12, 17, 30], [12, 18, 20], [12, 18, 23]]
def leftK88 : List (List N) := [[12, 18, 24], [12, 18, 27], [12, 18, 29], [12, 18, 30]]
def leftK89 : List (List N) := [[12, 20, 23], [12, 20, 24], [12, 20, 27], [12, 20, 29]]
def leftK90 : List (List N) := [[12, 20, 30], [12, 23, 24], [12, 23, 27], [12, 23, 29]]
def leftK91 : List (List N) := [[12, 23, 30], [12, 24, 27], [12, 24, 29], [12, 24, 30]]
def leftK92 : List (List N) := [[12, 27, 29], [12, 27, 30], [12, 29, 30], [15, 17, 18]]
def leftK93 : List (List N) := [[15, 17, 20], [15, 17, 23], [15, 17, 24], [15, 17, 27]]
def leftK94 : List (List N) := [[15, 17, 29], [15, 17, 30], [15, 18, 20], [15, 18, 23]]
def leftK95 : List (List N) := [[15, 18, 24], [15, 18, 27], [15, 18, 29], [15, 18, 30]]
def leftK96 : List (List N) := [[15, 20, 23], [15, 20, 24], [15, 20, 27], [15, 20, 29]]
def leftK97 : List (List N) := [[15, 20, 30], [15, 23, 24], [15, 23, 27], [15, 23, 29]]
def leftK98 : List (List N) := [[15, 23, 30], [15, 24, 27], [15, 24, 29], [15, 24, 30]]
def leftK99 : List (List N) := [[15, 27, 29], [15, 27, 30], [15, 29, 30], [17, 18, 20]]
def leftK100 : List (List N) := [[17, 18, 23], [17, 18, 24], [17, 18, 27], [17, 18, 29]]
def leftK101 : List (List N) := [[17, 18, 30], [17, 20, 23], [17, 20, 24], [17, 20, 27]]
def leftK102 : List (List N) := [[17, 20, 29], [17, 20, 30], [17, 23, 24], [17, 23, 27]]
def leftK103 : List (List N) := [[17, 23, 29], [17, 23, 30], [17, 24, 27], [17, 24, 29]]
def leftK104 : List (List N) := [[17, 24, 30], [17, 27, 29], [17, 27, 30], [17, 29, 30]]
def leftK105 : List (List N) := [[18, 20, 23], [18, 20, 24], [18, 20, 27], [18, 20, 29]]
def leftK106 : List (List N) := [[18, 20, 30], [18, 23, 24], [18, 23, 27], [18, 23, 29]]
def leftK107 : List (List N) := [[18, 23, 30], [18, 24, 27], [18, 24, 29], [18, 24, 30]]
def leftK108 : List (List N) := [[18, 27, 29], [18, 27, 30], [18, 29, 30], [20, 23, 24]]
def leftK109 : List (List N) := [[20, 23, 27], [20, 23, 29], [20, 23, 30], [20, 24, 27]]
def leftK110 : List (List N) := [[20, 24, 29], [20, 24, 30], [20, 27, 29], [20, 27, 30]]
def leftK111 : List (List N) := [[20, 29, 30], [23, 24, 27], [23, 24, 29], [23, 24, 30]]
def leftK112 : List (List N) := [[23, 27, 29], [23, 27, 30], [23, 29, 30], [24, 27, 29]]
def leftK113 : List (List N) := [[24, 27, 30], [24, 29, 30], [27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK0 : pool 1 false 3 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52 ++ leftK53 ++ leftK54 ++ leftK55 ++ leftK56 ++ leftK57 ++ leftK58 ++ leftK59 ++ leftK60 ++ leftK61 ++ leftK62 ++ leftK63 ++ leftK64 ++ leftK65 ++ leftK66 ++ leftK67 ++ leftK68 ++ leftK69 ++ leftK70 ++ leftK71 ++ leftK72 ++ leftK73 ++ leftK74 ++ leftK75 ++ leftK76 ++ leftK77 ++ leftK78 ++ leftK79 ++ leftK80 ++ leftK81 ++ leftK82 ++ leftK83 ++ leftK84 ++ leftK85 ++ leftK86 ++ leftK87 ++ leftK88 ++ leftK89 ++ leftK90 ++ leftK91 ++ leftK92 ++ leftK93 ++ leftK94 ++ leftK95 ++ leftK96 ++ leftK97 ++ leftK98 ++ leftK99 ++ leftK100 ++ leftK101 ++ leftK102 ++ leftK103 ++ leftK104 ++ leftK105 ++ leftK106 ++ leftK107 ++ leftK108 ++ leftK109 ++ leftK110 ++ leftK111 ++ leftK112 ++ leftK113) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK0 : pool 1 true 4 = rightK0 := by decide +kernel
def rightK1 : List (List N) := [[1, 2, 4], [1, 2, 8], [1, 2, 16], [1, 4, 8], [1, 4, 16], [1, 8, 16], [2, 4, 8], [2, 4, 16], [2, 8, 16], [4, 8, 16]]
def leftK114 : List (List N) := [[3, 5, 6, 9], [3, 5, 6, 10], [3, 5, 6, 12], [3, 5, 6, 15], [3, 5, 6, 17], [3, 5, 6, 18], [3, 5, 6, 20], [3, 5, 6, 23], [3, 5, 6, 24], [3, 5, 6, 27], [3, 5, 6, 29], [3, 5, 6, 30], [3, 5, 9, 10], [3, 5, 9, 12], [3, 5, 9, 15], [3, 5, 9, 17], [3, 5, 9, 18], [3, 5, 9, 20], [3, 5, 9, 23], [3, 5, 9, 24], [3, 5, 9, 27], [3, 5, 9, 29], [3, 5, 9, 30], [3, 5, 10, 12], [3, 5, 10, 15], [3, 5, 10, 17], [3, 5, 10, 18], [3, 5, 10, 20], [3, 5, 10, 23], [3, 5, 10, 24], [3, 5, 10, 27], [3, 5, 10, 29], [3, 5, 10, 30], [3, 5, 12, 15], [3, 5, 12, 17], [3, 5, 12, 18], [3, 5, 12, 20], [3, 5, 12, 23], [3, 5, 12, 24], [3, 5, 12, 27], [3, 5, 12, 29], [3, 5, 12, 30], [3, 5, 15, 17], [3, 5, 15, 18], [3, 5, 15, 20], [3, 5, 15, 23]]
def leftK115 : List (List N) := [[3, 5, 15, 24], [3, 5, 15, 27], [3, 5, 15, 29], [3, 5, 15, 30], [3, 5, 17, 18], [3, 5, 17, 20], [3, 5, 17, 23], [3, 5, 17, 24], [3, 5, 17, 27], [3, 5, 17, 29], [3, 5, 17, 30], [3, 5, 18, 20], [3, 5, 18, 23], [3, 5, 18, 24], [3, 5, 18, 27], [3, 5, 18, 29], [3, 5, 18, 30], [3, 5, 20, 23], [3, 5, 20, 24], [3, 5, 20, 27], [3, 5, 20, 29], [3, 5, 20, 30], [3, 5, 23, 24], [3, 5, 23, 27], [3, 5, 23, 29], [3, 5, 23, 30], [3, 5, 24, 27], [3, 5, 24, 29], [3, 5, 24, 30], [3, 5, 27, 29], [3, 5, 27, 30], [3, 5, 29, 30], [3, 6, 9, 10], [3, 6, 9, 12], [3, 6, 9, 15], [3, 6, 9, 17], [3, 6, 9, 18], [3, 6, 9, 20], [3, 6, 9, 23], [3, 6, 9, 24], [3, 6, 9, 27], [3, 6, 9, 29], [3, 6, 9, 30], [3, 6, 10, 12], [3, 6, 10, 15], [3, 6, 10, 17]]
def leftK116 : List (List N) := [[3, 6, 10, 18], [3, 6, 10, 20], [3, 6, 10, 23], [3, 6, 10, 24], [3, 6, 10, 27], [3, 6, 10, 29], [3, 6, 10, 30], [3, 6, 12, 15], [3, 6, 12, 17], [3, 6, 12, 18], [3, 6, 12, 20], [3, 6, 12, 23], [3, 6, 12, 24], [3, 6, 12, 27], [3, 6, 12, 29], [3, 6, 12, 30], [3, 6, 15, 17], [3, 6, 15, 18], [3, 6, 15, 20], [3, 6, 15, 23], [3, 6, 15, 24], [3, 6, 15, 27], [3, 6, 15, 29], [3, 6, 15, 30], [3, 6, 17, 18], [3, 6, 17, 20], [3, 6, 17, 23], [3, 6, 17, 24], [3, 6, 17, 27], [3, 6, 17, 29], [3, 6, 17, 30], [3, 6, 18, 20], [3, 6, 18, 23], [3, 6, 18, 24], [3, 6, 18, 27], [3, 6, 18, 29], [3, 6, 18, 30], [3, 6, 20, 23], [3, 6, 20, 24], [3, 6, 20, 27], [3, 6, 20, 29], [3, 6, 20, 30], [3, 6, 23, 24], [3, 6, 23, 27], [3, 6, 23, 29], [3, 6, 23, 30]]
def leftK117 : List (List N) := [[3, 6, 24, 27], [3, 6, 24, 29], [3, 6, 24, 30], [3, 6, 27, 29], [3, 6, 27, 30], [3, 6, 29, 30], [3, 9, 10, 12], [3, 9, 10, 15], [3, 9, 10, 17], [3, 9, 10, 18], [3, 9, 10, 20], [3, 9, 10, 23], [3, 9, 10, 24], [3, 9, 10, 27], [3, 9, 10, 29], [3, 9, 10, 30], [3, 9, 12, 15], [3, 9, 12, 17], [3, 9, 12, 18], [3, 9, 12, 20], [3, 9, 12, 23], [3, 9, 12, 24], [3, 9, 12, 27], [3, 9, 12, 29], [3, 9, 12, 30], [3, 9, 15, 17], [3, 9, 15, 18], [3, 9, 15, 20], [3, 9, 15, 23], [3, 9, 15, 24], [3, 9, 15, 27], [3, 9, 15, 29], [3, 9, 15, 30], [3, 9, 17, 18], [3, 9, 17, 20], [3, 9, 17, 23], [3, 9, 17, 24], [3, 9, 17, 27], [3, 9, 17, 29], [3, 9, 17, 30], [3, 9, 18, 20], [3, 9, 18, 23], [3, 9, 18, 24], [3, 9, 18, 27], [3, 9, 18, 29], [3, 9, 18, 30]]
def leftK118 : List (List N) := [[3, 9, 20, 23], [3, 9, 20, 24], [3, 9, 20, 27], [3, 9, 20, 29], [3, 9, 20, 30], [3, 9, 23, 24], [3, 9, 23, 27], [3, 9, 23, 29], [3, 9, 23, 30], [3, 9, 24, 27], [3, 9, 24, 29], [3, 9, 24, 30], [3, 9, 27, 29], [3, 9, 27, 30], [3, 9, 29, 30], [3, 10, 12, 15], [3, 10, 12, 17], [3, 10, 12, 18], [3, 10, 12, 20], [3, 10, 12, 23], [3, 10, 12, 24], [3, 10, 12, 27], [3, 10, 12, 29], [3, 10, 12, 30], [3, 10, 15, 17], [3, 10, 15, 18], [3, 10, 15, 20], [3, 10, 15, 23], [3, 10, 15, 24], [3, 10, 15, 27], [3, 10, 15, 29], [3, 10, 15, 30], [3, 10, 17, 18], [3, 10, 17, 20], [3, 10, 17, 23], [3, 10, 17, 24], [3, 10, 17, 27], [3, 10, 17, 29], [3, 10, 17, 30], [3, 10, 18, 20], [3, 10, 18, 23], [3, 10, 18, 24], [3, 10, 18, 27], [3, 10, 18, 29], [3, 10, 18, 30], [3, 10, 20, 23]]
def leftK119 : List (List N) := [[3, 10, 20, 24], [3, 10, 20, 27], [3, 10, 20, 29], [3, 10, 20, 30], [3, 10, 23, 24], [3, 10, 23, 27], [3, 10, 23, 29], [3, 10, 23, 30], [3, 10, 24, 27], [3, 10, 24, 29], [3, 10, 24, 30], [3, 10, 27, 29], [3, 10, 27, 30], [3, 10, 29, 30], [3, 12, 15, 17], [3, 12, 15, 18], [3, 12, 15, 20], [3, 12, 15, 23], [3, 12, 15, 24], [3, 12, 15, 27], [3, 12, 15, 29], [3, 12, 15, 30], [3, 12, 17, 18], [3, 12, 17, 20], [3, 12, 17, 23], [3, 12, 17, 24], [3, 12, 17, 27], [3, 12, 17, 29], [3, 12, 17, 30], [3, 12, 18, 20], [3, 12, 18, 23], [3, 12, 18, 24], [3, 12, 18, 27], [3, 12, 18, 29], [3, 12, 18, 30], [3, 12, 20, 23], [3, 12, 20, 24], [3, 12, 20, 27], [3, 12, 20, 29], [3, 12, 20, 30], [3, 12, 23, 24], [3, 12, 23, 27], [3, 12, 23, 29], [3, 12, 23, 30], [3, 12, 24, 27], [3, 12, 24, 29]]
def leftK120 : List (List N) := [[3, 12, 24, 30], [3, 12, 27, 29], [3, 12, 27, 30], [3, 12, 29, 30], [3, 15, 17, 18], [3, 15, 17, 20], [3, 15, 17, 23], [3, 15, 17, 24], [3, 15, 17, 27], [3, 15, 17, 29], [3, 15, 17, 30], [3, 15, 18, 20], [3, 15, 18, 23], [3, 15, 18, 24], [3, 15, 18, 27], [3, 15, 18, 29], [3, 15, 18, 30], [3, 15, 20, 23], [3, 15, 20, 24], [3, 15, 20, 27], [3, 15, 20, 29], [3, 15, 20, 30], [3, 15, 23, 24], [3, 15, 23, 27], [3, 15, 23, 29], [3, 15, 23, 30], [3, 15, 24, 27], [3, 15, 24, 29], [3, 15, 24, 30], [3, 15, 27, 29], [3, 15, 27, 30], [3, 15, 29, 30], [3, 17, 18, 20], [3, 17, 18, 23], [3, 17, 18, 24], [3, 17, 18, 27], [3, 17, 18, 29], [3, 17, 18, 30], [3, 17, 20, 23], [3, 17, 20, 24], [3, 17, 20, 27], [3, 17, 20, 29], [3, 17, 20, 30], [3, 17, 23, 24], [3, 17, 23, 27], [3, 17, 23, 29]]
def leftK121 : List (List N) := [[3, 17, 23, 30], [3, 17, 24, 27], [3, 17, 24, 29], [3, 17, 24, 30], [3, 17, 27, 29], [3, 17, 27, 30], [3, 17, 29, 30], [3, 18, 20, 23], [3, 18, 20, 24], [3, 18, 20, 27], [3, 18, 20, 29], [3, 18, 20, 30], [3, 18, 23, 24], [3, 18, 23, 27], [3, 18, 23, 29], [3, 18, 23, 30], [3, 18, 24, 27], [3, 18, 24, 29], [3, 18, 24, 30], [3, 18, 27, 29], [3, 18, 27, 30], [3, 18, 29, 30], [3, 20, 23, 24], [3, 20, 23, 27], [3, 20, 23, 29], [3, 20, 23, 30], [3, 20, 24, 27], [3, 20, 24, 29], [3, 20, 24, 30], [3, 20, 27, 29], [3, 20, 27, 30], [3, 20, 29, 30], [3, 23, 24, 27], [3, 23, 24, 29], [3, 23, 24, 30], [3, 23, 27, 29], [3, 23, 27, 30], [3, 23, 29, 30], [3, 24, 27, 29], [3, 24, 27, 30], [3, 24, 29, 30], [3, 27, 29, 30], [5, 6, 9, 10], [5, 6, 9, 12], [5, 6, 9, 15], [5, 6, 9, 17]]
def leftK122 : List (List N) := [[5, 6, 9, 18], [5, 6, 9, 20], [5, 6, 9, 23], [5, 6, 9, 24], [5, 6, 9, 27], [5, 6, 9, 29], [5, 6, 9, 30], [5, 6, 10, 12], [5, 6, 10, 15], [5, 6, 10, 17], [5, 6, 10, 18], [5, 6, 10, 20], [5, 6, 10, 23], [5, 6, 10, 24], [5, 6, 10, 27], [5, 6, 10, 29], [5, 6, 10, 30], [5, 6, 12, 15], [5, 6, 12, 17], [5, 6, 12, 18], [5, 6, 12, 20], [5, 6, 12, 23], [5, 6, 12, 24], [5, 6, 12, 27], [5, 6, 12, 29], [5, 6, 12, 30], [5, 6, 15, 17], [5, 6, 15, 18], [5, 6, 15, 20], [5, 6, 15, 23], [5, 6, 15, 24], [5, 6, 15, 27], [5, 6, 15, 29], [5, 6, 15, 30], [5, 6, 17, 18], [5, 6, 17, 20], [5, 6, 17, 23], [5, 6, 17, 24], [5, 6, 17, 27], [5, 6, 17, 29], [5, 6, 17, 30], [5, 6, 18, 20], [5, 6, 18, 23], [5, 6, 18, 24], [5, 6, 18, 27], [5, 6, 18, 29]]
def leftK123 : List (List N) := [[5, 6, 18, 30], [5, 6, 20, 23], [5, 6, 20, 24], [5, 6, 20, 27], [5, 6, 20, 29], [5, 6, 20, 30], [5, 6, 23, 24], [5, 6, 23, 27], [5, 6, 23, 29], [5, 6, 23, 30], [5, 6, 24, 27], [5, 6, 24, 29], [5, 6, 24, 30], [5, 6, 27, 29], [5, 6, 27, 30], [5, 6, 29, 30], [5, 9, 10, 12], [5, 9, 10, 15], [5, 9, 10, 17], [5, 9, 10, 18], [5, 9, 10, 20], [5, 9, 10, 23], [5, 9, 10, 24], [5, 9, 10, 27], [5, 9, 10, 29], [5, 9, 10, 30], [5, 9, 12, 15], [5, 9, 12, 17], [5, 9, 12, 18], [5, 9, 12, 20], [5, 9, 12, 23], [5, 9, 12, 24], [5, 9, 12, 27], [5, 9, 12, 29], [5, 9, 12, 30], [5, 9, 15, 17], [5, 9, 15, 18], [5, 9, 15, 20], [5, 9, 15, 23], [5, 9, 15, 24], [5, 9, 15, 27], [5, 9, 15, 29], [5, 9, 15, 30], [5, 9, 17, 18], [5, 9, 17, 20], [5, 9, 17, 23]]
def leftK124 : List (List N) := [[5, 9, 17, 24], [5, 9, 17, 27], [5, 9, 17, 29], [5, 9, 17, 30], [5, 9, 18, 20], [5, 9, 18, 23], [5, 9, 18, 24], [5, 9, 18, 27], [5, 9, 18, 29], [5, 9, 18, 30], [5, 9, 20, 23], [5, 9, 20, 24], [5, 9, 20, 27], [5, 9, 20, 29], [5, 9, 20, 30], [5, 9, 23, 24], [5, 9, 23, 27], [5, 9, 23, 29], [5, 9, 23, 30], [5, 9, 24, 27], [5, 9, 24, 29], [5, 9, 24, 30], [5, 9, 27, 29], [5, 9, 27, 30], [5, 9, 29, 30], [5, 10, 12, 15], [5, 10, 12, 17], [5, 10, 12, 18], [5, 10, 12, 20], [5, 10, 12, 23], [5, 10, 12, 24], [5, 10, 12, 27], [5, 10, 12, 29], [5, 10, 12, 30], [5, 10, 15, 17], [5, 10, 15, 18], [5, 10, 15, 20], [5, 10, 15, 23], [5, 10, 15, 24], [5, 10, 15, 27], [5, 10, 15, 29], [5, 10, 15, 30], [5, 10, 17, 18], [5, 10, 17, 20], [5, 10, 17, 23], [5, 10, 17, 24]]
def leftK125 : List (List N) := [[5, 10, 17, 27], [5, 10, 17, 29], [5, 10, 17, 30], [5, 10, 18, 20], [5, 10, 18, 23], [5, 10, 18, 24], [5, 10, 18, 27], [5, 10, 18, 29], [5, 10, 18, 30], [5, 10, 20, 23], [5, 10, 20, 24], [5, 10, 20, 27], [5, 10, 20, 29], [5, 10, 20, 30], [5, 10, 23, 24], [5, 10, 23, 27], [5, 10, 23, 29], [5, 10, 23, 30], [5, 10, 24, 27], [5, 10, 24, 29], [5, 10, 24, 30], [5, 10, 27, 29], [5, 10, 27, 30], [5, 10, 29, 30], [5, 12, 15, 17], [5, 12, 15, 18], [5, 12, 15, 20], [5, 12, 15, 23], [5, 12, 15, 24], [5, 12, 15, 27], [5, 12, 15, 29], [5, 12, 15, 30], [5, 12, 17, 18], [5, 12, 17, 20], [5, 12, 17, 23], [5, 12, 17, 24], [5, 12, 17, 27], [5, 12, 17, 29], [5, 12, 17, 30], [5, 12, 18, 20], [5, 12, 18, 23], [5, 12, 18, 24], [5, 12, 18, 27], [5, 12, 18, 29], [5, 12, 18, 30], [5, 12, 20, 23]]
def leftK126 : List (List N) := [[5, 12, 20, 24], [5, 12, 20, 27], [5, 12, 20, 29], [5, 12, 20, 30], [5, 12, 23, 24], [5, 12, 23, 27], [5, 12, 23, 29], [5, 12, 23, 30], [5, 12, 24, 27], [5, 12, 24, 29], [5, 12, 24, 30], [5, 12, 27, 29], [5, 12, 27, 30], [5, 12, 29, 30], [5, 15, 17, 18], [5, 15, 17, 20], [5, 15, 17, 23], [5, 15, 17, 24], [5, 15, 17, 27], [5, 15, 17, 29], [5, 15, 17, 30], [5, 15, 18, 20], [5, 15, 18, 23], [5, 15, 18, 24], [5, 15, 18, 27], [5, 15, 18, 29], [5, 15, 18, 30], [5, 15, 20, 23], [5, 15, 20, 24], [5, 15, 20, 27], [5, 15, 20, 29], [5, 15, 20, 30], [5, 15, 23, 24], [5, 15, 23, 27], [5, 15, 23, 29], [5, 15, 23, 30], [5, 15, 24, 27], [5, 15, 24, 29], [5, 15, 24, 30], [5, 15, 27, 29], [5, 15, 27, 30], [5, 15, 29, 30], [5, 17, 18, 20], [5, 17, 18, 23], [5, 17, 18, 24], [5, 17, 18, 27]]
def leftK127 : List (List N) := [[5, 17, 18, 29], [5, 17, 18, 30], [5, 17, 20, 23], [5, 17, 20, 24], [5, 17, 20, 27], [5, 17, 20, 29], [5, 17, 20, 30], [5, 17, 23, 24], [5, 17, 23, 27], [5, 17, 23, 29], [5, 17, 23, 30], [5, 17, 24, 27], [5, 17, 24, 29], [5, 17, 24, 30], [5, 17, 27, 29], [5, 17, 27, 30], [5, 17, 29, 30], [5, 18, 20, 23], [5, 18, 20, 24], [5, 18, 20, 27], [5, 18, 20, 29], [5, 18, 20, 30], [5, 18, 23, 24], [5, 18, 23, 27], [5, 18, 23, 29], [5, 18, 23, 30], [5, 18, 24, 27], [5, 18, 24, 29], [5, 18, 24, 30], [5, 18, 27, 29], [5, 18, 27, 30], [5, 18, 29, 30], [5, 20, 23, 24], [5, 20, 23, 27], [5, 20, 23, 29], [5, 20, 23, 30], [5, 20, 24, 27], [5, 20, 24, 29], [5, 20, 24, 30], [5, 20, 27, 29], [5, 20, 27, 30], [5, 20, 29, 30], [5, 23, 24, 27], [5, 23, 24, 29], [5, 23, 24, 30], [5, 23, 27, 29]]
def leftK128 : List (List N) := [[5, 23, 27, 30], [5, 23, 29, 30], [5, 24, 27, 29], [5, 24, 27, 30], [5, 24, 29, 30], [5, 27, 29, 30], [6, 9, 10, 12], [6, 9, 10, 15], [6, 9, 10, 17], [6, 9, 10, 18], [6, 9, 10, 20], [6, 9, 10, 23], [6, 9, 10, 24], [6, 9, 10, 27], [6, 9, 10, 29], [6, 9, 10, 30], [6, 9, 12, 15], [6, 9, 12, 17], [6, 9, 12, 18], [6, 9, 12, 20], [6, 9, 12, 23], [6, 9, 12, 24], [6, 9, 12, 27], [6, 9, 12, 29], [6, 9, 12, 30], [6, 9, 15, 17], [6, 9, 15, 18], [6, 9, 15, 20], [6, 9, 15, 23], [6, 9, 15, 24], [6, 9, 15, 27], [6, 9, 15, 29], [6, 9, 15, 30], [6, 9, 17, 18], [6, 9, 17, 20], [6, 9, 17, 23], [6, 9, 17, 24], [6, 9, 17, 27], [6, 9, 17, 29], [6, 9, 17, 30], [6, 9, 18, 20], [6, 9, 18, 23], [6, 9, 18, 24], [6, 9, 18, 27], [6, 9, 18, 29], [6, 9, 18, 30]]
def leftK129 : List (List N) := [[6, 9, 20, 23], [6, 9, 20, 24], [6, 9, 20, 27], [6, 9, 20, 29], [6, 9, 20, 30], [6, 9, 23, 24], [6, 9, 23, 27], [6, 9, 23, 29], [6, 9, 23, 30], [6, 9, 24, 27], [6, 9, 24, 29], [6, 9, 24, 30], [6, 9, 27, 29], [6, 9, 27, 30], [6, 9, 29, 30], [6, 10, 12, 15], [6, 10, 12, 17], [6, 10, 12, 18], [6, 10, 12, 20], [6, 10, 12, 23], [6, 10, 12, 24], [6, 10, 12, 27], [6, 10, 12, 29], [6, 10, 12, 30], [6, 10, 15, 17], [6, 10, 15, 18], [6, 10, 15, 20], [6, 10, 15, 23], [6, 10, 15, 24], [6, 10, 15, 27], [6, 10, 15, 29], [6, 10, 15, 30], [6, 10, 17, 18], [6, 10, 17, 20], [6, 10, 17, 23], [6, 10, 17, 24], [6, 10, 17, 27], [6, 10, 17, 29], [6, 10, 17, 30], [6, 10, 18, 20], [6, 10, 18, 23], [6, 10, 18, 24], [6, 10, 18, 27], [6, 10, 18, 29], [6, 10, 18, 30], [6, 10, 20, 23]]
def leftK130 : List (List N) := [[6, 10, 20, 24], [6, 10, 20, 27], [6, 10, 20, 29], [6, 10, 20, 30], [6, 10, 23, 24], [6, 10, 23, 27], [6, 10, 23, 29], [6, 10, 23, 30], [6, 10, 24, 27], [6, 10, 24, 29], [6, 10, 24, 30], [6, 10, 27, 29], [6, 10, 27, 30], [6, 10, 29, 30], [6, 12, 15, 17], [6, 12, 15, 18], [6, 12, 15, 20], [6, 12, 15, 23], [6, 12, 15, 24], [6, 12, 15, 27], [6, 12, 15, 29], [6, 12, 15, 30], [6, 12, 17, 18], [6, 12, 17, 20], [6, 12, 17, 23], [6, 12, 17, 24], [6, 12, 17, 27], [6, 12, 17, 29], [6, 12, 17, 30], [6, 12, 18, 20], [6, 12, 18, 23], [6, 12, 18, 24], [6, 12, 18, 27], [6, 12, 18, 29], [6, 12, 18, 30], [6, 12, 20, 23], [6, 12, 20, 24], [6, 12, 20, 27], [6, 12, 20, 29], [6, 12, 20, 30], [6, 12, 23, 24], [6, 12, 23, 27], [6, 12, 23, 29], [6, 12, 23, 30], [6, 12, 24, 27], [6, 12, 24, 29]]
def leftK131 : List (List N) := [[6, 12, 24, 30], [6, 12, 27, 29], [6, 12, 27, 30], [6, 12, 29, 30], [6, 15, 17, 18], [6, 15, 17, 20], [6, 15, 17, 23], [6, 15, 17, 24], [6, 15, 17, 27], [6, 15, 17, 29], [6, 15, 17, 30], [6, 15, 18, 20], [6, 15, 18, 23], [6, 15, 18, 24], [6, 15, 18, 27], [6, 15, 18, 29], [6, 15, 18, 30], [6, 15, 20, 23], [6, 15, 20, 24], [6, 15, 20, 27], [6, 15, 20, 29], [6, 15, 20, 30], [6, 15, 23, 24], [6, 15, 23, 27], [6, 15, 23, 29], [6, 15, 23, 30], [6, 15, 24, 27], [6, 15, 24, 29], [6, 15, 24, 30], [6, 15, 27, 29], [6, 15, 27, 30], [6, 15, 29, 30], [6, 17, 18, 20], [6, 17, 18, 23], [6, 17, 18, 24], [6, 17, 18, 27], [6, 17, 18, 29], [6, 17, 18, 30], [6, 17, 20, 23], [6, 17, 20, 24], [6, 17, 20, 27], [6, 17, 20, 29], [6, 17, 20, 30], [6, 17, 23, 24], [6, 17, 23, 27], [6, 17, 23, 29]]
def leftK132 : List (List N) := [[6, 17, 23, 30], [6, 17, 24, 27], [6, 17, 24, 29], [6, 17, 24, 30], [6, 17, 27, 29], [6, 17, 27, 30], [6, 17, 29, 30], [6, 18, 20, 23], [6, 18, 20, 24], [6, 18, 20, 27], [6, 18, 20, 29], [6, 18, 20, 30], [6, 18, 23, 24], [6, 18, 23, 27], [6, 18, 23, 29], [6, 18, 23, 30], [6, 18, 24, 27], [6, 18, 24, 29], [6, 18, 24, 30], [6, 18, 27, 29], [6, 18, 27, 30], [6, 18, 29, 30], [6, 20, 23, 24], [6, 20, 23, 27], [6, 20, 23, 29], [6, 20, 23, 30], [6, 20, 24, 27], [6, 20, 24, 29], [6, 20, 24, 30], [6, 20, 27, 29], [6, 20, 27, 30], [6, 20, 29, 30], [6, 23, 24, 27], [6, 23, 24, 29], [6, 23, 24, 30], [6, 23, 27, 29], [6, 23, 27, 30], [6, 23, 29, 30], [6, 24, 27, 29], [6, 24, 27, 30], [6, 24, 29, 30], [6, 27, 29, 30], [9, 10, 12, 15], [9, 10, 12, 17], [9, 10, 12, 18], [9, 10, 12, 20]]
def leftK133 : List (List N) := [[9, 10, 12, 23], [9, 10, 12, 24], [9, 10, 12, 27], [9, 10, 12, 29], [9, 10, 12, 30], [9, 10, 15, 17], [9, 10, 15, 18], [9, 10, 15, 20], [9, 10, 15, 23], [9, 10, 15, 24], [9, 10, 15, 27], [9, 10, 15, 29], [9, 10, 15, 30], [9, 10, 17, 18], [9, 10, 17, 20], [9, 10, 17, 23], [9, 10, 17, 24], [9, 10, 17, 27], [9, 10, 17, 29], [9, 10, 17, 30], [9, 10, 18, 20], [9, 10, 18, 23], [9, 10, 18, 24], [9, 10, 18, 27], [9, 10, 18, 29], [9, 10, 18, 30], [9, 10, 20, 23], [9, 10, 20, 24], [9, 10, 20, 27], [9, 10, 20, 29], [9, 10, 20, 30], [9, 10, 23, 24], [9, 10, 23, 27], [9, 10, 23, 29], [9, 10, 23, 30], [9, 10, 24, 27], [9, 10, 24, 29], [9, 10, 24, 30], [9, 10, 27, 29], [9, 10, 27, 30], [9, 10, 29, 30], [9, 12, 15, 17], [9, 12, 15, 18], [9, 12, 15, 20], [9, 12, 15, 23], [9, 12, 15, 24]]
def leftK134 : List (List N) := [[9, 12, 15, 27], [9, 12, 15, 29], [9, 12, 15, 30], [9, 12, 17, 18], [9, 12, 17, 20], [9, 12, 17, 23], [9, 12, 17, 24], [9, 12, 17, 27], [9, 12, 17, 29], [9, 12, 17, 30], [9, 12, 18, 20], [9, 12, 18, 23], [9, 12, 18, 24], [9, 12, 18, 27], [9, 12, 18, 29], [9, 12, 18, 30], [9, 12, 20, 23], [9, 12, 20, 24], [9, 12, 20, 27], [9, 12, 20, 29], [9, 12, 20, 30], [9, 12, 23, 24], [9, 12, 23, 27], [9, 12, 23, 29], [9, 12, 23, 30], [9, 12, 24, 27], [9, 12, 24, 29], [9, 12, 24, 30], [9, 12, 27, 29], [9, 12, 27, 30], [9, 12, 29, 30], [9, 15, 17, 18], [9, 15, 17, 20], [9, 15, 17, 23], [9, 15, 17, 24], [9, 15, 17, 27], [9, 15, 17, 29], [9, 15, 17, 30], [9, 15, 18, 20], [9, 15, 18, 23], [9, 15, 18, 24], [9, 15, 18, 27], [9, 15, 18, 29], [9, 15, 18, 30], [9, 15, 20, 23], [9, 15, 20, 24]]
def leftK135 : List (List N) := [[9, 15, 20, 27], [9, 15, 20, 29], [9, 15, 20, 30], [9, 15, 23, 24], [9, 15, 23, 27], [9, 15, 23, 29], [9, 15, 23, 30], [9, 15, 24, 27], [9, 15, 24, 29], [9, 15, 24, 30], [9, 15, 27, 29], [9, 15, 27, 30], [9, 15, 29, 30], [9, 17, 18, 20], [9, 17, 18, 23], [9, 17, 18, 24], [9, 17, 18, 27], [9, 17, 18, 29], [9, 17, 18, 30], [9, 17, 20, 23], [9, 17, 20, 24], [9, 17, 20, 27], [9, 17, 20, 29], [9, 17, 20, 30], [9, 17, 23, 24], [9, 17, 23, 27], [9, 17, 23, 29], [9, 17, 23, 30], [9, 17, 24, 27], [9, 17, 24, 29], [9, 17, 24, 30], [9, 17, 27, 29], [9, 17, 27, 30], [9, 17, 29, 30], [9, 18, 20, 23], [9, 18, 20, 24], [9, 18, 20, 27], [9, 18, 20, 29], [9, 18, 20, 30], [9, 18, 23, 24], [9, 18, 23, 27], [9, 18, 23, 29], [9, 18, 23, 30], [9, 18, 24, 27], [9, 18, 24, 29], [9, 18, 24, 30]]
def leftK136 : List (List N) := [[9, 18, 27, 29], [9, 18, 27, 30], [9, 18, 29, 30], [9, 20, 23, 24], [9, 20, 23, 27], [9, 20, 23, 29], [9, 20, 23, 30], [9, 20, 24, 27], [9, 20, 24, 29], [9, 20, 24, 30], [9, 20, 27, 29], [9, 20, 27, 30], [9, 20, 29, 30], [9, 23, 24, 27], [9, 23, 24, 29], [9, 23, 24, 30], [9, 23, 27, 29], [9, 23, 27, 30], [9, 23, 29, 30], [9, 24, 27, 29], [9, 24, 27, 30], [9, 24, 29, 30], [9, 27, 29, 30], [10, 12, 15, 17], [10, 12, 15, 18], [10, 12, 15, 20], [10, 12, 15, 23], [10, 12, 15, 24], [10, 12, 15, 27], [10, 12, 15, 29], [10, 12, 15, 30], [10, 12, 17, 18], [10, 12, 17, 20], [10, 12, 17, 23], [10, 12, 17, 24], [10, 12, 17, 27], [10, 12, 17, 29], [10, 12, 17, 30], [10, 12, 18, 20], [10, 12, 18, 23], [10, 12, 18, 24], [10, 12, 18, 27], [10, 12, 18, 29], [10, 12, 18, 30], [10, 12, 20, 23], [10, 12, 20, 24]]
def leftK137 : List (List N) := [[10, 12, 20, 27], [10, 12, 20, 29], [10, 12, 20, 30], [10, 12, 23, 24], [10, 12, 23, 27], [10, 12, 23, 29], [10, 12, 23, 30], [10, 12, 24, 27], [10, 12, 24, 29], [10, 12, 24, 30], [10, 12, 27, 29], [10, 12, 27, 30], [10, 12, 29, 30], [10, 15, 17, 18], [10, 15, 17, 20], [10, 15, 17, 23], [10, 15, 17, 24], [10, 15, 17, 27], [10, 15, 17, 29], [10, 15, 17, 30], [10, 15, 18, 20], [10, 15, 18, 23], [10, 15, 18, 24], [10, 15, 18, 27], [10, 15, 18, 29], [10, 15, 18, 30], [10, 15, 20, 23], [10, 15, 20, 24], [10, 15, 20, 27], [10, 15, 20, 29], [10, 15, 20, 30], [10, 15, 23, 24], [10, 15, 23, 27], [10, 15, 23, 29], [10, 15, 23, 30], [10, 15, 24, 27], [10, 15, 24, 29], [10, 15, 24, 30], [10, 15, 27, 29], [10, 15, 27, 30], [10, 15, 29, 30], [10, 17, 18, 20], [10, 17, 18, 23], [10, 17, 18, 24], [10, 17, 18, 27], [10, 17, 18, 29]]
def leftK138 : List (List N) := [[10, 17, 18, 30], [10, 17, 20, 23], [10, 17, 20, 24], [10, 17, 20, 27], [10, 17, 20, 29], [10, 17, 20, 30], [10, 17, 23, 24], [10, 17, 23, 27], [10, 17, 23, 29], [10, 17, 23, 30], [10, 17, 24, 27], [10, 17, 24, 29], [10, 17, 24, 30], [10, 17, 27, 29], [10, 17, 27, 30], [10, 17, 29, 30], [10, 18, 20, 23], [10, 18, 20, 24], [10, 18, 20, 27], [10, 18, 20, 29], [10, 18, 20, 30], [10, 18, 23, 24], [10, 18, 23, 27], [10, 18, 23, 29], [10, 18, 23, 30], [10, 18, 24, 27], [10, 18, 24, 29], [10, 18, 24, 30], [10, 18, 27, 29], [10, 18, 27, 30], [10, 18, 29, 30], [10, 20, 23, 24], [10, 20, 23, 27], [10, 20, 23, 29], [10, 20, 23, 30], [10, 20, 24, 27], [10, 20, 24, 29], [10, 20, 24, 30], [10, 20, 27, 29], [10, 20, 27, 30], [10, 20, 29, 30], [10, 23, 24, 27], [10, 23, 24, 29], [10, 23, 24, 30], [10, 23, 27, 29], [10, 23, 27, 30]]
def leftK139 : List (List N) := [[10, 23, 29, 30], [10, 24, 27, 29], [10, 24, 27, 30], [10, 24, 29, 30], [10, 27, 29, 30], [12, 15, 17, 18], [12, 15, 17, 20], [12, 15, 17, 23], [12, 15, 17, 24], [12, 15, 17, 27], [12, 15, 17, 29], [12, 15, 17, 30], [12, 15, 18, 20], [12, 15, 18, 23], [12, 15, 18, 24], [12, 15, 18, 27], [12, 15, 18, 29], [12, 15, 18, 30], [12, 15, 20, 23], [12, 15, 20, 24], [12, 15, 20, 27], [12, 15, 20, 29], [12, 15, 20, 30], [12, 15, 23, 24], [12, 15, 23, 27], [12, 15, 23, 29], [12, 15, 23, 30], [12, 15, 24, 27], [12, 15, 24, 29], [12, 15, 24, 30], [12, 15, 27, 29], [12, 15, 27, 30], [12, 15, 29, 30], [12, 17, 18, 20], [12, 17, 18, 23], [12, 17, 18, 24], [12, 17, 18, 27], [12, 17, 18, 29], [12, 17, 18, 30], [12, 17, 20, 23], [12, 17, 20, 24], [12, 17, 20, 27], [12, 17, 20, 29], [12, 17, 20, 30], [12, 17, 23, 24], [12, 17, 23, 27]]
def leftK140 : List (List N) := [[12, 17, 23, 29], [12, 17, 23, 30], [12, 17, 24, 27], [12, 17, 24, 29], [12, 17, 24, 30], [12, 17, 27, 29], [12, 17, 27, 30], [12, 17, 29, 30], [12, 18, 20, 23], [12, 18, 20, 24], [12, 18, 20, 27], [12, 18, 20, 29], [12, 18, 20, 30], [12, 18, 23, 24], [12, 18, 23, 27], [12, 18, 23, 29], [12, 18, 23, 30], [12, 18, 24, 27], [12, 18, 24, 29], [12, 18, 24, 30], [12, 18, 27, 29], [12, 18, 27, 30], [12, 18, 29, 30], [12, 20, 23, 24], [12, 20, 23, 27], [12, 20, 23, 29], [12, 20, 23, 30], [12, 20, 24, 27], [12, 20, 24, 29], [12, 20, 24, 30], [12, 20, 27, 29], [12, 20, 27, 30], [12, 20, 29, 30], [12, 23, 24, 27], [12, 23, 24, 29], [12, 23, 24, 30], [12, 23, 27, 29], [12, 23, 27, 30], [12, 23, 29, 30], [12, 24, 27, 29], [12, 24, 27, 30], [12, 24, 29, 30], [12, 27, 29, 30], [15, 17, 18, 20], [15, 17, 18, 23], [15, 17, 18, 24]]
def leftK141 : List (List N) := [[15, 17, 18, 27], [15, 17, 18, 29], [15, 17, 18, 30], [15, 17, 20, 23], [15, 17, 20, 24], [15, 17, 20, 27], [15, 17, 20, 29], [15, 17, 20, 30], [15, 17, 23, 24], [15, 17, 23, 27], [15, 17, 23, 29], [15, 17, 23, 30], [15, 17, 24, 27], [15, 17, 24, 29], [15, 17, 24, 30], [15, 17, 27, 29], [15, 17, 27, 30], [15, 17, 29, 30], [15, 18, 20, 23], [15, 18, 20, 24], [15, 18, 20, 27], [15, 18, 20, 29], [15, 18, 20, 30], [15, 18, 23, 24], [15, 18, 23, 27], [15, 18, 23, 29], [15, 18, 23, 30], [15, 18, 24, 27], [15, 18, 24, 29], [15, 18, 24, 30], [15, 18, 27, 29], [15, 18, 27, 30], [15, 18, 29, 30], [15, 20, 23, 24], [15, 20, 23, 27], [15, 20, 23, 29], [15, 20, 23, 30], [15, 20, 24, 27], [15, 20, 24, 29], [15, 20, 24, 30], [15, 20, 27, 29], [15, 20, 27, 30], [15, 20, 29, 30], [15, 23, 24, 27], [15, 23, 24, 29], [15, 23, 24, 30]]
def leftK142 : List (List N) := [[15, 23, 27, 29], [15, 23, 27, 30], [15, 23, 29, 30], [15, 24, 27, 29], [15, 24, 27, 30], [15, 24, 29, 30], [15, 27, 29, 30], [17, 18, 20, 23], [17, 18, 20, 24], [17, 18, 20, 27], [17, 18, 20, 29], [17, 18, 20, 30], [17, 18, 23, 24], [17, 18, 23, 27], [17, 18, 23, 29], [17, 18, 23, 30], [17, 18, 24, 27], [17, 18, 24, 29], [17, 18, 24, 30], [17, 18, 27, 29], [17, 18, 27, 30], [17, 18, 29, 30], [17, 20, 23, 24], [17, 20, 23, 27], [17, 20, 23, 29], [17, 20, 23, 30], [17, 20, 24, 27], [17, 20, 24, 29], [17, 20, 24, 30], [17, 20, 27, 29], [17, 20, 27, 30], [17, 20, 29, 30], [17, 23, 24, 27], [17, 23, 24, 29], [17, 23, 24, 30], [17, 23, 27, 29], [17, 23, 27, 30], [17, 23, 29, 30], [17, 24, 27, 29], [17, 24, 27, 30], [17, 24, 29, 30], [17, 27, 29, 30], [18, 20, 23, 24], [18, 20, 23, 27], [18, 20, 23, 29], [18, 20, 23, 30]]
def leftK143 : List (List N) := [[18, 20, 24, 27], [18, 20, 24, 29], [18, 20, 24, 30], [18, 20, 27, 29], [18, 20, 27, 30], [18, 20, 29, 30], [18, 23, 24, 27], [18, 23, 24, 29], [18, 23, 24, 30], [18, 23, 27, 29], [18, 23, 27, 30], [18, 23, 29, 30], [18, 24, 27, 29], [18, 24, 27, 30], [18, 24, 29, 30], [18, 27, 29, 30], [20, 23, 24, 27], [20, 23, 24, 29], [20, 23, 24, 30], [20, 23, 27, 29], [20, 23, 27, 30], [20, 23, 29, 30], [20, 24, 27, 29], [20, 24, 27, 30], [20, 24, 29, 30], [20, 27, 29, 30], [23, 24, 27, 29], [23, 24, 27, 30], [23, 24, 29, 30], [23, 27, 29, 30], [24, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK1 : pool 1 false 4 = (leftK114 ++ leftK115 ++ leftK116 ++ leftK117 ++ leftK118 ++ leftK119 ++ leftK120 ++ leftK121 ++ leftK122 ++ leftK123 ++ leftK124 ++ leftK125 ++ leftK126 ++ leftK127 ++ leftK128 ++ leftK129 ++ leftK130 ++ leftK131 ++ leftK132 ++ leftK133 ++ leftK134 ++ leftK135 ++ leftK136 ++ leftK137 ++ leftK138 ++ leftK139 ++ leftK140 ++ leftK141 ++ leftK142 ++ leftK143) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK1 : pool 1 true 3 = rightK1 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso1.all (fun t => decide (Rule 1 t)) := by decide +kernel
def clues0 := refs25 460 36 0x1e1e361e371f1f361e1e1e183018183119193018181831373131313731313731303630303036303030363031300006000001070100060000071f07071f07071f0707061e06061e0606061e060607060101190119010119010100001800180000001800000100001e1800310701013006000000390001c10011e10041004000300468381000014e08181c0c1800000404070039840601000004070404040704040704040306030603030303060306000260818181c1c18181818181c180410041004040404100404000c0000000c00000c000018041023002b868015c2c011e0e00010f000084800041000000000000800010d0000848000410000068680000006800680068686868681e000109000086000bc2c00d21a004709060000004109018181818180a00010a000b8512031203120303031212030302c000208484848484804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso1 (grid leftK0 rightK0) clues0 := fromIndex treeOK (by decide +kernel)
def clues1 := refs25 460 49 0x704003d890016c5800ba1400170b0003820001c18000a0800000c0000000c060000820300000000000140002080c0c0c0c0c0400388680808181808081818080808182c00ea120e1a0e1a0e1a0e1a0e0e0e1a0e0c002e848487848484878484878484828000a0a1a1a1e1e1a1a1e1a1a1a1a0612061206120606060606021a0612021a06020e02020e0202020e0226001a84802c4146c04040400a904002085800043400021200010401010101010200004340002120001041b1b00800241004046c6c6c046c04041000010e000085000ac2c941c1c1c060061060017850000410005a0a00010a000b8512839283929292838383838382c0002084a4a4a4a4a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso1 (grid leftK1 rightK0) clues1 := fromIndex treeOK (by decide +kernel)
def clues2 := refs25 460 41 0x704003d890016c5800ba1400170b000382000141c01b60a00d5040025848380000c612009105003382802dc5c02e22c001b06000482038080808380808380800300000003000000030000850011616015d0a000382800dc7400123a000d05000000010008c1c0002080202020202040000850000000000808080000000028000e0a00371d00048e80034141818180400230700008203838383838100002140c0c0c0c0e0e0e0c0c0c0c0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso1 (grid leftK2 rightK0) clues2 := fromIndex treeOK (by decide +kernel)
def clues3 := refs25 460 54 0x1220a005f0900008200000000000100002080c0e0c02020202020700008203030303030100002080e0e0e0e0e04000d8300024101c0404041c04041c0400180000001800000018000428000504021806060606070707060606060000000001010109802842c00161600930500008880004240002080404040404040000870000424000208004b041802020202181802180202050015410009a0e3464343430040025830c0d0040006083034303030303406000282242518240d19190d0d0d0d190d0d0d0c180c0c180c0c180c0c0c24190d07000561400310448484a4a48484848484a48324a32324a32324a3232323048480c000042c000216006f0c000085000642c0036129c00001485a7271800800220a6060010000822718181818180140002089c9c9c9c9c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso1 (grid leftK3 rightK0) clues3 := fromIndex treeOK (by decide +kernel)
def clues4 := refs25 460 48 0x1e82801242400021600250b0000830014410008a0e000104301818181818028000428002e146030603030603030603030300b0000821818181818010000e0a00a5080055820c8180400020e00011300008480004100c0c0c0c0c0800010e00008480004100c0c0c0c640c0c64640c64646464641c002d0d19191b1b19191b1b1919191b05800c424646402000106314949314931314931313149311b33331b331b1b1b1b1b1b1949331b49191b3119191931191912800642525252d2d25252d25252524cd2ccccd2ccccd2ccccccc2a00010d000085001bc3000de1400290d00068327a798a7a798a7989898a79882c002a1462000000822798989898988140002089e9e9e9e9e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso1 (grid leftK4 rightK0) clues4 := fromIndex treeOK (by decide +kernel)
def clues5 := refs25 460 37 0x3d05002484800042c004a16000106002882001141c011e1262000000850005c28640000790931000029c2401cee4000705001b8e8000c80008e2c0093070017848006c14015a0a6232010018820c0c804000208303030303004000082188c8c988c8c988c8c8c180c0c180c0c0c180c0c0c8c0c8c8c8c8c868000a08606260303030303232320900008218181818180100002086060606062626260606060306030306232326030303062626262621a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso1 (grid leftK5 rightK0) clues5 := fromIndex treeOK (by decide +kernel)
def clues6 := refs25 460 38 0xe0a00371d00048e8003414c0c0c004002307000082189898989881000021404040460606060626262606060600d0001820404010402020e020e02020e020201101a050d010202190401020101010d010d07c01120a404074447040447040404068746874686868687468683464683834343864343464706470646464646470643464144444141414144414141404100814040408041004104040440000828000438004216004f0f005d850007420001e1a4c4c104c1010104c104c4c100b0000848000410989898989808008b0c00238a8003c340062281004040403000a828004c10000208040401000082040104010401010101c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso1 (grid leftK6 rightK0) clues6 := fromIndex treeOK (by decide +kernel)
def clues7 := refs25 460 44 0x404040401800841010101010060045160b110b110b0b0b0b110b0a100a100a100a100a0a0a0b0a0b0010c2c102810140601e707101010101111111010101004100410050b05040a0404050b050b050b050505050f8007c14017e0c3a080100178a000042c00021401b70a000086800042400020808083a083a3a3a080808083a3a3a3a3a0f006387820104008006e0a00d10a080208010000410280820102808081008200820202020201e0001040202020a0a0a0a0a038011c142008200400890c08080a0a08080a08080808040a040a040404040a09800ac4010080200211000009080004140002080400000b8502000000208040408080404080404040408080808080f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso1 (grid leftK7 rightK0) clues7 := fromIndex treeOK (by decide +kernel)
def clues8 := refs25 460 42 0x22400010a0006858013414017e1200070900068714140514141405140505050502c0002120001042828282828020022c30008e2a000f0d00188a0000c1000360e01470900db85001dc28005620141001001a83000bc28000242008f0a000b85002342801a612008905004082002141410082004003506000082040104020202020201c000208140410081404040804100410101010100f00008201010505050505018000a0a1010141410101410101010081408140808080814080804040808040408040404041004100424
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso1 (grid leftK8 rightK0) clues8 := fromIndex treeOK (by decide +kernel)
def clues9 := refs25 460 41 0x10b00ae8a800343800622800270c007185a8192819192819192828024000208343434a0a0a0a0a00700008b0003c38002a0a0015040000820d0d0d00800361200110c32321a32321a1a1a1a321a1a0580004240002080a646464646405001082002fc18015608005d04004b83000044c0002120001040505050505020000434000212000104000b820e0e0e0e02828e028282828e0e0e0283800420800090400008b1aa6a69a9a9a9aa69a9a9a26261a261a1a261a1a1a1a9a0e26260e1a8e8e9a0e0e0e0e9a9a8e9a8e8e8e8e8e8e1a1a0e0e0e0e0e1a0e0e0e8dc000214989898989a9a9a989898980a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso1 (grid leftK9 rightK0) clues9 := fromIndex treeOK (by decide +kernel)
def clues10 := refs25 460 47 0x3144070c802007b050064870022414c8c80200d10a014e85190d1900800020864683834343864343464646464640d007d8599191a1a19191a19191919028005620383401001088000048400020a0001041a000005c2801fa1434343838343438343434340a0000868056454002218003d08001685800641400260a00bd0a5252008000424000208383838a4a4a4a4a40700008b0003c38002a0a0015040000820e0e0e00800361200110c34341c34341c1c1c1c341c1c058000424000208686868686804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso1 (grid leftK10 rightK0) clues10 := fromIndex treeOK (by decide +kernel)
def clues11 := refs25 460 41 0x104001f82000fc1870c8020079060000820d0d0d0d0e0e0e0e0e020000a083464386868383838386838383834343838343438343434346464341a001e850d191a0e0d0d0e190d0d024018622002314343200800844000024200010500008219000002e14680000008201000100000c000c0000000c0000000019191a1a19191a191919191a1a1a1a1a07c000608067878ac7ca87878a8787c7834ac3434ac3434acac343430a8a830303030a8a830a8a8acaca8a8a8a8a8a8ac30a8047c0404047c047c7c04040078007800000078780078787c7c7878787878787c00780000340430000030000404043404345e000082801dc1814140c040001040042820181804001a0c0a1206020028828184828580c000208005d050000820181858585858581800060c12121616121212121216120a160a160a160a0a0a0a0a0612061206120606060606060a0a23
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso1 (grid leftK11 rightK0) clues11 := fromIndex treeOK (by decide +kernel)
def clues12 := refs25 460 59 0x1441800660c004b060020828d8d80400a20c3636010001830d999a8e998d8d998d8d8e998d8e9a9a8e9a8e8e8e8e8e8e8d99998d998d8d8d8d8d8d8d8e8e8940002080019050000822d19999a9a99999999999a999a9a9a9a9a84001860ae6b6010002822d2d2d808014608b4b6b4b6b6e6b6e6b6b6e6b6b6b4b4e4b4100000822d2d2d2d2d010000208b6b6010000833939b92d2d2d2d2dadad824000208e4e4e4e4e40400008239b980400020cb4b4e4b4e6b6b6e4b4b4b4e4e4e4e4e6e6e6110000860002c1400120a008d0800008780004240002080000000000040000868000424000208b8b8b800003000300000300000003030303030120001823a2e3a00800820abce8010052832f2f3b2f3b2f2f3b2f2f02400020a0001045e5c5c5e5e5c5c5e5c5c5c5c5c0600004117979797978080001050000823b3a3a3b3b3a3a3b3a3a3a3a3a030000208b8b8ecbce8b8bce8b8b8b8ececececec0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso1 (grid leftK12 rightK0) clues12 := fromIndex treeOK (by decide +kernel)
def clues13 := refs25 460 48 0x860002c1400120a008d0800008780004240002080404040404040000868000424000208040434043404043404040434343434340f0026840009c14f80000410a0003848000484f0f8f004002f08000082000641400020878787c7c78787878787c787c7c7c7c7c0f0026840009c15580000410a000384800048551595004002f080000820006414000208a8a8acaca8a8a8a8a8aca8acacacacac0f0026840009c14140000410a00038480004840c140c04002f08000082000641400020806060a0a06060606060a060a0a0a0a0a0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso1 (grid leftK13 rightK0) clues13 := fromIndex treeOK (by decide +kernel)
def clues14 := refs25 460 54 0x9a100027051d000010428000e120001211b1d1b01000bc200002080019050000820d8d8e8e8d8d8d8d8d8e8d8e8e8e8e8e83c000218000b05000482802342000021e000109005e84800043400021200bd090100000cc2801860a32020100028200000080801460800020002023202320202320202000030001000008200000000000100002080202010000830c0c8c000000000080808240002083030303030040000820c8c80400020c000030003202023000000030303030323232110000860002c1400120a008d0800008780004240002080808080808040000868000424000208080838083808083808080838383838380f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso1 (grid leftK14 rightK0) clues14 := fromIndex treeOK (by decide +kernel)
def clues15 := refs25 460 41 0x40404020001820d010d00800820a0834010052830101010102020e020e02020e0202034013a160804040808040408070000820d0d0d0d0202020202020027e163834343838343438070000820e020d01020d0101010e0e0e0e0e03400921400270502000010428000e1200012100020001000bc200002080019050000820000010100000000000100010101010103c009a100027051a000010428000e12000121181a1801000bc2000020800190500008202818281818d818d8181818d818181818c0c0d0d0c0c0c0c0c0d0c0d0d0d0d0d07c00060842427646724242724246426a766a766a766a6a6a6a6a6672667266726666666636666a3a6636366636363a663616464616461616161616161242421242121212121206120a160612061206060a120606426a1666120636060a0a0a3a0a3a5d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso1 (grid leftK15 rightK0) clues15 := fromIndex treeOK (by decide +kernel)
def clues16 := refs25 460 51 0x434020628002704270900803a4140066100003050008820002414000608124e12120300008580004240002084e4e4e4e4e04000086001145800c60812000027878011c28003e0c00150500008504818481848184818181818182c000208121212121204000087803fc500002100001040b000004c38001e0816525252161616521652160a0000858000424000208525252525204000086001145800c60816000027878011c28003e0c00150500008505828582858285828282828282c000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso1 (grid leftK16 rightK0) clues16 := fromIndex treeOK (by decide +kernel)
def clues17 := refs25 460 52 0x26840009c142c0000410a0003848000484242c2404002f08003c8a00344280c00000105003b83028281808000208008504030300800341814240c040051050309050b01800041000ba0a00010403030b0b0b0b0b030000c18cccc24242c2c24242424242c24142c142c142c14141414140c240c240c240c0c0c0c0c0c14144a01491f002082a880000922400190a001082003a414002a146600000082a899a89999810000208a2a2a2a2a204001089000045800260c00010a1b1b1b010004410000a0836666636663636663636090000858000424000208666666666604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso1 (grid leftK17 rightK0) clues17 := fromIndex treeOK (by decide +kernel)
def clues18 := refs25 460 43 0x5546c009216a600000f8e000241401c610a6a66aa6a6a66a6a6aa60900008480004114d4d4d4d4c0800010c00008b002942c00021400d5080002821a8e8e808017e0c000107000085804142c00a20c00330600258300104146c6c020051061b1b008000c186cccd474cc6c6ccc6c6c74cc6c74d4d474d47474747474746ccccc6ccc6c6c6c6c6c6c6c74744a00b916001f888009c14d40000410a0003848000484ccd4cc04002f08000082000641400020866666a6a66666666666a666a6a6a6a6a0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso1 (grid leftK18 rightK0) clues18 := fromIndex treeOK (by decide +kernel)
def clues19 := refs25 460 48 0x10101010000c1004046c0c64040c0c6404040c0404046404642201b90901013d0101800041404f40404029f095f5d5f5d5d755d755d5d5d755d5d5d5d3d3d573f553d3f553d3d3d1b571b1b57571b571b1b1b5555575755555755555519555519555519551919195519033f03033f3f03033f0303238000c117d7ddd7ddc08008f07000282000341d7574020001045f5d5d5d5d5d028000411ddd5d57d7d7d7d7c0e000d077575008000411ddd5d5d5d5d40a0001045d5d775f755d5d755d5f5d777777777707800043000160a000905004684000043c000212000104030303030302000043400021200010403031b031b03031b0303031b1b1b1b1b07800ac40fcf40200211000009080004140002087a00000b851f8000002087a7a7e7e7a7a7e7a7a7a7a7e7e7e7e7e0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso1 (grid leftK19 rightK0) clues19 := fromIndex treeOK (by decide +kernel)
def clues20 := refs25 460 51 0xac415d54020021100000908000414000208aa00000b852b8000002080a0aaaaaaeaeaaaaaeaaaaaaaaaeaeaeaeae110000860034c24011a1000010d000085003442800021200010b006985000c41000560800530505030503031b031b0303031b058000c10141474147408008f07000282000341c0c0000e70a05000000410746c6c14141414140e000d071b1b008000410746c6c6c6c6c0a00010403031d051b03031b0305031d1d1d1d1d07800ac400c040200211000009080004140002080200000b8501800000208020206060202060202020206060606060f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso1 (grid leftK20 rightK0) clues20 := fromIndex treeOK (by decide +kernel)
def clues21 := refs25 460 37 0x2b101b190080084400002420001050000820c800002e1436000000820e8282828e020202020c8c8d8d8c8c8d8c8c8c8c8d8d8d8d8d860000a080a8282820a0a0a0a820a08808080088008800808080a080a0a3a0a3a0a0a3a0a0a08083808380808083808080a2c0068850eacacac8e8e8eac8e8e8e2c2c2c2c0e0e2c0e0e0e0e8e05802e614b080b28282b080808008000d83800dc7400123a000d05404040010008c1c0002088282828282040000852020202020a0a0a0202020028000e0a00371d00048e8003415616160040023070000822cacacacac810000214b0b0b0b0b2b2b2b0b0b0b00a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso1 (grid leftK21 rightK0) clues21 := fromIndex treeOK (by decide +kernel)
def clues22 := refs25 460 35 0x1c14006e3a00091d00068282020200800460e000104050505050502000042802ba14000705001b8e8002474001a0a38383802001183800041074747474740800010a005c858f00000e020c80818c0001000e0e0e0e0e8e8e8e0e0e0e0c8c8d8d8c8c8d8c8c8c8c0c0d0d0c0c0c0c0c0c0d0c8c0202020202828282020202008081818080818080808000010100000000000001008001818e828d81818d818281010e020d0102020d0101018100000c000c8080808c0000001c800e6140021080013870002430009e0a0001040000820600000720a00010a000a850f060606060f060f0f06060280002083c3c3c3c3c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso1 (grid leftK22 rightK0) clues22 := fromIndex treeOK (by decide +kernel)
def clues23 := refs25 460 52 0x18858017c2c00921601e1170010830005411200000110b000d82241b242400c00020890909090900400b9850033c2c008a08789c486c3c3c3c9c07006984800841090f002001d064e544e364e243c3c242424243c2424241e241e241e1e1e1e241e0c8006c1cf0f150f150f0f150f0f0f13951395139393939513938d93938d8d8d8d938d8d83e00010c0005828002414011a1000010f000084800041078787878780800010d00008480004107878d878d87878d8787878d8d8d8d8d81e0003040039830005c50000e083e000036820f80000020800010900008206800006e0c00010a0009850f868686868f86868f868240002083e3e3e3e3e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso1 (grid leftK23 rightK0) clues23 := fromIndex treeOK (by decide +kernel)
def clues24 := refs25 460 48 0x1a84801cc1000be2801db1a0006831b9ba49b80c000208926e92926e04000084800041125252525240801730a00558e8f928f928f928f928f8f8f928f8f9ea792a7928480006126e9e9e6e9e6e6e9e6e6e6e9e6e4a7a7a4a7a4a4a4a4a4a4a170001849e9eaa9eaa9e9eaa9e9e9ea7aaa7aaa7aaa7a7a7a7a7854000218000b05000482802342000021e000109005e84800043400021200bd091f00000cc2801860a6e3e010002820f0f0f8080146083c3e3c3e3e6e3e6e3e3e6e3e3e3c3c6c3c100000820f0f0f0f0f0100002083e3e010000831b1b9b0f0f0f0f0f8f8f8240002086c6c6c6c6c040000821b9b80400020c3c3c6c3c6e3e3e6c3c3c3c6c6c6c6c6e6e6e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso1 (grid leftK24 rightK0) clues24 := fromIndex treeOK (by decide +kernel)
def clues25 := refs25 460 41 0x3c000062820030c1001b60a00a304371f371f1f371f1f1e1e361e058027c8c028a426c3c6e3e3e6c3c3c3c08000d83800dc7400123a000d051e1e1e010008c1c0002083e3e3e3e3e040000850f0f0f0f0f8f8f8f0f0f0f028000e0a00371d00048e8003414d8d8d8040023070000821b9b9b9b9b8100002146c6c6c6c6e6e6e6c6c6c6c0a000f85001543800021a000109000082070707070701000321400110c20200e0e200e0e0e20200e050000424000208404040404004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso1 (grid leftK25 rightK0) clues25 := fromIndex treeOK (by decide +kernel)
def clues26 := refs25 460 42 0x9030309030303090303030301600dd0426000035c1098980202950e42424444424242424244422644262c3e2c263e26262624423c2a242a243c24243c3c3e3e3c3c3c3c3c3c3e243c142c2c141414142c141414122a12122a12122a12120c42261424120c123c25006646401161200012100db850044c2c0236161c0000bd84090909008009e082600001b82090a8a8b8b8a8a8a8a8a8b8a0a0b0b0a0a0b0b0a0a0a0a85800024224282602008a840a89898a8989898180036081824242c2c26262a242428242c2c2c2c2e2e2e2c2c14000082801dc18383830040001040042820606004001a0c1c2418020028828609070a00c000208005d0500008206060a0a0a0a0a01800060c24242828242424242428241c281c281c281c1c1c1c1c1824182418241818181818181c1c23
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso1 (grid leftK26 rightK0) clues26 := fromIndex treeOK (by decide +kernel)
def clues27 := refs25 460 46 0x6a0a00ab05008a86800042c00022800bf090018848007428000a085624562424565656242409000082159595959581000021800451600318209000009e1e00470a000f8300054140002142418241824182418181818180b0000820909090909010005a24007b050000858035450000e12000d0e2e2e142e2e2e14142e1414140580004240002085c5c5c5c5c04000086001145800c60828000027878011c28003e0c0015050000850a070a070a070a070707070702c000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso1 (grid leftK27 rightK0) clues27 := fromIndex treeOK (by decide +kernel)
def clues28 := refs25 460 43 0x13420004e0a28000020850001c2400024224282402001784001e45001a2141800000082801dc18383830040001040042820606004001a0c1c2418020028828609070a00c000208005d0500008206060a0a0a0a0a01800060c24242828242424242428241c281c281c281c1c1c1c1c1824182418241818181818181c1c23001586001643001220c005705000084800bc2800061400130b0000822b1e1e1e1e1e01400020878acacacacac05000082121928191c251919251c19190f25250f0f0f0f250f2525282528252525252528250f2506061c0606061c1c061c06031203060f03030f06030612060612060606120606030603031919030303190319191c191c19191919191c190319030f03030f0303030f030303031e1e2b1e2b1b40002084848a048a004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso1 (grid leftK28 rightK0) clues28 := fromIndex treeOK (by decide +kernel)
def clues29 := refs25 460 57 0x10400408200214143c344c04003506000082098689878787878781c0002082a1a261e2a1a1a1e1a261a26262626260f00008206868a8a8a8a8a818000a0a9826262a2a26262a262626261e2a1e2a1e1e1e1e2a1e1e1a1a1e1e1a1a1e1a1a1a1a261a261a25005682b2a6804006208989a010000822626262626010000208ca9a9aca9a9aca9a9a98c89898c8989898c898989a989a9a9a9a9a1a0002823232b22626262626a6a6824000208c8c8c8c8c8040000821292b232323232b2b2b23232322632262632a6a6b226262632b2b2b2b287000020c001505000183000a414ac94f4f494f494949410001f05000a8292959280800460c7a7a4a867a567a4a4a7a4a564a7a4a5686865686565656565656190000821e9e804000208867a867a867a7a7a0700008221a1a1a1a1810007a0a004909000085800942c00020c00510400228380004107818181818180a00010a000b850f030f03030f03030f03030302c0002083c3c3c3c3c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso1 (grid leftK29 rightK0) clues29 := fromIndex treeOK (by decide +kernel)
def clues30 := refs25 460 56 0x52525252018029415a948020001070000822c3529292c29292c292c292c292929292904000c20c000304585870585870028000411616161616008000106000082382938292c352c29352929293538353835383535353535058000208e0e0e0e0e0040045860011c54001e1a003114383232320180054140026080001043232008000410e0c8e0c8e0c8c8c80e000104383838383802000f41400921200010b001285800041800a20800450700008212060606060601400021400170a240c240c0c240c0c240c0c0c058000410909090909008008b0c00238a8003c34006228a094949403000a828004c10000208949401000082282528252825252501c000208a0a0a0a0a004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso1 (grid leftK30 rightK0) clues30 := fromIndex treeOK (by decide +kernel)
def clues31 := refs25 460 46 0x3363001711600aa858006c24035a1e01310400c486005dc284c00004509001189801cc2000d610000108000082800e41000621200910c0005820995098989898981800c6140001060000820000c1000060a4848484848787806000682151e121215121201800960c54545402000082002341401020c78487802000082000541108f108f108f108f0f0f0f0f09108f0a890a890f090902a00010442424242018006c1000420800090400008b21adada1a1a1a1ada1a1a12d2d212d21212d21212121a1152d2d15219595a115151515a1a195a195959595959521211515151515211515158dc000214b4b4b4b4b6b6b6b4b4b4b40a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso1 (grid leftK31 rightK0) clues31 := fromIndex treeOK (by decide +kernel)
def clues32 := refs25 460 49 0x10c00228b0018c10a80000590a011388004a42c00021401310900a3858010434008216002708011386000645400320a001305007e852e2e0040002120001045c5c5c5c5c02000041800020800030400018292121212121e1e018001a085478484854484806002583002f450f090f004000104000a821e211e211e211e1e1e1e1e12211e151215121e1212050012a1000290400008b0003c38002a0a00150400008215151500800361200110c42422a42422a2a2a2a422a2a058000424000208848484848404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso1 (grid leftK32 rightK0) clues32 := fromIndex treeOK (by decide +kernel)
def clues33 := refs25 460 52 0x86001145800c60884000027878011c28003e0c001505000085211e211e211e211e1e1e1e1e02c0002088484848484040045860011c54001e1a003114130d0d0d0180054140026080001040d0d0080004104c344c344c3434340e000104131313131302000f41400921200010b001285800041800a2080045070000820f838383838381400021400170a1f071f07071f07071f0707070580004107c7c7c7c7c08008b0c00238a8003c34006228564a4a4a03000a828004c100002084a4a01000082159295929592929281c000208565656565604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso1 (grid leftK33 rightK0) clues33 := fromIndex treeOK (by decide +kernel)
def clues34 := refs25 460 53 0xc000056828f838040062080e0000cc8500004107c1c1c7c1c1c7c1c1c18781818781818187818181c181c1c1c1c1c340005041e1f1e060606060707070480004107878787878080001041e1e1e1e1f1f1f1e1e1e1e061e06061f07071e0606061f1f1f1f1f0d000f41400921200010b0012858015c2003462854000000850005c284800015f0900db850022c30008e2a000f0d00188a0603030300c002a0a00130400008203030040002080c180c180c0c0c060008870029414903002000107000082091206060906060906090609060606060604000c20c00030412122a12122a0280004104848484848080001060000821506150609120906120606061215121512151212121212058000208545454545404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso1 (grid leftK34 rightK0) clues34 := fromIndex treeOK (by decide +kernel)
def clues35 := refs25 460 46 0x11618004715000786800c45090787878060015050009820000410787802000104241e241e241e1e1e038000410909090909008002f0c0030820005c1400b6161e1e010000850072c283c3c8404000d06210f008001c103c3c843c843c0a00010b0000848000410343484848484840c000504130d0f0d0d250d0d250d0480374104c3c540400db0543434545434345434343432745272d3f27273f2d27273d3d3f3f3d3d3f3d3d3d25433d2b3d25253d252b253d25152d2d152d1515151515150d4327153d0d0f25130d132b13132b1313132b13130d130f27270f2729800ac403c340200211000009080004140002081a00000b85078000002081a1a1e1e1a1a1e1a1a1a1a1e1e1e1e1e0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso1 (grid leftK35 rightK0) clues35 := fromIndex treeOK (by decide +kernel)
def clues36 := refs25 460 43 0xb44800660e002707000085802fc28003e10000d05152f2f2f1515152f151504800042c0002120001042f2f2f2f2f020022c30008e2a000f0d00188a0000c1000360e01470900db85001dc280056202a2601001a83000bc28000242008f0a000b85002342801a61200890500408200214143c344c04003506000082098689878787878781c0002082a1a261e2a1a1a1e1a261a26262626260f00008206868a8a8a8a8a818000a0a26262a2a26262a262626261e2a1e2a1e1e1e1e2a1e1e1a1a1e1e1a1a1e1a1a1a1a261a261a24
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso1 (grid leftK36 rightK0) clues36 := fromIndex treeOK (by decide +kernel)
def clues37 := refs25 460 50 0x5e18000904005382800ac2c000210000106001183000b42c006e08ae7a7a7a7a7a7a7a0700008480004101c1cf4f55cf55cf55d5cf4f4f55d5d5d5d5c2200050407073333330733330707073307071f07071f0709006e4241c941c347c341c347c1c1c341c180003041f1f4b1f0d0d390d390d390d0d390d0d250d0d250980004114d4c9495449544954544949494cd44cce52ce4cd2ccccccd2d452d452d452d2d2d2c7d2d2c7c4a0003056b53536b018000c10001a0ea6000000822cb8acacb8acacacb8acaca9aca9a9a9a9a9844008e12b20000008235b5acacacacac81800060cd6e2d6e20300008238a9b8a9acb5a9a9b5aca9a9b5b5b5b5b5840000208e2e2e2e2e204000086001145800c60872000027878011c28003e0c0015050000851c999c999c999c999999999982c000208727272727204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso1 (grid leftK37 rightK0) clues37 := fromIndex treeOK (by decide +kernel)
def clues38 := refs25 460 49 0x3d05002484800042c004a16000106002882001141c0002081a1a1a1a1a0400898b069286869286869286868682801ce1400010c00228b0018c114400004f0f0023850007c18002a0a00010a514b514b514b514b4b4b4b4b05800041145454545440800211200008b0004c180002144a4a4a02000882000141094f4f494f49494f494941200010b0000848000410f4f4f4f4f408000104003b85ae80000ee0e002b0c0000848009420005a160003085d5d435d5d5d4343435d434343434343078000424000208bababababa04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso1 (grid leftK38 rightK0) clues38 := fromIndex treeOK (by decide +kernel)
def clues39 := refs25 460 51 0x129280400020c001505000183000a41494ac94f4f494f49494941200850a252b25010008c18011a144a867a567a4a4a7a4a564a7a4a0c008885005344800561a00011600fd85800042803b60800110400028215a1a195a19595a1959582400020e00010b0027850022434008e2a000f0d00188a219e9e9e80c002a0a0013040000821e9e804000208867a867a867a7a7a0700008221a1a1a1a1810007a0a004909000085800942c00020c0051040022838000410ac4c4c4c4c4c0a00010a000b8515899589899589899589898982c000208565656565604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso1 (grid leftK39 rightK0) clues39 := fromIndex treeOK (by decide +kernel)
def clues40 := refs25 460 50 0x2180045160031820680000ae1600470e000f8300054140002141a1a0e1a0e1a0e1a0e0e0e0e0e0c0017850000c1494343494060003040006838680000020826562626562626265626261a261a1a1a1a1a11002384898000002084a4a262626262606000183159295808011e14561a561a264a1a1a4a261a1a0b000082159595959581000021800451600318212800009e1e00470a000f8300054140002144a3e4a3e4a3e4a3e3e3e3e3e0b0000821292929292810000e0a00371d00048e80034151919180400230700008223a3a3a3a38100002148c8c8c8c8e8e8e8c8c8c8c0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso1 (grid leftK40 rightK0) clues40 := fromIndex treeOK (by decide +kernel)
def clues41 := refs25 460 29 0x5424245626262654242424240b00e082a389232323090923230200382088e8e8e0200e182232f23232fa3a3af23232315afafaf959595af9595952f2f2f2f15152f15151515952323232323a3a3a3232323099589899589899589898915090915090909150fc00160c001709001b8e8002474001a0abcbcbc0200118380004117d7d7d7d7c0800010a5e5e5e5e5f5f5f5e5e5e5e050001c14006e3a00091d00068289090900800460e000104131313131302000042800ee1454545454565656545454540c540c243e1a0e3c180c0c3e4a3e4a3e4a3e3e3e3e3c483c483c3c3c3c3c483c3e3c24242424262626242424241a561a264a1a1a4a261a18541824482418244818181a180e1a0e1a0e1a0e0e0e0e0c180c180c0c0c0c0c180c0e0c0c3c0c0c3e0e0e0e3c0c0c0c0c72
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso1 (grid leftK41 rightK0) clues41 := fromIndex treeOK (by decide +kernel)
def clues42 := refs25 460 36 0x382800dc7400123a000d052a2a2a010008c1c000208565656565604000085251c251515151515959595151515034002e16002f14000786000c45129292928060001090000822525252500c00020a707094707094050000822a1c1c1c1c1c01400e21600150c0045849f00000261600191554540080004240002087ca8a8a8a8a80500008218272418181b18241b18242724242427242424272418240413100404070410070404070707071b071b1b070707131307070707071307071b070404040418180418040404101004040404041004041804181b1818181b1818181b1804181f1f2a1f2a1f1f2a1f1f2a1f1f1f1f1f1b00006084c4c9c4c9c4c4c9c4c4c9c40904040904010
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso1 (grid leftK42 rightK0) clues42 := fromIndex treeOK (by decide +kernel)
def clues43 := refs25 460 59 0x2441400be120001041010101010020000410585c5844444444440e00010416161616160200004105c5c5c5c5c08001b060004820b8888888b88888b88880b0808080b0808080b0808850000a082c2c2c2c2e2e2e2c2c2c2c2020202022222211000082000fc10007e0c96c201003c830000411252525252d2d2d2d2c100005046149614b63634b4b4b4b634b4b4b49494b4b49494b494949496161490d80004118d25858d2d25252d85252585858585841e00010461616363616163616161616363636363078000418000208000304000182a7a7a7a7a7b3b3818001a08aace9e9eaa9e9e060025832aaaaa808000208aa0000008233a7b3aab6b6aaaaaaaa8240002080015046d676d676d676d67676767674f6d67554f554f674f4f0a8000411b5b5b5b5b408000704003d890016c5800ba1400170b0003820001c18000a0860606c6060606c060000821b18181818180140002086c6c6c6c6c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso1 (grid leftK43 rightK0) clues43 := fromIndex treeOK (by decide +kernel)
def clues44 := refs25 460 52 0x3820018c10b8a0020001080000821420201420141414141402400020e000104282e28282e46462e462e2e2e2e2e0680034190101190101011901011900a11900a100b8a100a0b8a100a02e00010446404040404002800041020202119191919180e0001160007870005414002a08000104080808010006c240022184040104040101010104010100b000084800041038383880808080800e0001160007870005414002a080001040e0e0e010006c240022184c4c1c4c4c1c1c1c1c4c1c1c0b0000848000410989898989808000704003d890016c5800ba1400170b0003820001c18000a0890909c9090909c060000822724242424240140002089c9c9c9c9c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso1 (grid leftK44 rightK0) clues44 := fromIndex treeOK (by decide +kernel)
def clues45 := refs25 460 37 0x704504a484a484e4848484e48480580364114129400401b70a6c6c6e6e6c6c6c6c6c6e6c626862686262626268626260666060606660606660486c6250604e486048544a6048506e6850685650505650504e6c6654664e4e4e544e54545656545454545454564e5427002cc64011612001716003b86242500400362400350b4a00001442000a20c00330600258300104152120020051064848008000c19818181812181892981212181212129812129898929892929292929292181812181212121212121212928520079060000823130313131313101800ae0a00470500278230800006e08c0c6c6cacac6c6c6c6c6cac4c4c8c8c4c4c8c8c4c4c4c616000090b1b0b0b1b0b0b0b03031313030303030303130848003608c0c0c8c8c2c2c6c0c0c4c0c8c8c8c8cacacac8c813
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece45 : Segment leftIds iso1 (grid leftK45 rightK0) clues45 := fromIndex treeOK (by decide +kernel)
def clues46 := refs25 460 49 0x33050033828056c30008a18006f0a001486800b4119d81819c06000114005e8533800000208cecececece04001089000045800260c00010a484848010004410000a0890c0c090c09090c09090090000858000424000208c0c0c0c0c004003789b131004007e1a000b0f6a000010c10005a1600d3166a6a008000424000208d4d4d4d4d404001089000045800260c00010a4a4a4a010004410000a0894c4c494c49494c49494090000858000424000208c4c4c4c4c404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece46 : Segment leftIds iso1 (grid leftK46 rightK0) clues46 := fromIndex treeOK (by decide +kernel)
def clues47 := refs25 460 47 0x1441800660c004b06002082a42400400a20c909001000183243031253024243024242530242531312531252525252525243030243024242424242424252509401722c003f11001382b1000008214000709000090b03130008005e10000104000c828000411818189898181818181898189898989881e008b0c00238a8003c34006228005d0b001686800d410008a1c9c00000083000541400060c002905544e66664e664e4e4e040007c14002a0a9ca89c0200118333332736332a33272733272a2733272a36362a362a2a2a2a2a2a064000208cccc01000082363336333633333301c000208d8d8d8d8d804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece47 : Segment leftIds iso1 (grid leftK47 rightK0) clues47 := fromIndex treeOK (by decide +kernel)
def clues48 := refs25 460 48 0x61000018c1000ca0cc2c201002f8a0080c4c00260c003d0566666661666102800a41d840000010900008230b0b0b0b0810030a1c00210466666666018011459b5cdb5cdb5b5b5b5cdb5b1c9b1c9b1c9b1c9b1b1b1b5b02c00450a6c666766018048c15c9c9c9c9cdcdcdc9c9c9c999c999c99db59d99b199999db59db59db59d9d9d9d99b1984400211200008b0004c180002149c9c9c020008820001411399999399939399939381200010b000084800041199999999980800850d001d870003c14002e0ce8e8e8d8e8d805000c8ab6363600800021200010474746c6c6c6c6c030000424000208e8e8e8e8e804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece48 : Segment leftIds iso1 (grid leftK48 rightK0) clues48 := fromIndex treeOK (by decide +kernel)
def clues49 := refs25 460 50 0x1393802000106000a828000c1800520a9ca89ccccc9ccc9c9c9c09004285272a2700800460c008d0a4e6c6654664e4e664e544e664e060044428029a24001d1400008b0004c18000214a8a8a802000882000141151b1b151b15151b15150120001070000858013c2801121a004715000786800c451b19999980600150500098200004119998020001046c666c666c666666038000411b1b1b1b1b008000704003d890016c5800ba1400170b0003820001c18000a0862626e6262626e060000821b98989898988140002086e6e6e6e6e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece49 : Segment leftIds iso1 (grid leftK49 rightK0) clues49 := fromIndex treeOK (by decide +kernel)
def clues50 := refs25 460 53 0x9292920200008b0003c38002a0a00150400008224a4a480800361200110c6161496161494949496149490580004240002089e9e9ec2c2c2c2c20700008b0003c38002a0a00150400008227a7a780800361200110c67674f67674f4f4f4f674f4f058000424000208cecececece040048828017c240002086060606060040000821b1b9b189898989881c0002086c6c6c6c6c040000821b9b9b9b9b81000360c0009043731313137313137313036303030363030303630310a0001410d8d8d8d8dcdcdcd8d8d8d8c0c0c0c0c4c4c422000704003d890016c5800ba1400170b0003820001c18000a08c0c0ccc0c0c0cc06000082333030303030014000208cccccccccc04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece50 : Segment leftIds iso1 (grid leftK50 rightK0) clues50 := fromIndex treeOK (by decide +kernel)
def clues51 := refs25 460 54 0xc0c0c0040001160007870005414002a08000104303030010006c24002218909090609090606060609060600c007f891b1b1b00800022c000f0e000a8280054100002086c6c6c02000d848004431393938d93938d8d8d8d938d8d818004b110002828018c113920020001080000822430302430242424242402400020e000104484e48484e66664e664e4e4e4e4e0680034198181998181819981819981219981218139218121392181202e00010466606060606002800041199999999980800070500478425a5a580800b20c001b080005829ca5804009e1e00430b4b4b4b4b01800042400020896969696030000829c9ca59c9ca5814000208727272727204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece51 : Segment leftIds iso1 (grid leftK51 rightK0) clues51 := fromIndex treeOK (by decide +kernel)
def clues52 := refs25 460 50 0xe0a00890a55000005410003a14008b043f555501000dc40005a16aaaa010000848000410fd55555555540a0001043f3f553f553f3f553f3f553f3f3f3f3f078001c10c4242424c4c42424c4c4dcc4c4c4dcc4242001b10d494f4949494f49494f49314f493149373149313731493109272109210f09090f09090f27270f270f0f0f0f0f0f0f0f0f370f0f0f370f370f371c0000c109c9d3c9d3c9c9d3c9c9d3c852484852484200003062f2929292f020000c1000060a5282820200008217979797949494949482000060a5e8e8e0200008214979797979781400321482528e8252525e52825e52828e8282828e8282828e82521600008223a0a0a0a0a08140002088e8e8e8e8e04001089000045800260c00010a090909010004410000a0812424212421212421212090000858000424000208424242424204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece52 : Segment leftIds iso1 (grid leftK52 rightK0) clues52 := fromIndex treeOK (by decide +kernel)
def clues53 := refs25 460 43 0x844800022c0013060000850787878080022080005040f27270f270f0f270f0f04800042c0002120001042727272727020001c1000f624005b16002e850005c2c007e1a9e00001883003f42d3c000001044f4f4f4f018000c193d2525253d240a00dd0461000037411858c0200dd046d6d6f6f6d6d6f6d6d6d6d6369636963696363636363496d635149554b614f4961676161616761616167614961516f695151575169575151555557575555575555554f6d67554f554f55674f4f554f4b514b514b512a000ac412d240200211000009080004140002089200000b8525800000208929296969292969292929296969696960f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece53 : Segment leftIds iso1 (grid leftK53 rightK0) clues53 := fromIndex treeOK (by decide +kernel)
def clues54 := refs25 460 45 0x6911002b838012c14007a08d6c6c6d6d604002a82800b4558c0000e7156b6b008000424000208969696d6d6d6d6d60700008b000343c003a0c00a5090068850004430014a1200010a005d850000410007e08003f064b6100801e4180002089292929296969696960800028224b0a5b1b1a5a5a5a5b1a5a5a5a4a4a5a5a4a4a5a4a4a4a4b0b0a4868007a1492c2c696929296c29292090061888008c518d84020021100000908000414000208c200000b8531800000208c2c2c6c6c2c2c6c2c2c2c2c6c6c6c6c60f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece54 : Segment leftIds iso1 (grid leftK54 rightK0) clues54 := fromIndex treeOK (by decide +kernel)
def clues55 := refs25 460 51 0x430008a2c00630455000016428044e2001290b000085004c424029214024f06001a84bab6ba808004220000705002284000fc18005a16da0000e68ababa8040002120001047575757575020000418000208000304000182a7a7a7a7a7b3b3818001a08aace9e9eaa9e9e06002583002f4519d3d9c04000104000a8233b6b3b6b3b6b3b3b3b3b3a7b6b3aaa7aaa7b3a7a7850012a1000290400008b0003c38002a0a0015040000822aaaaa80800361200110c6d6d556d6d555555556d5555058000424000208dadadadada04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece55 : Segment leftIds iso1 (grid leftK55 rightK0) clues55 := fromIndex treeOK (by decide +kernel)
def clues56 := refs25 460 49 0x10c00228b0018c11b400004d100022850023428000214006b056d676d676d676d030000411b5b5b5b5b408000704003d890016c5800ba1400170b0003820001c18000a08c2c2cec2c2c2ce0600008233b0b0b0b0b0814000208cecececece04001089000045800260c00010a313131010004410000a0862929262926262926262090000858000424000208929292929204001089000045800260c00010a373737010004410000a086e9e9e6e9e6e6e9e6e6e0900008580004240002089e9e9e9e9e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece56 : Segment leftIds iso1 (grid leftK56 rightK0) clues56 := fromIndex treeOK (by decide +kernel)
def clues57 := refs25 460 44 0x18327a4a4a4a78100006080003054961610100004113d3d3d3d2525252524100003054f6767010000411253d3d3d3d3c0a00190a616761490180adc1d85259d8525253d25853d2414000104010c8233800000208cecececece04000382800dc7400123a000d05707070010008c1c000208e2e2e2e2e2040000850068428000e0a00371d00048e8003415d9d9d8040023070000823bbbbbbbbb81000021400d10a004882b0b3b080800f608ececececeeeeeeecececece0e0e0e0e2e2e2e0e0e0e0c2cec2c2c2cec2c2cec2c0ccc0c0c0ccc0c0c0ccc0c2c0e0ece0e0e2eee2e0ece0e0ceeeeeeececececeeececcecececccecccecccccccceccc2e2e2e2c2c2c2c2c2e2c0e0e0e0c0c0e0e0c0c0c0c264
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece57 : Segment leftIds iso1 (grid leftK57 rightK0) clues57 := fromIndex treeOK (by decide +kernel)
def clues58 := refs25 460 32 0x49676149494f49614f4948666048604e4860484e4849483066603049373148363030374f4f374f3737373737364e4e36363636364e363637363149493149313131313130484830303030304830303130303630303137313130363030302e002342802ba14000705001b8e8002474001a0ac0c0c002001183800041185858585840800010a6060606061616160606060050001c14006e3a00091d000682b3333300800460e000104676767676702000042880f8e081409880814098808081999999999d9d9d999999982e000b050003831310101c101c10101c101002800160a000106502026202020262020262020263e26263e26263e260a000341c0006087c7cac7cac7c7cac7c7c7c70a07070a07070a0707070a0aca0a0a0aca0a0ac1e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece58 : Segment leftIds iso1 (grid leftK58 rightK0) clues58 := fromIndex treeOK (by decide +kernel)
def clues59 := refs25 460 57 0x10c0141850012c1004ea0e4000000087809bc3c00022002710f00f18200764184088400400150c222200801641800260a0007060026830011410000212000104101010010003c3c4040884040404088401000010a00ae851d26004013e1600130b003786000343000460c74000021851d1d26008000208987498987404000084800041131313131300800b50d0001821c101c00800820a44700100528311111d111d11111d111102400020a000104222020222220202220202020200600004108888888888080001050000821d1c1c1d1d1c1c1d1c1c1c1c1c030000208404074447040447040404074747474740f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece59 : Segment leftIds iso1 (grid leftK59 rightK0) clues59 := fromIndex treeOK (by decide +kernel)
def clues60 := refs25 460 42 0x8080800400030438203801001041488e00200a50600de8380a0460030a140001050000821c1c1d1d1c1c1d1c1c1c1c1c02c03121440407444704044704040400a00558e9114111411141114111111141111202914291404800061274a4a474a47474a4747474a474508080508050505050505017000184a0202c202c20202c202020292c292c292c2929292929054000218000b05000482802342000021a00010a006885000043400021200010422223a223a22223a2222223a3a3a3a3a07800ac4088800200211000009080004140002084000000b8511000000208404044444040444040404044444444440f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece60 : Segment leftIds iso1 (grid leftK60 rightK0) clues60 := fromIndex treeOK (by decide +kernel)
def clues61 := refs25 460 50 0x5620747001001088000048400020a00010438000005c28e80000010438383a3a38383a383838383a3a3a3a3a07806a444033a2201730800b4830053c4000720a01a110008982004241802e614002106000284000bc1c00460c005d08002a84000042000020a0023040009868b160b0b0b0b0b16160b02400021200750b26262626018029414f89802000107000082161f13131613131613161316131313131304000c20c0003042c2c442c2c44028000410b0b0b0b0b00800010600008222132213161f16131f1313131f221f221f221f1f1f1f1f058000208888888888804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece61 : Segment leftIds iso1 (grid leftK61 rightK0) clues61 := fromIndex treeOK (by decide +kernel)
def clues62 := refs25 460 47 0x2d222d00800821a003d0b00288322000002a14002d0b001585ad2d222d2d222d222222024002a1400e70a5a0000004109898989969696969681000a5053e2600806546cb0f802006106442c2c01001fc1403461600010600008222132213161f16131f1313131f221f221f221f1f1f1f1f05800020888888888880400168696161717161617171616161702c006212585801000083222e2e222e22222e2222222e221723231723171717171717162e23172e161722161616221616094003212b8b8bcbcb8b8bcb8b8b8b88cbc8c8cbc8c8cbc8c8c8c15000086001145800c60858000027878011c28003e0c00150500008516131613161316131313131302c000208585858585804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece62 : Segment leftIds iso1 (grid leftK62 rightK0) clues62 := fromIndex treeOK (by decide +kernel)
def clues63 := refs25 460 48 0x1e82801242400021600250b0000830014410008a0e00010444442c2c2c2c2c030023c50b110b0b110b0b110b0b0b014005d1700228b0018c111000004f0f0023850007c18002a0a00010a443e443e443e443e3e3e3e3e058000411111111111008000704003d890016c5800ba1400170b0003820001c18000a0820202c2020202c060000820b08080808080140002081414142c2c2c2c2c0700008b0003c38002a0a00150400008205050500800361200110c22220a22220a0a0a0a220a0a058000424000208444444444404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece63 : Segment leftIds iso1 (grid leftK63 rightK0) clues63 := fromIndex treeOK (by decide +kernel)
def clues64 := refs25 460 52 0x141414010000458001e1c001505000a82000041050505004001b0900088616160a16160a0a0a0a160a0a02c0002120001042c2c2c2c2c020001c1000f624005b16002e850005c2c000e08000706000282070404040701001fa161c000000820707070707010000e08007b12002d8b0017428002e160007040003830001410a0a0b8a0a0a0b80c0001042e2828282828028000410b8b8b8b8b808000104001f82000fc18288002007906000082040404040505050505020000a08401040144444141414144414141410101414101014101010104040101b0000821104101105040405100404101010101003c000208404044444040444040404044444444440f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece64 : Segment leftIds iso1 (grid leftK64 rightK0) clues64 := fromIndex treeOK (by decide +kernel)
def clues65 := refs25 460 63 0x41800020800030400018287070707071313018001a08284c1c1c281c1c060025830a0a0a008000208280000008207130a16160a0a0a0a0200112141c584c281c281c4c1c1c0900358216131613161316018000208585858585804000382001ec4800b62c005d0a000b858001c10000e0c000504202026202020260300004109880808080800a000104111111112626262626040000420003214005f090024820002c3000460c2200000082088888808000208222246224622464622220900008580004240002082e2e2e4646464646070000840008c1400261400510617000005428005e142e000000820b96968b8b8b8b8b81c00020a2e5a2e2e0300008580004240002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece65 : Segment leftIds iso1 (grid leftK65 rightK0) clues65 := fromIndex treeOK (by decide +kernel)
def clues66 := refs25 460 43 0x1c1000f624005b16002e850005c2c000e0800070600028208888b8888888b8180262122e000100848b0808088b8888880b08080802c01ba085000005c82141400401b60a5c2c2c2e2c22525222520900b882171700403260a8c8c8c8c8e8e8e8c8c8c8c8080808082828280808080528e8252525e52825e52508c8050805c5080505c505250208c8020522e22502c20202e5e5e2e5e3c000382800dc7400123a000d05101010010008c1c0002082222222222040000850808080808888888080808028000e0a00371d00048e8003414585858040023070000820b8b8b8b8b8100002142c2c2c2c2e2e2e2c2c2c2c0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece66 : Segment leftIds iso1 (grid leftK66 rightK0) clues66 := fromIndex treeOK (by decide +kernel)
def clues67 := refs25 460 56 0x48828017c240002082020202020040000820b0b8b088888888881c0002082c2c2c2c2c040000820b8b8b8b8b81000360c0009041711111117111117111016101010161010101610110a0001410585858585c5c5c5858585840404040444444220003065751515157020000c1000060aa2d2d2020000822babababa8a8a8a8a882000060aaedede0200008228ababababab814003214d2a2ded2a2a2aea2d2aea2d2ded2d2d2ded2d2d2ded2a21600008237b4b4b4b4b4814000208dedededede04000086001145800c60876000027878011c28003e0c0015050000851d9a9d9a9d9a9d9a9a9a9a9a82c000208767676767604001182002f41c00022c0041050012878005c1400160c00370459404040404040400380004240002088080b280b280b2b2808080b2b2b2b2b20f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece67 : Segment leftIds iso1 (grid leftK67 rightK0) clues67 := fromIndex treeOK (by decide +kernel)
def clues68 := refs25 460 43 0x505050500c0042087620762076202020145044201420142044141476146a766a766a766a6a6a6a14444414141414144414146a1414146a142f0066861aa9a69d9a9d9aa69a9a9126a691269126a69111111a91058025e14a650a650a6a6505050080014820000458001e1c001505000a82000041040404004001b0900088614140814140808080814080802c0002120001042828282828020000430008a2c00630453000013c3c008e14001f06000a8280004294d354d354d354d353535353416000104535353535302000ac41150c0200211000009080004140002088600000b852280000020886868a8a86868a868686868a8a8a8a8a0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece68 : Segment leftIds iso1 (grid leftK68 rightK0) clues68 := fromIndex treeOK (by decide +kernel)
def clues69 := refs25 460 42 0x460800a70700008b0010414004a1e0017050005830007c1519191919180800150a460000004157d197d1918080001041616165f5f5f5f5f038000458001e1c001505000a82000041058580200d10a0008860029424b8b80200010900008217171717170100092085cba5c5cbaba5cba5c5c5c86b6ba8a86868ab6868658b6b658b6b658b658585886582c5c5c2c2c2c2c5c2c2c2c86868a8a86868a868686285858282828282858282886282c8a2c2c8a8a2c2c2c2c28585c2c28282c2c5828288a28288628288686868662000e830008c51756c020021100000908000414000208b600000b852e800000208b6b6babab6b6bab6b6b6b6bababababa0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece69 : Segment leftIds iso1 (grid leftK69 rightK0) clues69 := fromIndex treeOK (by decide +kernel)
def clues70 := refs25 460 43 0x1c1000c6085c50010000840000410a10100a100a0a0a0a0a0120001070000821417141417232317231717171717034001a0c80808c8080808c80808c80508c8050805c5080505c508050170000822320202020200140002088c8c8c8c8c04000086001145800c60820000027878011c28003e0c0015050000850500002760801350500008208080808080100056202c2801001088000048400020a00010414000005c285800000104141616161616028018c24000a0a58585c5c58585c58585858445044504450444444444410584420102814401c10404c4040404c4040404c401040205c5020202c20502c202028282c2c28282c2828281c584c281c281c284c1c1c281c1420142014201414141410404414101014144010101410101c1010101c106c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece70 : Segment leftIds iso1 (grid leftK70 rightK0) clues70 := fromIndex treeOK (by decide +kernel)
def clues71 := refs25 460 50 0x218000116018785000042805de080011040002821420201420141420141402400020e00ff170000860000458047e1400010a010f820004410000a085c8c8c5c8c5c5c8c5c5c090000838012c58000a0a007b12002d8b0017428002e160007040003830001411010119010101180c0001044640404040400280004111919191918080003061610101016020000c1000060a205050020000820b0b0b0b080808080802000060a2c5c5c02000082080b0b0b0b0b01400321450205c5020202c20502c20505c5050505c5050505c5020160000821714141414140140002085c5c5c5c5c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece71 : Segment leftIds iso1 (grid leftK71 rightK0) clues71 := fromIndex treeOK (by decide +kernel)
def clues72 := refs25 460 46 0x21800451600318214000009e1e00470a000f8300054140002145044504450445044444444440b00008214141414140100056205c5801001088000048400020a0001042c000005c28b8000001042c2c2e2e2c2c2e2c2c2c2c2e2e2e2e2e07802dc5c00d21e00bb11000b85801242001660a002311002485000141400c608aca001000084000041141a1a141a1414141414012000107000082282b28282b37372b372b2b2b2b2b034001a0cd0d0dcd0d0d0dcd0d0dcd0a0dcd0a0d0aca0d0a0aca0d0a017000082373434343434014000208dcdcdcdcdc04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece72 : Segment leftIds iso1 (grid leftK72 rightK0) clues72 := fromIndex treeOK (by decide +kernel)
def clues73 := refs25 460 54 0x420c0005086868008002c1800e21600130c001883000541800120ed0d0d002001483b20000002120001046464646464020067c29c9b9c80400410d001e858003c14007608000105726e00800b42c00021600011400738539000000208e4e4e4e4e4040003820018c115940020001080000822834342834282828282802400020e00010450565050566e6e566e5656565656068003419b9a141b9a141a15941a1415941a1401c002d08000082373434343434014000208dcdcdcdcdc04003886b4343535343435353434343502c00ea12dce8dce8dce8dce8dcdcdce8dc0c002e84b83b3838383b38383b3838028000a0ae8e8ecece8e8ece8e8e8e8d4e0d4e0d4e0d4d4d4d4d4d0e8d4e0d0e8d4d0dcd0d0dcd0d0d0dcd026
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece73 : Segment leftIds iso1 (grid leftK73 rightK0) clues73 := fromIndex treeOK (by decide +kernel)
def clues74 := refs25 460 46 0x42240001160009830000429414140040011040002822834342834282834282802400020e00ff17001089000045800260c00010a565656010004410000a08acdcdcacdcacacdcacac090000838012c58000a0a007b12002d8b0017428002e160007040003830001411a1a1b9a1a1a1b80c0001046e6868686868028000411b9b9b9b9b808008b0c00238a8003c340062287468686803000a828004c100002086868010000821d1a1d1a1d1a1a1a01c000208747474747404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece74 : Segment leftIds iso1 (grid leftK74 rightK0) clues74 := fromIndex treeOK (by decide +kernel)
def clues75 := refs25 460 55 0xf41400921200010b001285800041800a20800450700008232262626262601400021400170a644c644c4c644c4c644c4c4c058000411919191919008008b0c00238a8003c34006228d0c4c4c403000a828004c10000208c4c401000082343134313431313101c000208d0d0d0d0d004001e82801242400021600250b0000830014410008a0e0001044a3232323232028000428002e149464946464946464946464640b0000822525252525010007a0a004909000085800942c00020c0051040022838000411a949494949480a00010a000b8535293529293529293529292902c000208d4d4d4d4d404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece75 : Segment leftIds iso1 (grid leftK75 rightK0) clues75 := fromIndex treeOK (by decide +kernel)
def clues76 := refs25 460 59 0x41001020800850534323801000d4180002086470686868686806004e851d191c1a1d19191a191c1902800020864647474747474060002829d1d1c1c1d1c1c1c1c1a1d1a1d1a1a1a1a1d1a1a19191a1a19191a191919191c191c1908800720e004909000085800942c00020c005104002283800041140e0e0e0e0e00a00010a000b851c281c1c281c1c281c1c1c0280096169400000083000541400060c002905504a62624a624a4a4a040007c14002a0a94a094020011833131253431283125253125282531252834342834282828282828064000208c4c401000082343134313431313101c000208d0d0d0d0d004000382801e42401021200250d0001828017c20009a14001f044d3b00800442c0036089a769a9a030000821da6a6a6a6a6814000208767676767604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece76 : Segment leftIds iso1 (grid leftK76 rightK0) clues76 := fromIndex treeOK (by decide +kernel)
def clues77 := refs25 460 50 0x9c9c020003053f27273f018000c10001a0e4e0000008216a29696a2969696a2969693969393939393844008e125a000000821f9f969696969681800060c7e8a7e8a030000822293a293969f93939f9693939f9f9f9f9f8400002088a8a8a8a8a04001089000045800260c00010a00bc8380014108c2c2c040161060000858000424000208b082b0b0824646464646090016828004438004e1c8200001a83800042400321400130b0000822c20a0a0a0a081400020882b0b0b0b0b0050000821a1a1a05a0a0ac20ac020003e0a742274167416464616461616161616687468746868681668746816681616681e000d8214a62926292626262629262611a62611919191a611a61a29261d261a1a261a1d1a119a08949488948888888888888594918891858585888588889d0e80002085252a452a404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece77 : Segment leftIds iso1 (grid leftK77 rightK0) clues77 := fromIndex treeOK (by decide +kernel)
def clues78 := refs25 460 53 0x211200008b0004c1800021422222202000882000141044a4a444a44444a444441200010b0000848000410a4a4a4a4a408008b0c00238a8003c34006228a498989803000a828004c10000208989801000082292629262926262601c000208cacacacaa4a4a4a4a4080000840019c1400a218000106000082b4b2b280800ae1600190a69000000450014614d20000008234b4b4b4b4810007a0a004909000085800942c00020c00510400228380004119535353535340a00010a000b8532a6b2a6a6b2a6a6b2a6a6a682c000208cacacacaca04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece78 : Segment leftIds iso1 (grid leftK78 rightK0) clues78 := fromIndex treeOK (by decide +kernel)
def clues79 := refs25 460 40 0xd687a9000017608a498a402005982353232b22c2c2c2c2cacacac2c2c2c29b8a9acb5a9a9b5aca9a938292c352c292c35292929a926a9a6a9a6a98ac037e08d4c8d40200e1823838383838b8b8b83838382638262c32a9a6b229262632b5b2b5b2b586c000e0a00371d0001900011c5801260e002f09000d82802b4159534020031044c4d008000411313131313008000104654d4d654d4d654d4d4c644c4c644c4c4c644c4c4d4c4d4d4d4d4d0d0001411313131313535340c0047164c644c4c654d4d644c4c4c050002c18002e1200371d00048e80034159191900400230700008232b2b2b2b2810000214c8c8c8c8cacacac8c8c8c80a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece79 : Segment leftIds iso1 (grid leftK79 rightK0) clues79 := fromIndex treeOK (by decide +kernel)
def clues80 := refs25 460 49 0x2b106f6d00800844000024200010500008236800002e14de0000008236b6b7b7b6b6b7b6b6b6b6b7b7b7b7b783c008608ee00001b8e800ec11dc0000250f0000833bb8383bb8383b818000228e0000000823bb838383838014000208eeeeeeeeee040045860011c54001e1a0031146a6464640180054140026080001046464008000411a991a991a99191900e0001046a6a6a6a6a02000ac41d5cc020021100000908000414000208e600000b853a800000208e6e6eaeae6e6eae6e6e6e6eaeaeaeaea0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece80 : Segment leftIds iso1 (grid leftK80 rightK0) clues80 := fromIndex treeOK (by decide +kernel)
def clues81 := refs25 460 33 0x8b0468626f62626d62626d6d6d6d0580cdc1149494949cdcdd5d5cdcdd5cdcdcdcd91a991a991919191a99191b5b5bdbdb5b5bdb5b5b589a189a18989898989a189b589a9d5a9a9d5d5a9a9d5a9a9b5cdbdd5b5b5bdb5cdb5a1cda1cdcdcda1cda1a1a1b5a191bd9191bdbd9191919189a191a8c000a5056a5200800041c000208b0d4a4a4b0a4a4b0a4b0a4b0a4a4a4a4a4100030830000c116161c16161c00a0001045858585858020000418000208e0a4e0a4b0d4b0a4d4a4a4a4d4e0d4e0d4e0d4d4d4d4d4160000823838383838010004224000116000983000042801260e0005044c343401001ec1800021600010900008219192626262626018000a08d0d0d4d4d0d0d4d0d0d0d098d498a4c89898c8a49898c4c4c8c8c4c4c8c4c4c494d0c4a0c49494c494a094c49474a4a474a474747474747464d09874c4646894706470a07070a0707070a07070647068989868986868686868647068746464686864706468646494646494646b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece81 : Segment leftIds iso1 (grid leftK81 rightK0) clues81 := fromIndex treeOK (by decide +kernel)
def clues82 := refs25 460 44 0x158832310040042200001210000828000411880000170a64000000411898991918989918989898991919191901e00010c00228b0018c116000004b06003a898007c18002a0a00010a5258525852585252525252050009c4000921200010b001285800041800a20800450700008238382c2c2c2c2c018011e28b0e0b0b0e0b0b0e0b0b0b00a002e8b801145800c608e0000027878011c28003e0c00150500008538353835383538353535353502c000208e0e0e0e0e004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece82 : Segment leftIds iso1 (grid leftK82 rightK0) clues82 := fromIndex treeOK (by decide +kernel)
def clues83 := refs25 460 51 0x844800022c0013060000851d1d1d0080022080005043a52523a523a3a523a3a04800042400021400770a4c4c008000c159131319006000304000683a6000000208a4d4a4a4d4a4a4a4d4a4a498a4989898989811002384a9000000208c8c8a4a4a4a4a4060001833235323500c00020898d498a4c89898c8a49898c8c8c8c8c80f003b85000ac41a9a0020021100000908000414000208d000000b8535000000208d0d0d4d4d0d0d4d0d0d0d0d4d4d4d4d40f0026840009c15100000410a000384800048509110804002f080000820006414000208848488888484848484888488888888880f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece83 : Segment leftIds iso1 (grid leftK83 rightK0) clues83 := fromIndex treeOK (by decide +kernel)
def clues84 := refs25 460 48 0x26840009c15b80000410a0003848000485b1b9b004002f080000820006414000208d8d8dcdcd8d8d8d8d8dcd8dcdcdcdcdc0f0000860002c1400120a008d080000878000424000208b4b4b4b4b4040000868000424000208b4b4e4b4e4b4b4e4b4b4b4e4e4e4e4e40f0000860002c1400120a008d08000087800042400020878787878780400008680004240002087878a878a87878a8787878a8a8a8a8a80f0000860002c1400120a008d080000878000424000208b8b8b8b8b8040000868000424000208b8b8e8b8e8b8b8e8b8b8b8e8e8e8e8e80f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece84 : Segment leftIds iso1 (grid leftK84 rightK0) clues84 := fromIndex treeOK (by decide +kernel)
def clues85 := refs25 460 56 0x860002c1400120a008d08000085800042c00f2160001090000858046c2cf0f8f958f958f8f958f8f8f816000105003b831f1f1e0080002080085043c3c008003418f908f0040051053c423e4401800041000ba0a0001043c3c4444444444030000c190909111109090909091108f910f910f910f8f8f8f8f8f108f108f108f0f0f0f0f0f0f8f8460051060019830012c1800820aa8a8010028832a2a00400060ca8d8dcacd8a8a8d8a8a8acd8a8acdcdcacdcacacacacacaca8d8d8a8d8a8a8a8a8a8a8a8acac25000082000641400020846424642427242724242427242424242d8d8dcdcd8d8d8d8d8dcd8dcdcdcdcdc1f00018211919d919d810011e0e0005040006839090804000208464242424242050000821d9c9c919191919181c001a0e7272010000821d9c9c9c9c9c814000208424276467242427242464276767676760f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece85 : Segment leftIds iso1 (grid leftK85 rightK0) clues85 := fromIndex treeOK (by decide +kernel)
def clues86 := refs25 460 54 0x16d6c0200330a0002820025418004e1c002f06002085000ac30005216b6b68a02000882a2a2804000208b68a8a8a8a8a050000822dadadadad8100042240001160009830000428545454040011040002820a96968a968a8a968a8a8240002160001090000821696969696810001e088e000055828004c34004e1c8e000014868007c2c00461c8e8e010000822f23af23a3af23a3af2f23a3a3a3a3838000208bcbcbcbcbc04001089000045800260c00010a171717010004410000a082e5e5e2e5e2e2e5e2e2e0900008580004240002085e5e5e5e5e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece86 : Segment leftIds iso1 (grid leftK86 rightK0) clues86 := fromIndex treeOK (by decide +kernel)
def clues87 := refs25 460 47 0xaa12121210a814009a0888882e2a882a84060023828b8ba2008004a08b8b45eb85e5eb85e5eb8b85e5e5ab4b45a5a5a5ab4b45a84b4b888b48484b48484885a842e5e5e2e5e2e2e2e2e2e2e2a5a5a2a5a2a2a2a2a2a848488888484842a8484882a842a5a5e2e49001f888009c15700000410a000384800048569716804002f080000820006414000208e6e6b4b4b8b8b4b4b4b4b4b8b4b8b8b8b8b811003b850029c10001e0c002d0b003984000a41400260a002b0c7373736f01800a41dbc0000010900008239b7b7b7b7b7814000208e6e6e6e6e604000086001145800c608d2000027878011c28003e0c00150500008534b1b4b1b4b1b4b1b1b1b1b182c000208d2d2d2d2d204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece87 : Segment leftIds iso1 (grid leftK87 rightK0) clues87 := fromIndex treeOK (by decide +kernel)
def clues88 := refs25 460 47 0x3c11c400004b13000e85001b42c00761aececece2ece2ece2e2e2ece20b001483b8800000212000104767171717171028000411d9d9d9d9d80800010c00228b0018c11ac00004f0f0023850007c18002a0a00010a00e082806f414000208d6d6d6d6d6040026840009c15d00000410a0003848000485c9d1c804002f080000820006414000208e8e8e8e8e80400688536363180801220acadcdccac6dcc6d8c6c60900458232b2b700800d208e4e4e8e8e4e4e4e4e4e8e4cad6cad6cad6cacacacacac6d2c6d2c6d2c6c6c6c6d8d8dcdcd8d8d8c6d8d8dcc6d8d6e8d6d6d6e8d6e8e8d6d6d2e4d2e4d2d2d2e4e4d2d8e4dce8d8e4d8e4d8d8dcd2d8c6d2cad652
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece88 : Segment leftIds iso1 (grid leftK88 rightK0) clues88 := fromIndex treeOK (by decide +kernel)
def clues89 := refs25 460 45 0x10c0005828002414011a1000010f0000848068c2400021a00010900d184ad80002361200cd0c5c5b5a5d5d775f755d5d755d5f5c5c765e745c5e5e745c5c5d5c0c802241571700200dd047473725e5e5e5e5f5f5f5e5e5e5e5b5b5d5d5b5b5d0a0036415d1d00200dd045a5a5a765e735b5d725a5c5a7676767677777776767676737375757373750e803141001860800db0500518239adb9adadb9adadad2d392d02c013e46e4e6e4020000823939393939010000208e6e601000083392d39adadb92d2d2d3939393939b9b983c00360e00371d00048e8003415696968040023070000822dadadadad810000214b4b4b4b4b6b6b6b4b4b4b40a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece89 : Segment leftIds iso1 (grid leftK89 rightK0) clues89 := fromIndex treeOK (by decide +kernel)
def clues90 := refs25 460 42 0xe0a00371d00048e8003415c9c9c80400230700008239b9b9b9b9810000214b8b8b8e4e4e4e4e6e6e6e4e4e4e40d0001823a2e3a00800820abce8010052832f2f3b2f3b2f2f3b2f2f02400020a0001045e5c5c5e5e5c5c5e5c5c5c5c5c0600004117979797978080001050000823b3a3a3b3b3a3a3b3a3a3a3a3a0300002087c787c7878a878a8787878a878787878b8b8ecbce8b8bce8b8b8b8ececececec1f0001821e211f221e211e211e1e1f211e1e2d372236211e2a1e1f1f1f2b1f2b06c014a12e8b8e4b4b4e4b4b8b4dce8dce8dce8dcdcdcdcdcd8e4d8e4d8e4d8d8d8d8a8d8dcacd8a8a8d8a8a8acd8a888b8b888b888888888888835000e8a000045800260c00010a424242010004410000a0884b4b484b48484b48484090000858000424000208b4b4b4b4b404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece90 : Segment leftIds iso1 (grid leftK90 rightK0) clues90 := fromIndex treeOK (by decide +kernel)
def clues91 := refs25 460 45 0x10c00228b0018c11c800004f0f0023850007c18002a0a00010a726c726c726c726c6c6c6c6c058000411c9c9c9c9c80800010c0005828002414011a1000010d000085003442800021600010a00b9852f2f3b2f3b2f2f3b2f2f2f028005620bcb801001088000048400020a0001045c000005c2978000001045c5c5e5e5c5c5e5c5c5c5c5e5e5e5e5e07800ac41d9d0020021100000908000414000208e800000b853b000000208e8e8ecece8e8ece8e8e8e8ececececec0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece91 : Segment leftIds iso1 (grid leftK91 rightK0) clues91 := fromIndex treeOK (by decide +kernel)
def clues92 := refs25 460 56 0x1089000045800260c00010a444444010004410000a0888b8b888b88888b8888809000084800042802ba1400010c00228b0018c11d000004f0f0023850007c18002a0a00010a6e746e746e746e6e6e6e6e05002f424007608b8b4b8b4b4e4b4e4b4b4b4e40b0001822e2e3a2e3a010011e0e000504000683ad2d004000208b8b4b4b4b4b4050000823a39392e2e2e2e2e01c001a0ee4e4010000823a393939393901400020846424642427242724242427242424242b4b4e8b8e4b4b4e4b4b8b4e8e8e8e8e81f00018211919d919d810011e0e0005040006839090804000208464242424242050000821d9c9c919191919181c001a0e7272010000821d9c9c9c9c9c814000208424276467242427242464276767676760f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece92 : Segment leftIds iso1 (grid leftK92 rightK0) clues92 := fromIndex treeOK (by decide +kernel)
def clues93 := refs25 460 61 0x4e4e010001829f93939f80c000608000d0727000000410b514b4b514b4b4b514b4b49cb49c9c9c9c9c220047092d000000410fcfcb4b4b4b4b40c0003063f453f45018000411149d149cb4fc9c9cfcb49c9cfcfcfcfcfc200001044545454545020001c1000f624005b16002e850005c2c000e08000706000282048487848484878180002081e121212121205000082078787878781000060c5e5252525e040001820000c14a50504040001042f2f2f2f2929292929040000c14bd1d1c04000104292f2f2f2f2f02800642904a51d04a4a4bca504bca5051d0505051d0505051d04a42c0001044741414141410280004111d1d1d1d1c08008b0c00238a8003c340062282216161603000a828004c10000208161601000082088588858885858581c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece93 : Segment leftIds iso1 (grid leftK93 rightK0) clues93 := fromIndex treeOK (by decide +kernel)
def clues94 := refs25 460 46 0x9a1000270517000010428000e1200012115000024c1c010a0c0079060000820b8a8b8b8b8b8b81800a2100007042d2d2f2f2d2d2d2d2d2f2d232923292323232329232321272121212721212721092d2311210f092109150b2109112f2911291711111711110f2d2715270f0f0f150f15151717151515151515170f150921230b21090909090b0b110b110b0b0b0b0b110b090b090f0909090f0909368000c195d4545455c08000304000182a8b4b4808000208aeaeaeaea2a2a2a2a208000182abb7b7808000208a2aeaeaeaeae05000c8534a8b7b4a8a8aba8b4aba8b4b7b4b4b4b7b4b4b4b7b4a8858000208ded2d2d2d2d20500008237b7b7b7b7810007a0a004909000085800942c00020c00510400228380004112ccccccccccc0a00010a000b852599a59999a59999a599999982c000208969696969604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece94 : Segment leftIds iso1 (grid leftK94 rightK0) clues94 := fromIndex treeOK (by decide +kernel)
def clues95 := refs25 460 45 0xa6a601000182b5a9a9b580c000608000d075300000041165c56565c5656565c565654d654d4d4d4d4c2200470959000000411adad65656565640c0003066b716b71018000411c54dc54d65ad4d4dad654d4dadadadadac20000104717171717102000543800022c00a5090000830024c1000361200110c4d3535010014c1935340200010900008225b19da9a99d9d9d9da99d9d9d9ca89c9ca89c9ca89c9c99b4a69da59c999cb1999a9c99999c9a9d999c9999999a9aa6a69a9a9a9a9aa69a9a999a99a59999a5999999a599999999a6a6a6a6a6930011a14d2d2d6d6d2d2d2d2d2d6d29ad69aa6caa69aca9a9a9a96d2c6a296a296c696961f0026840009c15940000410a00038480004858d958c04002f080000820006414000208c6c6cacac6c6c6c6c6cac6cacacacaca0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece95 : Segment leftIds iso1 (grid leftK95 rightK0) clues95 := fromIndex treeOK (by decide +kernel)
def clues96 := refs25 460 47 0x430033616008d0800008780004240002087a7a7a7a7a040000868000424000208aaaaaaaa03007e82003cc197d757d7575d575d5757575d5757575741e0003045f5f775f77020023c1c000a08000d075d5d0080004117d75757575740a0001047775755f5f5f5f5f03800341dd5d402000104777575757575028000410f4f4f57575dd7dd57575d5757d75dddddddddc240003043d433f3f573f573f3f573f3f3d5b6f45553d3f3f6d433d3f3d3d3d553d550e8028c29d575cd6d75cd6d6d6dbdd5bdd5bdbdbdbdd5bdbd55b5bd5d55555db55555b5cdb5cdb5b5b5b5b5cdb555b51575751515151575151514f50cfd14f4f4fcf50cf47e00290400008b0003c38002a0a00150400008221a1a180800361200110c5b5b435b5b434343435b4343058000424000208b6b6b6b6b604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece96 : Segment leftIds iso1 (grid leftK96 rightK0) clues96 := fromIndex treeOK (by decide +kernel)
def clues97 := refs25 460 14 0x11618004715000786800c451cdb5b5b4060015050009820000411b5b402000104736d736d736d6d6d038000411c5ddc5c5ddc5c1d9c1c1c1d9c1c1c1d9c1c5c101190101051d05011901011d7d1d1d7d1d1d7d1d1d19791919791919197919191d19050565056505056505050101610161010101610101050101796101c51d0505c119010101cdcdcdcdccba54545454565656545454540c540c243e1a0e3c180c0c3e4a3e4a3e4a3e3e3e3e3c483c483c3c3c3c3c483c3e3c24242424262626242424241a561a264a1a1a4a261a18541824482418244818181a180e1a0e1a0e1a0e0e0e0e0c180c180c0c0c0c0c180c0e0c0c3c0c0c3e0e0e0e3c0c0c0c0c0000380832020630000400383838383a3a3a383838383232363632323632323230303434303030303030343230080808080a0a0a08080808020206060202060202020000040400000000000004020006063a0a36060636060a0404380834040808340404060400003000320202023000000000bcbcecbceebebeecbcbcbcb0e0b0b0e2b2b2e0b0b0b0e2eee2e2ff
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece97 : Segment leftIds iso1 (grid leftK97 rightK0) clues97 := fromIndex treeOK (by decide +kernel)
def clues98 := refs25 460 40 0x6666666667676766666666606060606161616060606049676149494f49614f4948666048604e4860484e4849483066603049373148363030374f4f374f3737373737364e4e36363636364e3636373631494931493131313131304848303030303048303031303036303031373131303630303039000043000160a000905004684000043c00021200010440404040400200004340002120001044040584058404058404040585858585807800f41400921200010b001285800041800a2080045070000822f232323232301400021400170a5e465e46465e46465e464646058000411797979797808000704003d890016c5800ba1400170b0003820001c18000a08e0e0ece0e0e0ec060000823b3838383838014000208ececececec04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece98 : Segment leftIds iso1 (grid leftK98 rightK0) clues98 := fromIndex treeOK (by decide +kernel)
def clues99 := refs25 460 15 0x1414c8c8b0b0b8b8b0b0b8b0b0b0b088a088a088a0888888888820b088402050288038208098808080988080809880208040b8a040405840a05840405050585850505850505038b09850385038509838385038284028402840282828282080882820202828802020282020382020203820dc0005043e3c3e3c3c543c543c3c3c543c3c3c3c68686a6a68686a686868684c6a4c52644c4c64524c4c626264646262646262624a686250624a4a624a504a624a3a52523a523a3a3a3a3a3a32684c3a6232344a383238503838503838385038383238344c4c344c34343434343238343a323234343238323432324a32324a323d8000c1084fce485449c8485449c8484856969d171c96969c9697169b9d1b9d1b9d1b9b9b9b9b9b1c9b1c9b1c9b1b1b1b151b1b959b15151b1515159b151117171117111111111111109696909690909090908f108f910f108f108f0f0f908f0f169b911b108f150f0f8f8f958f958d4000b050003831390909c909c90909c909082800160a000106512127212121272121272121273f27273f27273f270a000341c0006087e7eae7eae7e7eae7e7e7e72a27272a27272a2727272a2aea2a2a2aea2a2ae1e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece99 : Segment leftIds iso1 (grid leftK99 rightK0) clues99 := fromIndex treeOK (by decide +kernel)
def clues100 := refs25 460 44 0x860002c1400120a008d080000848000430044e1800010d00008480004108484e484e48484e4848484e4e4e4e4e41e00cf0b00228220a9949d919191a981c01a61200210429410080074194d654ced4ca50504a4a4a4a504a4a4a48ca48ca48c8c8c8ca48c32001b07414159415941415941414153595359535353535953533b53533b3b3b3b533b3b0f800043000160a000905004684000042c00021600790b000086800042400020876467646467646464676767676760d0024850009c148c0000410a0003848000484848c8404002f080000820006414000208424246464242424242464246464646460f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece100 : Segment leftIds iso1 (grid leftK100 rightK0) clues100 := fromIndex treeOK (by decide +kernel)
def clues101 := refs25 460 48 0x26840009c14ec0000410a0003848000484e4ece404002f080000820006414000208727276767272727272767276767676760f001e82800e44402fa1e000106002285005042cfc0000010a000b851f939f93939f93939f93939382c0002085a7e7e7e7e7e05002a82001341cbd1cbcbcb408004b062d2f008000c10b4bcb4b4b4b4bc0c0005045d5f455d2f47472f2f2f2f472f2f2f2d452d2d452d2d452d2d2d5d472f0e000bc2175757d7d75757575757d751d7d1d1d7d1d1d7d1d1d1d157575151515157515143e008b0c00238a8003c340062285a4e4e4e03000a828004c100002084e4e01000082169396939693939381c0002085a5a5a5a5a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece101 : Segment leftIds iso1 (grid leftK101 rightK0) clues101 := fromIndex treeOK (by decide +kernel)
def clues102 := refs25 460 52 0x1e82801242400021600250b0000830014410008a0e000104452d2d2d2d2d028000428002e145a8a5a5a8a5a5a8a5a5a5a0a0027848022434008e2a000f0d00188a229f9f9f80c002a0a0013040000821f9f8040002088a7e8a7e8a7e7e7e0700008222a2a2a2a2810000e08007b12002d8b0017428002e160007040003830001410a4a4bca4a4a4bc0c0001042f2929292929028000410bcbcbcbcbc080051060019830012c1800820a121201002883048480400060c1242461642121242121216421216464616461616161616161242421242121212121212121616250000820006414000208424246464242424242464246464646460f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece102 : Segment leftIds iso1 (grid leftK102 rightK0) clues102 := fromIndex treeOK (by decide +kernel)
def clues103 := refs25 460 53 0x1e1e01000083000541400060c002905150f27270f270f0f0f040007c14002a0a1e2a1e020011830796938a93878793878a8793878a96968a968a8a8a8a8a8a85c00ee100001042d272d272d272727038000410b4b4b4b4b408000704003d890016c5800ba1400170b0003820001c18000a0842424e4242424e060000821390909090908140002085252524e4e4e4e4e0700008b0003c38002a0a00150400008214949480800361200110c4141294141292929294129290580004240002085e5e5e82828282820700008b0003c38002a0a00150400008217979780800361200110c47472f47472f2f2f2f472f2f0580004240002088e8e8e8e8e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece103 : Segment leftIds iso1 (grid leftK103 rightK0) clues103 := fromIndex treeOK (by decide +kernel)
def clues104 := refs25 460 51 0x1c1000f624005b16002e850005c2c000e0800070600028220a0a3a0a0a0a38180002088e82828282820500008223a3a3a3a3810000e08006304171100800042000020822525222522222222222090000838000410445c44445cbcbc5cbc5c5c5c5c5c1a000d06292f2929292f29292f29112f29112917112911171129110b0018c28020a14008b0c00238a8003c340062285246464603000a828004c10000208464601000082149194919491919181c0002085252525252040026840009c14bc0000410a0003848000484b4bcb404002f0800008200064140002085a5a5e5e5a5a5a5a5a5e5a5e5e5e5e5e0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece104 : Segment leftIds iso1 (grid leftK104 rightK0) clues104 := fromIndex treeOK (by decide +kernel)
def clues105 := refs25 460 46 0xe08007b12003388008fc40002e1600070400038300014115d4545455c0800fd0b00e6850001c10011e10d6e2d6d203004683b5800026e08eaeedeead2d2d6d6070039843ab5b4b4b8bbb8b8b8bbb8b8bbb8b8b7bab7bab7b7b7b7bab7860002608a2a2a2eaeaeeeeeaeaeaeaeaeeead6e2d6e2d6d6d6d6e2d6d6d2ded2d2d2ded2d2ded2d2ead6e22600008b0003c38002a0a00150400008228a8a880800361200110c696951696951515151695151058000424000208aeaeaed2d2d2d2d20700008b0003c38002a0a0015040000822babab80800361200110c6f6f576f6f575757576f5757058000424000208dedededede04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece105 : Segment leftIds iso1 (grid leftK105 rightK0) clues105 := fromIndex treeOK (by decide +kernel)
def clues106 := refs25 460 59 0x1c1000f624005b16002e850005c2c000e0800070600028234b4b7b4b4b4b7818000208ded2d2d2d2d20500008237b7b7b7b7810007a0a004909000085800942c00020c0051040022838000411ad4d4d4d4d4c0a00010a000b8535a9b5a9a9b5a9a9b5a9a9a982c00020866d6d6d6d6d605000082801dc18d4d4cc040001040042821999804001a0c6a726602002882999c9a9d80c000208005d0500008219999d9d9d9d9d81800060c726a766a766a766a6a6a6a6a6672667266726666666666666a6a190001829d9d80400720e004909000085800942c00020c005104002283800041144e4e4e4e4e40a00010a000b85289ca89c9ca89c9ca89c9c9c82c000208a2a2a2a2a204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece106 : Segment leftIds iso1 (grid leftK106 rightK0) clues106 := fromIndex treeOK (by decide +kernel)
def clues107 := refs25 460 55 0x418000208000304000182a5a5a5a5a5b1b1818001a08a2c69696a296960600258328a8a8808000208a20000008231a5b1a8b4b4a8a8a8a88240002080015046963696369636963636363634b6963514b514b634b4b0a8000411a5a5a5a5a408008b0c00238a8003c34006228b2a6a6a603000a828004c10000208a6a60100008229aca9aca9a9a9818004e20004909000085800942c00020c0051040022838000411c565656565640a00010a000b852cb8acacb8acacb8acacac828009e1200890d00238a8003c34006228e2d6d6d603000a828004c10000208d6d60100008238b5b8b5b8b5b5b581c000208e2e2e2e2e204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece107 : Segment leftIds iso1 (grid leftK107 rightK0) clues107 := fromIndex treeOK (by decide +kernel)
def clues108 := refs25 460 51 0x1d9d9d80800022c000f0e000a82800541000020876767602000d848004430ed4d4cecececed4cecec12000109003a85a6a6a6a680c014a0aca9a0100008380004114d9535354d35354d354d354d35353535342000610600018229a9b5a9a9b5814000208a6a6a6a6a604000083000041135ad354d954d359535353595ad95ad95ad95959595942a0023080024850009c15ac0000410a0003848000485a5ada404002f080000820006414000208d2d2d6d6d2d2d2d2d2d6d2d6d6d6d6d60f0000860002c1400120a008d080000878000424000208bababababa040000868000424000208babaeabaeababaeabababaeaeaeaeaea0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece108 : Segment leftIds iso1 (grid leftK108 rightK0) clues108 := fromIndex treeOK (by decide +kernel)
def clues109 := refs25 460 49 0x10c0005828002414011a1000010f0000848023c2400021a0001090098849f9fab9fab9f9fab9f9f9f8280002080081040042829f9ea1808006a0c000104433d433f3f3f3f3f03800041114f50cfd14f4f4fcf50cf50d0d0d0d0c1e0001043d3d45454545450300014150d0d15150d0d150d0d0d0cfd14fd14fcfcfcfd14fcfcf4f4fcfcf4f4fcf4f4f4f50cf50cf448000104001f82000fc195db4020079060000822aaaaaaaababababab820000a08daaadaaededeaeaeaeaedeaeaeaeaaaaaeaeaaaaaeaaaaaaaadadaaa1b00008237aab6b7abaaaaabb6aaaab6b6b6b6b683c000208dadadededadadedadadadadedededede0f0000860002c1400120a008d080000878000424000208bebebebebe040000868000424000208bebeeebeeebebeeebebebeeeeeeeeeee0f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece109 : Segment leftIds iso1 (grid leftK109 rightK0) clues109 := fromIndex treeOK (by decide +kernel)
def clues110 := refs25 460 53 0x4d08001382af800008214000709000090afae804001a0e01ad06000c8280004117d757d7d7d7d7c0c017f045d5d5f5f018013420004e0aee000020850001c24000242eeea01000683805a41800320a0001047775777777777703004ec11151515d5d5dddc0c0001160007870005414002a08000104454545010006c24002218baba8ababa8a8a8a8aba8a8a0b0000848000411757575757408008b0c00238a8003c34006228eadedede03000a828004c10000208dede010000823ab7bab7bab7b7b781c000208eaeaeaeaea04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece110 : Segment leftIds iso1 (grid leftK110 rightK0) clues110 := fromIndex treeOK (by decide +kernel)
def clues111 := refs25 460 56 0x5b5b5b010000c11cd6dcc040041055d730080294197575d575d57575d57574120001050000822eadadaeaeadadaeadadadadad830000208bababababa040000828000411d5cdcdd5d5cdcdd5cdcdcdcdcc180001045b5b755d735b5d735b5b5b757575757507800043000160a000905004684000043c00021200010441414141410200004340002120001044141594159414159414141595959595907800f41400921200010b001285800041800a2080045070000822fa3a3a3a3a381400021400170a5f475f47475f47475f4747470580004117d7d7d7d7c08000704003d890016c5800ba1400170b0003820001c18000a08e2e2eee2e2e2ee060000823bb8b8b8b8b8814000208eeeeeeeeee04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece111 : Segment leftIds iso1 (grid leftK111 rightK0) clues111 := fromIndex treeOK (by decide +kernel)
def clues112 := refs25 460 19 0x1c10f4f4f5a5a5adada5a5a5a5a5ada535ad354d954d35953535352da58d452d452d8d2d2d8d8d95958d8d8d8d8d8d952d8ced4d4cecececed4cececece544e4e544e4e544e4e4cda534ed2ce4cce58cccd4e4cccce4d4eccce4ccccccd4d53534d4d4d4d4d534d4d4ccd4cd2ccccd2ccccccd2cccccccccb4b4bcbcb4b4b4b4b4bcb48ca48ca48c8c8c8ca48c8c849c8484849c84849c8424b48c44843c248424542c842444bca444a45c44445c44443cb49c549c3c3c3c543c54545c5c5454545454545c3c5424848c2c84242424242c2c442c442c2c2c2c2c442c242c243c2424243c2425c60003045b5b755d735b5d735b5b5b6f756f756f6f6f6f756f6f556d6f575555576d55556d736d736d6d6d6d6d736d556d455d5d454545455d4545453d433f453d3d3f3d433d435b5b43434343435b43433d433f3f573f573f3f573f3f3d5b6f45553d3f3f6d433d3f3d3d3d553d5535002441400be120001044040404040020000411191d1905050505040e00010446464646460200004111d1d1d1d1c08001b0600048223a0a0a0a3a0a0a3a0a02320202023202020232020850000a088c8c8c8c8e8e8e8c8c8c8c8080808082828211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece112 : Segment leftIds iso1 (grid leftK112 rightK0) clues112 := fromIndex treeOK (by decide +kernel)
def clues113 := refs25 345 37 0xb000005682b8ac804006208b0b2010000822c2c2c2c2c010000208e2b2b2e2b2b2e2b2b2b0e0b0b0e0b0b0b0e0b0b0b2b0b2b2b2b2b21a0002823838b82c2c2c2c2cacac824000208e0e0e0e0e00400008238b8b8b880c036a16bce0e0e0e0e2e2e2e0e0e0e00b006182bbaf804000a08bcbcbe020051822f2faf2fafbbafbbafafbbafafaf2f3b2f040000208bcbcbcbcbc040000822faf80400020ceceeecbcbcbcbcbebebe090000823b3b3b3b3b010000208eeee010000833b3b3b3b3bbbbb81801a214bcbcecbceebebeecbcbcbcb0e0b0b0e2b2b2e0b0b0b0e2eee2e2e2eee2e2eee2e0ece0e0e0ece0e0e0ece0e2e0808c8080828e82808c80808ebe8e8ebe8e8ebe8e8e8cbc8c8cbc8c8c8cbc8c8c8e8c8282b282b28282b282828080b080b0808080b08080828080bcb080e28e8282e08c80808072
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece113 : Segment leftIds iso1 (grid leftK113 rightK0) clues113 := fromIndex treeOK (by decide +kernel)
def clues114 := refs25 460 34 0x2aa123c6c6c6c3c3c3c3c3c3c60306060303030303030130090828f0c181800c05ca123e6e6e6e3e3e3e3e3e3e62326262323232323232130158828f8c989880c05b20a6c606260606e6c6260603c0c3e3c0c0e0c0e0c0c003032300002000200003c3062602100318f0d001e190d28000312000d000601000004030600010006070606070606060706040101010401040101010704040404070704040403000000000303000000060303030603060303030001000001000000010009020080080686018116800960c0e000e00000e0e00000038383a38383a383a383802060202060202060202001e000f871a1a0d1a1a010002a120001040000000000020000410a8a8aca8a8aca8aca8a818040418041818040404341c1c1c34341c1c1c1c90189090181890181818686868686858000b0e42422442420200004101818181818080001090000821212121212010003208000d0400008200808080808100002080c000200000e0c0200000e0e0e0e0e0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece114 : Segment leftIds iso1 (grid leftK114 rightK1) clues114 := fromIndex treeOK (by decide +kernel)
def clues115 := refs25 460 46 0x5212000104000000000002000041018181804000104060000000006060300054746c0404f4cd446c04941c6c0404340c040424341c0c0404343c34343c34343c3434240c0c0c24240c0c0c0c3c242424243c3c242424680039050018829a9a9a8d9a810002a12008d090000820d8d8d8d8d8100056084a4a0e02000e8321a1a192a181000a212000109000082129292929281000521200010401010101010200004101c1c1c040001040701010101070703000a44c04000004000109183e18304e08022602021832321a321a1a1a1a1a1a06060706060706070606000001000001000100000600010000070617802141cc460c4c460c460606060646c64646c64646c646410101410101410141010083c003d090a0a02020a020a0202020480004240002080404040404040000822524242524242425240c0c0c0c0c034000e0c30343030343030303430906460900d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece115 : Segment leftIds iso1 (grid leftK115 rightK1) clues115 := fromIndex treeOK (by decide +kernel)
def clues116 := refs25 460 49 0xc098929038323036343009005e82a424182400c02aa129094909094909090949090646090343030303430646434643434343434349464949464646464646427002a82180c98180c8c980c8c8ca718182718038014a0ccccccecccccecccecccc9292920c00078636362727362736018016612000109000082272727272701003c23a6030626030323032303009000a848000414000208603060603030303030080000821818181818010016614327e329e62124e06060609001a8380034102c2c0c0c2c2c0a000109000082018181818181001e212005109001484a4a5a4a4a5a4a4a5a4a4a499a4988d8c8c8d8c8c9999998d8d8d8d8d8d8da599a5a599999999999989c005a089e626202000f82b6b6a7a7b6b681400c61200010900008227a7a7a7a7810002a12000105000082188c98988c8c8c8c8c820000208626262626204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece116 : Segment leftIds iso1 (grid leftK116 rightK1) clues116 := fromIndex treeOK (by decide +kernel)
def clues117 := refs25 460 47 0x47400120a407070704040404040406060626060626062606060306260303230323030303032302100c28290190d1900c028212686838683838383838380900c282911d1d1d111111111111010e0d0d020101020101101a0d1905c01ca0a080810100810080808201414142020141414144c4c104c10104c10101070686464746470686464404410401410101410104468386834002382221322221322014002a12585c58585c58585c585809004f8480004240002084c4c4c4c4c04000182050202020501002a612005109000082010101010101000020814141414030001820402010105010140002081010101003000182040101010401014003a0a0015040b0505050b0b05050505110b0b0b110b110b0b09000044ccccccc7474cc7474747440101410402c28141010404044404044404440403a004306000e820e820220299a8e9402050e82800220a080000008202020202020100002083a3a3a3a3a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece117 : Segment leftIds iso1 (grid leftK117 rightK1) clues117 := fromIndex treeOK (by decide +kernel)
def clues118 := refs25 460 53 0x8d094646462828462828282804802d44c00521200790900008202020202020100006080408040408040408040410080404140e0019821414051414010000212000104282828282802000041028282828060003040404040a04020000c10c8c870c87070c870707140c8c94140c940c8c8c82028202028203200cf066e506e50506e6e5050504c4c4c060005425a1a9a1a1a9a1a1a9a1a01200b1090000848000411414141414008000105007c849a1a0e1a00c007e100033040014828000410d0d0d0d0d00801350532321a321a1a1a1a1a1a32341a32068000410c8c8c8c8c808008d0909050905090905050505048008c2c7015054870d0a42c141412000f06050000004101414141414080001043535351d1d1d1d1d1d1d4d4d354d3535353535351c1c1c1c1c0c000a4240002123438343438343438343498989a98989a989a989898986a68383a383a38381d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece118 : Segment leftIds iso1 (grid leftK118 rightK1) clues118 := fromIndex treeOK (by decide +kernel)
def clues119 := refs25 460 29 0xe0a4e0a4e0e0a4a4a4a409005a848014424016a120089091c1c1c1c018019414706868040003055252343452345234343432341a321c1a1a1c1a1a1a0a000042400020868683868383838383838a4a4a4a4a40e0000821a1a1a1a00c000608060a06060a0606060a066468646468640f00ad832a2b2a2a2b2a2a2a2b2a1e1f1e1e1f1e1e1e1f1e010d0d0d0101010101012e3a3a3a2e2e2e2e2e2e000c0c0c0000000000002d3939392d2d2d2d2d2d0d8e8d8f800da0a363a3636363a366a6a6a3a3a3a3a3a3a3ae2a6a6e2e2a6e2a6a6a666666636363636363636dea2a2dea2dedea2a2a2120a0606161206060a0612161212161212121612160a0a0a16160a0a0a0a8e8e528e52528e525252120606061212060606068a4e8a8a4e4e8a4e4e4e426a66366e000182bb39b92f2dad2eae2d2db9b9b9adadadadadad999a99999a9999864000e0ce4e4e6e4e4e6e4e6e4e4b4b4b6b4b4b6b4b6b4b4b4e4e6e417002c82bb3b3b2f2f2f2f2f2f2a0c0c2a0c2a2a0c0c0c1e001e1e00001e000000000d0c0c0100000001002e3b3a3a0a8000608b8bcb8b8bcb805
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece119 : Segment leftIds iso1 (grid leftK119 rightK1) clues119 := fromIndex treeOK (by decide +kernel)
def clues120 := refs25 460 36 0x3c5654543e3c3c3c3e3c561a1a56561a561a1a1a3e3e023e02023e0202027476747476747476747413801b4140c746c6c0602a9090000820181818181810057a1200010405050505050200aa4240c140c0c140c0c0c140c1200010433333333330200004106c6c6c6c6c0800010435353535350200004106c746c74747474740e000304013335331b1d1b1b1b1d1b1b1d06000bc106060646060646064606000000400000400040000007064601004000c08001070747010141014101154655464655554646464f404f4f404f404040404046c64640c04040c040575ddd5d57d7575757d7404646464a6000705393533333b3933333533212321090b0909090b092335351d0b0b05050505233b3b3b2323232323232133331b09090303030321393939212121212121001a18180200000002001a1c1a1a1c1a1a1c1a1a0204020204020204020258581c1c581c581c1c1c40400440400404040404041c1c1c38800ac10004a085a5e5a5a5e5a5a5a5e5a0900278480004240002084e4e4e4e4e04000082048281818584818182818585858585838000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece120 : Segment leftIds iso1 (grid leftK120 rightK1) clues120 := fromIndex treeOK (by decide +kernel)
def clues121 := refs25 460 32 0x903030309090303030304800cc10a4a4a42ca408000109000082149494949481000020816161602000182048584848584848485848582828285858284000520ad2d6d2d2d6d2d2d2d6d2a266a2660d002f848000424000208a2a2a2a2a204004384806fc18cccccc6c6c6c6c6c6c6cccd4cc180001045353353553533535353533333333330700004240002086a6a6a3a3a3a3a3a3a3aa6a6a6a6a60e0000821f9e9e818d8d8d818181818181aebababaaeaeaeaeaeae999a99999a9999999a999a9a9a9a9a89400f60a7aaeaaaa7e7a7a7e7a7aae36ae36aeae363636367e7e7e06067e06060606eaeeeaeaeeeaeaeaeeeababebababebabababebabeeeeeeebebebebebebeaaaeaaaaaeaaaaaeaaaa7a46000382808d8c8c8180808180808d8e8d8d8e8d8d8d8e8d81828181828181818281acac8e8eacac8e8e8e8ea0a0a082a08282828282828e8e8e8d4003a0a242426242426242624243c183c3c18181818183c787848784848484848483c706c901c181818403c08383a38080a080a080880b0b2b0808280828080b0b0b2b0b0b2b0b2b0b08080828049
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece121 : Segment leftIds iso1 (grid leftK121 rightK1) clues121 := fromIndex treeOK (by decide +kernel)
def clues122 := refs25 460 50 0x947c7c7c94947c7c7c7c78dcdcdc787878dc787826003d0914140c0c140c0c0c140c04800042400020818181818180400f9848055424d800007d04606061606061606160601f3636361f1f1f1f361f364836480b804cc193d3d3c0400270a62624848624848486204000542402aa120001044848484848020019c2000ae0c483c3c3c03008682ad3327a71512920f8f0f27271b27034014212a89c9c9ca89ca89c9c9c78784878484848484848789c6c9c483c483c3c3c78a8a8a878787878787827008284805542401ca0a6c6e6c3c3e3c3e3c3c3e6e6e6e0c000084800242478000001041e1e1e1e1e0200004107cf4f4f4949494949494947ce524dc3c343484347cd8d8d8d8d83200370615150d0d150d0d150d0d1f0d0580004240002081a1a1a1a1a040000821baaa7a7a7aaaaa7a7a7a78f8f8f8f8f83c00560ac6c69292c69292c692926e92920c00008224a4a4a4a48100002086e6e6e6e6e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece122 : Segment leftIds iso1 (grid leftK122 rightK1) clues122 := fromIndex treeOK (by decide +kernel)
def clues123 := refs25 460 42 0x208929292929204000a84aaa7a7a7aaaaa7a7a7a79e9e9e929292929292929ea7a79b92928f8f8f8f9eaaaaaa9e9e9e9e9e9e89c0006100009091f0000004107c7c7c7c7c080001043737373737020014424003a0a000113200e3e263e3e2626262626261e3637361e1f1e1f1e1e363637363637363736361e1e1f1e118022c104838483838483838384880e8e8e8808080e88080505850505850505850508080384000290928222222282822222222048005424025a12000104202020202002002f414f09890f006008d09007c82961307130a0a070707072216222216161616161615061212090906060606212115211515151515152113121e0ac003a0a282424282424242824847c7878888478787c78845854841600318500004104848484848080001040c0c0c0c0c0200004105050505050080001041715151715151517150c0e0c0c0e0c0c0c0e0c120e0c0c14120c0c0e0c0e0e0e0e0e108000c1000020c262a26262a26262a2608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece123 : Segment leftIds iso1 (grid leftK123 rightK1) clues123 := fromIndex treeOK (by decide +kernel)
def clues124 := refs25 460 37 0x10916161716161716171616048000424f4f4f4acacacacf4acac48584c48584c485450482600ed0b4040402e2e2e2e4003804644c00f61000390a1212125d46432b2e2b12121412060011c28ac48acac48ac0a0001042b2b2b2b2b02001e4244838303050483030383012000104121212010000c10483030304848300c000b0e2e2e142e2e020000410b8b8b8b8b808000104141414010000c1158f0485048485048484850485038383850503824008d045a5a5a42424242424242566868565656566868563c3c2a3c2a2a2a2a3c2a3c563c10000a425d1b9b9b9d1d1b9b9b9b8120015090000821e1e1e1e1e01000020882825e825e5e5e5e825e1a1e1a1a1e1a1a1e1a1a864e7a4a2a1a261e1a1a42767676424242427642a0949494a094a09494944818484818181818181870646464706470646464d4a4d4d4a4a4a4a4a4a43c0c3c3c0c0c0c0c0c0c564a4a4a564a564a4a4ac898c8c8989898989898261a1a1a261a261a1a1aacacacacac7c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece124 : Segment leftIds iso1 (grid leftK124 rightK1) clues124 := fromIndex treeOK (by decide +kernel)
def clues125 := refs25 460 36 0xf0f0f150f150f0f0f040000c11c1319591614d49353131953595953535353535355da55da55d5d5da5a55c4c3c343454344c3c34344c544c4c544c5a000905433d3d252b252b2525255d775d77775d5d5d775d3d3d3d2525252525252564646564646564656464644c65644c4d4c4d4c4c4c4c4d4c1a8064c20000608867a7a7a867a050022828338293535010000a08a43c943c943c3c3c94943c480c3c3c180c180c0c0c0c6464641800008212281228281212122812281925251c191c1919191c1c061c060606061c0638353535383835353535382c38382c2c2c2c2c2c2c2929290d4020612003d0900a2838007414002a0a0001043c3c243c2424242424244242424242070037424000208261e1e261e1e261e1e2678787878780e006e84800442c4c4c4d711ca908bc4ca85414000104132a2a13132a131313131305000041000a20ab6b686b686868686868609000e829521151515151515211e121e1515121212122e3b3b2e3b2e2e3b2e2e1512121207c000608868686565656565656568478787884847810
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece125 : Segment leftIds iso1 (grid leftK125 rightK1) clues125 := fromIndex treeOK (by decide +kernel)
def clues126 := refs25 460 47 0xa424000212b4b4b6b4b4b6b4b6b4b4b4b4868454565456545413004f8480afc20000208005105014e829e121e008001e14b8b88484b8848484b884090000821e212115211515151515152e2e2e2e2e03c000208847878780300008221212121210100002081e1e1e1e1e04002c829586929280c0002081a1a1a1a1a040000820a8a8a8a80c000608261e1a1a2a1a050000820989898980c000608261a1a1a261a05000082039e9e9e9e9e814005e083e96963e3e3e3e96963e4a0e3e3e1a1a0e0e0e0e0e6666660e0e0e660e0ee2a6d6d6b2a6b2a6a6a63e0e3e3e2b0000821292929292810000208868686868604000f820004c100002083c3c3e3c3c3e3c3e3c3c540c3e3c241a180e0c0c0c0c0e0c0c0e0c0e0c0c54245654242624262424867a7a4a564a564a4a4a56565656563600058214919191949194919191909090878787879087879f939f9f9393939393939512121215151212121212030f0f060306030303090606060909060606062f2f15152f1515152f15150915150909090909092323092323150000208424242424204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece126 : Segment leftIds iso1 (grid leftK126 rightK1) clues126 := fromIndex treeOK (by decide +kernel)
def clues127 := refs25 460 47 0x23424000208424242424204004a82a296a2a29696969696969e939e92834019e0c5a4e4e02006882a19f9e9ea29ea19f9e9ea196a19583400f2120001040f0f0f0f0f020000c10343c34343c34343c34344c3c3434541c000b0e2f2f2f152f020000410bcbcbcbcbc0800010415151515018000c103c3c3c543c08000304756f6f6f756f756f6f6f3d57573d573d3d573d3d1315131315130c8005424023212000104333333336b536b6b535353535353575757575709001dc1000c208b2e2e2b2b2b2b2b2b2b2a6a6a6b2a6b2a6a6a6a2969696a2a2969696964a1a4a4a1a1a2200018212a8a892a89292a89292a899a5a59c9c999999999c9c9c868686869c8686b8b5b5b5b8b588c013e12867a7a4a564a564a4a4a7a7a7a4a4a4a4a4a4a4a130000821e9e9e9e9e810002212baba8686ba8686ba86860900008221a195959595959595aeaeaeaeae834000608867a7a7a867a0500008221a1a1a1a1810001608261a1a1a261a261a1a1abebe5656be5656be5656562656562626262626268e8e8e268e22
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece127 : Segment leftIds iso1 (grid leftK127 rightK1) clues127 := fromIndex treeOK (by decide +kernel)
def clues128 := refs25 460 23 0x1592929295929592929292838f8f86868383838384c00120a947094aca0a0a0a0acaca0a0a054245654242624262424bcbcbebcbcbebcbebcbcbc8cbebc8c8e8c8e8c8c8c8c8e8c2e0045823025302525302525253031323131323131323131111c1c1c11111111111c1c1c07c007a12a4a4a474747474747474090000848000410e0e0e0e0e008000104726c6c6c72726c6c6c6c546666545454546654663e2c3e3e2c2c2c2c2c3e3e3e54543e543e3e3e544a4a4a4a4a16000f42571717111111111111110120001090000821f1f1f1f1f0100002082e222222222e2e2222227e5a7e7e5a5a5a5a5a7e467272724646464646729c909090909c9c9090904c4c1c4c1c1c1c1c1c1c404010401010101010105c505050505c5c5050506c606060606c6c606060cece9ece9e9e9e9e9e9ec2c292c29292929292922c202020202c2c202020a8a8a8a8a872001882a5a4a4b6b1a4b0a8aaa7a5a4a48b080888080b8b0888080b0b0b8b0b0b8b0b8b0b08080888080888088808232014940b800560ac2c6c2c2c6c2c2c6c2c2c2c692c2969292969292c6c696c6969696969696b2b2d6d6b2b2b2d6b2d69228
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece128 : Segment leftIds iso1 (grid leftK128 rightK1) clues128 := fromIndex treeOK (by decide +kernel)
def clues129 := refs25 460 33 0x1d05556d5555555555556d674f6755554f4f4f4f5f5f75755f755f5f5f75554f4f4f0f8000c1118b8b8b8b8b8b8b9010100a0a0a0a0a0a0a13920c120c0d8d8c0c0c0d838d8d83838383838d820c0c0c02020202020c1190100a0a0b8b8a0a0a1b59d9d9db5b59c8000010426264e4e264e2626264e2020484820202048204826200820080e0e08080846404040404646120001c19b189812141395121292151292018008d096c62606068666c6062606c6e6c545654545456546862624a504a504a4a4a6e686868686e6e68686866606048484e4e4848486c6666666c666c6666661d801942401e212000104484848606060606003801e418000208949494c4c4c4c4c407003c83242524008000608909401003284a4252424242524313131252525252525252c2c35352c2c2c2c3535303030242424242424242ab3aab3aaaaaaaab3b3b1b2b1b1b2b1b1b1b2b18e000060ac2c6c2c2c0c4c0c0c4c0c00a00008330b1b0b0b1b0b0b1b0820000212c8c8cac8c8cac8cac8c809000084b03230b03230b031b130024000208cecececece04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece129 : Segment leftIds iso1 (grid leftK129 rightK1) clues129 := fromIndex treeOK (by decide +kernel)
def clues130 := refs25 460 49 0xead4cec0e0dacec0c4c009002f8480004119d819d81819d9d8181819d9d9d9d9c1c00870960606048484848484848606260484a4848484a4809800041181818181800800010900008231313125252525252525353531313531353131313535353535060000208c0c4c0c0c4c0c0c0c4c0c4c4c4c4c40e002884805542401ba129c9c9c02003c830069424003e0800130454545401001e41800a212e6dadadae6dae6dadadac29696c29696c29696c21300a084af2f3a3a2f2f3a2f2f3a024025a12d8d8a8a8a8a8a8a8a8080001820045c11b0000065096161008004425d1ad8599c599b18c0e000104616161616102002d425b59d9d9db5b59d9d9d9d998585998599998585842600011372666766726d6c67666672727372727372737272098000411b199993951395139393999999939393939393939b1b1b1b1b0300001046666666666020000424000208e8e8e8e8e804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece130 : Segment leftIds iso1 (grid leftK130 rightK1) clues130 := fromIndex treeOK (by decide +kernel)
def clues131 := refs25 460 37 0xd8d8a8a8a8a8a8a8a8e8e8d8d8e8d8d8d8e8d812000182363333333633014000208d8d8d8d8d80401408480b442400860c6e62620201628298a3a094a0810058a086e126262620401628224a4a4a4b3b0a4b0a4a7a7a4a4a4a7a4a498989b9b9898989b879b9b86c00520a00010461614961494949494949616349614b49494b494963636363630c00004113d3d3d3d85858585841000150500008236b3a7b3aaaaa7a7a7a7b3b3a7b3a7a7a7a7a7a7b6b6b6b6b68600002089696aea2a2a2a2aeaea2a2a2cccccc9c9c9c9c9c9c9cc0c0c0909090909090909c906090606c6c606060ccc0c0c0c0ccccc0c0c0ececcccceccccccceccce0e0c0c0e0c0e0c0c0c0ccc09290606e6c6260606c6c6e6c6c6e6c6e6c6c60606260606260626060ccc0c2c0c0ceccc2c0c0cecececece74001c82a9a99da99d9d9d9d9d9d9c9c82c000212000104393939393902000041175751575151515151514fcfd5554fcfd54fcfd552d2d2d2d2c300001090000821f9f9f9f9f8100002084e4e4e1e1e1e1e1e1e1e424242121212121212125e525252525e5e525252aaaaaaaaaa22
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece131 : Segment leftIds iso1 (grid leftK131 rightK1) clues131 := fromIndex treeOK (by decide +kernel)
def clues132 := refs25 460 33 0x9e92929203015e8217a3979797979797a0a094a0949494949494a7848000208dac6c2c2d2dacec6c2c2dadeaadaaeaaaaaeaaaad2c696c6a2a296969696ded2d2d2d2deded2d2d2aa969292a2aa9e9692924e4e9e9e4e4e9e4e4e9e424292924242424292924e424212121e1e1212128e828282828e8e56004484a5a5a5a580c00ca0a96929202000182b0b1a4b0a5a4a4a5a4a4a482800021200010463634b634b4b4b4b4b4b6b6b63636b6b636363636b6b6b6b6b0c00004118d8d8d8c06000304616361616361028027c253d3d3d3c060013040000820014415b59d3d9d55553d3d3d3c1200010900008233b6b6aab6aaaaaaaaaaaababab6b6bab6b6bab6b6bababababa864000208dacecece03000082333030b03033b330b0303b3b3bbb3b3bbb3bbb3b383838b83838b838b8383b3838b8383bbb38b83833b3a7b3a7a7a7a7a7a7b0b0a4b0a4a4a4a4a4a4a7a4a498989b9b989898b3b0b0b0b0b3b3b0b0b0bbbbb3b3bbb3b3bbb3b3b8b8b0b0b8b8b0b0b0b0b6b6b6b6b69a000120a7cacacac7c7c7c7c7c7ca070a0a07070707070704c404040404c4c4040407c70a0a021
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece132 : Segment leftIds iso1 (grid leftK132 rightK1) clues132 := fromIndex treeOK (by decide +kernel)
def clues133 := refs25 460 50 0x17149a140a0b098888080f8e1414080989880808026005109017c84ab282828282b2b28282802404da260003080018849000002d212012d0900008210101010100100002082020449876742022204644207070707070100000820b880b808005212017d092210008004c1088884004000104101010101002005a425313002000104654c6501000f424023212987498020007829d0000232120001044c4c4c4c4c02004142501616161010101010100120001270037841110101100c00f60ab0a4a4a4b0b0a4a4a4a48080805050505050505080a4a47450504444444470747070747070747070402800008211111111110100002085858585840747070444040444040747474747412001e828005424000208885888885858585858587c4c7c7c4c4c4c4c4c4c888888888818
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece133 : Segment leftIds iso1 (grid leftK133 rightK1) clues133 := fromIndex treeOK (by decide +kernel)
def clues134 := refs25 460 48 0x26262626018000410980000b5090000822d1622a20b16960b8b0b0b08888b08888b088b089f1f1f1f1f060002a1201690916161601008ac24b0b058b05858b00c0169095a73735a5a735a735a5a04805542405120abc8cbcbc03003d8e000e428016a1200db095a445a44445a4444445a0480004116969696968080051092626262601801dc1000b20cb8bcb8b8bcb8b8bcb8b8b88cb8885c58585c58588c8c8c5c5c5c5c5c5c5c887c7c7c88887c7c7c7c885888882b00008222131f1f16161313131316161616160380002088888888888040000820888888888810000208202220202e2c2220202e2e2e2e2e0d0017831714081400c0002082020202020040000820b0b0b008000208146a6a6a1414146a1414ded2a2d2a2aeaea2a2a22c202020202c2c1a000082218a21a18a218a0a0a0a1126a691111111269126941105110808050505051111051105050505050520202020200b00002088c8c8c8c8c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece134 : Segment leftIds iso1 (grid leftK134 rightK1) clues134 := fromIndex treeOK (by decide +kernel)
def clues135 := refs25 460 42 0x16cb16cb0b16cb0b0b16cb0b050b0505050505050b0b850b05850505850503a005504002482131004100407070404040a0707070a0a070707070405040405040405040407400020850505050500400008213909090909393909090961313131616131313131011101011101011101016110410080a070504042320201414171714141417171717170d8007a12462222828252825252525252520c0006830023424000208464646464604001b848b8b8b8ba3a397a39797979797978340092125a5a5a2e2e5a050000821696969696810005e0c5e52520200008208888888888100002082e2e2e020000820b888888888b8b818008a0a8080525003002282abb7ababababababb4b4a8b4a8a8a8a8a8a8bbb8b8b8b8bbbbb8b8b8aba8a8a8a8ababa8a8a88b0b0b8b0b0b8b0b8b0b080808880808880888080b080888080b8b088808232020a02023a320a02023231797144000208ded2d2d2d2dede060032849a9a9a9a80c00260880b2b28080b280b28080a69a6a9a76766a6a6a6a76767620202020762020761e0000822020202020010000208b2b2b2b2b204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece135 : Segment leftIds iso1 (grid leftK135 rightK1) clues135 := fromIndex treeOK (by decide +kernel)
def clues136 := refs25 460 48 0x28535328285328532828534d4d4d53534d4d4d4d282810281010101010100e8017435150d0d151514585914100003055b5d435b45434345434343050041424000208be8cbe8c8c0400008217170b170b0b0b0b0b0b2fafafafaf8380002085cba5c5c0300018223232317171717171717202020141414141414142daeadadaead86400d208005d042c2e142c16141416141428220a2210100a0a0a0a161010101016161010100e800bc19190100040001044040404040020000410b8a0a0a0a0b8b8a0a0a119191919181c00290900aa848000411b9b9b9b9b808002d04001082002d42400fe0c0011045600001e418005212c89a9ac89a9ac89ac89a09000082372b2b2b2b2b2b2b343434282828282828283b383838383b3b38383837343428282b2b2828282db92db92d8a8000208e4c8d2d0d0dedccac8c8dcd0d0d0d0dcdc10000a84b8353535383835353535024000208c8c8c8c8c804000082343232343432343232323434343434038000208e8ece8e8ece8e8ece8e8e4e4e4e4e40e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece136 : Segment leftIds iso1 (grid leftK136 rightK1) clues136 := fromIndex treeOK (by decide +kernel)
def clues137 := refs25 460 44 0x6e84b9000000208e4dce4dcdce4dcdcdce4e4e4e4e40d00328480af425b9b9b95959595959595812006904002e8237343428282b2b2828283a353434383a373534343a3b3a3a3b3a3a3b3a3a3835353538383535353509c000208d0d0d0d0d0040000823737373737010000208166868681616161668168a4e7e7e5a4e5a4e4e4e9a9a9a9a9a180000822c2c2c2c2c010003e08001304524c4c343a343a3434343a3a113a111111113a11098000411a931919149314931313191319591313531353131959595959430000105000082322632322626262626020000208dac4dac4c4dadac4c4c4c8c8c8c8c80e0000823431313134313431313139b439b43439b4343439b43231313531343231313838383838088008a0ad4a4d4d4030001822929292931313125252525252525281925251c191c191919191a19191a070000208e0a4d4d4b0b0a4a4a4a4a40a000082289ca8a89c9c9c9c9c9cb4343428282828282828342631251d191c1a19191c1d1c1c1d1c1c1d1c1c35353535350b0004e129ab2a6a6a6b2a6b2a6a6a60a0002821da69da680c000208767676767604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece137 : Segment leftIds iso1 (grid leftK137 rightK1) clues137 := fromIndex treeOK (by decide +kernel)
def clues138 := refs25 460 42 0x34a125a8a8a5a5a5a5a5a5a5a4e4e4e5a4e5a4e4e4ebe8ebebe8e8e8e8e8e8e7e4e7e7e4e4e4e4e4e4e26000182229f9f9fa29f814009e12824698469846464646989852464616221622161616464646161616161616161e00008220ac20ac00c000208b0b0b0828282828207012183292626261494948888888888888883404ae08a40000008214a914a914810005212e2d6d6d6e2d6e2d6d6d6090031848000411ad3595954d4d35353535a595a595a5a595959595a5a5a5a5a43000010500008232a6b2b2a6a6a6a6a6820000208e0c8cac8e0d6d4cac8c8e0b0e2e0b0b2b0b2b0b0b0989a98b0a6a49a9898cacacacaca22000482b23232b23232b232b232322632b22626a626a626262626a605c00a212dec8dec8dedec8c8c8c80900018236b7b6b6b7b6b6b7b6b6b9b7b6b6ba838000208e0e0e0e0e0040000823bbbbbbbbb810000208eee0eee0e0040000822939bab9b9bab9b9bab9b9b53232323532353232323ab53ab535064000208c898c8c8989898989898a4989868746874686868e0d4d4d4e0e0d4d4d4d4e0b0e0e0b0b0b0b0b0b0b0a4a4a42b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece138 : Segment leftIds iso1 (grid leftK138 rightK1) clues138 := fromIndex treeOK (by decide +kernel)
def clues139 := refs25 460 39 0x34323131353134323131024000208e0a4d4d4b0b0a4a4a4a4b0b0b0b0b00e00008235293535292929292929383838383803804ea0a4276727203016784a10aa1210a8aa10a8a8a82400020884888488882e882e2e882e2e2ebcbcbcbcbc110001822d2e2d21222121212221212202c000208d8c6c6d8c6d8d8c6c6c6e6e6e6e6e60e0000823a39392e2d2d2d2e2d2d3939b92d2dad2dad2d36373636373636363736393736363a39363637363732b2b73732b732b2b2bb3b3b3b3b0d4001212b4000000822d2d2d2d2d010000208e4e4e4e4e404002d842e3b3a3a2f2e2e2f2e2e3636362a2a2a2a2a2a2a211e1e1e21211e1e1e1e1e2b2a2a1f1e1e1e1f1e2e0a0000208b8b8b8b8b8040000821c9d9c9c9d9c9c9c9d9c90919090919090909190919d9d9d919191919191a0acacaca0a0a0a0a0a0909c9c9c9090909090909fababab9f9f9f9f9f9fad37362a22211e1e1f1e3737372b2b2b2b2b2b2b221f1f1f22221f1f1f1f3a3a3a3a3a178002a12babebababebabababeba0900008222a2a280800020ab68a8ab68a8a050000822dadadadad8100002085a5e5a2a2e2a2a2a2e2a8e8e8e8e8e0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece139 : Segment leftIds iso1 (grid leftK139 rightK1) clues139 := fromIndex treeOK (by decide +kernel)
def clues140 := refs25 460 37 0x5a2a2a2a2a2a2a2a07000082a3ad1696ad1696818000208bc8e8ebc8e8ebc8ebc8e8e8e8e8e0d015484ad2e2d2d2e2d2d2d2e2d2e1797ae1797ae17ae179797978b8b8b8b8b8b8b874002a12eaeeeaeaeeeaeaeaeeea0900008239b7b7b7b7b7814022e12e6dedee6dedee6dede08001e84b2b1b1b5b4b1b1b2b1820000608d2c6c6c6d2d2c6c6c6c6e4d2d2e4d2d20f00008238b8b8b8b8810034a12eae6e6bab6b6bab6b6e4e8e4e4e8e4e4e4e8e4d6cacacad6d6cacacacae8d6d6e8d6d6e8d6e8d6ece2e2ece2e2ece2ece230000484ad800000208b6b6b6b6b6040000823b39b93b39b93aba392d2f2dad2f2dad2eae2d2f3b3bbb2f2faf2faf2f39b9b9b9b988400360cb4e4e6e4b4b6b4b6b4b4e4e4e6e4e4e6e4e6e4e4b4b4b6b4170037842f2e2e2f00c00f60ab4e4e4e4b4b4b4b4b4b4e4dcd8d8e8e4d8d8dcd8b4b8b484888484848884e8ece8e8ece8e8ece8e8b8280000822f2f2f2f2f01000020882a676a6524652464646427272724242424242427e72a2a2424e4e424242b8e8e8e8b8b8b8b8b8b8b8ece8e8bcb8b8bcb8b8ececececec36
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece140 : Segment leftIds iso1 (grid leftK140 rightK1) clues140 := fromIndex treeOK (by decide +kernel)
def clues141 := refs25 460 11 0x16a2a296969696969696939393969396939393aea3a2ae9796969697969f939f9f9393939393939c9d9c9c9d9c9c9c9d9c90919090919090909190919d9d9d9191919191919100006085e8e5e5e5e5e5e5e828252825252525252524e424212121e1e1212122a1e1e1e2a1e2a1e1e1e121612121612121216125e525252525e5e5252528a7e7e7e8a7e3f0000822bb7ababababababb4b4a8b4a8a8a8a8a8a8bab5b4b4b8b7bab4b5b4aba8a8a8a8ababa8a8a89697968a8b8a8a8a8b8a949191858885888585858b888888888b8b888888a3a0a0a0a0a3a3928000208d6a6d6d6a6a6a6a6a6a6ded2d2d2d2dede100002822cb8b8acacacacacacaca9a9a9aca9aca9a9a9b1b1a5b1a5a5a5a5a5a5a899a5a59c9c99999999999a99999a8ac000608ece0e2e0e0eeece2e0e0bc8cbebc8c8e8c8e8c8c80b0b2b0808280828080b6e6e6e6b6b6b6b6b6b6e6dedadaeadae6dedadab6ba86b68a86868a8686eaeeeaeaeeeaeaeaeeeababebababebabababebabeeeeeeebebebebebebedadaaadaaaaaaaaaaaaa867a7a7a867a867a7a7a7aaeaaaa7e7a7a7e7a7abaeaeaeababababababad2cac6c6d6d2c6c6cac6ca9acaca9a9a9a9a9a9aa69a6a9a76766a6a6a6ae2d6d6d6e2d6a5
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece141 : Segment leftIds iso1 (grid leftK141 rightK1) clues141 := fromIndex treeOK (by decide +kernel)
def clues142 := refs25 460 53 0xbaa6a2d2524e5a4246427e72a2a2424e4e424242b8a4d0a050584c444040bcecececbcbcbcbcbcbce0b0e0e0b0b0b0b0b0b08c808080808c8c808080b4cc9e9c544a483e3c3cc098929038323036343024080200201a1806040059002d841080001f20a7e4e7e7e03014282009e4100106104600004684800041084848484840800010441533b532923292323233939393939070048415654d4d4d654d654d4d4d0504a5041a0001042323232323020000410ececececec08012105213b39390180204149c9c9d14b515140c00010427270080194240002087e7e7e7e7e04004082aeafaeaeafaeaeaeafaeaea3a2ae979696969796a3a397a385c0002085a5a5a5a5a04004082a2939f9f80c0002088a8a8a8a8a0400008214949494948100002085e5e5e5e5e04001e8496939393969396939393909190909190909091909691908488878a84858487400620a8e8252820300008220a0a0a0a0810000208ded2d2d2d2deded2d2d25e525252525e5e5252528e8e8e8e8e1800008228a8a8a8a8810000208ded2a2d2a2aeaea2a2a2aeaeaeaeae0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece142 : Segment leftIds iso1 (grid leftK142 rightK1) clues142 := fromIndex treeOK (by decide +kernel)
def clues143 := refs25 310 20 0x6f695169515757515151756b6969716f75696b6975777575777575757775716b6b6b716b716b6b6b138000411a5a5a5a5a408000104535353536f6f6f6f6f04002841400ca120001045959595969695169515151515151694d4b633b3933333533393b39393b3939393b396b6b6b6b6b130046415c54dadad654d654d4d4c120001046b536b6b5353535353537171717171070021c3001160c0001045f5f5f5f5b6f556d453d433f3d3d6f6f576f575757575757453f3f3f453f453f3f3f7575757575130019414000208bcb0e2e0808e8c828080baa6a2d2524e5a424642beeeeeeebebebebebebee2b2e2e2b2b2b2b2b2b28e828282828e8e828282baeaeaeabababababababaeeeaeabebabababebaeeeeeeeeee4a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece143 : Segment leftIds iso1 (grid leftK143 rightK1) clues143 := fromIndex treeOK (by decide +kernel)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 1 1 leftIds iso1 ((clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47 ++ clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52 ++ clues53 ++ clues54 ++ clues55 ++ clues56 ++ clues57 ++ clues58 ++ clues59 ++ clues60 ++ clues61 ++ clues62 ++ clues63 ++ clues64 ++ clues65 ++ clues66 ++ clues67 ++ clues68 ++ clues69 ++ clues70 ++ clues71 ++ clues72 ++ clues73 ++ clues74 ++ clues75 ++ clues76 ++ clues77 ++ clues78 ++ clues79 ++ clues80 ++ clues81 ++ clues82 ++ clues83 ++ clues84 ++ clues85 ++ clues86 ++ clues87 ++ clues88 ++ clues89 ++ clues90 ++ clues91 ++ clues92 ++ clues93 ++ clues94 ++ clues95 ++ clues96 ++ clues97 ++ clues98 ++ clues99 ++ clues100 ++ clues101 ++ clues102 ++ clues103 ++ clues104 ++ clues105 ++ clues106 ++ clues107 ++ clues108 ++ clues109 ++ clues110 ++ clues111 ++ clues112 ++ clues113) ++ (clues114 ++ clues115 ++ clues116 ++ clues117 ++ clues118 ++ clues119 ++ clues120 ++ clues121 ++ clues122 ++ clues123 ++ clues124 ++ clues125 ++ clues126 ++ clues127 ++ clues128 ++ clues129 ++ clues130 ++ clues131 ++ clues132 ++ clues133 ++ clues134 ++ clues135 ++ clues136 ++ clues137 ++ clues138 ++ clues139 ++ clues140 ++ clues141 ++ clues142 ++ clues143)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) piece48) piece49) piece50) piece51) piece52) piece53) piece54) piece55) piece56) piece57) piece58) piece59) piece60) piece61) piece62) piece63) piece64) piece65) piece66) piece67) piece68) piece69) piece70) piece71) piece72) piece73) piece74) piece75) piece76) piece77) piece78) piece79) piece80) piece81) piece82) piece83) piece84) piece85) piece86) piece87) piece88) piece89) piece90) piece91) piece92) piece93) piece94) piece95) piece96) piece97) piece98) piece99) piece100) piece101) piece102) piece103) piece104) piece105) piece106) piece107) piece108) piece109) piece110) piece111) piece112) piece113) (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece114 piece115) piece116) piece117) piece118) piece119) piece120) piece121) piece122) piece123) piece124) piece125) piece126) piece127) piece128) piece129) piece130) piece131) piece132) piece133) piece134) piece135) piece136) piece137) piece138) piece139) piece140) piece141) piece142) piece143)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route1 : RoutedChart 1 1 :=
  completeChart _ _ _ _ _ (by decide) pass1 gridOK
end Q6TwoAxis.Mid25.D1
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem reached {d : Nat} {k : ℤ} (lo : 1≤k) (hi : k≤4) (route : RoutedChart d k)
    (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6) (E : N ≃ W)
    (ct : count 26 (fun i j => z i (p j)) = k)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, d.testBit i.val = true ↔ doubl (fun i j => z i (p j)) (E i) = 1) : HasChart z := by
  subst k
  have hx : ordered 26 z := by
    refine ⟨hz.1,fun i j => ?_⟩
    rw [show edge6 (z i) (z j) ↔ _ from hz.2 i j,seq]
    omega
  let y : X := fun i j => z i (p j)
  have hy : ordered 26 y := by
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
  obtain ⟨sh,col,top⟩ := atChart 26 y rfl hy lo hi d E hE db
  obtain ⟨l,mem,holes⟩ := menuMem d _ _ ⟨lo,hi⟩ sh col top
  exact route z hz p E hE l mem hy db holes
end Q6TwoAxis.Mid25
open Q6TwoAxis.Mid25 Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl
    · exact reached (by decide) (by decide) D1.route1 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
