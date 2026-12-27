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
def chunk9_0p0 : List Item := [
(1782,8,0x15ceed5edffb9d2b4f7798,[]),
(3702,7,0x5b35c6711d5b35ed39886f3bf77f7,[]),
(525942,7,0x1dc33b9bfe1cc7790c6f1bf77ef,[]),
(591462,4,0x7f734e377feef0ff778c,[]),
(4854,8,0x15b5ef58,[]),
(6774,7,0x1ad635886f5bf77f7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p0 : chunk9_0p0.all (routeTest 9) := by decide +kernel
def chunk9_0p6 : List Item := [
(529014,7,0xf5ffad6b1886fef,[]),
(5094,4,0xd6b72d6e74,[]),
(70374,4,0x15d6fddc3bdfd6b73,[]),
(7014,4,0x355adedaf563bfde74,[]),
(529254,4,0xd7b5eed7efb57dafbd74,[]),
(72294,4,0x358cd7dadf758e7bb4fdf5ea5654af77fb52bda7ef3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p6 : chunk9_0p6.all (routeTest 9) := by decide +kernel
def chunk9_0p12 : List Item := [
(594534,4,0x1fd395f7bbda56ffefe9eb,[]),
(131830,8,0x6f4aeea795dbdde6f58,[]),
(133750,7,0xc439ace39ed6f5bf77f7,[]),
(133990,4,0x2feb7e7cd677ff6b17f7794,[]),
(656230,4,0x677daceffed6358f7794,[]),
(262902,8,0x2aaeff9574f3fced6ef7798,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p12 : chunk9_0p12.all (routeTest 9) := by decide +kernel
def chunk9_0p18 : List Item := [
(264822,7,0x67335c661c7671846f3bf77f7,[15072000979388953737,12792831023284138377,7190401466651280777]),
(265062,4,0xadfb5fe675bbabddffb5bcf17f7794,[]),
(787302,4,0x33ced7995e67aefbfbfae9cf5e338f7794,[]),
(1049334,8,0x6f4a5ef58,[]),
(1051254,7,0xfe91cee33ed6f5bf77f7,[]),
(1573494,7,0x308feb3ed6f5bf77ef,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p18 : chunk9_0p18.all (routeTest 9) := by decide +kernel
def chunk9_0p24 : List Item := [
(1049574,4,0xee2defebdadbb73,[]),
(1114854,4,0x1b5eb3656b5bd6e6c,[]),
(1051494,4,0xfeab1fde39d6b31dfef3,[]),
(1573734,4,0x18f6b3ed6facfbf3ead7bbfb58e67deb,[]),
(1116774,4,0x1dd6baef37bfbb7dbfbb5dfde6c,[]),
(1639014,4,0x3febd69ce7f5cadffdc73d6c,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p24 : chunk9_0p24.all (routeTest 9) := by decide +kernel
def chunk9_0p30 : List Item := [
(16777974,8,0x35afed5596bd7fbb73,[]),
(16779894,7,0xfeab1d56daf5ab186f5bf77f7,[11564334587211624585]),
(17302134,7,0x3cca5feefe95cb6bde76f5bf77ef,[11584801996157387145]),
(16778214,4,0xb575bdcbeedcffeff794,[6540132697933399065]),
(16843494,4,0x77eed6f4baffcedee7ff778c,[5395938017382548505]),
(16780134,4,0x1ab56b7addd2af77fbcffeff794,[6540124451596190745])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p30 : chunk9_0p30.all (routeTest 9) := by decide +kernel
def chunk9_0p36 : List Item := [
(17302374,4,0x3bed7cf7b574eb3befb57ae7affeff794,[12737688316123717785]),
(16845414,4,0xefb56f7eefefffabcdd6ad9dfbfbeeade7ff778c,[12708248892297326745]),
(17367654,4,0x1a739fe77d6e7b9b5eeffe73d7ff778c,[6499470009168051225]),
(536871670,8,0xde95b5ef58,[]),
(536873590,7,0x1cb6b1ac437adfbf7,[]),
(537395830,7,0x308d3adad6310de3ef,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p36 : chunk9_0p36.all (routeTest 9) := by decide +kernel
def chunk9_0p42 : List Item := [
(536873830,4,0xd5afad46de75e78bfb94,[]),
(537396070,4,0xd4a56f6b1ac7b94,[]),
(537461350,4,0x1fefb97cd395ed638c,[]),
(1073742582,8,0x34ad6d78,[]),
(1073744502,7,0xd66b8c66bac4379df7f7,[12792831022210658697]),
(1074266742,7,0x14feb08462dacd758c4379df7ef,[12790588018489995657,2698967935413867657])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p42 : chunk9_0p42.all (routeTest 9) := by decide +kernel
def chunk9_0p48 : List Item := [
(1073744742,4,0x2b7adf558de78bf794,[]),
(1074266982,4,0x359effb57daba7af19c7794,[]),
(1074332262,4,0x1d73ddfd2f6b6bdca73d787f78c,[]),
(37110,8,0x329d6f38,[]),
(39030,7,0xce711ce217,[]),
(561270,7,0x2b8f477ace710,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p48 : chunk9_0p48.all (routeTest 9) := by decide +kernel
def chunk9_0p54 : List Item := [
(39270,4,0xad6b7b6ab98de74,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_0p54 : chunk9_0p54.all (routeTest 9) := by decide +kernel
def chunk9_0 := chunk9_0p0 ++ chunk9_0p6 ++ chunk9_0p12 ++ chunk9_0p18 ++ chunk9_0p24 ++ chunk9_0p30 ++ chunk9_0p36 ++ chunk9_0p42 ++ chunk9_0p48 ++ chunk9_0p54
theorem pieceschunk9_0 : chunk9_0.all (routeTest 9) := by
  simp only [chunk9_0,List.all_append,okchunk9_0p0,okchunk9_0p6,okchunk9_0p12,okchunk9_0p18,okchunk9_0p24,okchunk9_0p30,okchunk9_0p36,okchunk9_0p42,okchunk9_0p48,okchunk9_0p54,Bool.and_self]
def chunk9_1p0 : List Item := [
(561510,4,0x33cefad1b5fb7aefbebefddbd574,[]),
(626790,4,0xe777ac6549a73b9d539ed652b,[]),
(1052918,8,0xca738,[]),
(1054838,7,0x328e7b08e635dcef3bf77f7,[]),
(1053158,4,0x11cefb8d676b,[]),
(1055078,4,0x67f58fefddfef3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p0 : chunk9_1p0.all (routeTest 9) := by decide +kernel
def chunk9_1p6 : List Item := [
(1577318,4,0xcff18d773befdfddfdeb,[]),
(8392950,8,0x194ef38,[]),
(8394870,7,0x277aceb388e710,[]),
(8917110,7,0xca7386ef59ce20f,[]),
(8395110,4,0xcd63cceb9acc674,[]),
(8917350,4,0x673bdf738ffbbc7f33dfeb3bcbd74,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p6 : chunk9_1p6.all (routeTest 9) := by decide +kernel
def chunk9_1p12 : List Item := [
(8460390,4,0x37bee71eef318ee77eeff7bee71ff77947c7b8ceeb1ec73acee93,[]),
(16781558,8,0xda92b,[]),
(16783478,7,0x3358eab6cdab186f3bf77f7,[]),
(17305718,7,0x1aca72986f3bf77ef,[]),
(16781798,4,0x16aee2dbff79fed74,[]),
(16847078,4,0x33fdd76b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p12 : chunk9_1p12.all (routeTest 9) := by decide +kernel
def chunk9_1p18 : List Item := [
(16783718,4,0x7eb7adfb6f563bfde74,[]),
(17305958,4,0x2f6ae6b5efdf6af5bdfbd74,[]),
(16848998,4,0x67d6ed6d5a6f9eed3f7a57cd6f77fb52bda7ef3,[]),
(17371238,4,0x1a9fbd3ed7729dfdeb,[]),
(134222070,8,0x194d338,[]),
(134223990,7,0x5ab9c671ab66b1c439ee77f7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p18 : chunk9_1p18.all (routeTest 9) := by decide +kernel
def chunk9_1p24 : List Item := [
(134746230,7,0xfc738ae310f77ef,[]),
(134222310,4,0xceab6cdab1ac574,[]),
(134287590,4,0x1df56face7b2f5b36bc7b7ad149f3b39d75bad652b,[]),
(134224230,4,0x15bd6b7edbd58de74,[]),
(134746470,4,0x6735eb9bdffadfed5f6af6ae6bd74,[]),
(134289510,4,0x1da57beb76b6ad3beed3f7a56be6b7bfce1fff7796a56f3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p24 : chunk9_1p24.all (routeTest 9) := by decide +kernel
def chunk9_1p30 : List Item := [
(134811750,4,0x67ae6b53f7f7f9d7bfaca5eb,[]),
(536875254,8,0x194ef58,[]),
(536877174,7,0xd6b1ac437adfbf7,[]),
(537399414,7,0xd6b1886fef,[]),
(536875494,4,0xd4b5bd6d74,[]),
(536940774,4,0x1f76bdaddb6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p30 : chunk9_1p30.all (routeTest 9) := by decide +kernel
def chunk9_1p36 : List Item := [
(536877414,4,0x1ab5af6d57598de74,[]),
(537399654,4,0x1ad7ffeb3eb6d3d74,[]),
(536942694,4,0x6a96f6b74fdddaf6ff5a5af3,[]),
(537464934,4,0xfe9ca4fdffcebfaca5eb,[]),
(150995190,8,0x1dadbb6ac5b16bb328a97dadbd6ac5d273569,[]),
(150997110,7,0x19eda95679bdad99d77ad58d628e3bdc6f7f7,[11564334587077407369,13869577262405604489])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p36 : chunk9_1p36.all (routeTest 9) := by decide +kernel
def chunk9_1p42 : List Item := [
(150997350,4,0xcf6d5bd6e992abfb79314dbf5eb6f3bbbd76f794,[3793531211777483289,5963665898316022809]),
(151519590,4,0x1df67fd69ef6ab9b5b35f6ab5ebfbbdf6f794,[12737688315989500569,15033923792065053849]),
(553648374,8,0x6f5ada92b,[]),
(553650294,7,0x355b56358a37adfbf7,[]),
(553648614,4,0x2b6d6daeded7177b94,[]),
(553650534,4,0xadad7b5ed58cade75e7777b94,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p42 : chunk9_1p42.all (routeTest 9) := by decide +kernel
def chunk9_1p48 : List Item := [
(554172774,4,0x1e7deb66b95e73eb673d7777b94,[]),
(1610612982,8,0x194e778,[]),
(1610614902,7,0x359c231b8eff7,[]),
(1610615142,4,0x2b7dc67bc5f94,[]),
(1611137382,4,0x65abdbd7bc676fbe394,[]),
(37558,6,0x5ef588f672d5b10,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p48 : chunk9_1p48.all (routeTest 9) := by decide +kernel
def chunk9_1p54 : List Item := [
(39478,6,0x37df6212b5ec7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_1p54 : chunk9_1p54.all (routeTest 9) := by decide +kernel
def chunk9_1 := chunk9_1p0 ++ chunk9_1p6 ++ chunk9_1p12 ++ chunk9_1p18 ++ chunk9_1p24 ++ chunk9_1p30 ++ chunk9_1p36 ++ chunk9_1p42 ++ chunk9_1p48 ++ chunk9_1p54
theorem pieceschunk9_1 : chunk9_1.all (routeTest 9) := by
  simp only [chunk9_1,List.all_append,okchunk9_1p0,okchunk9_1p6,okchunk9_1p12,okchunk9_1p18,okchunk9_1p24,okchunk9_1p30,okchunk9_1p36,okchunk9_1p42,okchunk9_1p48,okchunk9_1p54,Bool.and_self]
def chunk9_2p0 : List Item := [
(561718,6,0x2cecef5856ad886b12d621857ac7,[]),
(627238,4,0xff95ea5ada728fcf6f4ed28fcf2ac6,[]),
(135862,6,0x3d6b56bdadde5b5bd6b53bd6,[]),
(137782,6,0x765fb3bf6beac7,[]),
(660022,6,0x577d673dc7,[]),
(201382,4,0x3aed6e8af5b9ff6b6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p0 : chunk9_2p0.all (routeTest 9) := by decide +kernel
def chunk9_2p6 : List Item := [
(725542,4,0x76bee77de777b7fb7fd673ce6,[]),
(266934,6,0x1dac42aeeff79aa9d0fdb5efbb6b,[]),
(268854,6,0x7759dfdd6be6b8743e7,[]),
(791094,6,0xee54efd9cfee9c7,[4891658004552828105]),
(332454,4,0x1d5ee7fbf6b9e7e7f5ceb6b,[]),
(856614,4,0x1df73bef3a9dedfede73ce6,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p6 : chunk9_2p6.all (routeTest 9) := by decide +kernel
def chunk9_2p12 : List Item := [
(1053366,6,0x16ffb4eddb73,[]),
(1055286,6,0xecbeeb5ec7,[]),
(1577526,6,0x15d53bf673dc7,[]),
(1053606,4,0x5bdadbb73,[]),
(1118886,4,0xb675b76b73,[]),
(1055526,4,0x2e695bdbfbaf3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p12 : chunk9_2p12.all (routeTest 9) := by decide +kernel
def chunk9_2p18 : List Item := [
(1577766,4,0x3cea77b7fb7b5f73ce6,[]),
(1120806,4,0xb9a56f6feed58dd37ef3,[]),
(1643046,4,0xd7de753bdbfdbfe73ce6,[]),
(8393398,6,0xbdeb0e5db10,[]),
(8395318,6,0x12d6359d5b128c358c4212d79c7,[]),
(8917558,6,0xcdb5f429cfee9c7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p18 : chunk9_2p18.all (routeTest 9) := by decide +kernel
def chunk9_2p24 : List Item := [
(8393638,4,0x19b6b7397ad4,[]),
(8458918,4,0xebbdade55aceb6b,[]),
(8395558,4,0x35a960f397ad4,[]),
(8917798,4,0x6bfcf39e7efad4,[]),
(8460838,4,0xf539ed4bfbd29db539e7ce9ca77b5297ad9ff7f8e78e6,[14587728229865152601]),
(8983078,4,0xed7dcf3f3da7395c73ce6,[14569784200103503961])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p24 : chunk9_2p24.all (routeTest 9) := by decide +kernel
def chunk9_2p30 : List Item := [
(536875702,6,0xbdeb0e5db10,[]),
(536877622,6,0xfd9dfb5ec7,[]),
(537399862,6,0x2bd673dc7,[]),
(536941222,4,0x2c6ffb5b76b73,[]),
(537465382,4,0xefe9ce79ffed39cab7fd673ce6,[]),
(1073746614,6,0x6b6bc6a515db10,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p30 : chunk9_2p30.all (routeTest 9) := by decide +kernel
def chunk9_2p36 : List Item := [
(1073748534,6,0x10959d5b5ec7,[]),
(1074270774,6,0xab39e8d7dc7,[281097886032282825]),
(1073812134,4,0x2d5d6eeed6773,[]),
(1074336294,4,0x51dafb9cafbcff776bf72adf73ce6,[]),
(537002678,6,0x358a4b08f63586291ed6292d618a47ace,[]),
(537004598,6,0x1b979dfb5ec7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p36 : chunk9_2p36.all (routeTest 9) := by decide +kernel
def chunk9_2p42 : List Item := [
(1073873590,6,0x4f3fe69d3b6179ff3565bb08,[]),
(1073875510,6,0x39c97ed277ed7ec2c7,[]),
(1311414,6,0x4f1b9e113dffddfee7f5ab0bd618a45bce,[]),
(1313334,6,0x3be75bf7af61ecbbe7,[]),
(1835574,6,0x66edefe6ca77dcfea1c7,[5630257689117412425]),
(1311654,4,0xcf3b3bee3d9abfec77f6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p42 : chunk9_2p42.all (routeTest 9) := by decide +kernel
def chunk9_2p48 : List Item := [
(1376934,4,0x1a7397bd7d6a579cc,[13260925283833395225]),
(1313574,4,0xf31d9ffbf977ee7edbdbfff37bb8e6,[]),
(1835814,4,0x34efb9acf33ee79f9cd7dfd7b8e6,[12808602692945621145]),
(1378854,4,0x6766e73f9cc,[]),
(1901094,4,0x3396f3bdcc,[13258674033775523865]),
(537133750,6,0x73149e11cc43d3c6b0c5235cc538bd618a45bce,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p48 : chunk9_2p48.all (routeTest 9) := by decide +kernel
def chunk9_2p54 : List Item := [
(537135670,6,0x6fceb5ed883be7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_2p54 : chunk9_2p54.all (routeTest 9) := by decide +kernel
def chunk9_2 := chunk9_2p0 ++ chunk9_2p6 ++ chunk9_2p12 ++ chunk9_2p18 ++ chunk9_2p24 ++ chunk9_2p30 ++ chunk9_2p36 ++ chunk9_2p42 ++ chunk9_2p48 ++ chunk9_2p54
theorem pieceschunk9_2 : chunk9_2.all (routeTest 9) := by
  simp only [chunk9_2,List.all_append,okchunk9_2p0,okchunk9_2p6,okchunk9_2p12,okchunk9_2p18,okchunk9_2p24,okchunk9_2p30,okchunk9_2p36,okchunk9_2p42,okchunk9_2p48,okchunk9_2p54,Bool.and_self]
def chunk9_3p0 : List Item := [
(537657910,6,0xdeff653bee7a1c7,[]),
(537723430,4,0xf719cb79dcc,[]),
(1074004662,6,0x3bccbb73c55535f7995bb08,[]),
(1074006582,6,0xee62ee3335c42f5c43e7,[2713950980362342857,11255205242809708617,11111103248906937417]),
(1074528822,6,0xed788cd54efb9ecea1c7,[1023075270317395017]),
(1074594342,4,0xe3396e73cec,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p0 : chunk9_3p0.all (routeTest 9) := by decide +kernel
def chunk9_3p6 : List Item := [
(9437878,6,0x4b088635ed6212d618a45bce,[]),
(9439798,6,0xefb588c256f3dd856b08979c7,[]),
(9962038,6,0xefb08539fa469c7,[]),
(9440038,4,0x3fe9798eeead289ed9d7b5989f99f49c6,[]),
(9962278,4,0x69de6b1cf3bceaf3dc6,[]),
(10027558,4,0x1cb76b8f3bdcc,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p6 : chunk9_3p6.all (routeTest 9) := by decide +kernel
def chunk9_3p12 : List Item := [
(17826486,6,0x6ef29efd6f7f6f56e6e,[]),
(17828406,6,0x25df3ae7,[]),
(18350646,6,0x1653bee7f5c7,[]),
(17892006,4,0x37adb9cb579cc,[]),
(18416166,4,0x19cb3bdcc,[]),
(135266998,6,0x1896110f2b1ac3148c4b93d618a45bce,[6098784332481872201])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p12 : chunk9_3p12.all (routeTest 9) := by decide +kernel
def chunk9_3p18 : List Item := [
(135268918,6,0xef9dfb5ec7,[6098776086144663881,3793531211793211721]),
(135791158,6,0x3965391e73edeea1c7,[]),
(135267238,4,0x16b3edaf5a3336a72f19dabc5bfe3ed19f9cc,[5828568354902556761,3523323480551104601]),
(135332518,4,0x1d59b9ee69dfe5b4b579cc,[3552461913069853721]),
(135856678,4,0xef4ce3bdcc,[]),
(537920182,6,0x6ef29ebded6dea56e6e,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p18 : chunk9_3p18.all (routeTest 9) := by decide +kernel
def chunk9_3p24 : List Item := [
(537922102,6,0x4bceb5ec7,[]),
(538444342,6,0xb29df73dc7,[]),
(537920422,4,0x16f6b6cf3b73,[]),
(537985702,4,0xdaf5b5a9cc,[]),
(537922342,4,0xb3ae6b6ada8baf3,[]),
(538444582,4,0x73b56f7d8e79f1a7effe7b8e6,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p24 : chunk9_3p24.all (routeTest 9) := by decide +kernel
def chunk9_3p30 : List Item := [
(537987622,4,0x7b56b9dcc,[]),
(538509862,4,0x397a79dcc,[]),
(1074791094,6,0x421db55b73,[]),
(1074793014,6,0x19966d275af9c7ec7,[]),
(1075315254,6,0x3f64594efb9ecea1c7,[1019697570596867145]),
(1074791334,4,0xfe6badbb73,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p30 : chunk9_3p30.all (routeTest 9) := by decide +kernel
def chunk9_3p36 : List Item := [
(1074856614,4,0xd2f39b696a5a9cc,[13260925282759915545]),
(1074793254,4,0xb3bf737f36d7f598baf3,[]),
(1075315494,4,0x188b5df7358e79dd9eb7bf73ce6,[12808602691872141465]),
(1074858534,4,0x6d3adb75cec,[12775798762465539225]),
(1075380774,4,0x19cb6fdce73cec,[13258674032702044185]),
(1610613430,6,0x2d6ec5b10,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p36 : chunk9_3p36.all (routeTest 9) := by decide +kernel
def chunk9_3p42 : List Item := [
(1610615350,6,0x1d5b5ec7,[]),
(1611137590,6,0x55bee7a1c7,[]),
(1611203110,4,0x38dc72f8e73cec,[]),
(38070,6,0x517bce25e96e71cdb10,[]),
(39990,6,0x37df6212b5ec7,[]),
(562230,6,0x11d6f384e6d887f388e710cfec7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p42 : chunk9_3p42.all (routeTest 9) := by decide +kernel
def chunk9_3p48 : List Item := [
(627750,4,0x15f52dfb73bade3293f379be527e26c6,[]),
(1053878,6,0x1bdeff19dbbd86f7f1cdb73,[]),
(1055798,6,0x465676ff6beac7,[]),
(1578038,6,0x3aefd9df7b6cdee7e7,[]),
(1054118,4,0xb773b8e773,[]),
(1119398,4,0x5b59df71ebb7bfce773,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p48 : chunk9_3p48.all (routeTest 9) := by decide +kernel
def chunk9_3p54 : List Item := [
(1056038,4,0xb9a4edfef3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_3p54 : chunk9_3p54.all (routeTest 9) := by decide +kernel
def chunk9_3 := chunk9_3p0 ++ chunk9_3p6 ++ chunk9_3p12 ++ chunk9_3p18 ++ chunk9_3p24 ++ chunk9_3p30 ++ chunk9_3p36 ++ chunk9_3p42 ++ chunk9_3p48 ++ chunk9_3p54
theorem pieceschunk9_3 : chunk9_3.all (routeTest 9) := by
  simp only [chunk9_3,List.all_append,okchunk9_3p0,okchunk9_3p6,okchunk9_3p12,okchunk9_3p18,okchunk9_3p24,okchunk9_3p30,okchunk9_3p36,okchunk9_3p42,okchunk9_3p48,okchunk9_3p54,Bool.and_self]
def chunk9_4p0 : List Item := [
(1578278,4,0xf3bbdbfd9df7f8e6,[]),
(1121318,4,0xcfee6ebb7fcd8dd37ef3,[]),
(1643558,4,0x2ddcfde777b7fb77f97f8e6,[12413085820538505241]),
(8393910,6,0xa2f79c6f315db10,[]),
(8395830,6,0x8c738ce6d894614ce239c4252ff9c7,[6492468868888789449]),
(8918070,6,0x3bcf6b79c2739b620e7a327,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p0 : chunk9_4p0.all (routeTest 9) := by decide +kernel
def chunk9_4p6 : List Item := [
(8394150,4,0x2d9deb3397ad4,[]),
(8459430,4,0x1cc6bdf6e7b9de939d676b,[]),
(8396070,4,0x6759960f397ad4,[]),
(8918310,4,0x33cf7b8e79f51efad4,[]),
(8461350,4,0x7a92d6f7ca5bfe777f9e7bd6a71cf3f33fde9d994bd6c78e6,[11918215428194230809]),
(8983590,4,0xe77facf3796a5e7e6f3feb7b6ca5d97f8e6,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p6 : chunk9_4p6.all (routeTest 9) := by decide +kernel
def chunk9_4p12 : List Item := [
(536876214,6,0x33b5e3315db10,[]),
(536878134,6,0x1884adfb5ec7,[]),
(537400374,6,0x3d673ddecdbe7,[]),
(536876454,4,0x19b6e7297ad4,[]),
(536941734,4,0x16cee91cdb73,[]),
(536878374,4,0xd73ded4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p12 : chunk9_4p12.all (routeTest 9) := by decide +kernel
def chunk9_4p18 : List Item := [
(537400614,4,0x6b65e73fad4,[]),
(536943654,4,0x2d5a5ae6ddb5f35af3,[]),
(537465894,4,0x14b67f9b3cfbcbbdf4d9d6cbce6,[]),
(9438390,6,0x6af38de52bde708,[]),
(9440310,6,0xedb7ace2516f239c23da8e5b84e708979c7,[]),
(9962550,6,0x1df6b10665bddfed94a3cecbf0873727,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p18 : chunk9_4p18.all (routeTest 9) := by decide +kernel
def chunk9_4p24 : List Item := [
(9440550,4,0x3d994b5163ad289edacf3dacc7d9938e6,[]),
(9962790,4,0x79cc6e5bfff52d639e7ef9cd73ce6,[]),
(10028070,4,0x1fceb9ab5e78dcb5e73bdcc,[]),
(17826998,6,0xf5bceeff76ba3ee73773,[6675240686722007881]),
(17828918,6,0x1dcf656fbae7,[6675232440384799561]),
(18351158,6,0xdf759dbbf673d0dee7e7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p24 : chunk9_4p24.all (routeTest 9) := by decide +kernel
def chunk9_4p30 : List Item := [
(17892518,4,0x7db9de57fb7f7b9f9cc,[]),
(18416678,4,0x6eb7eb737ed73cec,[]),
(135267510,6,0x778b739baf5b194b57e6fb9ecbb08,[6098782133458616649]),
(135269430,6,0x1d8b732fd9dfb5ec7,[6098773887121408329,5963665898331750729]),
(135791670,6,0x1d4f7eeb36fc73db9c5907,[15169023534533232969]),
(135267750,4,0xef92d765af9479acf6d5ef3319f2398adf3bdbf15bfadef9cc,[5828566155879301209])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p30 : chunk9_4p30.all (routeTest 9) := by decide +kernel
def chunk9_4p36 : List Item := [
(135333030,4,0xeb56dcf1f7e2d315bf375a7adef9cc,[3552461913069853209]),
(135857190,4,0x3ae6af31e39b1c5dad73cec,[]),
(537920694,6,0x19c236e45b73,[]),
(537922614,6,0x1297eceb5ec7,[]),
(538444854,6,0xdfdd673f2ec23e7,[]),
(537920934,4,0x5b3bf6b3173773,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p36 : chunk9_4p36.all (routeTest 9) := by decide +kernel
def chunk9_4p42 : List Item := [
(537986214,4,0x6bb2bcdb7b9f9cc,[]),
(537922854,4,0xb5ae6b6ad98baf3,[]),
(538445094,4,0x798efe5ac73cfe779ae7e4e6,[]),
(537988134,4,0x3d975bf675cec,[]),
(538510374,4,0x1bdf7657efb9ad73cec,[]),
(1074791606,6,0xba319db519c5b73,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p42 : chunk9_4p42.all (routeTest 9) := by decide +kernel
def chunk9_4p48 : List Item := [
(1074793526,6,0x335fe5b843ad7cfec7,[]),
(1075315766,6,0x9c42d9c21f8467e7,[]),
(1074791846,4,0xfa73dcee31cb773,[]),
(1074857126,4,0x1b5e539b677b9adcc,[]),
(1074793766,4,0x5ab1fdcd2ebaf3,[]),
(1075316006,4,0x1cc6ff1dcb1ccfbcfd73b2d7e4e6,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p48 : chunk9_4p48.all (routeTest 9) := by decide +kernel
def chunk9_4p54 : List Item := [
(1074859046,4,0x3b977edd4ffad75cec,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_4p54 : chunk9_4p54.all (routeTest 9) := by decide +kernel
def chunk9_4 := chunk9_4p0 ++ chunk9_4p6 ++ chunk9_4p12 ++ chunk9_4p18 ++ chunk9_4p24 ++ chunk9_4p30 ++ chunk9_4p36 ++ chunk9_4p42 ++ chunk9_4p48 ++ chunk9_4p54
theorem pieceschunk9_4 : chunk9_4.all (routeTest 9) := by
  simp only [chunk9_4,List.all_append,okchunk9_4p0,okchunk9_4p6,okchunk9_4p12,okchunk9_4p18,okchunk9_4p24,okchunk9_4p30,okchunk9_4p36,okchunk9_4p42,okchunk9_4p48,okchunk9_4p54,Bool.and_self]
def chunk9_5p0 : List Item := [
(1075381286,4,0x7f7ed5e7bf6e5ad73cec,[]),
(1610613942,6,0x1b5e3315db10,[]),
(1610615862,6,0x15cda2dc21d5b5ec7,[]),
(1611138102,6,0x62d4cbb087d188a23e7,[11278476405869037897,11137738917546477897]),
(1611203622,4,0xa35e6737365b9b76bcec,[]),
(1085622,6,0x19c6f198db73,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p0 : chunk9_5p0.all (routeTest 9) := by decide +kernel
def chunk9_5p6 : List Item := [
(1087542,6,0x1ec4256beac7,[]),
(1609782,6,0x4e71676f59c292896f59d630857ac7,[]),
(1085862,4,0x16d677d8e773,[]),
(1151142,4,0x2dbf471ace773,[]),
(1087782,4,0x6b6adacc6f3,[]),
(1610022,4,0x15eb6ffe3f6fbd2afeb78e6,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p6 : chunk9_5p6.all (routeTest 9) := by decide +kernel
def chunk9_5p12 : List Item := [
(1153062,4,0xdffc6ecbd6b1af3,[]),
(1675302,4,0xb773ad652776757b79daca4e6,[12413085820538473497]),
(16814262,6,0xddb73,[]),
(16816182,6,0x1e8c256beac7,[]),
(17338422,6,0x1e4a14ef5eda96b29ad21257ac7,[]),
(16814502,4,0x19dda7297ad4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p12 : chunk9_5p12.all (routeTest 9) := by decide +kernel
def chunk9_5p18 : List Item := [
(16879782,4,0x2dbedb73,[]),
(16816422,4,0x63ded4,[]),
(17338662,4,0x15aa9ad58d6e7bfad4,[]),
(16881702,4,0x46b4b5cd2f5bf535af3,[]),
(17403942,4,0xff95ea59493bb5e76527f2ac6,[]),
(536907958,6,0x6b198db10,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p18 : chunk9_5p18.all (routeTest 9) := by decide +kernel
def chunk9_5p24 : List Item := [
(536909878,6,0xf6212b5ec7,[]),
(537432118,6,0x3b79d6149b621896b1057ac7,[]),
(536910118,4,0x6ab73ded4,[]),
(537432358,4,0x34af56e7bfad4,[]),
(537497638,4,0x3f9f2bd4b69ca49dd9d7b5949f99f2ac6,[]),
(1073778870,6,0x19c6b798db10,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p24 : chunk9_5p24.all (routeTest 9) := by decide +kernel
def chunk9_5p30 : List Item := [
(1073780790,6,0x7612b5ec7,[]),
(1074303030,6,0xedeb38526d886239c42c7,[]),
(1073781030,4,0x193ded4,[]),
(1074303270,4,0xcc6b73ded4,[]),
(1074368550,4,0x14b6b34b6b2972927bbadacdedaca4e6,[]),
(17830070,6,0x6f6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p30 : chunk9_5p30.all (routeTest 9) := by decide +kernel
def chunk9_5p36 : List Item := [
(17831990,6,0x97656fbae7,[]),
(17830310,4,0x1dbcff6b,[]),
(17832230,4,0x695bdbfbaf3,[]),
(18354470,4,0x7994ef6ff6f38dd37deb,[]),
(135270582,6,0x69cab632993b08,[]),
(135272502,6,0x7632fd9dfb5ec7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p36 : chunk9_5p36.all (routeTest 9) := by decide +kernel
def chunk9_5p42 : List Item := [
(135270822,4,0xdeb65da56b598f73e35b2e7ca2b,[]),
(135272742,4,0xb9fb6f66d175ce6,[]),
(135794982,4,0x3ceaff9d6967bfbfacd73ce6,[]),
(537923766,6,0x16dbb6b,[]),
(537925686,6,0x97eceb5ec7,[]),
(537924006,4,0x3b76f6b6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p42 : chunk9_5p42.all (routeTest 9) := by decide +kernel
def chunk9_5p48 : List Item := [
(537925926,4,0x5cd6d5b598baf3,[]),
(538448166,4,0x79b7ff3ada719eb,[]),
(1074794678,6,0x2adb93b6b,[]),
(1074796598,6,0x663843ad7cfec7,[]),
(1074794918,4,0x11ced39ee76b,[]),
(1074796838,4,0x693af3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p48 : chunk9_5p48.all (routeTest 9) := by decide +kernel
def chunk9_5p54 : List Item := [
(1075319078,4,0x79adf719eb,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_5p54 : chunk9_5p54.all (routeTest 9) := by decide +kernel
def chunk9_5 := chunk9_5p0 ++ chunk9_5p6 ++ chunk9_5p12 ++ chunk9_5p18 ++ chunk9_5p24 ++ chunk9_5p30 ++ chunk9_5p36 ++ chunk9_5p42 ++ chunk9_5p48 ++ chunk9_5p54
theorem pieceschunk9_5 : chunk9_5.all (routeTest 9) := by
  simp only [chunk9_5,List.all_append,okchunk9_5p0,okchunk9_5p6,okchunk9_5p12,okchunk9_5p18,okchunk9_5p24,okchunk9_5p30,okchunk9_5p36,okchunk9_5p42,okchunk9_5p48,okchunk9_5p54,Bool.and_self]
def chunk9_6p0 : List Item := [
(25170102,6,0x2adbca76b,[]),
(25172022,6,0x795094256b7a4f75a598aadaf66d186a12d79c7,[6492468868872013257]),
(25694262,6,0x3dfeb728539e7,[]),
(25170342,4,0xad1adbce9d397ad4,[6492468868872014937]),
(25235622,4,0x677aca76b,[]),
(25172262,4,0x1bfaf48f397ad4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p0 : chunk9_6p0.all (routeTest 9) := by decide +kernel
def chunk9_6p6 : List Item := [
(25694502,4,0x1e6b6d3cffbce79df1efad4,[]),
(25237542,4,0x1ea6f94b79bbcb7fbd29d6dff6af39e7ce9ca77b5297ad9e779bff8e6,[11846162232202813977]),
(25759782,4,0x1cf33b5e725eb,[]),
(545263798,6,0x1ad63794bb6b,[]),
(545265718,6,0x4b58d5b128c358c4212d79c7,[]),
(545787958,6,0xc214e7e9c7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p6 : chunk9_6p6.all (routeTest 9) := by decide +kernel
def chunk9_6p12 : List Item := [
(545265958,4,0x6b52c1ed4,[]),
(545788198,4,0xd73ce79ed4,[]),
(545331238,4,0x533b97f7a53b0a73cfa729ded4a5eb6358e78e6,[]),
(1082134710,6,0x6738de32993b6b,[]),
(1082136630,6,0x8e719deb36c4a30a6718849c7,[]),
(1082658870,6,0x754e7e5c7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p12 : chunk9_6p12.all (routeTest 9) := by decide +kernel
def chunk9_6p18 : List Item := [
(1082136870,4,0x19b6b35b6b31ac4f4,[]),
(1082659110,4,0xce5d2576dd73cf4,[]),
(1082202150,4,0x9525baef52b514ecabae79faed6b3b54a56928e6,[]),
(150999222,6,0x490f5ad5ff56179214b921ebfd64b53bd6,[6069905659569327177]),
(151001142,6,0x1d9465fb3abeb5ec7,[]),
(151523382,6,0x3adf59e7,[6067654409511455817])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p18 : chunk9_6p18.all (routeTest 9) := by decide +kernel
def chunk9_6p24 : List Item := [
(150999462,4,0x7df535ab397ad4,[]),
(151064742,4,0x23df7549d52d5bfac6379d7ff8ceeb52b,[3484912041827895897,5816648549332814937]),
(151001382,4,0x63ded4,[]),
(151523622,4,0xfd4d6fb9e73fad4,[]),
(151066662,4,0xb59deefeb4b5cf5bcbfebd8e6,[]),
(151588902,4,0x1cf3ba2dff9c9b3ce6,[3770820799110466137])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p24 : chunk9_6p24.all (routeTest 9) := by decide +kernel
def chunk9_6p30 : List Item := [
(553652406,6,0xb6f6b,[]),
(553654326,6,0x12fd9dfb5ec7,[]),
(554176566,6,0xaf59e7,[]),
(553652646,4,0x6b769cad4,[]),
(553717926,4,0x16ddb6b,[]),
(553654566,4,0x31ed4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p30 : chunk9_6p30.all (routeTest 9) := by decide +kernel
def chunk9_6p36 : List Item := [
(554176806,4,0x1ace79ed4,[]),
(553719846,4,0xb5696b9b7ff5b5f35af3,[]),
(554242086,4,0x39e677bee4d9eb,[]),
(1090523318,6,0xab6f6b,[]),
(1090525238,6,0x212b3ad7fd6c7,[]),
(1091047478,6,0xeab2e559e7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p36 : chunk9_6p36.all (routeTest 9) := by decide +kernel
def chunk9_6p42 : List Item := [
(1090523558,4,0x2d5ceeae9cad4,[]),
(1090588838,4,0x33bb576b,[]),
(1090525478,4,0x6b5cf4,[]),
(1091047718,4,0xd6ad9d5b3cf4,[]),
(1090590758,4,0x5b3befeb4b5cd6adbf5b1af3,[]),
(1091112998,4,0x353f79bb5fb9df4d9eb,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p42 : chunk9_6p42.all (routeTest 9) := by decide +kernel
def chunk9_6p48 : List Item := [
(671092918,6,0x93b1a75b10,[]),
(671094838,6,0x111fd9d8b5ec7,[]),
(671617078,6,0x7adf73dc7,[]),
(671093158,4,0xd5bd397ad4,[]),
(671158438,4,0x1bdaf19ca49bced652b,[]),
(671095078,4,0xd73ded4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p48 : chunk9_6p48.all (routeTest 9) := by decide +kernel
def chunk9_6p54 : List Item := [
(671617318,4,0x68d6fb9e73fad4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_6p54 : chunk9_6p54.all (routeTest 9) := by decide +kernel
def chunk9_6 := chunk9_6p0 ++ chunk9_6p6 ++ chunk9_6p12 ++ chunk9_6p18 ++ chunk9_6p24 ++ chunk9_6p30 ++ chunk9_6p36 ++ chunk9_6p42 ++ chunk9_6p48 ++ chunk9_6p54
theorem pieceschunk9_6 : chunk9_6.all (routeTest 9) := by
  simp only [chunk9_6,List.all_append,okchunk9_6p0,okchunk9_6p6,okchunk9_6p12,okchunk9_6p18,okchunk9_6p24,okchunk9_6p30,okchunk9_6p36,okchunk9_6p42,okchunk9_6p48,okchunk9_6p54,Bool.and_self]
def chunk9_7p0 : List Item := [
(671160358,4,0xb5ab4b5ceeadffebd8e6,[]),
(671682598,4,0x7dce79ddcd79c9b3ce6,[]),
(1207963830,6,0x19c4b3155b10,[]),
(1207965750,6,0x563843ab6be6c7,[]),
(1208487990,6,0xab39f5a61c7,[]),
(1207964070,4,0xcd6729cad4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p0 : chunk9_7p0.all (routeTest 9) := by decide +kernel
def chunk9_7p6 : List Item := [
(1208029350,4,0x1dcc6b9adf35cd6f6a293ad67adae52b,[]),
(1207965990,4,0xd6b5cf4,[]),
(1208488230,4,0x372b9b3bf5b3cf4,[12808602691738968729]),
(1208031270,4,0xfd6d6efeb4b5cf6fe715b5ce6,[]),
(1208553510,4,0xe6a5e7765c9b3ce6,[]),
(1610617014,6,0x2db93b6b,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p6 : chunk9_7p6.all (routeTest 9) := by decide +kernel
def chunk9_7p12 : List Item := [
(1610618934,6,0xc21d5b5ec7,[]),
(1611141174,6,0x2ace7fdc7,[]),
(1610617254,4,0x199cad4,[]),
(1610682534,4,0x5dd9ddb6b,[]),
(1610619174,4,0xd6b5cf4,[]),
(1611141414,4,0xcd9d8b3cf4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p12 : chunk9_7p12.all (routeTest 9) := by decide +kernel
def chunk9_7p18 : List Item := [
(1610684454,4,0x2d5a5ae6b56d5b1af3,[]),
(1611206694,4,0xe7292f37f2ed3b594d9eb,[]),
(687866038,6,0x2a7493548f354d5b148f2a9292d8a47ace,[]),
(687867958,6,0x12f3abeb5ec7,[]),
(687868198,4,0xe5ec63ded4,[]),
(688390438,4,0x3cf39acf3fad4,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p18 : chunk9_7p18.all (routeTest 9) := by decide +kernel
def chunk9_7p24 : List Item := [
(1224736950,6,0xab4a39ada2d7257272979ada2d72d28,[]),
(1224738870,6,0xacab275aed656c7,[]),
(1224739110,4,0x1635cf4,[]),
(1225261350,4,0x76ed35aad73cf4,[]),
(1627390134,6,0x2adb93b6b,[]),
(1627392054,6,0x49d6bd6c7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p24 : chunk9_7p24.all (routeTest 9) := by decide +kernel
def chunk9_7p30 : List Item := [
(1627390374,4,0x56d9dbad4,[]),
(1627392294,4,0x1635cf4,[]),
(1627914534,4,0x35c769ad673cf4,[]),
(9474198,5,0x198e7194e708,[]),
(9476118,5,0x36bbd67128c738447384ef59ce107,[]),
(9476358,4,0xb674ab73b5d66263f3d64b7b5ceabacc4e5,[12403833430185091641,14575093879191258201])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p30 : chunk9_7p30.all (routeTest 9) := by decide +kernel
def chunk9_7p36 : List Item := [
(9998598,4,0x166fb49ea73dd677bc78c76a5dd8a73dd677bc74e5,[]),
(17862806,5,0x6f73,[]),
(17864726,5,0x76568d6e7,[]),
(18386966,5,0x7ece9365ed79486a13ad5bf14f6a7,[]),
(17928326,4,0x577eee773,[]),
(18452486,4,0x777fdcd53631fdff6acd4d4e5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p36 : chunk9_7p36.all (routeTest 9) := by decide +kernel
def chunk9_7p42 : List Item := [
(135303318,5,0x26b8ca708,[]),
(135305238,5,0x373683b568d6d5bdaa7,[]),
(135827478,5,0xae7556eb29c292882a164f6a7,[]),
(135303558,4,0xb76beb58b5944deb68bdae633,[]),
(135368838,4,0x2d639ce8d696b594f7deea933,[]),
(135892998,4,0x3aed37b5ca6c63bbd6d79b94d4e5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p42 : chunk9_7p42.all (routeTest 9) := by decide +kernel
def chunk9_7p48 : List Item := [
(537956502,5,0x1ac6f314d773,[]),
(537958422,5,0x1ec4256adea7,[]),
(538480662,5,0x56b0dde7585251ad5aa7,[]),
(537956742,4,0x16f6b7e96b73,[]),
(538022022,4,0x16de7d2d6b73,[]),
(537958662,4,0x316f3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p48 : chunk9_7p48.all (routeTest 9) := by decide +kernel
def chunk9_7p54 : List Item := [
(538480902,4,0x6651aab56ffbc63d4e5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_7p54 : chunk9_7p54.all (routeTest 9) := by decide +kernel
def chunk9_7 := chunk9_7p0 ++ chunk9_7p6 ++ chunk9_7p12 ++ chunk9_7p18 ++ chunk9_7p24 ++ chunk9_7p30 ++ chunk9_7p36 ++ chunk9_7p42 ++ chunk9_7p48 ++ chunk9_7p54
theorem pieceschunk9_7 : chunk9_7.all (routeTest 9) := by
  simp only [chunk9_7,List.all_append,okchunk9_7p0,okchunk9_7p6,okchunk9_7p12,okchunk9_7p18,okchunk9_7p24,okchunk9_7p30,okchunk9_7p36,okchunk9_7p42,okchunk9_7p48,okchunk9_7p54,Bool.and_self]
def chunk9_8p0 : List Item := [
(538023942,4,0x7fc62d6d6a96f3,[]),
(538546182,4,0x7674ef6b29b18f5ceabaca4e5,[]),
(1610649750,5,0xcef198d710,[]),
(1610651670,5,0x4235adea7,[]),
(1611173910,5,0x1bbd670a4d71055aa7,[]),
(1611239430,4,0x1c8bb3a6eb29ad9aa498edceb926eb29b54e5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_8p0 : chunk9_8p0.all (routeTest 9) := by decide +kernel
def chunk9_8p6 : List Item := [
(554700950,5,0x6f6b,[]),
(554702870,5,0x1fb3ae7,[]),
(672141462,5,0x198eb194eb08,[]),
(672143382,5,0x11fd9d5bdaa7,[]),
(672141702,4,0x1bd6d6b31b28de35b4e7ca2b,[]),
(672143622,4,0xb98a7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_8p6 : chunk9_8p6.all (routeTest 9) := by decide +kernel
def chunk9_8p12 : List Item := [
(672665862,4,0x166b9a5798a7,[]),
(1611665558,5,0x26bb8b76b,[]),
(1611667478,5,0xc21b5bdaa7,[]),
(1611665798,4,0x1bbae76b,[]),
(1611667718,4,0xb98a7,[]),
(1612189958,4,0x39a5798a7,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_8p12 : chunk9_8p12.all (routeTest 9) := by decide +kernel
def chunk9_8p18 : List Item := [
(1619005590,5,0x339c6f298b76b,[]),
(1619007510,5,0x238cbeb894608745a7,[]),
(1619529750,5,0x25ad7b9a7,[]),
(1619007750,4,0x152d634,[]),
(1619529990,4,0xca6d5735f4,[]),
(1619073030,4,0x6b92e6bdaa31dcd724e5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem okchunk9_8p18 : chunk9_8p18.all (routeTest 9) := by decide +kernel
def chunk9_8 := chunk9_8p0 ++ chunk9_8p6 ++ chunk9_8p12 ++ chunk9_8p18
theorem pieceschunk9_8 : chunk9_8.all (routeTest 9) := by
  simp only [chunk9_8,List.all_append,okchunk9_8p0,okchunk9_8p6,okchunk9_8p12,okchunk9_8p18,Bool.and_self]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows9 := chunk9_0 ++ chunk9_1 ++ chunk9_2 ++ chunk9_3 ++ chunk9_4 ++ chunk9_5 ++ chunk9_6 ++ chunk9_7 ++ chunk9_8
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_0 : chunk9_0.all (routeTest 9) := pieceschunk9_0
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_1 : chunk9_1.all (routeTest 9) := pieceschunk9_1
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_2 : chunk9_2.all (routeTest 9) := pieceschunk9_2
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_3 : chunk9_3.all (routeTest 9) := pieceschunk9_3
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_4 : chunk9_4.all (routeTest 9) := pieceschunk9_4
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_5 : chunk9_5.all (routeTest 9) := pieceschunk9_5
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_6 : chunk9_6.all (routeTest 9) := pieceschunk9_6
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_7 : chunk9_7.all (routeTest 9) := pieceschunk9_7
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok9_8 : chunk9_8.all (routeTest 9) := pieceschunk9_8
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass9 : rows9.all (routeTest 9) := by
  simp only [rows9,List.all_append,ok9_0,ok9_1,ok9_2,ok9_3,ok9_4,ok9_5,ok9_6,ok9_7,ok9_8,Bool.and_self]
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
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso9 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1385783832008018416201096534951902764123875563907109123, 1530900852477531365737186836795318132733217603450245376, 1385783832007658726762411211430574886166157103572914435, 1530900663897394314649119918822676262572675626300905728, 1385783643427521675674344293457933016005615126423574787, 1530900663896854780491091933540684445636097935799656704, 1385783643426982141516316308175941199069037435922325763, 1530900286736041144156930112313408888378436290999556352, 1385783266266168505182154486948665641811375791122225411, 1530900286735861299437587450552744949399577060832502016, 1385783266265988660462811825188001702832516560955171075, 1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 1529451041470651589138000817434821166173696549439606816, 1387233643014538503361597230791071852725678157583552547, 1529450852890514538049933899462179296013154572290267168, 1387233454434401452273530312818429982565136180434212899, 1529450852889975003891905914180187479076576881789018144, 1387233454433861918115502327536438165628558489932963875, 1529450475729161367557744092952911921818915236988917792, 1387233077273048281781340506309162608370896845132863523, 1529450475728981522838401431192247982840056006821863456, 1387233077272868437061997844548498669392037614965809187]
def leftIds := rows9.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
def leftK0 : List (List N) := [[5, 6, 9, 10], [5, 6, 9, 12]]
def leftK1 : List (List N) := [[5, 6, 9, 15], [5, 6, 9, 17]]
def leftK2 : List (List N) := [[5, 6, 9, 18], [5, 6, 9, 20]]
def leftK3 : List (List N) := [[5, 6, 9, 23], [5, 6, 9, 24]]
def leftK4 : List (List N) := [[5, 6, 9, 27], [5, 6, 9, 29]]
def leftK5 : List (List N) := [[5, 6, 9, 30], [5, 6, 10, 12]]
def leftK6 : List (List N) := [[5, 6, 10, 15], [5, 6, 10, 17]]
def leftK7 : List (List N) := [[5, 6, 10, 18], [5, 6, 10, 20]]
def leftK8 : List (List N) := [[5, 6, 10, 23], [5, 6, 10, 24]]
def leftK9 : List (List N) := [[5, 6, 10, 27], [5, 6, 10, 29]]
def leftK10 : List (List N) := [[5, 6, 10, 30], [5, 6, 12, 15]]
def leftK11 : List (List N) := [[5, 6, 12, 17], [5, 6, 12, 18]]
def leftK12 : List (List N) := [[5, 6, 12, 20], [5, 6, 12, 23]]
def leftK13 : List (List N) := [[5, 6, 12, 24], [5, 6, 12, 27]]
def leftK14 : List (List N) := [[5, 6, 12, 29], [5, 6, 12, 30]]
def leftK15 : List (List N) := [[5, 6, 15, 17], [5, 6, 15, 18]]
def leftK16 : List (List N) := [[5, 6, 15, 20], [5, 6, 15, 23]]
def leftK17 : List (List N) := [[5, 6, 15, 24], [5, 6, 15, 27]]
def leftK18 : List (List N) := [[5, 6, 15, 29], [5, 6, 15, 30]]
def leftK19 : List (List N) := [[5, 6, 17, 18], [5, 6, 17, 20]]
def leftK20 : List (List N) := [[5, 6, 17, 23], [5, 6, 17, 24]]
def leftK21 : List (List N) := [[5, 6, 17, 27], [5, 6, 17, 29]]
def leftK22 : List (List N) := [[5, 6, 17, 30], [5, 6, 18, 20]]
def leftK23 : List (List N) := [[5, 6, 18, 23], [5, 6, 18, 24]]
def leftK24 : List (List N) := [[5, 6, 18, 27], [5, 6, 18, 29]]
def leftK25 : List (List N) := [[5, 6, 18, 30], [5, 6, 20, 23]]
def leftK26 : List (List N) := [[5, 6, 20, 24], [5, 6, 20, 27]]
def leftK27 : List (List N) := [[5, 6, 20, 29], [5, 6, 20, 30]]
def leftK28 : List (List N) := [[5, 6, 23, 24], [5, 6, 23, 27]]
def leftK29 : List (List N) := [[5, 6, 23, 29], [5, 6, 23, 30]]
def leftK30 : List (List N) := [[5, 6, 24, 27], [5, 6, 24, 29]]
def leftK31 : List (List N) := [[5, 6, 24, 30], [5, 6, 27, 29]]
def leftK32 : List (List N) := [[5, 6, 27, 30], [5, 6, 29, 30]]
def leftK33 : List (List N) := [[5, 9, 10, 12], [5, 9, 10, 15]]
def leftK34 : List (List N) := [[5, 9, 10, 17], [5, 9, 10, 18]]
def leftK35 : List (List N) := [[5, 9, 10, 20], [5, 9, 10, 23]]
def leftK36 : List (List N) := [[5, 9, 10, 24], [5, 9, 10, 27]]
def leftK37 : List (List N) := [[5, 9, 10, 29], [5, 9, 10, 30]]
def leftK38 : List (List N) := [[5, 9, 12, 15], [5, 9, 12, 17]]
def leftK39 : List (List N) := [[5, 9, 12, 18], [5, 9, 12, 20]]
def leftK40 : List (List N) := [[5, 9, 12, 23], [5, 9, 12, 24]]
def leftK41 : List (List N) := [[5, 9, 12, 27], [5, 9, 12, 29]]
def leftK42 : List (List N) := [[5, 9, 12, 30], [5, 9, 15, 17]]
def leftK43 : List (List N) := [[5, 9, 15, 18], [5, 9, 15, 20]]
def leftK44 : List (List N) := [[5, 9, 15, 23], [5, 9, 15, 24]]
def leftK45 : List (List N) := [[5, 9, 15, 27], [5, 9, 15, 29]]
def leftK46 : List (List N) := [[5, 9, 15, 30], [5, 9, 17, 18]]
def leftK47 : List (List N) := [[5, 9, 17, 20], [5, 9, 17, 23]]
def leftK48 : List (List N) := [[5, 9, 17, 24], [5, 9, 17, 27]]
def leftK49 : List (List N) := [[5, 9, 17, 29], [5, 9, 17, 30]]
def leftK50 : List (List N) := [[5, 9, 18, 20], [5, 9, 18, 23]]
def leftK51 : List (List N) := [[5, 9, 18, 24], [5, 9, 18, 27]]
def leftK52 : List (List N) := [[5, 9, 18, 29], [5, 9, 18, 30]]
def leftK53 : List (List N) := [[5, 9, 20, 23], [5, 9, 20, 24]]
def leftK54 : List (List N) := [[5, 9, 20, 27], [5, 9, 20, 29]]
def leftK55 : List (List N) := [[5, 9, 20, 30], [5, 9, 23, 24]]
def leftK56 : List (List N) := [[5, 9, 23, 27], [5, 9, 23, 29]]
def leftK57 : List (List N) := [[5, 9, 23, 30], [5, 9, 24, 27]]
def leftK58 : List (List N) := [[5, 9, 24, 29], [5, 9, 24, 30]]
def leftK59 : List (List N) := [[5, 9, 27, 29], [5, 9, 27, 30]]
def leftK60 : List (List N) := [[5, 9, 29, 30], [5, 10, 12, 15]]
def leftK61 : List (List N) := [[5, 10, 12, 17], [5, 10, 12, 18]]
def leftK62 : List (List N) := [[5, 10, 12, 20], [5, 10, 12, 23]]
def leftK63 : List (List N) := [[5, 10, 12, 24], [5, 10, 12, 27]]
def leftK64 : List (List N) := [[5, 10, 12, 29], [5, 10, 12, 30]]
def leftK65 : List (List N) := [[5, 10, 15, 17], [5, 10, 15, 18]]
def leftK66 : List (List N) := [[5, 10, 15, 20], [5, 10, 15, 23]]
def leftK67 : List (List N) := [[5, 10, 15, 24], [5, 10, 15, 27]]
def leftK68 : List (List N) := [[5, 10, 15, 29], [5, 10, 15, 30]]
def leftK69 : List (List N) := [[5, 10, 17, 18], [5, 10, 17, 20]]
def leftK70 : List (List N) := [[5, 10, 17, 23], [5, 10, 17, 24]]
def leftK71 : List (List N) := [[5, 10, 17, 27], [5, 10, 17, 29]]
def leftK72 : List (List N) := [[5, 10, 17, 30], [5, 10, 18, 20]]
def leftK73 : List (List N) := [[5, 10, 18, 23], [5, 10, 18, 24]]
def leftK74 : List (List N) := [[5, 10, 18, 27], [5, 10, 18, 29]]
def leftK75 : List (List N) := [[5, 10, 18, 30], [5, 10, 20, 23]]
def leftK76 : List (List N) := [[5, 10, 20, 24], [5, 10, 20, 27]]
def leftK77 : List (List N) := [[5, 10, 20, 29], [5, 10, 20, 30]]
def leftK78 : List (List N) := [[5, 10, 23, 24], [5, 10, 23, 27]]
def leftK79 : List (List N) := [[5, 10, 23, 29], [5, 10, 23, 30]]
def leftK80 : List (List N) := [[5, 10, 24, 27], [5, 10, 24, 29]]
def leftK81 : List (List N) := [[5, 10, 24, 30], [5, 10, 27, 29]]
def leftK82 : List (List N) := [[5, 10, 27, 30], [5, 10, 29, 30]]
def leftK83 : List (List N) := [[5, 12, 15, 17], [5, 12, 15, 18]]
def leftK84 : List (List N) := [[5, 12, 15, 20], [5, 12, 15, 23]]
def leftK85 : List (List N) := [[5, 12, 15, 24], [5, 12, 15, 27]]
def leftK86 : List (List N) := [[5, 12, 15, 29], [5, 12, 15, 30]]
def leftK87 : List (List N) := [[5, 12, 17, 18], [5, 12, 17, 20]]
def leftK88 : List (List N) := [[5, 12, 17, 23], [5, 12, 17, 24]]
def leftK89 : List (List N) := [[5, 12, 17, 27], [5, 12, 17, 29]]
def leftK90 : List (List N) := [[5, 12, 17, 30], [5, 12, 18, 20]]
def leftK91 : List (List N) := [[5, 12, 18, 23], [5, 12, 18, 24]]
def leftK92 : List (List N) := [[5, 12, 18, 27], [5, 12, 18, 29]]
def leftK93 : List (List N) := [[5, 12, 18, 30], [5, 12, 20, 23]]
def leftK94 : List (List N) := [[5, 12, 20, 24], [5, 12, 20, 27]]
def leftK95 : List (List N) := [[5, 12, 20, 29], [5, 12, 20, 30]]
def leftK96 : List (List N) := [[5, 12, 23, 24], [5, 12, 23, 27]]
def leftK97 : List (List N) := [[5, 12, 23, 29], [5, 12, 23, 30]]
def leftK98 : List (List N) := [[5, 12, 24, 27], [5, 12, 24, 29]]
def leftK99 : List (List N) := [[5, 12, 24, 30], [5, 12, 27, 29]]
def leftK100 : List (List N) := [[5, 12, 27, 30], [5, 12, 29, 30]]
def leftK101 : List (List N) := [[5, 15, 17, 18], [5, 15, 17, 20]]
def leftK102 : List (List N) := [[5, 15, 17, 23], [5, 15, 17, 24]]
def leftK103 : List (List N) := [[5, 15, 17, 27], [5, 15, 17, 29]]
def leftK104 : List (List N) := [[5, 15, 17, 30], [5, 15, 18, 20]]
def leftK105 : List (List N) := [[5, 15, 18, 23], [5, 15, 18, 24]]
def leftK106 : List (List N) := [[5, 15, 18, 27], [5, 15, 18, 29]]
def leftK107 : List (List N) := [[5, 15, 18, 30], [5, 15, 20, 23]]
def leftK108 : List (List N) := [[5, 15, 20, 24], [5, 15, 20, 27]]
def leftK109 : List (List N) := [[5, 15, 20, 29], [5, 15, 20, 30]]
def leftK110 : List (List N) := [[5, 15, 23, 24], [5, 15, 23, 27]]
def leftK111 : List (List N) := [[5, 15, 23, 29], [5, 15, 23, 30]]
def leftK112 : List (List N) := [[5, 15, 24, 27], [5, 15, 24, 29]]
def leftK113 : List (List N) := [[5, 15, 24, 30], [5, 15, 27, 29]]
def leftK114 : List (List N) := [[5, 15, 27, 30], [5, 15, 29, 30]]
def leftK115 : List (List N) := [[5, 17, 18, 20], [5, 17, 18, 23]]
def leftK116 : List (List N) := [[5, 17, 18, 24], [5, 17, 18, 27]]
def leftK117 : List (List N) := [[5, 17, 18, 29], [5, 17, 18, 30]]
def leftK118 : List (List N) := [[5, 17, 20, 23], [5, 17, 20, 24]]
def leftK119 : List (List N) := [[5, 17, 20, 27], [5, 17, 20, 29]]
def leftK120 : List (List N) := [[5, 17, 20, 30], [5, 17, 23, 24]]
def leftK121 : List (List N) := [[5, 17, 23, 27], [5, 17, 23, 29]]
def leftK122 : List (List N) := [[5, 17, 23, 30], [5, 17, 24, 27]]
def leftK123 : List (List N) := [[5, 17, 24, 29], [5, 17, 24, 30]]
def leftK124 : List (List N) := [[5, 17, 27, 29], [5, 17, 27, 30]]
def leftK125 : List (List N) := [[5, 17, 29, 30], [5, 18, 20, 23]]
def leftK126 : List (List N) := [[5, 18, 20, 24], [5, 18, 20, 27]]
def leftK127 : List (List N) := [[5, 18, 20, 29], [5, 18, 20, 30]]
def leftK128 : List (List N) := [[5, 18, 23, 24], [5, 18, 23, 27]]
def leftK129 : List (List N) := [[5, 18, 23, 29], [5, 18, 23, 30]]
def leftK130 : List (List N) := [[5, 18, 24, 27], [5, 18, 24, 29]]
def leftK131 : List (List N) := [[5, 18, 24, 30], [5, 18, 27, 29]]
def leftK132 : List (List N) := [[5, 18, 27, 30], [5, 18, 29, 30]]
def leftK133 : List (List N) := [[5, 20, 23, 24], [5, 20, 23, 27]]
def leftK134 : List (List N) := [[5, 20, 23, 29], [5, 20, 23, 30]]
def leftK135 : List (List N) := [[5, 20, 24, 27], [5, 20, 24, 29]]
def leftK136 : List (List N) := [[5, 20, 24, 30], [5, 20, 27, 29]]
def leftK137 : List (List N) := [[5, 20, 27, 30], [5, 20, 29, 30]]
def leftK138 : List (List N) := [[5, 23, 24, 27], [5, 23, 24, 29]]
def leftK139 : List (List N) := [[5, 23, 24, 30], [5, 23, 27, 29]]
def leftK140 : List (List N) := [[5, 23, 27, 30], [5, 23, 29, 30]]
def leftK141 : List (List N) := [[5, 24, 27, 29], [5, 24, 27, 30]]
def leftK142 : List (List N) := [[5, 24, 29, 30], [5, 27, 29, 30]]
def leftK143 : List (List N) := [[6, 9, 10, 12], [6, 9, 10, 15]]
def leftK144 : List (List N) := [[6, 9, 10, 17], [6, 9, 10, 18]]
def leftK145 : List (List N) := [[6, 9, 10, 20], [6, 9, 10, 23]]
def leftK146 : List (List N) := [[6, 9, 10, 24], [6, 9, 10, 27]]
def leftK147 : List (List N) := [[6, 9, 10, 29], [6, 9, 10, 30]]
def leftK148 : List (List N) := [[6, 9, 12, 15], [6, 9, 12, 17]]
def leftK149 : List (List N) := [[6, 9, 12, 18], [6, 9, 12, 20]]
def leftK150 : List (List N) := [[6, 9, 12, 23], [6, 9, 12, 24]]
def leftK151 : List (List N) := [[6, 9, 12, 27], [6, 9, 12, 29]]
def leftK152 : List (List N) := [[6, 9, 12, 30], [6, 9, 15, 17]]
def leftK153 : List (List N) := [[6, 9, 15, 18], [6, 9, 15, 20]]
def leftK154 : List (List N) := [[6, 9, 15, 23], [6, 9, 15, 24]]
def leftK155 : List (List N) := [[6, 9, 15, 27], [6, 9, 15, 29]]
def leftK156 : List (List N) := [[6, 9, 15, 30], [6, 9, 17, 18]]
def leftK157 : List (List N) := [[6, 9, 17, 20], [6, 9, 17, 23]]
def leftK158 : List (List N) := [[6, 9, 17, 24], [6, 9, 17, 27]]
def leftK159 : List (List N) := [[6, 9, 17, 29], [6, 9, 17, 30]]
def leftK160 : List (List N) := [[6, 9, 18, 20], [6, 9, 18, 23]]
def leftK161 : List (List N) := [[6, 9, 18, 24], [6, 9, 18, 27]]
def leftK162 : List (List N) := [[6, 9, 18, 29], [6, 9, 18, 30]]
def leftK163 : List (List N) := [[6, 9, 20, 23], [6, 9, 20, 24]]
def leftK164 : List (List N) := [[6, 9, 20, 27], [6, 9, 20, 29]]
def leftK165 : List (List N) := [[6, 9, 20, 30], [6, 9, 23, 24]]
def leftK166 : List (List N) := [[6, 9, 23, 27], [6, 9, 23, 29]]
def leftK167 : List (List N) := [[6, 9, 23, 30], [6, 9, 24, 27]]
def leftK168 : List (List N) := [[6, 9, 24, 29], [6, 9, 24, 30]]
def leftK169 : List (List N) := [[6, 9, 27, 29], [6, 9, 27, 30]]
def leftK170 : List (List N) := [[6, 9, 29, 30], [6, 10, 12, 15]]
def leftK171 : List (List N) := [[6, 10, 12, 17], [6, 10, 12, 18]]
def leftK172 : List (List N) := [[6, 10, 12, 20], [6, 10, 12, 23]]
def leftK173 : List (List N) := [[6, 10, 12, 24], [6, 10, 12, 27]]
def leftK174 : List (List N) := [[6, 10, 12, 29], [6, 10, 12, 30]]
def leftK175 : List (List N) := [[6, 10, 15, 17], [6, 10, 15, 18]]
def leftK176 : List (List N) := [[6, 10, 15, 20], [6, 10, 15, 23]]
def leftK177 : List (List N) := [[6, 10, 15, 24], [6, 10, 15, 27]]
def leftK178 : List (List N) := [[6, 10, 15, 29], [6, 10, 15, 30]]
def leftK179 : List (List N) := [[6, 10, 17, 18], [6, 10, 17, 20]]
def leftK180 : List (List N) := [[6, 10, 17, 23], [6, 10, 17, 24]]
def leftK181 : List (List N) := [[6, 10, 17, 27], [6, 10, 17, 29]]
def leftK182 : List (List N) := [[6, 10, 17, 30], [6, 10, 18, 20]]
def leftK183 : List (List N) := [[6, 10, 18, 23], [6, 10, 18, 24]]
def leftK184 : List (List N) := [[6, 10, 18, 27], [6, 10, 18, 29]]
def leftK185 : List (List N) := [[6, 10, 18, 30], [6, 10, 20, 23]]
def leftK186 : List (List N) := [[6, 10, 20, 24], [6, 10, 20, 27]]
def leftK187 : List (List N) := [[6, 10, 20, 29], [6, 10, 20, 30]]
def leftK188 : List (List N) := [[6, 10, 23, 24], [6, 10, 23, 27]]
def leftK189 : List (List N) := [[6, 10, 23, 29], [6, 10, 23, 30]]
def leftK190 : List (List N) := [[6, 10, 24, 27], [6, 10, 24, 29]]
def leftK191 : List (List N) := [[6, 10, 24, 30], [6, 10, 27, 29]]
def leftK192 : List (List N) := [[6, 10, 27, 30], [6, 10, 29, 30]]
def leftK193 : List (List N) := [[6, 12, 15, 17], [6, 12, 15, 18]]
def leftK194 : List (List N) := [[6, 12, 15, 20], [6, 12, 15, 23]]
def leftK195 : List (List N) := [[6, 12, 15, 24], [6, 12, 15, 27]]
def leftK196 : List (List N) := [[6, 12, 15, 29], [6, 12, 15, 30]]
def leftK197 : List (List N) := [[6, 12, 17, 18], [6, 12, 17, 20]]
def leftK198 : List (List N) := [[6, 12, 17, 23], [6, 12, 17, 24]]
def leftK199 : List (List N) := [[6, 12, 17, 27], [6, 12, 17, 29]]
def leftK200 : List (List N) := [[6, 12, 17, 30], [6, 12, 18, 20]]
def leftK201 : List (List N) := [[6, 12, 18, 23], [6, 12, 18, 24]]
def leftK202 : List (List N) := [[6, 12, 18, 27], [6, 12, 18, 29]]
def leftK203 : List (List N) := [[6, 12, 18, 30], [6, 12, 20, 23]]
def leftK204 : List (List N) := [[6, 12, 20, 24], [6, 12, 20, 27]]
def leftK205 : List (List N) := [[6, 12, 20, 29], [6, 12, 20, 30]]
def leftK206 : List (List N) := [[6, 12, 23, 24], [6, 12, 23, 27]]
def leftK207 : List (List N) := [[6, 12, 23, 29], [6, 12, 23, 30]]
def leftK208 : List (List N) := [[6, 12, 24, 27], [6, 12, 24, 29]]
def leftK209 : List (List N) := [[6, 12, 24, 30], [6, 12, 27, 29]]
def leftK210 : List (List N) := [[6, 12, 27, 30], [6, 12, 29, 30]]
def leftK211 : List (List N) := [[6, 15, 17, 18], [6, 15, 17, 20]]
def leftK212 : List (List N) := [[6, 15, 17, 23], [6, 15, 17, 24]]
def leftK213 : List (List N) := [[6, 15, 17, 27], [6, 15, 17, 29]]
def leftK214 : List (List N) := [[6, 15, 17, 30], [6, 15, 18, 20]]
def leftK215 : List (List N) := [[6, 15, 18, 23], [6, 15, 18, 24]]
def leftK216 : List (List N) := [[6, 15, 18, 27], [6, 15, 18, 29]]
def leftK217 : List (List N) := [[6, 15, 18, 30], [6, 15, 20, 23]]
def leftK218 : List (List N) := [[6, 15, 20, 24], [6, 15, 20, 27]]
def leftK219 : List (List N) := [[6, 15, 20, 29], [6, 15, 20, 30]]
def leftK220 : List (List N) := [[6, 15, 23, 24], [6, 15, 23, 27]]
def leftK221 : List (List N) := [[6, 15, 23, 29], [6, 15, 23, 30]]
def leftK222 : List (List N) := [[6, 15, 24, 27], [6, 15, 24, 29]]
def leftK223 : List (List N) := [[6, 15, 24, 30], [6, 15, 27, 29]]
def leftK224 : List (List N) := [[6, 15, 27, 30], [6, 15, 29, 30]]
def leftK225 : List (List N) := [[6, 17, 18, 20], [6, 17, 18, 23]]
def leftK226 : List (List N) := [[6, 17, 18, 24], [6, 17, 18, 27]]
def leftK227 : List (List N) := [[6, 17, 18, 29], [6, 17, 18, 30]]
def leftK228 : List (List N) := [[6, 17, 20, 23], [6, 17, 20, 24]]
def leftK229 : List (List N) := [[6, 17, 20, 27], [6, 17, 20, 29]]
def leftK230 : List (List N) := [[6, 17, 20, 30], [6, 17, 23, 24]]
def leftK231 : List (List N) := [[6, 17, 23, 27], [6, 17, 23, 29]]
def leftK232 : List (List N) := [[6, 17, 23, 30], [6, 17, 24, 27]]
def leftK233 : List (List N) := [[6, 17, 24, 29], [6, 17, 24, 30]]
def leftK234 : List (List N) := [[6, 17, 27, 29], [6, 17, 27, 30]]
def leftK235 : List (List N) := [[6, 17, 29, 30], [6, 18, 20, 23]]
def leftK236 : List (List N) := [[6, 18, 20, 24], [6, 18, 20, 27]]
def leftK237 : List (List N) := [[6, 18, 20, 29], [6, 18, 20, 30]]
def leftK238 : List (List N) := [[6, 18, 23, 24], [6, 18, 23, 27]]
def leftK239 : List (List N) := [[6, 18, 23, 29], [6, 18, 23, 30]]
def leftK240 : List (List N) := [[6, 18, 24, 27], [6, 18, 24, 29]]
def leftK241 : List (List N) := [[6, 18, 24, 30], [6, 18, 27, 29]]
def leftK242 : List (List N) := [[6, 18, 27, 30], [6, 18, 29, 30]]
def leftK243 : List (List N) := [[6, 20, 23, 24], [6, 20, 23, 27]]
def leftK244 : List (List N) := [[6, 20, 23, 29], [6, 20, 23, 30]]
def leftK245 : List (List N) := [[6, 20, 24, 27], [6, 20, 24, 29]]
def leftK246 : List (List N) := [[6, 20, 24, 30], [6, 20, 27, 29]]
def leftK247 : List (List N) := [[6, 20, 27, 30], [6, 20, 29, 30]]
def leftK248 : List (List N) := [[6, 23, 24, 27], [6, 23, 24, 29]]
def leftK249 : List (List N) := [[6, 23, 24, 30], [6, 23, 27, 29]]
def leftK250 : List (List N) := [[6, 23, 27, 30], [6, 23, 29, 30]]
def leftK251 : List (List N) := [[6, 24, 27, 29], [6, 24, 27, 30]]
def leftK252 : List (List N) := [[6, 24, 29, 30], [6, 27, 29, 30]]
def leftK253 : List (List N) := [[9, 10, 12, 15], [9, 10, 12, 17]]
def leftK254 : List (List N) := [[9, 10, 12, 18], [9, 10, 12, 20]]
def leftK255 : List (List N) := [[9, 10, 12, 23], [9, 10, 12, 24]]
def leftK256 : List (List N) := [[9, 10, 12, 27], [9, 10, 12, 29]]
def leftK257 : List (List N) := [[9, 10, 12, 30], [9, 10, 15, 17]]
def leftK258 : List (List N) := [[9, 10, 15, 18], [9, 10, 15, 20]]
def leftK259 : List (List N) := [[9, 10, 15, 23], [9, 10, 15, 24]]
def leftK260 : List (List N) := [[9, 10, 15, 27], [9, 10, 15, 29]]
def leftK261 : List (List N) := [[9, 10, 15, 30], [9, 10, 17, 18]]
def leftK262 : List (List N) := [[9, 10, 17, 20], [9, 10, 17, 23]]
def leftK263 : List (List N) := [[9, 10, 17, 24], [9, 10, 17, 27]]
def leftK264 : List (List N) := [[9, 10, 17, 29], [9, 10, 17, 30]]
def leftK265 : List (List N) := [[9, 10, 18, 20], [9, 10, 18, 23]]
def leftK266 : List (List N) := [[9, 10, 18, 24], [9, 10, 18, 27]]
def leftK267 : List (List N) := [[9, 10, 18, 29], [9, 10, 18, 30]]
def leftK268 : List (List N) := [[9, 10, 20, 23], [9, 10, 20, 24]]
def leftK269 : List (List N) := [[9, 10, 20, 27], [9, 10, 20, 29]]
def leftK270 : List (List N) := [[9, 10, 20, 30], [9, 10, 23, 24]]
def leftK271 : List (List N) := [[9, 10, 23, 27], [9, 10, 23, 29]]
def leftK272 : List (List N) := [[9, 10, 23, 30], [9, 10, 24, 27]]
def leftK273 : List (List N) := [[9, 10, 24, 29], [9, 10, 24, 30]]
def leftK274 : List (List N) := [[9, 10, 27, 29], [9, 10, 27, 30]]
def leftK275 : List (List N) := [[9, 10, 29, 30], [9, 12, 15, 17]]
def leftK276 : List (List N) := [[9, 12, 15, 18], [9, 12, 15, 20]]
def leftK277 : List (List N) := [[9, 12, 15, 23], [9, 12, 15, 24]]
def leftK278 : List (List N) := [[9, 12, 15, 27], [9, 12, 15, 29]]
def leftK279 : List (List N) := [[9, 12, 15, 30], [9, 12, 17, 18]]
def leftK280 : List (List N) := [[9, 12, 17, 20], [9, 12, 17, 23]]
def leftK281 : List (List N) := [[9, 12, 17, 24], [9, 12, 17, 27]]
def leftK282 : List (List N) := [[9, 12, 17, 29], [9, 12, 17, 30]]
def leftK283 : List (List N) := [[9, 12, 18, 20], [9, 12, 18, 23]]
def leftK284 : List (List N) := [[9, 12, 18, 24], [9, 12, 18, 27]]
def leftK285 : List (List N) := [[9, 12, 18, 29], [9, 12, 18, 30]]
def leftK286 : List (List N) := [[9, 12, 20, 23], [9, 12, 20, 24]]
def leftK287 : List (List N) := [[9, 12, 20, 27], [9, 12, 20, 29]]
def leftK288 : List (List N) := [[9, 12, 20, 30], [9, 12, 23, 24]]
def leftK289 : List (List N) := [[9, 12, 23, 27], [9, 12, 23, 29]]
def leftK290 : List (List N) := [[9, 12, 23, 30], [9, 12, 24, 27]]
def leftK291 : List (List N) := [[9, 12, 24, 29], [9, 12, 24, 30]]
def leftK292 : List (List N) := [[9, 12, 27, 29], [9, 12, 27, 30]]
def leftK293 : List (List N) := [[9, 12, 29, 30], [9, 15, 17, 18]]
def leftK294 : List (List N) := [[9, 15, 17, 20], [9, 15, 17, 23]]
def leftK295 : List (List N) := [[9, 15, 17, 24], [9, 15, 17, 27]]
def leftK296 : List (List N) := [[9, 15, 17, 29], [9, 15, 17, 30]]
def leftK297 : List (List N) := [[9, 15, 18, 20], [9, 15, 18, 23]]
def leftK298 : List (List N) := [[9, 15, 18, 24], [9, 15, 18, 27]]
def leftK299 : List (List N) := [[9, 15, 18, 29], [9, 15, 18, 30]]
def leftK300 : List (List N) := [[9, 15, 20, 23], [9, 15, 20, 24]]
def leftK301 : List (List N) := [[9, 15, 20, 27], [9, 15, 20, 29]]
def leftK302 : List (List N) := [[9, 15, 20, 30], [9, 15, 23, 24]]
def leftK303 : List (List N) := [[9, 15, 23, 27], [9, 15, 23, 29]]
def leftK304 : List (List N) := [[9, 15, 23, 30], [9, 15, 24, 27]]
def leftK305 : List (List N) := [[9, 15, 24, 29], [9, 15, 24, 30]]
def leftK306 : List (List N) := [[9, 15, 27, 29], [9, 15, 27, 30]]
def leftK307 : List (List N) := [[9, 15, 29, 30], [9, 17, 18, 20]]
def leftK308 : List (List N) := [[9, 17, 18, 23], [9, 17, 18, 24]]
def leftK309 : List (List N) := [[9, 17, 18, 27], [9, 17, 18, 29]]
def leftK310 : List (List N) := [[9, 17, 18, 30], [9, 17, 20, 23]]
def leftK311 : List (List N) := [[9, 17, 20, 24], [9, 17, 20, 27]]
def leftK312 : List (List N) := [[9, 17, 20, 29], [9, 17, 20, 30]]
def leftK313 : List (List N) := [[9, 17, 23, 24], [9, 17, 23, 27]]
def leftK314 : List (List N) := [[9, 17, 23, 29], [9, 17, 23, 30]]
def leftK315 : List (List N) := [[9, 17, 24, 27], [9, 17, 24, 29]]
def leftK316 : List (List N) := [[9, 17, 24, 30], [9, 17, 27, 29]]
def leftK317 : List (List N) := [[9, 17, 27, 30], [9, 17, 29, 30]]
def leftK318 : List (List N) := [[9, 18, 20, 23], [9, 18, 20, 24]]
def leftK319 : List (List N) := [[9, 18, 20, 27], [9, 18, 20, 29]]
def leftK320 : List (List N) := [[9, 18, 20, 30], [9, 18, 23, 24]]
def leftK321 : List (List N) := [[9, 18, 23, 27], [9, 18, 23, 29]]
def leftK322 : List (List N) := [[9, 18, 23, 30], [9, 18, 24, 27]]
def leftK323 : List (List N) := [[9, 18, 24, 29], [9, 18, 24, 30]]
def leftK324 : List (List N) := [[9, 18, 27, 29], [9, 18, 27, 30]]
def leftK325 : List (List N) := [[9, 18, 29, 30], [9, 20, 23, 24]]
def leftK326 : List (List N) := [[9, 20, 23, 27], [9, 20, 23, 29]]
def leftK327 : List (List N) := [[9, 20, 23, 30], [9, 20, 24, 27]]
def leftK328 : List (List N) := [[9, 20, 24, 29], [9, 20, 24, 30]]
def leftK329 : List (List N) := [[9, 20, 27, 29], [9, 20, 27, 30]]
def leftK330 : List (List N) := [[9, 20, 29, 30], [9, 23, 24, 27]]
def leftK331 : List (List N) := [[9, 23, 24, 29], [9, 23, 24, 30]]
def leftK332 : List (List N) := [[9, 23, 27, 29], [9, 23, 27, 30]]
def leftK333 : List (List N) := [[9, 23, 29, 30], [9, 24, 27, 29]]
def leftK334 : List (List N) := [[9, 24, 27, 30], [9, 24, 29, 30]]
def leftK335 : List (List N) := [[9, 27, 29, 30], [10, 12, 15, 17]]
def leftK336 : List (List N) := [[10, 12, 15, 18], [10, 12, 15, 20]]
def leftK337 : List (List N) := [[10, 12, 15, 23], [10, 12, 15, 24]]
def leftK338 : List (List N) := [[10, 12, 15, 27], [10, 12, 15, 29]]
def leftK339 : List (List N) := [[10, 12, 15, 30], [10, 12, 17, 18]]
def leftK340 : List (List N) := [[10, 12, 17, 20], [10, 12, 17, 23]]
def leftK341 : List (List N) := [[10, 12, 17, 24], [10, 12, 17, 27]]
def leftK342 : List (List N) := [[10, 12, 17, 29], [10, 12, 17, 30]]
def leftK343 : List (List N) := [[10, 12, 18, 20], [10, 12, 18, 23]]
def leftK344 : List (List N) := [[10, 12, 18, 24], [10, 12, 18, 27]]
def leftK345 : List (List N) := [[10, 12, 18, 29], [10, 12, 18, 30]]
def leftK346 : List (List N) := [[10, 12, 20, 23], [10, 12, 20, 24]]
def leftK347 : List (List N) := [[10, 12, 20, 27], [10, 12, 20, 29]]
def leftK348 : List (List N) := [[10, 12, 20, 30], [10, 12, 23, 24]]
def leftK349 : List (List N) := [[10, 12, 23, 27], [10, 12, 23, 29]]
def leftK350 : List (List N) := [[10, 12, 23, 30], [10, 12, 24, 27]]
def leftK351 : List (List N) := [[10, 12, 24, 29], [10, 12, 24, 30]]
def leftK352 : List (List N) := [[10, 12, 27, 29], [10, 12, 27, 30]]
def leftK353 : List (List N) := [[10, 12, 29, 30], [10, 15, 17, 18]]
def leftK354 : List (List N) := [[10, 15, 17, 20], [10, 15, 17, 23]]
def leftK355 : List (List N) := [[10, 15, 17, 24], [10, 15, 17, 27]]
def leftK356 : List (List N) := [[10, 15, 17, 29], [10, 15, 17, 30]]
def leftK357 : List (List N) := [[10, 15, 18, 20], [10, 15, 18, 23]]
def leftK358 : List (List N) := [[10, 15, 18, 24], [10, 15, 18, 27]]
def leftK359 : List (List N) := [[10, 15, 18, 29], [10, 15, 18, 30]]
def leftK360 : List (List N) := [[10, 15, 20, 23], [10, 15, 20, 24]]
def leftK361 : List (List N) := [[10, 15, 20, 27], [10, 15, 20, 29]]
def leftK362 : List (List N) := [[10, 15, 20, 30], [10, 15, 23, 24]]
def leftK363 : List (List N) := [[10, 15, 23, 27], [10, 15, 23, 29]]
def leftK364 : List (List N) := [[10, 15, 23, 30], [10, 15, 24, 27]]
def leftK365 : List (List N) := [[10, 15, 24, 29], [10, 15, 24, 30]]
def leftK366 : List (List N) := [[10, 15, 27, 29], [10, 15, 27, 30]]
def leftK367 : List (List N) := [[10, 15, 29, 30], [10, 17, 18, 20]]
def leftK368 : List (List N) := [[10, 17, 18, 23], [10, 17, 18, 24]]
def leftK369 : List (List N) := [[10, 17, 18, 27], [10, 17, 18, 29]]
def leftK370 : List (List N) := [[10, 17, 18, 30], [10, 17, 20, 23]]
def leftK371 : List (List N) := [[10, 17, 20, 24], [10, 17, 20, 27]]
def leftK372 : List (List N) := [[10, 17, 20, 29], [10, 17, 20, 30]]
def leftK373 : List (List N) := [[10, 17, 23, 24], [10, 17, 23, 27]]
def leftK374 : List (List N) := [[10, 17, 23, 29], [10, 17, 23, 30]]
def leftK375 : List (List N) := [[10, 17, 24, 27], [10, 17, 24, 29]]
def leftK376 : List (List N) := [[10, 17, 24, 30], [10, 17, 27, 29]]
def leftK377 : List (List N) := [[10, 17, 27, 30], [10, 17, 29, 30]]
def leftK378 : List (List N) := [[10, 18, 20, 23], [10, 18, 20, 24]]
def leftK379 : List (List N) := [[10, 18, 20, 27], [10, 18, 20, 29]]
def leftK380 : List (List N) := [[10, 18, 20, 30], [10, 18, 23, 24]]
def leftK381 : List (List N) := [[10, 18, 23, 27], [10, 18, 23, 29]]
def leftK382 : List (List N) := [[10, 18, 23, 30], [10, 18, 24, 27]]
def leftK383 : List (List N) := [[10, 18, 24, 29], [10, 18, 24, 30]]
def leftK384 : List (List N) := [[10, 18, 27, 29], [10, 18, 27, 30]]
def leftK385 : List (List N) := [[10, 18, 29, 30], [10, 20, 23, 24]]
def leftK386 : List (List N) := [[10, 20, 23, 27], [10, 20, 23, 29]]
def leftK387 : List (List N) := [[10, 20, 23, 30], [10, 20, 24, 27]]
def leftK388 : List (List N) := [[10, 20, 24, 29], [10, 20, 24, 30]]
def leftK389 : List (List N) := [[10, 20, 27, 29], [10, 20, 27, 30]]
def leftK390 : List (List N) := [[10, 20, 29, 30], [10, 23, 24, 27]]
def leftK391 : List (List N) := [[10, 23, 24, 29], [10, 23, 24, 30]]
def leftK392 : List (List N) := [[10, 23, 27, 29], [10, 23, 27, 30]]
def leftK393 : List (List N) := [[10, 23, 29, 30], [10, 24, 27, 29]]
def leftK394 : List (List N) := [[10, 24, 27, 30], [10, 24, 29, 30]]
def leftK395 : List (List N) := [[10, 27, 29, 30], [12, 15, 17, 18]]
def leftK396 : List (List N) := [[12, 15, 17, 20], [12, 15, 17, 23]]
def leftK397 : List (List N) := [[12, 15, 17, 24], [12, 15, 17, 27]]
def leftK398 : List (List N) := [[12, 15, 17, 29], [12, 15, 17, 30]]
def leftK399 : List (List N) := [[12, 15, 18, 20], [12, 15, 18, 23]]
def leftK400 : List (List N) := [[12, 15, 18, 24], [12, 15, 18, 27]]
def leftK401 : List (List N) := [[12, 15, 18, 29], [12, 15, 18, 30]]
def leftK402 : List (List N) := [[12, 15, 20, 23], [12, 15, 20, 24]]
def leftK403 : List (List N) := [[12, 15, 20, 27], [12, 15, 20, 29]]
def leftK404 : List (List N) := [[12, 15, 20, 30], [12, 15, 23, 24]]
def leftK405 : List (List N) := [[12, 15, 23, 27], [12, 15, 23, 29]]
def leftK406 : List (List N) := [[12, 15, 23, 30], [12, 15, 24, 27]]
def leftK407 : List (List N) := [[12, 15, 24, 29], [12, 15, 24, 30]]
def leftK408 : List (List N) := [[12, 15, 27, 29], [12, 15, 27, 30]]
def leftK409 : List (List N) := [[12, 15, 29, 30], [12, 17, 18, 20]]
def leftK410 : List (List N) := [[12, 17, 18, 23], [12, 17, 18, 24]]
def leftK411 : List (List N) := [[12, 17, 18, 27], [12, 17, 18, 29]]
def leftK412 : List (List N) := [[12, 17, 18, 30], [12, 17, 20, 23]]
def leftK413 : List (List N) := [[12, 17, 20, 24], [12, 17, 20, 27]]
def leftK414 : List (List N) := [[12, 17, 20, 29], [12, 17, 20, 30]]
def leftK415 : List (List N) := [[12, 17, 23, 24], [12, 17, 23, 27]]
def leftK416 : List (List N) := [[12, 17, 23, 29], [12, 17, 23, 30]]
def leftK417 : List (List N) := [[12, 17, 24, 27], [12, 17, 24, 29]]
def leftK418 : List (List N) := [[12, 17, 24, 30], [12, 17, 27, 29]]
def leftK419 : List (List N) := [[12, 17, 27, 30], [12, 17, 29, 30]]
def leftK420 : List (List N) := [[12, 18, 20, 23], [12, 18, 20, 24]]
def leftK421 : List (List N) := [[12, 18, 20, 27], [12, 18, 20, 29]]
def leftK422 : List (List N) := [[12, 18, 20, 30], [12, 18, 23, 24]]
def leftK423 : List (List N) := [[12, 18, 23, 27], [12, 18, 23, 29]]
def leftK424 : List (List N) := [[12, 18, 23, 30], [12, 18, 24, 27]]
def leftK425 : List (List N) := [[12, 18, 24, 29], [12, 18, 24, 30]]
def leftK426 : List (List N) := [[12, 18, 27, 29], [12, 18, 27, 30]]
def leftK427 : List (List N) := [[12, 18, 29, 30], [12, 20, 23, 24]]
def leftK428 : List (List N) := [[12, 20, 23, 27], [12, 20, 23, 29]]
def leftK429 : List (List N) := [[12, 20, 23, 30], [12, 20, 24, 27]]
def leftK430 : List (List N) := [[12, 20, 24, 29], [12, 20, 24, 30]]
def leftK431 : List (List N) := [[12, 20, 27, 29], [12, 20, 27, 30]]
def leftK432 : List (List N) := [[12, 20, 29, 30], [12, 23, 24, 27]]
def leftK433 : List (List N) := [[12, 23, 24, 29], [12, 23, 24, 30]]
def leftK434 : List (List N) := [[12, 23, 27, 29], [12, 23, 27, 30]]
def leftK435 : List (List N) := [[12, 23, 29, 30], [12, 24, 27, 29]]
def leftK436 : List (List N) := [[12, 24, 27, 30], [12, 24, 29, 30]]
def leftK437 : List (List N) := [[12, 27, 29, 30], [15, 17, 18, 20]]
def leftK438 : List (List N) := [[15, 17, 18, 23], [15, 17, 18, 24]]
def leftK439 : List (List N) := [[15, 17, 18, 27], [15, 17, 18, 29]]
def leftK440 : List (List N) := [[15, 17, 18, 30], [15, 17, 20, 23]]
def leftK441 : List (List N) := [[15, 17, 20, 24], [15, 17, 20, 27]]
def leftK442 : List (List N) := [[15, 17, 20, 29], [15, 17, 20, 30]]
def leftK443 : List (List N) := [[15, 17, 23, 24], [15, 17, 23, 27]]
def leftK444 : List (List N) := [[15, 17, 23, 29], [15, 17, 23, 30]]
def leftK445 : List (List N) := [[15, 17, 24, 27], [15, 17, 24, 29]]
def leftK446 : List (List N) := [[15, 17, 24, 30], [15, 17, 27, 29]]
def leftK447 : List (List N) := [[15, 17, 27, 30], [15, 17, 29, 30]]
def leftK448 : List (List N) := [[15, 18, 20, 23], [15, 18, 20, 24]]
def leftK449 : List (List N) := [[15, 18, 20, 27], [15, 18, 20, 29]]
def leftK450 : List (List N) := [[15, 18, 20, 30], [15, 18, 23, 24]]
def leftK451 : List (List N) := [[15, 18, 23, 27], [15, 18, 23, 29]]
def leftK452 : List (List N) := [[15, 18, 23, 30], [15, 18, 24, 27]]
def leftK453 : List (List N) := [[15, 18, 24, 29], [15, 18, 24, 30]]
def leftK454 : List (List N) := [[15, 18, 27, 29], [15, 18, 27, 30]]
def leftK455 : List (List N) := [[15, 18, 29, 30], [15, 20, 23, 24]]
def leftK456 : List (List N) := [[15, 20, 23, 27], [15, 20, 23, 29]]
def leftK457 : List (List N) := [[15, 20, 23, 30], [15, 20, 24, 27]]
def leftK458 : List (List N) := [[15, 20, 24, 29], [15, 20, 24, 30]]
def leftK459 : List (List N) := [[15, 20, 27, 29], [15, 20, 27, 30]]
def leftK460 : List (List N) := [[15, 20, 29, 30], [15, 23, 24, 27]]
def leftK461 : List (List N) := [[15, 23, 24, 29], [15, 23, 24, 30]]
def leftK462 : List (List N) := [[15, 23, 27, 29], [15, 23, 27, 30]]
def leftK463 : List (List N) := [[15, 23, 29, 30], [15, 24, 27, 29]]
def leftK464 : List (List N) := [[15, 24, 27, 30], [15, 24, 29, 30]]
def leftK465 : List (List N) := [[15, 27, 29, 30], [17, 18, 20, 23]]
def leftK466 : List (List N) := [[17, 18, 20, 24], [17, 18, 20, 27]]
def leftK467 : List (List N) := [[17, 18, 20, 29], [17, 18, 20, 30]]
def leftK468 : List (List N) := [[17, 18, 23, 24], [17, 18, 23, 27]]
def leftK469 : List (List N) := [[17, 18, 23, 29], [17, 18, 23, 30]]
def leftK470 : List (List N) := [[17, 18, 24, 27], [17, 18, 24, 29]]
def leftK471 : List (List N) := [[17, 18, 24, 30], [17, 18, 27, 29]]
def leftK472 : List (List N) := [[17, 18, 27, 30], [17, 18, 29, 30]]
def leftK473 : List (List N) := [[17, 20, 23, 24], [17, 20, 23, 27]]
def leftK474 : List (List N) := [[17, 20, 23, 29], [17, 20, 23, 30]]
def leftK475 : List (List N) := [[17, 20, 24, 27], [17, 20, 24, 29]]
def leftK476 : List (List N) := [[17, 20, 24, 30], [17, 20, 27, 29]]
def leftK477 : List (List N) := [[17, 20, 27, 30], [17, 20, 29, 30]]
def leftK478 : List (List N) := [[17, 23, 24, 27], [17, 23, 24, 29]]
def leftK479 : List (List N) := [[17, 23, 24, 30], [17, 23, 27, 29]]
def leftK480 : List (List N) := [[17, 23, 27, 30], [17, 23, 29, 30]]
def leftK481 : List (List N) := [[17, 24, 27, 29], [17, 24, 27, 30]]
def leftK482 : List (List N) := [[17, 24, 29, 30], [17, 27, 29, 30]]
def leftK483 : List (List N) := [[18, 20, 23, 24], [18, 20, 23, 27]]
def leftK484 : List (List N) := [[18, 20, 23, 29], [18, 20, 23, 30]]
def leftK485 : List (List N) := [[18, 20, 24, 27], [18, 20, 24, 29]]
def leftK486 : List (List N) := [[18, 20, 24, 30], [18, 20, 27, 29]]
def leftK487 : List (List N) := [[18, 20, 27, 30], [18, 20, 29, 30]]
def leftK488 : List (List N) := [[18, 23, 24, 27], [18, 23, 24, 29]]
def leftK489 : List (List N) := [[18, 23, 24, 30], [18, 23, 27, 29]]
def leftK490 : List (List N) := [[18, 23, 27, 30], [18, 23, 29, 30]]
def leftK491 : List (List N) := [[18, 24, 27, 29], [18, 24, 27, 30]]
def leftK492 : List (List N) := [[18, 24, 29, 30], [18, 27, 29, 30]]
def leftK493 : List (List N) := [[20, 23, 24, 27], [20, 23, 24, 29]]
def leftK494 : List (List N) := [[20, 23, 24, 30], [20, 23, 27, 29]]
def leftK495 : List (List N) := [[20, 23, 27, 30], [20, 23, 29, 30]]
def leftK496 : List (List N) := [[20, 24, 27, 29], [20, 24, 27, 30]]
def leftK497 : List (List N) := [[20, 24, 29, 30], [20, 27, 29, 30]]
def leftK498 : List (List N) := [[23, 24, 27, 29], [23, 24, 27, 30]]
def leftK499 : List (List N) := [[23, 24, 29, 30], [23, 27, 29, 30]]
def leftK500 : List (List N) := [[24, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 9 false 4 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52 ++ leftK53 ++ leftK54 ++ leftK55 ++ leftK56 ++ leftK57 ++ leftK58 ++ leftK59 ++ leftK60 ++ leftK61 ++ leftK62 ++ leftK63 ++ leftK64 ++ leftK65 ++ leftK66 ++ leftK67 ++ leftK68 ++ leftK69 ++ leftK70 ++ leftK71 ++ leftK72 ++ leftK73 ++ leftK74 ++ leftK75 ++ leftK76 ++ leftK77 ++ leftK78 ++ leftK79 ++ leftK80 ++ leftK81 ++ leftK82 ++ leftK83 ++ leftK84 ++ leftK85 ++ leftK86 ++ leftK87 ++ leftK88 ++ leftK89 ++ leftK90 ++ leftK91 ++ leftK92 ++ leftK93 ++ leftK94 ++ leftK95 ++ leftK96 ++ leftK97 ++ leftK98 ++ leftK99 ++ leftK100 ++ leftK101 ++ leftK102 ++ leftK103 ++ leftK104 ++ leftK105 ++ leftK106 ++ leftK107 ++ leftK108 ++ leftK109 ++ leftK110 ++ leftK111 ++ leftK112 ++ leftK113 ++ leftK114 ++ leftK115 ++ leftK116 ++ leftK117 ++ leftK118 ++ leftK119 ++ leftK120 ++ leftK121 ++ leftK122 ++ leftK123 ++ leftK124 ++ leftK125 ++ leftK126 ++ leftK127 ++ leftK128 ++ leftK129 ++ leftK130 ++ leftK131 ++ leftK132 ++ leftK133 ++ leftK134 ++ leftK135 ++ leftK136 ++ leftK137 ++ leftK138 ++ leftK139 ++ leftK140 ++ leftK141 ++ leftK142 ++ leftK143 ++ leftK144 ++ leftK145 ++ leftK146 ++ leftK147 ++ leftK148 ++ leftK149 ++ leftK150 ++ leftK151 ++ leftK152 ++ leftK153 ++ leftK154 ++ leftK155 ++ leftK156 ++ leftK157 ++ leftK158 ++ leftK159 ++ leftK160 ++ leftK161 ++ leftK162 ++ leftK163 ++ leftK164 ++ leftK165 ++ leftK166 ++ leftK167 ++ leftK168 ++ leftK169 ++ leftK170 ++ leftK171 ++ leftK172 ++ leftK173 ++ leftK174 ++ leftK175 ++ leftK176 ++ leftK177 ++ leftK178 ++ leftK179 ++ leftK180 ++ leftK181 ++ leftK182 ++ leftK183 ++ leftK184 ++ leftK185 ++ leftK186 ++ leftK187 ++ leftK188 ++ leftK189 ++ leftK190 ++ leftK191 ++ leftK192 ++ leftK193 ++ leftK194 ++ leftK195 ++ leftK196 ++ leftK197 ++ leftK198 ++ leftK199 ++ leftK200 ++ leftK201 ++ leftK202 ++ leftK203 ++ leftK204 ++ leftK205 ++ leftK206 ++ leftK207 ++ leftK208 ++ leftK209 ++ leftK210 ++ leftK211 ++ leftK212 ++ leftK213 ++ leftK214 ++ leftK215 ++ leftK216 ++ leftK217 ++ leftK218 ++ leftK219 ++ leftK220 ++ leftK221 ++ leftK222 ++ leftK223 ++ leftK224 ++ leftK225 ++ leftK226 ++ leftK227 ++ leftK228 ++ leftK229 ++ leftK230 ++ leftK231 ++ leftK232 ++ leftK233 ++ leftK234 ++ leftK235 ++ leftK236 ++ leftK237 ++ leftK238 ++ leftK239 ++ leftK240 ++ leftK241 ++ leftK242 ++ leftK243 ++ leftK244 ++ leftK245 ++ leftK246 ++ leftK247 ++ leftK248 ++ leftK249 ++ leftK250 ++ leftK251 ++ leftK252 ++ leftK253 ++ leftK254 ++ leftK255 ++ leftK256 ++ leftK257 ++ leftK258 ++ leftK259 ++ leftK260 ++ leftK261 ++ leftK262 ++ leftK263 ++ leftK264 ++ leftK265 ++ leftK266 ++ leftK267 ++ leftK268 ++ leftK269 ++ leftK270 ++ leftK271 ++ leftK272 ++ leftK273 ++ leftK274 ++ leftK275 ++ leftK276 ++ leftK277 ++ leftK278 ++ leftK279 ++ leftK280 ++ leftK281 ++ leftK282 ++ leftK283 ++ leftK284 ++ leftK285 ++ leftK286 ++ leftK287 ++ leftK288 ++ leftK289 ++ leftK290 ++ leftK291 ++ leftK292 ++ leftK293 ++ leftK294 ++ leftK295 ++ leftK296 ++ leftK297 ++ leftK298 ++ leftK299 ++ leftK300 ++ leftK301 ++ leftK302 ++ leftK303 ++ leftK304 ++ leftK305 ++ leftK306 ++ leftK307 ++ leftK308 ++ leftK309 ++ leftK310 ++ leftK311 ++ leftK312 ++ leftK313 ++ leftK314 ++ leftK315 ++ leftK316 ++ leftK317 ++ leftK318 ++ leftK319 ++ leftK320 ++ leftK321 ++ leftK322 ++ leftK323 ++ leftK324 ++ leftK325 ++ leftK326 ++ leftK327 ++ leftK328 ++ leftK329 ++ leftK330 ++ leftK331 ++ leftK332 ++ leftK333 ++ leftK334 ++ leftK335 ++ leftK336 ++ leftK337 ++ leftK338 ++ leftK339 ++ leftK340 ++ leftK341 ++ leftK342 ++ leftK343 ++ leftK344 ++ leftK345 ++ leftK346 ++ leftK347 ++ leftK348 ++ leftK349 ++ leftK350 ++ leftK351 ++ leftK352 ++ leftK353 ++ leftK354 ++ leftK355 ++ leftK356 ++ leftK357 ++ leftK358 ++ leftK359 ++ leftK360 ++ leftK361 ++ leftK362 ++ leftK363 ++ leftK364 ++ leftK365 ++ leftK366 ++ leftK367 ++ leftK368 ++ leftK369 ++ leftK370 ++ leftK371 ++ leftK372 ++ leftK373 ++ leftK374 ++ leftK375 ++ leftK376 ++ leftK377 ++ leftK378 ++ leftK379 ++ leftK380 ++ leftK381 ++ leftK382 ++ leftK383 ++ leftK384 ++ leftK385 ++ leftK386 ++ leftK387 ++ leftK388 ++ leftK389 ++ leftK390 ++ leftK391 ++ leftK392 ++ leftK393 ++ leftK394 ++ leftK395 ++ leftK396 ++ leftK397 ++ leftK398 ++ leftK399 ++ leftK400 ++ leftK401 ++ leftK402 ++ leftK403 ++ leftK404 ++ leftK405 ++ leftK406 ++ leftK407 ++ leftK408 ++ leftK409 ++ leftK410 ++ leftK411 ++ leftK412 ++ leftK413 ++ leftK414 ++ leftK415 ++ leftK416 ++ leftK417 ++ leftK418 ++ leftK419 ++ leftK420 ++ leftK421 ++ leftK422 ++ leftK423 ++ leftK424 ++ leftK425 ++ leftK426 ++ leftK427 ++ leftK428 ++ leftK429 ++ leftK430 ++ leftK431 ++ leftK432 ++ leftK433 ++ leftK434 ++ leftK435 ++ leftK436 ++ leftK437 ++ leftK438 ++ leftK439 ++ leftK440 ++ leftK441 ++ leftK442 ++ leftK443 ++ leftK444 ++ leftK445 ++ leftK446 ++ leftK447 ++ leftK448 ++ leftK449 ++ leftK450 ++ leftK451 ++ leftK452 ++ leftK453 ++ leftK454 ++ leftK455 ++ leftK456 ++ leftK457 ++ leftK458 ++ leftK459 ++ leftK460 ++ leftK461 ++ leftK462 ++ leftK463 ++ leftK464 ++ leftK465 ++ leftK466 ++ leftK467 ++ leftK468 ++ leftK469 ++ leftK470 ++ leftK471 ++ leftK472 ++ leftK473 ++ leftK474 ++ leftK475 ++ leftK476 ++ leftK477 ++ leftK478 ++ leftK479 ++ leftK480 ++ leftK481 ++ leftK482 ++ leftK483 ++ leftK484 ++ leftK485 ++ leftK486 ++ leftK487 ++ leftK488 ++ leftK489 ++ leftK490 ++ leftK491 ++ leftK492 ++ leftK493 ++ leftK494 ++ leftK495 ++ leftK496 ++ leftK497 ++ leftK498 ++ leftK499 ++ leftK500) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 9 true 4 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso9.all (fun t => decide (Rule 9 t)) := by decide +kernel
def clues0 := refs25 18 3 0x28202008080000001c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso9 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 18 1 0x40400001e1a0400001a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso9 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 18 1 0x61a0000061a1c000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso9 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso9 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 18 1 0x1a00001a1a0000001a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso9 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 18 1 0x181818181818181818001a00001a1a00000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso9 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 18 2 0x208040218021e02041802020202020c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso9 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 18 1 0x1818181818181818180602060206021c180211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso9 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 18 1 0x18181818181818181802020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso9 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 18 2 0x208020218020202181802020202020c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso9 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 18 1 0x20000020200000002021802020218180211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso9 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c04040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso9 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 18 1 0x6000000060600000004040000040004000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso9 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso9 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 18 1 0x18181818181818181800000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso9 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 18 1 0x606060606060606061e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso9 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 18 1 0x6020602060206020204020202020204040211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso9 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso9 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 18 1 0x202020202020202021a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso9 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 18 1 0x404040404040404040c0c0e04060604040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso9 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 18 1 0x404040404040404041e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso9 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 18 1 0x4041e041e1e0404041e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso9 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c04041e041e1e04040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso9 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c06060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso9 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 18 4 0x8201800000608061c060606061c06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso9 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 18 1 0x40406040606040404061c060606061c1c0611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso9 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso9 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c04040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso9 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 18 3 0x41c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso9 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 18 1 0x606060606060606061e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso9 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 18 1 0x4040000040004000004020000060204000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso9 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 18 1 0x1e1a1e1a1e1a1e1a1a1c1c18181c181c181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso9 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 18 1 0x4020000060204000006020602060206020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso9 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 18 1 0x22222222222222222208080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso9 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 18 1 0x121228082208082208102a1008100808220811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso9 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 18 1 0x22222222222222222208080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso9 (grid leftK35 rightK) clues35 := by decide +kernel
def clues36 := refs25 18 1 0x22222222222222222208080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso9 (grid leftK36 rightK) clues36 := by decide +kernel
def clues37 := refs25 18 3 0x41400020a08220808220805
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso9 (grid leftK37 rightK) clues37 := by decide +kernel
def clues38 := refs25 18 1 0x808080008000000002208081a0800000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso9 (grid leftK38 rightK) clues38 := by decide +kernel
def clues39 := refs25 18 3 0x20202000200000001c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso9 (grid leftK39 rightK) clues39 := by decide +kernel
def clues40 := refs25 18 1 0x8080808080808080800000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso9 (grid leftK40 rightK) clues40 := by decide +kernel
def clues41 := refs25 18 1 0x80808000800000008080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso9 (grid leftK41 rightK) clues41 := by decide +kernel
def clues42 := refs25 18 1 0x1a2222221a1a1a221a00080808000800000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso9 (grid leftK42 rightK) clues42 := by decide +kernel
def clues43 := refs25 18 3 0x88888868686888681c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso9 (grid leftK43 rightK) clues43 := by decide +kernel
def clues44 := refs25 18 1 0x2222222222222222221a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso9 (grid leftK44 rightK) clues44 := by decide +kernel
def clues45 := refs25 18 1 0x1a2222221a1a1a221a22222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece45 : Segment leftIds iso9 (grid leftK45 rightK) clues45 := by decide +kernel
def clues46 := refs25 18 1 0xc142e140c14260c0c1a2222221a1a1a221a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece46 : Segment leftIds iso9 (grid leftK46 rightK) clues46 := by decide +kernel
def clues47 := refs25 18 1 0x2626261e1e1e261e1e0c0c0c040c0404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece47 : Segment leftIds iso9 (grid leftK47 rightK) clues47 := by decide +kernel
def clues48 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a14141010141014101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece48 : Segment leftIds iso9 (grid leftK48 rightK) clues48 := by decide +kernel
def clues49 := refs25 18 2 0x2100c1410080c0804000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece49 : Segment leftIds iso9 (grid leftK49 rightK) clues49 := by decide +kernel
def clues50 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a00000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece50 : Segment leftIds iso9 (grid leftK50 rightK) clues50 := by decide +kernel
def clues51 := refs25 18 1 0x22222222222222222208080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece51 : Segment leftIds iso9 (grid leftK51 rightK) clues51 := by decide +kernel
def clues52 := refs25 18 2 0x210002208081a0800000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece52 : Segment leftIds iso9 (grid leftK52 rightK) clues52 := by decide +kernel
def clues53 := refs25 18 1 0x808080008000000001a00001a1a00000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece53 : Segment leftIds iso9 (grid leftK53 rightK) clues53 := by decide +kernel
def clues54 := refs25 18 4 0x382088888808000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece54 : Segment leftIds iso9 (grid leftK54 rightK) clues54 := by decide +kernel
def clues55 := refs25 18 1 0x80808081a081a081a00000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece55 : Segment leftIds iso9 (grid leftK55 rightK) clues55 := by decide +kernel
def clues56 := refs25 18 3 0x88888868686888681c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece56 : Segment leftIds iso9 (grid leftK56 rightK) clues56 := by decide +kernel
def clues57 := refs25 18 1 0x822080822080822081a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece57 : Segment leftIds iso9 (grid leftK57 rightK) clues57 := by decide +kernel
def clues58 := refs25 18 3 0x41c000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece58 : Segment leftIds iso9 (grid leftK58 rightK) clues58 := by decide +kernel
def clues59 := refs25 18 3 0x41c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece59 : Segment leftIds iso9 (grid leftK59 rightK) clues59 := by decide +kernel
def clues60 := refs25 18 1 0xa200a1a1a000000002208081a0800000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece60 : Segment leftIds iso9 (grid leftK60 rightK) clues60 := by decide +kernel
def clues61 := refs25 18 1 0x28282828282828282804040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece61 : Segment leftIds iso9 (grid leftK61 rightK) clues61 := by decide +kernel
def clues62 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece62 : Segment leftIds iso9 (grid leftK62 rightK) clues62 := by decide +kernel
def clues63 := refs25 18 3 0x41c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece63 : Segment leftIds iso9 (grid leftK63 rightK) clues63 := by decide +kernel
def clues64 := refs25 18 1 0x20202020202020202000000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece64 : Segment leftIds iso9 (grid leftK64 rightK) clues64 := by decide +kernel
def clues65 := refs25 18 1 0x1212121212121212121e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece65 : Segment leftIds iso9 (grid leftK65 rightK) clues65 := by decide +kernel
def clues66 := refs25 18 3 0x41c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece66 : Segment leftIds iso9 (grid leftK66 rightK) clues66 := by decide +kernel
def clues67 := refs25 18 3 0x41c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece67 : Segment leftIds iso9 (grid leftK67 rightK) clues67 := by decide +kernel
def clues68 := refs25 18 1 0xa0a0a0a0a0a0a0a0a1a1a1a1a1a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece68 : Segment leftIds iso9 (grid leftK68 rightK) clues68 := by decide +kernel
def clues69 := refs25 18 1 0xc0c0c040c040404040c2c16160c26260c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece69 : Segment leftIds iso9 (grid leftK69 rightK) clues69 := by decide +kernel
def clues70 := refs25 18 1 0xc0c0c0c0c0c0c0c0c2626261e1e1e261e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece70 : Segment leftIds iso9 (grid leftK70 rightK) clues70 := by decide +kernel
def clues71 := refs25 18 1 0xc0c26040c1e04040426262626262626262611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece71 : Segment leftIds iso9 (grid leftK71 rightK) clues71 := by decide +kernel
def clues72 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0c0c26040c1e04040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece72 : Segment leftIds iso9 (grid leftK72 rightK) clues72 := by decide +kernel
def clues73 := refs25 18 1 0x2c2c28282c282c282816161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece73 : Segment leftIds iso9 (grid leftK73 rightK) clues73 := by decide +kernel
def clues74 := refs25 18 1 0x161216122c2816121216121612161216121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece74 : Segment leftIds iso9 (grid leftK74 rightK) clues74 := by decide +kernel
def clues75 := refs25 18 1 0x1a00001a1a000000161216122c2816121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece75 : Segment leftIds iso9 (grid leftK75 rightK) clues75 := by decide +kernel
def clues76 := refs25 18 1 0xa0a0a000000000000202020002000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece76 : Segment leftIds iso9 (grid leftK76 rightK) clues76 := by decide +kernel
def clues77 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece77 : Segment leftIds iso9 (grid leftK77 rightK) clues77 := by decide +kernel
def clues78 := refs25 18 1 0xa0a0a0a1a1a1a0a1a1a2020201a1a1a1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece78 : Segment leftIds iso9 (grid leftK78 rightK) clues78 := by decide +kernel
def clues79 := refs25 18 3 0x41c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece79 : Segment leftIds iso9 (grid leftK79 rightK) clues79 := by decide +kernel
def clues80 := refs25 18 1 0x2020202020202020200a0a200a0a20200a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece80 : Segment leftIds iso9 (grid leftK80 rightK) clues80 := by decide +kernel
def clues81 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece81 : Segment leftIds iso9 (grid leftK81 rightK) clues81 := by decide +kernel
def clues82 := refs25 18 1 0xa200a1a1a0000000a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece82 : Segment leftIds iso9 (grid leftK82 rightK) clues82 := by decide +kernel
def clues83 := refs25 18 2 0x21004041e041e1e04040408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece83 : Segment leftIds iso9 (grid leftK83 rightK) clues83 := by decide +kernel
def clues84 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a00000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece84 : Segment leftIds iso9 (grid leftK84 rightK) clues84 := by decide +kernel
def clues85 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a00000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece85 : Segment leftIds iso9 (grid leftK85 rightK) clues85 := by decide +kernel
def clues86 := refs25 18 2 0x210001a00001a1a00000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece86 : Segment leftIds iso9 (grid leftK86 rightK) clues86 := by decide +kernel
def clues87 := refs25 18 1 0x404040404040404040c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece87 : Segment leftIds iso9 (grid leftK87 rightK) clues87 := by decide +kernel
def clues88 := refs25 18 1 0xc0c0c040c040404041e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece88 : Segment leftIds iso9 (grid leftK88 rightK) clues88 := by decide +kernel
def clues89 := refs25 18 2 0xe0a0404040404040404042626260b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece89 : Segment leftIds iso9 (grid leftK89 rightK) clues89 := by decide +kernel
def clues90 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece90 : Segment leftIds iso9 (grid leftK90 rightK) clues90 := by decide +kernel
def clues91 := refs25 18 1 0x2424240424040404041e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece91 : Segment leftIds iso9 (grid leftK91 rightK) clues91 := by decide +kernel
def clues92 := refs25 18 2 0xe0a0404040404040404040e0e0e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece92 : Segment leftIds iso9 (grid leftK92 rightK) clues92 := by decide +kernel
def clues93 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece93 : Segment leftIds iso9 (grid leftK93 rightK) clues93 := by decide +kernel
def clues94 := refs25 18 2 0x21004040000040004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece94 : Segment leftIds iso9 (grid leftK94 rightK) clues94 := by decide +kernel
def clues95 := refs25 18 2 0x21004040000040004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece95 : Segment leftIds iso9 (grid leftK95 rightK) clues95 := by decide +kernel
def clues96 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e00000000000000000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece96 : Segment leftIds iso9 (grid leftK96 rightK) clues96 := by decide +kernel
def clues97 := refs25 18 3 0xc1c0002081e0000001e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece97 : Segment leftIds iso9 (grid leftK97 rightK) clues97 := by decide +kernel
def clues98 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece98 : Segment leftIds iso9 (grid leftK98 rightK) clues98 := by decide +kernel
def clues99 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece99 : Segment leftIds iso9 (grid leftK99 rightK) clues99 := by decide +kernel
def clues100 := refs25 18 3 0x41c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece100 : Segment leftIds iso9 (grid leftK100 rightK) clues100 := by decide +kernel
def clues101 := refs25 18 1 0x4040404040404040426262626262626262611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece101 : Segment leftIds iso9 (grid leftK101 rightK) clues101 := by decide +kernel
def clues102 := refs25 18 3 0x78000002080c0c0c0c0c1e0c1e1e1e1e1e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece102 : Segment leftIds iso9 (grid leftK102 rightK) clues102 := by decide +kernel
def clues103 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e2626261e1e1e261e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece103 : Segment leftIds iso9 (grid leftK103 rightK) clues103 := by decide +kernel
def clues104 := refs25 18 1 0x404040404040404041e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece104 : Segment leftIds iso9 (grid leftK104 rightK) clues104 := by decide +kernel
def clues105 := refs25 18 3 0x4100002082424241e1e1e1e1e07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece105 : Segment leftIds iso9 (grid leftK105 rightK) clues105 := by decide +kernel
def clues106 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e0e0e0e0e1e1e0e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece106 : Segment leftIds iso9 (grid leftK106 rightK) clues106 := by decide +kernel
def clues107 := refs25 18 3 0x41c0002081e1e1e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece107 : Segment leftIds iso9 (grid leftK107 rightK) clues107 := by decide +kernel
def clues108 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a04040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece108 : Segment leftIds iso9 (grid leftK108 rightK) clues108 := by decide +kernel
def clues109 := refs25 18 2 0x2100404041a1a1a04040408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece109 : Segment leftIds iso9 (grid leftK109 rightK) clues109 := by decide +kernel
def clues110 := refs25 18 3 0x7868680800020c1e1a1e1a1e1a1e1a07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece110 : Segment leftIds iso9 (grid leftK110 rightK) clues110 := by decide +kernel
def clues111 := refs25 18 3 0x7868680800020c1e1a1e1a1e1a1e1a07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece111 : Segment leftIds iso9 (grid leftK111 rightK) clues111 := by decide +kernel
def clues112 := refs25 18 3 0x41c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece112 : Segment leftIds iso9 (grid leftK112 rightK) clues112 := by decide +kernel
def clues113 := refs25 18 3 0x41c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece113 : Segment leftIds iso9 (grid leftK113 rightK) clues113 := by decide +kernel
def clues114 := refs25 18 3 0x41c0002081a1a1a1a1a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece114 : Segment leftIds iso9 (grid leftK114 rightK) clues114 := by decide +kernel
def clues115 := refs25 18 1 0x2626262626262626260c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece115 : Segment leftIds iso9 (grid leftK115 rightK) clues115 := by decide +kernel
def clues116 := refs25 18 1 0x2626262626262626260c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece116 : Segment leftIds iso9 (grid leftK116 rightK) clues116 := by decide +kernel
def clues117 := refs25 18 2 0x2100c0c260c0c26260c0c08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece117 : Segment leftIds iso9 (grid leftK117 rightK) clues117 := by decide +kernel
def clues118 := refs25 18 3 0x30981030781010101c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece118 : Segment leftIds iso9 (grid leftK118 rightK) clues118 := by decide +kernel
def clues119 := refs25 18 1 0xc0c0c040c040404040c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece119 : Segment leftIds iso9 (grid leftK119 rightK) clues119 := by decide +kernel
def clues120 := refs25 18 1 0x2626262626262626260c0c0c040c0404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece120 : Segment leftIds iso9 (grid leftK120 rightK) clues120 := by decide +kernel
def clues121 := refs25 18 1 0x2626261e1e1e261e1e26262626262626262611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece121 : Segment leftIds iso9 (grid leftK121 rightK) clues121 := by decide +kernel
def clues122 := refs25 18 1 0xc0c260c0c26260c0c2626261e1e1e261e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece122 : Segment leftIds iso9 (grid leftK122 rightK) clues122 := by decide +kernel
def clues123 := refs25 18 3 0x41c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece123 : Segment leftIds iso9 (grid leftK123 rightK) clues123 := by decide +kernel
def clues124 := refs25 18 3 0x41c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece124 : Segment leftIds iso9 (grid leftK124 rightK) clues124 := by decide +kernel
def clues125 := refs25 18 1 0xe240e041e1e0404040c0c26040c1e04040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece125 : Segment leftIds iso9 (grid leftK125 rightK) clues125 := by decide +kernel
def clues126 := refs25 18 3 0x41c000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece126 : Segment leftIds iso9 (grid leftK126 rightK) clues126 := by decide +kernel
def clues127 := refs25 18 1 0x24242424242424242404040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece127 : Segment leftIds iso9 (grid leftK127 rightK) clues127 := by decide +kernel
def clues128 := refs25 18 3 0x41c0002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece128 : Segment leftIds iso9 (grid leftK128 rightK) clues128 := by decide +kernel
def clues129 := refs25 18 1 0xe0e0e0e0e0e0e0e0e1e1e1e1e1e1e1e1e1e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece129 : Segment leftIds iso9 (grid leftK129 rightK) clues129 := by decide +kernel
def clues130 := refs25 18 1 0x2424242424242424240e240e0e240e0e240e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece130 : Segment leftIds iso9 (grid leftK130 rightK) clues130 := by decide +kernel
def clues131 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece131 : Segment leftIds iso9 (grid leftK131 rightK) clues131 := by decide +kernel
def clues132 := refs25 18 1 0xe240e041e1e0404040e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece132 : Segment leftIds iso9 (grid leftK132 rightK) clues132 := by decide +kernel
def clues133 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e04040404040404040411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece133 : Segment leftIds iso9 (grid leftK133 rightK) clues133 := by decide +kernel
def clues134 := refs25 18 2 0x21004041e041e1e04040408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece134 : Segment leftIds iso9 (grid leftK134 rightK) clues134 := by decide +kernel
def clues135 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece135 : Segment leftIds iso9 (grid leftK135 rightK) clues135 := by decide +kernel
def clues136 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece136 : Segment leftIds iso9 (grid leftK136 rightK) clues136 := by decide +kernel
def clues137 := refs25 18 3 0x41c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece137 : Segment leftIds iso9 (grid leftK137 rightK) clues137 := by decide +kernel
def clues138 := refs25 18 3 0x41c0002081e1e1e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece138 : Segment leftIds iso9 (grid leftK138 rightK) clues138 := by decide +kernel
def clues139 := refs25 18 3 0x41c0002081e1e1e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece139 : Segment leftIds iso9 (grid leftK139 rightK) clues139 := by decide +kernel
def clues140 := refs25 18 3 0x41c0002081e1e1e1e1e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece140 : Segment leftIds iso9 (grid leftK140 rightK) clues140 := by decide +kernel
def clues141 := refs25 18 2 0x210040400001e1a04000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece141 : Segment leftIds iso9 (grid leftK141 rightK) clues141 := by decide +kernel
def clues142 := refs25 18 1 0x1e1a1e1a1e1a1e1a1a04040000040004000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece142 : Segment leftIds iso9 (grid leftK142 rightK) clues142 := by decide +kernel
def clues143 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece143 : Segment leftIds iso9 (grid leftK143 rightK) clues143 := by decide +kernel
def clues144 := refs25 18 1 0x1212280a0a20120a0a102a100a0a20200a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece144 : Segment leftIds iso9 (grid leftK144 rightK) clues144 := by decide +kernel
def clues145 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece145 : Segment leftIds iso9 (grid leftK145 rightK) clues145 := by decide +kernel
def clues146 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece146 : Segment leftIds iso9 (grid leftK146 rightK) clues146 := by decide +kernel
def clues147 := refs25 18 2 0x2100a0a200a0a20200a0a08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece147 : Segment leftIds iso9 (grid leftK147 rightK) clues147 := by decide +kernel
def clues148 := refs25 18 1 0x10101010101010101002220808020218180211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece148 : Segment leftIds iso9 (grid leftK148 rightK) clues148 := by decide +kernel
def clues149 := refs25 18 1 0x1818181818181818181c1c1c1c1c1c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece149 : Segment leftIds iso9 (grid leftK149 rightK) clues149 := by decide +kernel
def clues150 := refs25 18 1 0x8080808080808080818181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece150 : Segment leftIds iso9 (grid leftK150 rightK) clues150 := by decide +kernel
def clues151 := refs25 18 3 0x41c000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece151 : Segment leftIds iso9 (grid leftK151 rightK) clues151 := by decide +kernel
def clues152 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a18181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece152 : Segment leftIds iso9 (grid leftK152 rightK) clues152 := by decide +kernel
def clues153 := refs25 18 1 0x2020202020202020206060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece153 : Segment leftIds iso9 (grid leftK153 rightK) clues153 := by decide +kernel
def clues154 := refs25 18 1 0x22222222222222222202020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece154 : Segment leftIds iso9 (grid leftK154 rightK) clues154 := by decide +kernel
def clues155 := refs25 18 3 0x41c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece155 : Segment leftIds iso9 (grid leftK155 rightK) clues155 := by decide +kernel
def clues156 := refs25 18 1 0xe142e14240e0e240e02020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece156 : Segment leftIds iso9 (grid leftK156 rightK) clues156 := by decide +kernel
def clues157 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece157 : Segment leftIds iso9 (grid leftK157 rightK) clues157 := by decide +kernel
def clues158 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a14141010141014101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece158 : Segment leftIds iso9 (grid leftK158 rightK) clues158 := by decide +kernel
def clues159 := refs25 18 2 0x2101414101014102e2a1008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece159 : Segment leftIds iso9 (grid leftK159 rightK) clues159 := by decide +kernel
def clues160 := refs25 18 1 0xe0e0e0606060e06062424241c241c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece160 : Segment leftIds iso9 (grid leftK160 rightK) clues160 := by decide +kernel
def clues161 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece161 : Segment leftIds iso9 (grid leftK161 rightK) clues161 := by decide +kernel
def clues162 := refs25 18 2 0x2100e240e0606060e1c0608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece162 : Segment leftIds iso9 (grid leftK162 rightK) clues162 := by decide +kernel
def clues163 := refs25 18 1 0x8080808180818181802021802020218180211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece163 : Segment leftIds iso9 (grid leftK163 rightK) clues163 := by decide +kernel
def clues164 := refs25 18 4 0x382088888808000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece164 : Segment leftIds iso9 (grid leftK164 rightK) clues164 := by decide +kernel
def clues165 := refs25 18 1 0x2080808020202020218181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece165 : Segment leftIds iso9 (grid leftK165 rightK) clues165 := by decide +kernel
def clues166 := refs25 18 3 0x88888808080888081c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece166 : Segment leftIds iso9 (grid leftK166 rightK) clues166 := by decide +kernel
def clues167 := refs25 18 1 0x8220808220808220802020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece167 : Segment leftIds iso9 (grid leftK167 rightK) clues167 := by decide +kernel
def clues168 := refs25 18 3 0x41c000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece168 : Segment leftIds iso9 (grid leftK168 rightK) clues168 := by decide +kernel
def clues169 := refs25 18 3 0x41c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece169 : Segment leftIds iso9 (grid leftK169 rightK) clues169 := by decide +kernel
def clues170 := refs25 18 1 0x20a200a0202180a0202220808020218180211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece170 : Segment leftIds iso9 (grid leftK170 rightK) clues170 := by decide +kernel
def clues171 := refs25 18 2 0x21018202020182018181808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece171 : Segment leftIds iso9 (grid leftK171 rightK) clues171 := by decide +kernel
def clues172 := refs25 18 3 0x41c000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece172 : Segment leftIds iso9 (grid leftK172 rightK) clues172 := by decide +kernel
def clues173 := refs25 18 3 0x41c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece173 : Segment leftIds iso9 (grid leftK173 rightK) clues173 := by decide +kernel
def clues174 := refs25 18 2 0x21018202020182018181808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece174 : Segment leftIds iso9 (grid leftK174 rightK) clues174 := by decide +kernel
def clues175 := refs25 18 2 0x210020a0a0a0202020a0208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece175 : Segment leftIds iso9 (grid leftK175 rightK) clues175 := by decide +kernel
def clues176 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece176 : Segment leftIds iso9 (grid leftK176 rightK) clues176 := by decide +kernel
def clues177 := refs25 18 3 0x41c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece177 : Segment leftIds iso9 (grid leftK177 rightK) clues177 := by decide +kernel
def clues178 := refs25 18 2 0x210020a0a0a0202020a0208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece178 : Segment leftIds iso9 (grid leftK178 rightK) clues178 := by decide +kernel
def clues179 := refs25 18 1 0x1818181818181818180e2c1616240e0e160e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece179 : Segment leftIds iso9 (grid leftK179 rightK) clues179 := by decide +kernel
def clues180 := refs25 18 1 0x20202020202020202002020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece180 : Segment leftIds iso9 (grid leftK180 rightK) clues180 := by decide +kernel
def clues181 := refs25 18 1 0x20a200a0202180a020a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece181 : Segment leftIds iso9 (grid leftK181 rightK) clues181 := by decide +kernel
def clues182 := refs25 18 1 0x2424241c241c1c1c1c020a200a0202180a0211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece182 : Segment leftIds iso9 (grid leftK182 rightK) clues182 := by decide +kernel
def clues183 := refs25 18 1 0x2c2c28282c282c28280e0e0e0606060e060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece183 : Segment leftIds iso9 (grid leftK183 rightK) clues183 := by decide +kernel
def clues184 := refs25 18 1 0xe12160a06020e0a0216121612161216121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece184 : Segment leftIds iso9 (grid leftK184 rightK) clues184 := by decide +kernel
def clues185 := refs25 18 1 0x202180202021818020e12160a06020e0a0211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece185 : Segment leftIds iso9 (grid leftK185 rightK) clues185 := by decide +kernel
def clues186 := refs25 18 1 0xa0a0a0a180a180a1818202020182018181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece186 : Segment leftIds iso9 (grid leftK186 rightK) clues186 := by decide +kernel
def clues187 := refs25 18 3 0x41c000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece187 : Segment leftIds iso9 (grid leftK187 rightK) clues187 := by decide +kernel
def clues188 := refs25 18 1 0x20a0a0a0202020a0202202020020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece188 : Segment leftIds iso9 (grid leftK188 rightK) clues188 := by decide +kernel
def clues189 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece189 : Segment leftIds iso9 (grid leftK189 rightK) clues189 := by decide +kernel
def clues190 := refs25 18 1 0x2020202020202020200a0a200a0a20200a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece190 : Segment leftIds iso9 (grid leftK190 rightK) clues190 := by decide +kernel
def clues191 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece191 : Segment leftIds iso9 (grid leftK191 rightK) clues191 := by decide +kernel
def clues192 := refs25 18 1 0x20a200a0202180a020a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece192 : Segment leftIds iso9 (grid leftK192 rightK) clues192 := by decide +kernel
def clues193 := refs25 18 2 0x210061c060606061c1c0608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece193 : Segment leftIds iso9 (grid leftK193 rightK) clues193 := by decide +kernel
def clues194 := refs25 18 1 0x2020202020202020218181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece194 : Segment leftIds iso9 (grid leftK194 rightK) clues194 := by decide +kernel
def clues195 := refs25 18 1 0x2020202020202020218181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece195 : Segment leftIds iso9 (grid leftK195 rightK) clues195 := by decide +kernel
def clues196 := refs25 18 3 0x1c140002080202180202021806
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece196 : Segment leftIds iso9 (grid leftK196 rightK) clues196 := by decide +kernel
def clues197 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece197 : Segment leftIds iso9 (grid leftK197 rightK) clues197 := by decide +kernel
def clues198 := refs25 18 1 0xc0c0c0c0c1c1c1c1c06060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece198 : Segment leftIds iso9 (grid leftK198 rightK) clues198 := by decide +kernel
def clues199 := refs25 18 2 0xe0a1c1c1c1c1c1c1c1c1c2626260b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece199 : Segment leftIds iso9 (grid leftK199 rightK) clues199 := by decide +kernel
def clues200 := refs25 18 3 0x41c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece200 : Segment leftIds iso9 (grid leftK200 rightK) clues200 := by decide +kernel
def clues201 := refs25 18 1 0x2424241c241c1c1c1c06060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece201 : Segment leftIds iso9 (grid leftK201 rightK) clues201 := by decide +kernel
def clues202 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c0e0e0e0e0e1c0e1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece202 : Segment leftIds iso9 (grid leftK202 rightK) clues202 := by decide +kernel
def clues203 := refs25 18 3 0x41c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece203 : Segment leftIds iso9 (grid leftK203 rightK) clues203 := by decide +kernel
def clues204 := refs25 18 2 0x2101c1c18181c181c181808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece204 : Segment leftIds iso9 (grid leftK204 rightK) clues204 := by decide +kernel
def clues205 := refs25 18 2 0x2101c1c18181c181c181808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece205 : Segment leftIds iso9 (grid leftK205 rightK) clues205 := by decide +kernel
def clues206 := refs25 18 1 0x6060606060606060618181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece206 : Segment leftIds iso9 (grid leftK206 rightK) clues206 := by decide +kernel
def clues207 := refs25 18 2 0x21006060618060618180608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece207 : Segment leftIds iso9 (grid leftK207 rightK) clues207 := by decide +kernel
def clues208 := refs25 18 3 0x41c000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece208 : Segment leftIds iso9 (grid leftK208 rightK) clues208 := by decide +kernel
def clues209 := refs25 18 3 0x41c000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece209 : Segment leftIds iso9 (grid leftK209 rightK) clues209 := by decide +kernel
def clues210 := refs25 18 3 0x41c000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece210 : Segment leftIds iso9 (grid leftK210 rightK) clues210 := by decide +kernel
def clues211 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c0e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece211 : Segment leftIds iso9 (grid leftK211 rightK) clues211 := by decide +kernel
def clues212 := refs25 18 3 0x4100002080c0c0c060606060607
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece212 : Segment leftIds iso9 (grid leftK212 rightK) clues212 := by decide +kernel
def clues213 := refs25 18 1 0x6060606060606060626262606060626060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece213 : Segment leftIds iso9 (grid leftK213 rightK) clues213 := by decide +kernel
def clues214 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c06060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece214 : Segment leftIds iso9 (grid leftK214 rightK) clues214 := by decide +kernel
def clues215 := refs25 18 3 0x410000208242424060606060607
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece215 : Segment leftIds iso9 (grid leftK215 rightK) clues215 := by decide +kernel
def clues216 := refs25 18 1 0x606060606060606060e0e0e0606060e060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece216 : Segment leftIds iso9 (grid leftK216 rightK) clues216 := by decide +kernel
def clues217 := refs25 18 3 0x41c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece217 : Segment leftIds iso9 (grid leftK217 rightK) clues217 := by decide +kernel
def clues218 := refs25 18 1 0x202020202020202021c1c1c1c1c1c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece218 : Segment leftIds iso9 (grid leftK218 rightK) clues218 := by decide +kernel
def clues219 := refs25 18 2 0x2101c02020202021c1c0208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece219 : Segment leftIds iso9 (grid leftK219 rightK) clues219 := by decide +kernel
def clues220 := refs25 18 3 0x1808080800020c060206020602060207
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece220 : Segment leftIds iso9 (grid leftK220 rightK) clues220 := by decide +kernel
def clues221 := refs25 18 3 0x1808080800020c060206020602060207
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece221 : Segment leftIds iso9 (grid leftK221 rightK) clues221 := by decide +kernel
def clues222 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece222 : Segment leftIds iso9 (grid leftK222 rightK) clues222 := by decide +kernel
def clues223 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece223 : Segment leftIds iso9 (grid leftK223 rightK) clues223 := by decide +kernel
def clues224 := refs25 18 3 0x41c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece224 : Segment leftIds iso9 (grid leftK224 rightK) clues224 := by decide +kernel
def clues225 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece225 : Segment leftIds iso9 (grid leftK225 rightK) clues225 := by decide +kernel
def clues226 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece226 : Segment leftIds iso9 (grid leftK226 rightK) clues226 := by decide +kernel
def clues227 := refs25 18 3 0x41400020a0e240e0e240e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece227 : Segment leftIds iso9 (grid leftK227 rightK) clues227 := by decide +kernel
def clues228 := refs25 18 3 0x30981818187070181c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece228 : Segment leftIds iso9 (grid leftK228 rightK) clues228 := by decide +kernel
def clues229 := refs25 18 3 0x41c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece229 : Segment leftIds iso9 (grid leftK229 rightK) clues229 := by decide +kernel
def clues230 := refs25 18 1 0x2626262626262626261c1c1c1c1c1c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece230 : Segment leftIds iso9 (grid leftK230 rightK) clues230 := by decide +kernel
def clues231 := refs25 18 3 0x41c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece231 : Segment leftIds iso9 (grid leftK231 rightK) clues231 := by decide +kernel
def clues232 := refs25 18 1 0xc0c260c0c26260c0c06060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece232 : Segment leftIds iso9 (grid leftK232 rightK) clues232 := by decide +kernel
def clues233 := refs25 18 3 0x41c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece233 : Segment leftIds iso9 (grid leftK233 rightK) clues233 := by decide +kernel
def clues234 := refs25 18 3 0x41c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece234 : Segment leftIds iso9 (grid leftK234 rightK) clues234 := by decide +kernel
def clues235 := refs25 18 1 0xe240e0606060e1c060c0c260606061c1c0611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece235 : Segment leftIds iso9 (grid leftK235 rightK) clues235 := by decide +kernel
def clues236 := refs25 18 3 0x41c000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece236 : Segment leftIds iso9 (grid leftK236 rightK) clues236 := by decide +kernel
def clues237 := refs25 18 2 0x2102424241c241c1c1c1c08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece237 : Segment leftIds iso9 (grid leftK237 rightK) clues237 := by decide +kernel
def clues238 := refs25 18 3 0x41c0002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece238 : Segment leftIds iso9 (grid leftK238 rightK) clues238 := by decide +kernel
def clues239 := refs25 18 2 0x2100e0e0e0606060e060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece239 : Segment leftIds iso9 (grid leftK239 rightK) clues239 := by decide +kernel
def clues240 := refs25 18 1 0x2424242424242424240e240e0e240e0e240e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece240 : Segment leftIds iso9 (grid leftK240 rightK) clues240 := by decide +kernel
def clues241 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece241 : Segment leftIds iso9 (grid leftK241 rightK) clues241 := by decide +kernel
def clues242 := refs25 18 1 0xe240e0606060e1c060e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece242 : Segment leftIds iso9 (grid leftK242 rightK) clues242 := by decide +kernel
def clues243 := refs25 18 1 0x606060606060606061c1c1c1c1c1c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece243 : Segment leftIds iso9 (grid leftK243 rightK) clues243 := by decide +kernel
def clues244 := refs25 18 2 0x210061c060606061c1c0608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece244 : Segment leftIds iso9 (grid leftK244 rightK) clues244 := by decide +kernel
def clues245 := refs25 18 3 0x41c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece245 : Segment leftIds iso9 (grid leftK245 rightK) clues245 := by decide +kernel
def clues246 := refs25 18 3 0x41c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece246 : Segment leftIds iso9 (grid leftK246 rightK) clues246 := by decide +kernel
def clues247 := refs25 18 3 0x41c0002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece247 : Segment leftIds iso9 (grid leftK247 rightK) clues247 := by decide +kernel
def clues248 := refs25 18 3 0x41c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece248 : Segment leftIds iso9 (grid leftK248 rightK) clues248 := by decide +kernel
def clues249 := refs25 18 3 0x41c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece249 : Segment leftIds iso9 (grid leftK249 rightK) clues249 := by decide +kernel
def clues250 := refs25 18 3 0x41c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece250 : Segment leftIds iso9 (grid leftK250 rightK) clues250 := by decide +kernel
def clues251 := refs25 18 3 0x2410000a080602060206021c1807
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece251 : Segment leftIds iso9 (grid leftK251 rightK) clues251 := by decide +kernel
def clues252 := refs25 18 1 0x602060206020602021c1c18181c181c181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece252 : Segment leftIds iso9 (grid leftK252 rightK) clues252 := by decide +kernel
def clues253 := refs25 18 1 0x101010101010101010080a08080a08080a0811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece253 : Segment leftIds iso9 (grid leftK253 rightK) clues253 := by decide +kernel
def clues254 := refs25 18 1 0x8080808080808080828282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece254 : Segment leftIds iso9 (grid leftK254 rightK) clues254 := by decide +kernel
def clues255 := refs25 18 3 0x202020080002081010100810080808080809
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece255 : Segment leftIds iso9 (grid leftK255 rightK) clues255 := by decide +kernel
def clues256 := refs25 18 3 0x200000060a08080808080808080812120a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece256 : Segment leftIds iso9 (grid leftK256 rightK) clues256 := by decide +kernel
def clues257 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a20202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece257 : Segment leftIds iso9 (grid leftK257 rightK) clues257 := by decide +kernel
def clues258 := refs25 18 1 0xa0a0a0a0a0a0a0a0a12121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece258 : Segment leftIds iso9 (grid leftK258 rightK) clues258 := by decide +kernel
def clues259 := refs25 18 3 0x282804000208100a100a0a100a0a0a0a0a0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece259 : Segment leftIds iso9 (grid leftK259 rightK) clues259 := by decide +kernel
def clues260 := refs25 18 1 0x2222222222222222221212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece260 : Segment leftIds iso9 (grid leftK260 rightK) clues260 := by decide +kernel
def clues261 := refs25 18 1 0x1412101014101612100a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece261 : Segment leftIds iso9 (grid leftK261 rightK) clues261 := by decide +kernel
def clues262 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece262 : Segment leftIds iso9 (grid leftK262 rightK) clues262 := by decide +kernel
def clues263 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece263 : Segment leftIds iso9 (grid leftK263 rightK) clues263 := by decide +kernel
def clues264 := refs25 18 2 0x210102a101010102a2a1008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece264 : Segment leftIds iso9 (grid leftK264 rightK) clues264 := by decide +kernel
def clues265 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece265 : Segment leftIds iso9 (grid leftK265 rightK) clues265 := by decide +kernel
def clues266 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece266 : Segment leftIds iso9 (grid leftK266 rightK) clues266 := by decide +kernel
def clues267 := refs25 18 2 0x21012122812282812121208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece267 : Segment leftIds iso9 (grid leftK267 rightK) clues267 := by decide +kernel
def clues268 := refs25 18 3 0x48402028202028201c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece268 : Segment leftIds iso9 (grid leftK268 rightK) clues268 := by decide +kernel
def clues269 := refs25 18 1 0x10101008100808080812121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece269 : Segment leftIds iso9 (grid leftK269 rightK) clues269 := by decide +kernel
def clues270 := refs25 18 1 0x10101010101010101028282820282020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece270 : Segment leftIds iso9 (grid leftK270 rightK) clues270 := by decide +kernel
def clues271 := refs25 18 1 0x2a2a2a2222222a222212121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece271 : Segment leftIds iso9 (grid leftK271 rightK) clues271 := by decide +kernel
def clues272 := refs25 18 1 0x1012101010101212101212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece272 : Segment leftIds iso9 (grid leftK272 rightK) clues272 := by decide +kernel
def clues273 := refs25 18 1 0x28282828282828282810101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece273 : Segment leftIds iso9 (grid leftK273 rightK) clues273 := by decide +kernel
def clues274 := refs25 18 1 0x1212121212121212122a2a2a2a2a2a2a2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece274 : Segment leftIds iso9 (grid leftK274 rightK) clues274 := by decide +kernel
def clues275 := refs25 18 1 0x102a101010102a2a10101210080a08080a0811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece275 : Segment leftIds iso9 (grid leftK275 rightK) clues275 := by decide +kernel
def clues276 := refs25 18 1 0x80808080808080808102a101010102a2a1011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece276 : Segment leftIds iso9 (grid leftK276 rightK) clues276 := by decide +kernel
def clues277 := refs25 18 1 0x8080808080808080822222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece277 : Segment leftIds iso9 (grid leftK277 rightK) clues277 := by decide +kernel
def clues278 := refs25 18 1 0x8220808220808220822222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece278 : Segment leftIds iso9 (grid leftK278 rightK) clues278 := by decide +kernel
def clues279 := refs25 18 1 0x14141414141414141408220808220808220811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece279 : Segment leftIds iso9 (grid leftK279 rightK) clues279 := by decide +kernel
def clues280 := refs25 18 1 0x2e1010102e102e101014141010141014101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece280 : Segment leftIds iso9 (grid leftK280 rightK) clues280 := by decide +kernel
def clues281 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece281 : Segment leftIds iso9 (grid leftK281 rightK) clues281 := by decide +kernel
def clues282 := refs25 18 3 0x41c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece282 : Segment leftIds iso9 (grid leftK282 rightK) clues282 := by decide +kernel
def clues283 := refs25 18 1 0x1610101016101610102c2c10102c102c101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece283 : Segment leftIds iso9 (grid leftK283 rightK) clues283 := by decide +kernel
def clues284 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece284 : Segment leftIds iso9 (grid leftK284 rightK) clues284 := by decide +kernel
def clues285 := refs25 18 3 0x41c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece285 : Segment leftIds iso9 (grid leftK285 rightK) clues285 := by decide +kernel
def clues286 := refs25 18 3 0x202020080002081010100810080808080809
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece286 : Segment leftIds iso9 (grid leftK286 rightK) clues286 := by decide +kernel
def clues287 := refs25 18 3 0x41c000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece287 : Segment leftIds iso9 (grid leftK287 rightK) clues287 := by decide +kernel
def clues288 := refs25 18 3 0x202020080002081010100810080808080809
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece288 : Segment leftIds iso9 (grid leftK288 rightK) clues288 := by decide +kernel
def clues289 := refs25 18 1 0x808080808080808082a2a2a2a2a2a2a2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece289 : Segment leftIds iso9 (grid leftK289 rightK) clues289 := by decide +kernel
def clues290 := refs25 18 1 0x10101010101010101008080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece290 : Segment leftIds iso9 (grid leftK290 rightK) clues290 := by decide +kernel
def clues291 := refs25 18 2 0x21010101008100808080808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece291 : Segment leftIds iso9 (grid leftK291 rightK) clues291 := by decide +kernel
def clues292 := refs25 18 2 0x2102a2a08080808082a0808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece292 : Segment leftIds iso9 (grid leftK292 rightK) clues292 := by decide +kernel
def clues293 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e08080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece293 : Segment leftIds iso9 (grid leftK293 rightK) clues293 := by decide +kernel
def clues294 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a1414142a142a142a1411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece294 : Segment leftIds iso9 (grid leftK294 rightK) clues294 := by decide +kernel
def clues295 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece295 : Segment leftIds iso9 (grid leftK295 rightK) clues295 := by decide +kernel
def clues296 := refs25 18 3 0x41c0002082a2a2a2a2a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece296 : Segment leftIds iso9 (grid leftK296 rightK) clues296 := by decide +kernel
def clues297 := refs25 18 1 0x162a162a162a162a162c2a2a2a2c2a2c2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece297 : Segment leftIds iso9 (grid leftK297 rightK) clues297 := by decide +kernel
def clues298 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece298 : Segment leftIds iso9 (grid leftK298 rightK) clues298 := by decide +kernel
def clues299 := refs25 18 3 0x41c0002082a2a2a2a2a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece299 : Segment leftIds iso9 (grid leftK299 rightK) clues299 := by decide +kernel
def clues300 := refs25 18 1 0x10101010101010101022222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece300 : Segment leftIds iso9 (grid leftK300 rightK) clues300 := by decide +kernel
def clues301 := refs25 18 1 0x2222222222222222222a2a2a2222222a222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece301 : Segment leftIds iso9 (grid leftK301 rightK) clues301 := by decide +kernel
def clues302 := refs25 18 3 0x41c000208222222222204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece302 : Segment leftIds iso9 (grid leftK302 rightK) clues302 := by decide +kernel
def clues303 := refs25 18 1 0x2222222222222222222a2a2a2222222a222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece303 : Segment leftIds iso9 (grid leftK303 rightK) clues303 := by decide +kernel
def clues304 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a22222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece304 : Segment leftIds iso9 (grid leftK304 rightK) clues304 := by decide +kernel
def clues305 := refs25 18 2 0x21010221010101010222208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece305 : Segment leftIds iso9 (grid leftK305 rightK) clues305 := by decide +kernel
def clues306 := refs25 18 2 0x2102a2a2a2222222a222208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece306 : Segment leftIds iso9 (grid leftK306 rightK) clues306 := by decide +kernel
def clues307 := refs25 18 1 0x14141414141414141422222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece307 : Segment leftIds iso9 (grid leftK307 rightK) clues307 := by decide +kernel
def clues308 := refs25 18 1 0x1414141414141414142e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece308 : Segment leftIds iso9 (grid leftK308 rightK) clues308 := by decide +kernel
def clues309 := refs25 18 1 0x14142e1414142e2e142e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece309 : Segment leftIds iso9 (grid leftK309 rightK) clues309 := by decide +kernel
def clues310 := refs25 18 3 0x1c1400020814142e1414142e06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece310 : Segment leftIds iso9 (grid leftK310 rightK) clues310 := by decide +kernel
def clues311 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece311 : Segment leftIds iso9 (grid leftK311 rightK) clues311 := by decide +kernel
def clues312 := refs25 18 3 0x41c000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece312 : Segment leftIds iso9 (grid leftK312 rightK) clues312 := by decide +kernel
def clues313 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece313 : Segment leftIds iso9 (grid leftK313 rightK) clues313 := by decide +kernel
def clues314 := refs25 18 3 0x41c0002082e2e2e2e2e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece314 : Segment leftIds iso9 (grid leftK314 rightK) clues314 := by decide +kernel
def clues315 := refs25 18 3 0xb8a84008000e0a14141010141014101008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece315 : Segment leftIds iso9 (grid leftK315 rightK) clues315 := by decide +kernel
def clues316 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a14141010141014101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece316 : Segment leftIds iso9 (grid leftK316 rightK) clues316 := by decide +kernel
def clues317 := refs25 18 1 0x1414101014102e2a102e2a2e2a2e2a2e2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece317 : Segment leftIds iso9 (grid leftK317 rightK) clues317 := by decide +kernel
def clues318 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c162c16162c2c16161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece318 : Segment leftIds iso9 (grid leftK318 rightK) clues318 := by decide +kernel
def clues319 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece319 : Segment leftIds iso9 (grid leftK319 rightK) clues319 := by decide +kernel
def clues320 := refs25 18 3 0x41c0002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece320 : Segment leftIds iso9 (grid leftK320 rightK) clues320 := by decide +kernel
def clues321 := refs25 18 3 0x41c000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece321 : Segment leftIds iso9 (grid leftK321 rightK) clues321 := by decide +kernel
def clues322 := refs25 18 1 0x162a10102c10162a1016161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece322 : Segment leftIds iso9 (grid leftK322 rightK) clues322 := by decide +kernel
def clues323 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c10101010101010101011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece323 : Segment leftIds iso9 (grid leftK323 rightK) clues323 := by decide +kernel
def clues324 := refs25 18 1 0x1616161616161616162a2a2a2a2a2a2a2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece324 : Segment leftIds iso9 (grid leftK324 rightK) clues324 := by decide +kernel
def clues325 := refs25 18 1 0x101010101010101010162a10102c10162a1011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece325 : Segment leftIds iso9 (grid leftK325 rightK) clues325 := by decide +kernel
def clues326 := refs25 18 1 0x102a100810080822082a2a2a2a2a2a2a2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece326 : Segment leftIds iso9 (grid leftK326 rightK) clues326 := by decide +kernel
def clues327 := refs25 18 3 0xa8402040202088201c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece327 : Segment leftIds iso9 (grid leftK327 rightK) clues327 := by decide +kernel
def clues328 := refs25 18 3 0x41c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece328 : Segment leftIds iso9 (grid leftK328 rightK) clues328 := by decide +kernel
def clues329 := refs25 18 3 0x41c0002082a2a2a2a2a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece329 : Segment leftIds iso9 (grid leftK329 rightK) clues329 := by decide +kernel
def clues330 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101008100808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece330 : Segment leftIds iso9 (grid leftK330 rightK) clues330 := by decide +kernel
def clues331 := refs25 18 3 0x41c000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece331 : Segment leftIds iso9 (grid leftK331 rightK) clues331 := by decide +kernel
def clues332 := refs25 18 3 0x41c0002082a2a2a2a2a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece332 : Segment leftIds iso9 (grid leftK332 rightK) clues332 := by decide +kernel
def clues333 := refs25 18 1 0x102a101010102a2a102a2a2a2222222a222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece333 : Segment leftIds iso9 (grid leftK333 rightK) clues333 := by decide +kernel
def clues334 := refs25 18 5 0x2a10010000820a800000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece334 : Segment leftIds iso9 (grid leftK334 rightK) clues334 := by decide +kernel
def clues335 := refs25 18 1 0x1212281228281212122a2a2a2a2a2a2a2a2a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece335 : Segment leftIds iso9 (grid leftK335 rightK) clues335 := by decide +kernel
def clues336 := refs25 18 1 0x20202020202020202012122812282812121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece336 : Segment leftIds iso9 (grid leftK336 rightK) clues336 := by decide +kernel
def clues337 := refs25 18 1 0x2020202020202020200a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece337 : Segment leftIds iso9 (grid leftK337 rightK) clues337 := by decide +kernel
def clues338 := refs25 18 3 0x28000002080a0a200a0a20200a0a0a0a0a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece338 : Segment leftIds iso9 (grid leftK338 rightK) clues338 := by decide +kernel
def clues339 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0a0a200a0a20200a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece339 : Segment leftIds iso9 (grid leftK339 rightK) clues339 := by decide +kernel
def clues340 := refs25 18 1 0x2e2828282e282e282814142828142814281411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece340 : Segment leftIds iso9 (grid leftK340 rightK) clues340 := by decide +kernel
def clues341 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece341 : Segment leftIds iso9 (grid leftK341 rightK) clues341 := by decide +kernel
def clues342 := refs25 18 3 0x41c000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece342 : Segment leftIds iso9 (grid leftK342 rightK) clues342 := by decide +kernel
def clues343 := refs25 18 1 0x1616162816281628162c2c28282c282c282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece343 : Segment leftIds iso9 (grid leftK343 rightK) clues343 := by decide +kernel
def clues344 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece344 : Segment leftIds iso9 (grid leftK344 rightK) clues344 := by decide +kernel
def clues345 := refs25 18 3 0x41c000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece345 : Segment leftIds iso9 (grid leftK345 rightK) clues345 := by decide +kernel
def clues346 := refs25 18 3 0x808080080002082828282028202020202009
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece346 : Segment leftIds iso9 (grid leftK346 rightK) clues346 := by decide +kernel
def clues347 := refs25 18 3 0x41c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece347 : Segment leftIds iso9 (grid leftK347 rightK) clues347 := by decide +kernel
def clues348 := refs25 18 3 0x808080080002082828282028202020202009
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece348 : Segment leftIds iso9 (grid leftK348 rightK) clues348 := by decide +kernel
def clues349 := refs25 18 1 0x20202020202020202012121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece349 : Segment leftIds iso9 (grid leftK349 rightK) clues349 := by decide +kernel
def clues350 := refs25 18 1 0x28282828282828282820202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece350 : Segment leftIds iso9 (grid leftK350 rightK) clues350 := by decide +kernel
def clues351 := refs25 18 2 0x21028282820282020202008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece351 : Segment leftIds iso9 (grid leftK351 rightK) clues351 := by decide +kernel
def clues352 := refs25 18 3 0x41400020a12122012122005
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece352 : Segment leftIds iso9 (grid leftK352 rightK) clues352 := by decide +kernel
def clues353 := refs25 18 1 0x16161616161616161620202020202020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece353 : Segment leftIds iso9 (grid leftK353 rightK) clues353 := by decide +kernel
def clues354 := refs25 18 1 0x2e122e122e122e121214121212141214121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece354 : Segment leftIds iso9 (grid leftK354 rightK) clues354 := by decide +kernel
def clues355 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece355 : Segment leftIds iso9 (grid leftK355 rightK) clues355 := by decide +kernel
def clues356 := refs25 18 3 0x41c000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece356 : Segment leftIds iso9 (grid leftK356 rightK) clues356 := by decide +kernel
def clues357 := refs25 18 1 0x1612161216121612122c1212122c122c121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece357 : Segment leftIds iso9 (grid leftK357 rightK) clues357 := by decide +kernel
def clues358 := refs25 18 1 0x12121212121212121228282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece358 : Segment leftIds iso9 (grid leftK358 rightK) clues358 := by decide +kernel
def clues359 := refs25 18 3 0x41c000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece359 : Segment leftIds iso9 (grid leftK359 rightK) clues359 := by decide +kernel
def clues360 := refs25 18 1 0x2828282828282828280a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece360 : Segment leftIds iso9 (grid leftK360 rightK) clues360 := by decide +kernel
def clues361 := refs25 18 1 0xa0a0a0a0a0a0a0a0a1212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece361 : Segment leftIds iso9 (grid leftK361 rightK) clues361 := by decide +kernel
def clues362 := refs25 18 3 0x41c0002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece362 : Segment leftIds iso9 (grid leftK362 rightK) clues362 := by decide +kernel
def clues363 := refs25 18 1 0xa0a0a0a0a0a0a0a0a1212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece363 : Segment leftIds iso9 (grid leftK363 rightK) clues363 := by decide +kernel
def clues364 := refs25 18 1 0x1212121212121212120a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece364 : Segment leftIds iso9 (grid leftK364 rightK) clues364 := by decide +kernel
def clues365 := refs25 18 2 0x210280a280a0a280a0a0a08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece365 : Segment leftIds iso9 (grid leftK365 rightK) clues365 := by decide +kernel
def clues366 := refs25 18 2 0x2101212120a0a0a120a0a08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece366 : Segment leftIds iso9 (grid leftK366 rightK) clues366 := by decide +kernel
def clues367 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0a0a0a0a0a0a0a0a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece367 : Segment leftIds iso9 (grid leftK367 rightK) clues367 := by decide +kernel
def clues368 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece368 : Segment leftIds iso9 (grid leftK368 rightK) clues368 := by decide +kernel
def clues369 := refs25 18 3 0x585804000208162c16162c2c16161616160a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece369 : Segment leftIds iso9 (grid leftK369 rightK) clues369 := by decide +kernel
def clues370 := refs25 18 1 0x14142e1414142e2e14162c16162c2c16161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece370 : Segment leftIds iso9 (grid leftK370 rightK) clues370 := by decide +kernel
def clues371 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece371 : Segment leftIds iso9 (grid leftK371 rightK) clues371 := by decide +kernel
def clues372 := refs25 18 3 0x41c000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece372 : Segment leftIds iso9 (grid leftK372 rightK) clues372 := by decide +kernel
def clues373 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece373 : Segment leftIds iso9 (grid leftK373 rightK) clues373 := by decide +kernel
def clues374 := refs25 18 3 0x41c0002082e2e2e2e2e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece374 : Segment leftIds iso9 (grid leftK374 rightK) clues374 := by decide +kernel
def clues375 := refs25 18 3 0x48a04850a0b848481c000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece375 : Segment leftIds iso9 (grid leftK375 rightK) clues375 := by decide +kernel
def clues376 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e28282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece376 : Segment leftIds iso9 (grid leftK376 rightK) clues376 := by decide +kernel
def clues377 := refs25 18 3 0x48000002081412281214282e12121212120b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece377 : Segment leftIds iso9 (grid leftK377 rightK) clues377 := by decide +kernel
def clues378 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c162c16162c2c16161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece378 : Segment leftIds iso9 (grid leftK378 rightK) clues378 := by decide +kernel
def clues379 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece379 : Segment leftIds iso9 (grid leftK379 rightK) clues379 := by decide +kernel
def clues380 := refs25 18 3 0x41c0002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece380 : Segment leftIds iso9 (grid leftK380 rightK) clues380 := by decide +kernel
def clues381 := refs25 18 3 0x41c000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece381 : Segment leftIds iso9 (grid leftK381 rightK) clues381 := by decide +kernel
def clues382 := refs25 18 1 0x161216122c2816121216161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece382 : Segment leftIds iso9 (grid leftK382 rightK) clues382 := by decide +kernel
def clues383 := refs25 18 2 0x2102c2c28282c282c282808
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece383 : Segment leftIds iso9 (grid leftK383 rightK) clues383 := by decide +kernel
def clues384 := refs25 18 3 0x5848480800020c161216121612161207
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece384 : Segment leftIds iso9 (grid leftK384 rightK) clues384 := by decide +kernel
def clues385 := refs25 18 1 0x282828282828282828161216122c2816121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece385 : Segment leftIds iso9 (grid leftK385 rightK) clues385 := by decide +kernel
def clues386 := refs25 18 1 0x1212280a0a20120a0a12121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece386 : Segment leftIds iso9 (grid leftK386 rightK) clues386 := by decide +kernel
def clues387 := refs25 18 1 0x2828282828282828281212280a0a20120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece387 : Segment leftIds iso9 (grid leftK387 rightK) clues387 := by decide +kernel
def clues388 := refs25 18 3 0x41c000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece388 : Segment leftIds iso9 (grid leftK388 rightK) clues388 := by decide +kernel
def clues389 := refs25 18 3 0x41c000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece389 : Segment leftIds iso9 (grid leftK389 rightK) clues389 := by decide +kernel
def clues390 := refs25 18 1 0x12121212121212121228282820282020202011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece390 : Segment leftIds iso9 (grid leftK390 rightK) clues390 := by decide +kernel
def clues391 := refs25 18 3 0x41c000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece391 : Segment leftIds iso9 (grid leftK391 rightK) clues391 := by decide +kernel
def clues392 := refs25 18 3 0x41c000208121212121204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece392 : Segment leftIds iso9 (grid leftK392 rightK) clues392 := by decide +kernel
def clues393 := refs25 18 1 0x1212281228281212121212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece393 : Segment leftIds iso9 (grid leftK393 rightK) clues393 := by decide +kernel
def clues394 := refs25 18 1 0x28282828282828282812122812282812121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece394 : Segment leftIds iso9 (grid leftK394 rightK) clues394 := by decide +kernel
def clues395 := refs25 18 1 0xc1416140c0e0e0c0c12121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece395 : Segment leftIds iso9 (grid leftK395 rightK) clues395 := by decide +kernel
def clues396 := refs25 18 1 0x2626262626262626260c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece396 : Segment leftIds iso9 (grid leftK396 rightK) clues396 := by decide +kernel
def clues397 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece397 : Segment leftIds iso9 (grid leftK397 rightK) clues397 := by decide +kernel
def clues398 := refs25 18 2 0x2100c142e140c14260c0c08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece398 : Segment leftIds iso9 (grid leftK398 rightK) clues398 := by decide +kernel
def clues399 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece399 : Segment leftIds iso9 (grid leftK399 rightK) clues399 := by decide +kernel
def clues400 := refs25 18 1 0x1616161616161616162c2c2c2c2c2c2c2c2c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece400 : Segment leftIds iso9 (grid leftK400 rightK) clues400 := by decide +kernel
def clues401 := refs25 18 2 0x2100e2c1616240e0e160e08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece401 : Segment leftIds iso9 (grid leftK401 rightK) clues401 := by decide +kernel
def clues402 := refs25 18 1 0x80808000800000004020000060204000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece402 : Segment leftIds iso9 (grid leftK402 rightK) clues402 := by decide +kernel
def clues403 := refs25 18 4 0x382028282808000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece403 : Segment leftIds iso9 (grid leftK403 rightK) clues403 := by decide +kernel
def clues404 := refs25 18 1 0x2080808020202020218181818181818181811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece404 : Segment leftIds iso9 (grid leftK404 rightK) clues404 := by decide +kernel
def clues405 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a020a0a0a0202020a0211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece405 : Segment leftIds iso9 (grid leftK405 rightK) clues405 := by decide +kernel
def clues406 := refs25 18 1 0x101210080a08080a0802020202020202020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece406 : Segment leftIds iso9 (grid leftK406 rightK) clues406 := by decide +kernel
def clues407 := refs25 18 1 0x20202020202020202008080808080808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece407 : Segment leftIds iso9 (grid leftK407 rightK) clues407 := by decide +kernel
def clues408 := refs25 18 1 0xa0a0a0a0a0a0a0a0a22222222222222222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece408 : Segment leftIds iso9 (grid leftK408 rightK) clues408 := by decide +kernel
def clues409 := refs25 18 1 0xc0c0c0c0c0c0c0c0c000a0808020200000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece409 : Segment leftIds iso9 (grid leftK409 rightK) clues409 := by decide +kernel
def clues410 := refs25 18 1 0x1414141414141414140e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece410 : Segment leftIds iso9 (grid leftK410 rightK) clues410 := by decide +kernel
def clues411 := refs25 18 1 0xc1414140c140c0c0c16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece411 : Segment leftIds iso9 (grid leftK411 rightK) clues411 := by decide +kernel
def clues412 := refs25 18 1 0xc0c0c0c0c0c0c0c0c242c2c2c242c24242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece412 : Segment leftIds iso9 (grid leftK412 rightK) clues412 := by decide +kernel
def clues413 := refs25 18 3 0x50505030503030301c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece413 : Segment leftIds iso9 (grid leftK413 rightK) clues413 := by decide +kernel
def clues414 := refs25 18 3 0x41c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece414 : Segment leftIds iso9 (grid leftK414 rightK) clues414 := by decide +kernel
def clues415 := refs25 18 1 0x262e2e2e2626262e2614141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece415 : Segment leftIds iso9 (grid leftK415 rightK) clues415 := by decide +kernel
def clues416 := refs25 18 3 0x41c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece416 : Segment leftIds iso9 (grid leftK416 rightK) clues416 := by decide +kernel
def clues417 := refs25 18 3 0x41c000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece417 : Segment leftIds iso9 (grid leftK417 rightK) clues417 := by decide +kernel
def clues418 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece418 : Segment leftIds iso9 (grid leftK418 rightK) clues418 := by decide +kernel
def clues419 := refs25 18 1 0xc1414140c140c0c0c2e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece419 : Segment leftIds iso9 (grid leftK419 rightK) clues419 := by decide +kernel
def clues420 := refs25 18 3 0x909004000208242c2c2c242c24242424240a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece420 : Segment leftIds iso9 (grid leftK420 rightK) clues420 := by decide +kernel
def clues421 := refs25 18 3 0x41c000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece421 : Segment leftIds iso9 (grid leftK421 rightK) clues421 := by decide +kernel
def clues422 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece422 : Segment leftIds iso9 (grid leftK422 rightK) clues422 := by decide +kernel
def clues423 := refs25 18 3 0x58585838383858381c0002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece423 : Segment leftIds iso9 (grid leftK423 rightK) clues423 := by decide +kernel
def clues424 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece424 : Segment leftIds iso9 (grid leftK424 rightK) clues424 := by decide +kernel
def clues425 := refs25 18 3 0x41c0002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece425 : Segment leftIds iso9 (grid leftK425 rightK) clues425 := by decide +kernel
def clues426 := refs25 18 3 0x41c000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece426 : Segment leftIds iso9 (grid leftK426 rightK) clues426 := by decide +kernel
def clues427 := refs25 18 1 0xc0c0c040c04040404242c2c2c242c24242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece427 : Segment leftIds iso9 (grid leftK427 rightK) clues427 := by decide +kernel
def clues428 := refs25 18 2 0xe0a0404040404040404040e0e0e0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece428 : Segment leftIds iso9 (grid leftK428 rightK) clues428 := by decide +kernel
def clues429 := refs25 18 1 0x1414101014101410101c1c1c1c1c1c1c1c1c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece429 : Segment leftIds iso9 (grid leftK429 rightK) clues429 := by decide +kernel
def clues430 := refs25 18 1 0x242c282024201c18180c1410080c0804000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece430 : Segment leftIds iso9 (grid leftK430 rightK) clues430 := by decide +kernel
def clues431 := refs25 18 1 0x1c1c18181c181c181804040000040004000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece431 : Segment leftIds iso9 (grid leftK431 rightK) clues431 := by decide +kernel
def clues432 := refs25 18 1 0x16101010161016101004040000040004000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece432 : Segment leftIds iso9 (grid leftK432 rightK) clues432 := by decide +kernel
def clues433 := refs25 18 1 0x28282820282020202010101008100808080811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece433 : Segment leftIds iso9 (grid leftK433 rightK) clues433 := by decide +kernel
def clues434 := refs25 18 1 0xe1616160e0e0e160e262e2e2e2626262e2611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece434 : Segment leftIds iso9 (grid leftK434 rightK) clues434 := by decide +kernel
def clues435 := refs25 18 1 0x10101010101010101006000000060600000011
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece435 : Segment leftIds iso9 (grid leftK435 rightK) clues435 := by decide +kernel
def clues436 := refs25 18 1 0x10101008100808080828282828282828282811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece436 : Segment leftIds iso9 (grid leftK436 rightK) clues436 := by decide +kernel
def clues437 := refs25 18 1 0xc0c0c0c0c0c0c0c0c12120808080808120811
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece437 : Segment leftIds iso9 (grid leftK437 rightK) clues437 := by decide +kernel
def clues438 := refs25 18 1 0x1414141414141414140e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece438 : Segment leftIds iso9 (grid leftK438 rightK) clues438 := by decide +kernel
def clues439 := refs25 18 1 0x262e2e2e2626262e2616161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece439 : Segment leftIds iso9 (grid leftK439 rightK) clues439 := by decide +kernel
def clues440 := refs25 18 1 0x2626262626262626260e1616160e0e0e160e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece440 : Segment leftIds iso9 (grid leftK440 rightK) clues440 := by decide +kernel
def clues441 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e0c1414140c140c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece441 : Segment leftIds iso9 (grid leftK441 rightK) clues441 := by decide +kernel
def clues442 := refs25 18 3 0x41c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece442 : Segment leftIds iso9 (grid leftK442 rightK) clues442 := by decide +kernel
def clues443 := refs25 18 2 0x208262e2e2e2626262e26262626260c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece443 : Segment leftIds iso9 (grid leftK443 rightK) clues443 := by decide +kernel
def clues444 := refs25 18 3 0x41c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece444 : Segment leftIds iso9 (grid leftK444 rightK) clues444 := by decide +kernel
def clues445 := refs25 18 1 0x1414141414141414142e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece445 : Segment leftIds iso9 (grid leftK445 rightK) clues445 := by decide +kernel
def clues446 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece446 : Segment leftIds iso9 (grid leftK446 rightK) clues446 := by decide +kernel
def clues447 := refs25 18 1 0x262e2e2e2626262e262e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece447 : Segment leftIds iso9 (grid leftK447 rightK) clues447 := by decide +kernel
def clues448 := refs25 18 1 0x242c2c2c242c2424240e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece448 : Segment leftIds iso9 (grid leftK448 rightK) clues448 := by decide +kernel
def clues449 := refs25 18 1 0x24242424242424242416161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece449 : Segment leftIds iso9 (grid leftK449 rightK) clues449 := by decide +kernel
def clues450 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece450 : Segment leftIds iso9 (grid leftK450 rightK) clues450 := by decide +kernel
def clues451 := refs25 18 3 0x58585838383858381c0002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece451 : Segment leftIds iso9 (grid leftK451 rightK) clues451 := by decide +kernel
def clues452 := refs25 18 1 0x1616161616161616160e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece452 : Segment leftIds iso9 (grid leftK452 rightK) clues452 := by decide +kernel
def clues453 := refs25 18 3 0x41c0002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece453 : Segment leftIds iso9 (grid leftK453 rightK) clues453 := by decide +kernel
def clues454 := refs25 18 3 0x41c000208161616161604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece454 : Segment leftIds iso9 (grid leftK454 rightK) clues454 := by decide +kernel
def clues455 := refs25 18 1 0xc0c0c0606060606060e1616160e0e0e160e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece455 : Segment leftIds iso9 (grid leftK455 rightK) clues455 := by decide +kernel
def clues456 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e0e0e0e0606060e060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece456 : Segment leftIds iso9 (grid leftK456 rightK) clues456 := by decide +kernel
def clues457 := refs25 18 1 0x14121212141214121206060606060606060611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece457 : Segment leftIds iso9 (grid leftK457 rightK) clues457 := by decide +kernel
def clues458 := refs25 18 1 0x242c2c2c242c2424240c1414140c140c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece458 : Segment leftIds iso9 (grid leftK458 rightK) clues458 := by decide +kernel
def clues459 := refs25 18 1 0x1212120a0a0a120a0a2a2a2a2222222a222211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece459 : Segment leftIds iso9 (grid leftK459 rightK) clues459 := by decide +kernel
def clues460 := refs25 18 1 0x16121612161216121204020202020204040211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece460 : Segment leftIds iso9 (grid leftK460 rightK) clues460 := by decide +kernel
def clues461 := refs25 18 1 0x602060206020602021e1a1e1a1e1a1e1a1a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece461 : Segment leftIds iso9 (grid leftK461 rightK) clues461 := by decide +kernel
def clues462 := refs25 18 1 0xe12160a06020e0a02262a2e221e1a26221a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece462 : Segment leftIds iso9 (grid leftK462 rightK) clues462 := by decide +kernel
def clues463 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a06020602060206020211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece463 : Segment leftIds iso9 (grid leftK463 rightK) clues463 := by decide +kernel
def clues464 := refs25 18 1 0x100a100a0a100a0a0a12121212121212121211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece464 : Segment leftIds iso9 (grid leftK464 rightK) clues464 := by decide +kernel
def clues465 := refs25 18 1 0xc0c0e0c0c0e0e0c0c1212120a0a0a120a0a11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece465 : Segment leftIds iso9 (grid leftK465 rightK) clues465 := by decide +kernel
def clues466 := refs25 18 1 0xc0c16160c0c160c0c0c1414140c140c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece466 : Segment leftIds iso9 (grid leftK466 rightK) clues466 := by decide +kernel
def clues467 := refs25 18 1 0x2424242424242424240c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece467 : Segment leftIds iso9 (grid leftK467 rightK) clues467 := by decide +kernel
def clues468 := refs25 18 1 0xe1616160e0e0e160e0e140e14140e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece468 : Segment leftIds iso9 (grid leftK468 rightK) clues468 := by decide +kernel
def clues469 := refs25 18 1 0xe0e0e0e0e0e0e0e0e26262626262626262611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece469 : Segment leftIds iso9 (grid leftK469 rightK) clues469 := by decide +kernel
def clues470 := refs25 18 3 0x50585050505858501c000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece470 : Segment leftIds iso9 (grid leftK470 rightK) clues470 := by decide +kernel
def clues471 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e2c2c2c2c2c2c2c2c2c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece471 : Segment leftIds iso9 (grid leftK471 rightK) clues471 := by decide +kernel
def clues472 := refs25 18 1 0xc1416140c0e0e0c0c16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece472 : Segment leftIds iso9 (grid leftK472 rightK) clues472 := by decide +kernel
def clues473 := refs25 18 1 0x2626262626262626260c0c0c0c0c0c0c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece473 : Segment leftIds iso9 (grid leftK473 rightK) clues473 := by decide +kernel
def clues474 := refs25 18 2 0x2100c0c260c0c26260c0c08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece474 : Segment leftIds iso9 (grid leftK474 rightK) clues474 := by decide +kernel
def clues475 := refs25 18 1 0xc1414140c140c0c0c14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece475 : Segment leftIds iso9 (grid leftK475 rightK) clues475 := by decide +kernel
def clues476 := refs25 18 1 0xc0c2e2e0c0c2e0c0c0c1414140c140c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece476 : Segment leftIds iso9 (grid leftK476 rightK) clues476 := by decide +kernel
def clues477 := refs25 18 3 0x30b8b83030b830301c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece477 : Segment leftIds iso9 (grid leftK477 rightK) clues477 := by decide +kernel
def clues478 := refs25 18 1 0x1414261414142614262e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece478 : Segment leftIds iso9 (grid leftK478 rightK) clues478 := by decide +kernel
def clues479 := refs25 18 1 0x262e2e2e2626262e2614142614141426142611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece479 : Segment leftIds iso9 (grid leftK479 rightK) clues479 := by decide +kernel
def clues480 := refs25 18 3 0xb8b8b8989898b8981c000208262626262604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece480 : Segment leftIds iso9 (grid leftK480 rightK) clues480 := by decide +kernel
def clues481 := refs25 18 3 0x1c1400020814142e1414142e06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece481 : Segment leftIds iso9 (grid leftK481 rightK) clues481 := by decide +kernel
def clues482 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece482 : Segment leftIds iso9 (grid leftK482 rightK) clues482 := by decide +kernel
def clues483 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece483 : Segment leftIds iso9 (grid leftK483 rightK) clues483 := by decide +kernel
def clues484 := refs25 18 3 0x41400020a0e240e0e240e05
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece484 : Segment leftIds iso9 (grid leftK484 rightK) clues484 := by decide +kernel
def clues485 := refs25 18 1 0x242c2c2c242c2424242c2c2c2c2c2c2c2c2c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece485 : Segment leftIds iso9 (grid leftK485 rightK) clues485 := by decide +kernel
def clues486 := refs25 18 1 0x162416162416161624242c2c2c242c24242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece486 : Segment leftIds iso9 (grid leftK486 rightK) clues486 := by decide +kernel
def clues487 := refs25 18 1 0x24242424242424242416241616241616162411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece487 : Segment leftIds iso9 (grid leftK487 rightK) clues487 := by decide +kernel
def clues488 := refs25 18 1 0xe2c0e2c2c0e0e0e0e16161616161616161611
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece488 : Segment leftIds iso9 (grid leftK488 rightK) clues488 := by decide +kernel
def clues489 := refs25 18 1 0xe1616160e0e0e160e0e2c0e2c2c0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece489 : Segment leftIds iso9 (grid leftK489 rightK) clues489 := by decide +kernel
def clues490 := refs25 18 3 0x58585838383858381c0002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece490 : Segment leftIds iso9 (grid leftK490 rightK) clues490 := by decide +kernel
def clues491 := refs25 18 2 0x210162c16162c2c16161608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece491 : Segment leftIds iso9 (grid leftK491 rightK) clues491 := by decide +kernel
def clues492 := refs25 18 1 0x1616161616161616162c2c2c2c2c2c2c2c2c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece492 : Segment leftIds iso9 (grid leftK492 rightK) clues492 := by decide +kernel
def clues493 := refs25 18 3 0x50585030383830301c0002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece493 : Segment leftIds iso9 (grid leftK493 rightK) clues493 := by decide +kernel
def clues494 := refs25 18 1 0x26262626262626262624242424242424242411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece494 : Segment leftIds iso9 (grid leftK494 rightK) clues494 := by decide +kernel
def clues495 := refs25 18 1 0xc0c0e0406060404040e0e0e0e0e0e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece495 : Segment leftIds iso9 (grid leftK495 rightK) clues495 := by decide +kernel
def clues496 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c14141414141414141411
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece496 : Segment leftIds iso9 (grid leftK496 rightK) clues496 := by decide +kernel
def clues497 := refs25 18 1 0xc0c16160c0c160c0c0c1414140c140c0c0c11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece497 : Segment leftIds iso9 (grid leftK497 rightK) clues497 := by decide +kernel
def clues498 := refs25 18 1 0x1616161616161616162e2e2e2e2e2e2e2e2e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece498 : Segment leftIds iso9 (grid leftK498 rightK) clues498 := by decide +kernel
def clues499 := refs25 18 1 0xe1616160e0e0e160e0e140e14140e0e0e0e11
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece499 : Segment leftIds iso9 (grid leftK499 rightK) clues499 := by decide +kernel
def clues500 := refs25 9 1 0x14121010141016121008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece500 : Segment leftIds iso9 (grid leftK500 rightK) clues500 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 9 2 leftIds iso9 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47 ++ clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52 ++ clues53 ++ clues54 ++ clues55 ++ clues56 ++ clues57 ++ clues58 ++ clues59 ++ clues60 ++ clues61 ++ clues62 ++ clues63 ++ clues64 ++ clues65 ++ clues66 ++ clues67 ++ clues68 ++ clues69 ++ clues70 ++ clues71 ++ clues72 ++ clues73 ++ clues74 ++ clues75 ++ clues76 ++ clues77 ++ clues78 ++ clues79 ++ clues80 ++ clues81 ++ clues82 ++ clues83 ++ clues84 ++ clues85 ++ clues86 ++ clues87 ++ clues88 ++ clues89 ++ clues90 ++ clues91 ++ clues92 ++ clues93 ++ clues94 ++ clues95 ++ clues96 ++ clues97 ++ clues98 ++ clues99 ++ clues100 ++ clues101 ++ clues102 ++ clues103 ++ clues104 ++ clues105 ++ clues106 ++ clues107 ++ clues108 ++ clues109 ++ clues110 ++ clues111 ++ clues112 ++ clues113 ++ clues114 ++ clues115 ++ clues116 ++ clues117 ++ clues118 ++ clues119 ++ clues120 ++ clues121 ++ clues122 ++ clues123 ++ clues124 ++ clues125 ++ clues126 ++ clues127 ++ clues128 ++ clues129 ++ clues130 ++ clues131 ++ clues132 ++ clues133 ++ clues134 ++ clues135 ++ clues136 ++ clues137 ++ clues138 ++ clues139 ++ clues140 ++ clues141 ++ clues142 ++ clues143 ++ clues144 ++ clues145 ++ clues146 ++ clues147 ++ clues148 ++ clues149 ++ clues150 ++ clues151 ++ clues152 ++ clues153 ++ clues154 ++ clues155 ++ clues156 ++ clues157 ++ clues158 ++ clues159 ++ clues160 ++ clues161 ++ clues162 ++ clues163 ++ clues164 ++ clues165 ++ clues166 ++ clues167 ++ clues168 ++ clues169 ++ clues170 ++ clues171 ++ clues172 ++ clues173 ++ clues174 ++ clues175 ++ clues176 ++ clues177 ++ clues178 ++ clues179 ++ clues180 ++ clues181 ++ clues182 ++ clues183 ++ clues184 ++ clues185 ++ clues186 ++ clues187 ++ clues188 ++ clues189 ++ clues190 ++ clues191 ++ clues192 ++ clues193 ++ clues194 ++ clues195 ++ clues196 ++ clues197 ++ clues198 ++ clues199 ++ clues200 ++ clues201 ++ clues202 ++ clues203 ++ clues204 ++ clues205 ++ clues206 ++ clues207 ++ clues208 ++ clues209 ++ clues210 ++ clues211 ++ clues212 ++ clues213 ++ clues214 ++ clues215 ++ clues216 ++ clues217 ++ clues218 ++ clues219 ++ clues220 ++ clues221 ++ clues222 ++ clues223 ++ clues224 ++ clues225 ++ clues226 ++ clues227 ++ clues228 ++ clues229 ++ clues230 ++ clues231 ++ clues232 ++ clues233 ++ clues234 ++ clues235 ++ clues236 ++ clues237 ++ clues238 ++ clues239 ++ clues240 ++ clues241 ++ clues242 ++ clues243 ++ clues244 ++ clues245 ++ clues246 ++ clues247 ++ clues248 ++ clues249 ++ clues250 ++ clues251 ++ clues252 ++ clues253 ++ clues254 ++ clues255 ++ clues256 ++ clues257 ++ clues258 ++ clues259 ++ clues260 ++ clues261 ++ clues262 ++ clues263 ++ clues264 ++ clues265 ++ clues266 ++ clues267 ++ clues268 ++ clues269 ++ clues270 ++ clues271 ++ clues272 ++ clues273 ++ clues274 ++ clues275 ++ clues276 ++ clues277 ++ clues278 ++ clues279 ++ clues280 ++ clues281 ++ clues282 ++ clues283 ++ clues284 ++ clues285 ++ clues286 ++ clues287 ++ clues288 ++ clues289 ++ clues290 ++ clues291 ++ clues292 ++ clues293 ++ clues294 ++ clues295 ++ clues296 ++ clues297 ++ clues298 ++ clues299 ++ clues300 ++ clues301 ++ clues302 ++ clues303 ++ clues304 ++ clues305 ++ clues306 ++ clues307 ++ clues308 ++ clues309 ++ clues310 ++ clues311 ++ clues312 ++ clues313 ++ clues314 ++ clues315 ++ clues316 ++ clues317 ++ clues318 ++ clues319 ++ clues320 ++ clues321 ++ clues322 ++ clues323 ++ clues324 ++ clues325 ++ clues326 ++ clues327 ++ clues328 ++ clues329 ++ clues330 ++ clues331 ++ clues332 ++ clues333 ++ clues334 ++ clues335 ++ clues336 ++ clues337 ++ clues338 ++ clues339 ++ clues340 ++ clues341 ++ clues342 ++ clues343 ++ clues344 ++ clues345 ++ clues346 ++ clues347 ++ clues348 ++ clues349 ++ clues350 ++ clues351 ++ clues352 ++ clues353 ++ clues354 ++ clues355 ++ clues356 ++ clues357 ++ clues358 ++ clues359 ++ clues360 ++ clues361 ++ clues362 ++ clues363 ++ clues364 ++ clues365 ++ clues366 ++ clues367 ++ clues368 ++ clues369 ++ clues370 ++ clues371 ++ clues372 ++ clues373 ++ clues374 ++ clues375 ++ clues376 ++ clues377 ++ clues378 ++ clues379 ++ clues380 ++ clues381 ++ clues382 ++ clues383 ++ clues384 ++ clues385 ++ clues386 ++ clues387 ++ clues388 ++ clues389 ++ clues390 ++ clues391 ++ clues392 ++ clues393 ++ clues394 ++ clues395 ++ clues396 ++ clues397 ++ clues398 ++ clues399 ++ clues400 ++ clues401 ++ clues402 ++ clues403 ++ clues404 ++ clues405 ++ clues406 ++ clues407 ++ clues408 ++ clues409 ++ clues410 ++ clues411 ++ clues412 ++ clues413 ++ clues414 ++ clues415 ++ clues416 ++ clues417 ++ clues418 ++ clues419 ++ clues420 ++ clues421 ++ clues422 ++ clues423 ++ clues424 ++ clues425 ++ clues426 ++ clues427 ++ clues428 ++ clues429 ++ clues430 ++ clues431 ++ clues432 ++ clues433 ++ clues434 ++ clues435 ++ clues436 ++ clues437 ++ clues438 ++ clues439 ++ clues440 ++ clues441 ++ clues442 ++ clues443 ++ clues444 ++ clues445 ++ clues446 ++ clues447 ++ clues448 ++ clues449 ++ clues450 ++ clues451 ++ clues452 ++ clues453 ++ clues454 ++ clues455 ++ clues456 ++ clues457 ++ clues458 ++ clues459 ++ clues460 ++ clues461 ++ clues462 ++ clues463 ++ clues464 ++ clues465 ++ clues466 ++ clues467 ++ clues468 ++ clues469 ++ clues470 ++ clues471 ++ clues472 ++ clues473 ++ clues474 ++ clues475 ++ clues476 ++ clues477 ++ clues478 ++ clues479 ++ clues480 ++ clues481 ++ clues482 ++ clues483 ++ clues484 ++ clues485 ++ clues486 ++ clues487 ++ clues488 ++ clues489 ++ clues490 ++ clues491 ++ clues492 ++ clues493 ++ clues494 ++ clues495 ++ clues496 ++ clues497 ++ clues498 ++ clues499 ++ clues500) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 9 2 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52 ++ leftK53 ++ leftK54 ++ leftK55 ++ leftK56 ++ leftK57 ++ leftK58 ++ leftK59 ++ leftK60 ++ leftK61 ++ leftK62 ++ leftK63 ++ leftK64 ++ leftK65 ++ leftK66 ++ leftK67 ++ leftK68 ++ leftK69 ++ leftK70 ++ leftK71 ++ leftK72 ++ leftK73 ++ leftK74 ++ leftK75 ++ leftK76 ++ leftK77 ++ leftK78 ++ leftK79 ++ leftK80 ++ leftK81 ++ leftK82 ++ leftK83 ++ leftK84 ++ leftK85 ++ leftK86 ++ leftK87 ++ leftK88 ++ leftK89 ++ leftK90 ++ leftK91 ++ leftK92 ++ leftK93 ++ leftK94 ++ leftK95 ++ leftK96 ++ leftK97 ++ leftK98 ++ leftK99 ++ leftK100 ++ leftK101 ++ leftK102 ++ leftK103 ++ leftK104 ++ leftK105 ++ leftK106 ++ leftK107 ++ leftK108 ++ leftK109 ++ leftK110 ++ leftK111 ++ leftK112 ++ leftK113 ++ leftK114 ++ leftK115 ++ leftK116 ++ leftK117 ++ leftK118 ++ leftK119 ++ leftK120 ++ leftK121 ++ leftK122 ++ leftK123 ++ leftK124 ++ leftK125 ++ leftK126 ++ leftK127 ++ leftK128 ++ leftK129 ++ leftK130 ++ leftK131 ++ leftK132 ++ leftK133 ++ leftK134 ++ leftK135 ++ leftK136 ++ leftK137 ++ leftK138 ++ leftK139 ++ leftK140 ++ leftK141 ++ leftK142 ++ leftK143 ++ leftK144 ++ leftK145 ++ leftK146 ++ leftK147 ++ leftK148 ++ leftK149 ++ leftK150 ++ leftK151 ++ leftK152 ++ leftK153 ++ leftK154 ++ leftK155 ++ leftK156 ++ leftK157 ++ leftK158 ++ leftK159 ++ leftK160 ++ leftK161 ++ leftK162 ++ leftK163 ++ leftK164 ++ leftK165 ++ leftK166 ++ leftK167 ++ leftK168 ++ leftK169 ++ leftK170 ++ leftK171 ++ leftK172 ++ leftK173 ++ leftK174 ++ leftK175 ++ leftK176 ++ leftK177 ++ leftK178 ++ leftK179 ++ leftK180 ++ leftK181 ++ leftK182 ++ leftK183 ++ leftK184 ++ leftK185 ++ leftK186 ++ leftK187 ++ leftK188 ++ leftK189 ++ leftK190 ++ leftK191 ++ leftK192 ++ leftK193 ++ leftK194 ++ leftK195 ++ leftK196 ++ leftK197 ++ leftK198 ++ leftK199 ++ leftK200 ++ leftK201 ++ leftK202 ++ leftK203 ++ leftK204 ++ leftK205 ++ leftK206 ++ leftK207 ++ leftK208 ++ leftK209 ++ leftK210 ++ leftK211 ++ leftK212 ++ leftK213 ++ leftK214 ++ leftK215 ++ leftK216 ++ leftK217 ++ leftK218 ++ leftK219 ++ leftK220 ++ leftK221 ++ leftK222 ++ leftK223 ++ leftK224 ++ leftK225 ++ leftK226 ++ leftK227 ++ leftK228 ++ leftK229 ++ leftK230 ++ leftK231 ++ leftK232 ++ leftK233 ++ leftK234 ++ leftK235 ++ leftK236 ++ leftK237 ++ leftK238 ++ leftK239 ++ leftK240 ++ leftK241 ++ leftK242 ++ leftK243 ++ leftK244 ++ leftK245 ++ leftK246 ++ leftK247 ++ leftK248 ++ leftK249 ++ leftK250 ++ leftK251 ++ leftK252 ++ leftK253 ++ leftK254 ++ leftK255 ++ leftK256 ++ leftK257 ++ leftK258 ++ leftK259 ++ leftK260 ++ leftK261 ++ leftK262 ++ leftK263 ++ leftK264 ++ leftK265 ++ leftK266 ++ leftK267 ++ leftK268 ++ leftK269 ++ leftK270 ++ leftK271 ++ leftK272 ++ leftK273 ++ leftK274 ++ leftK275 ++ leftK276 ++ leftK277 ++ leftK278 ++ leftK279 ++ leftK280 ++ leftK281 ++ leftK282 ++ leftK283 ++ leftK284 ++ leftK285 ++ leftK286 ++ leftK287 ++ leftK288 ++ leftK289 ++ leftK290 ++ leftK291 ++ leftK292 ++ leftK293 ++ leftK294 ++ leftK295 ++ leftK296 ++ leftK297 ++ leftK298 ++ leftK299 ++ leftK300 ++ leftK301 ++ leftK302 ++ leftK303 ++ leftK304 ++ leftK305 ++ leftK306 ++ leftK307 ++ leftK308 ++ leftK309 ++ leftK310 ++ leftK311 ++ leftK312 ++ leftK313 ++ leftK314 ++ leftK315 ++ leftK316 ++ leftK317 ++ leftK318 ++ leftK319 ++ leftK320 ++ leftK321 ++ leftK322 ++ leftK323 ++ leftK324 ++ leftK325 ++ leftK326 ++ leftK327 ++ leftK328 ++ leftK329 ++ leftK330 ++ leftK331 ++ leftK332 ++ leftK333 ++ leftK334 ++ leftK335 ++ leftK336 ++ leftK337 ++ leftK338 ++ leftK339 ++ leftK340 ++ leftK341 ++ leftK342 ++ leftK343 ++ leftK344 ++ leftK345 ++ leftK346 ++ leftK347 ++ leftK348 ++ leftK349 ++ leftK350 ++ leftK351 ++ leftK352 ++ leftK353 ++ leftK354 ++ leftK355 ++ leftK356 ++ leftK357 ++ leftK358 ++ leftK359 ++ leftK360 ++ leftK361 ++ leftK362 ++ leftK363 ++ leftK364 ++ leftK365 ++ leftK366 ++ leftK367 ++ leftK368 ++ leftK369 ++ leftK370 ++ leftK371 ++ leftK372 ++ leftK373 ++ leftK374 ++ leftK375 ++ leftK376 ++ leftK377 ++ leftK378 ++ leftK379 ++ leftK380 ++ leftK381 ++ leftK382 ++ leftK383 ++ leftK384 ++ leftK385 ++ leftK386 ++ leftK387 ++ leftK388 ++ leftK389 ++ leftK390 ++ leftK391 ++ leftK392 ++ leftK393 ++ leftK394 ++ leftK395 ++ leftK396 ++ leftK397 ++ leftK398 ++ leftK399 ++ leftK400 ++ leftK401 ++ leftK402 ++ leftK403 ++ leftK404 ++ leftK405 ++ leftK406 ++ leftK407 ++ leftK408 ++ leftK409 ++ leftK410 ++ leftK411 ++ leftK412 ++ leftK413 ++ leftK414 ++ leftK415 ++ leftK416 ++ leftK417 ++ leftK418 ++ leftK419 ++ leftK420 ++ leftK421 ++ leftK422 ++ leftK423 ++ leftK424 ++ leftK425 ++ leftK426 ++ leftK427 ++ leftK428 ++ leftK429 ++ leftK430 ++ leftK431 ++ leftK432 ++ leftK433 ++ leftK434 ++ leftK435 ++ leftK436 ++ leftK437 ++ leftK438 ++ leftK439 ++ leftK440 ++ leftK441 ++ leftK442 ++ leftK443 ++ leftK444 ++ leftK445 ++ leftK446 ++ leftK447 ++ leftK448 ++ leftK449 ++ leftK450 ++ leftK451 ++ leftK452 ++ leftK453 ++ leftK454 ++ leftK455 ++ leftK456 ++ leftK457 ++ leftK458 ++ leftK459 ++ leftK460 ++ leftK461 ++ leftK462 ++ leftK463 ++ leftK464 ++ leftK465 ++ leftK466 ++ leftK467 ++ leftK468 ++ leftK469 ++ leftK470 ++ leftK471 ++ leftK472 ++ leftK473 ++ leftK474 ++ leftK475 ++ leftK476 ++ leftK477 ++ leftK478 ++ leftK479 ++ leftK480 ++ leftK481 ++ leftK482 ++ leftK483 ++ leftK484 ++ leftK485 ++ leftK486 ++ leftK487 ++ leftK488 ++ leftK489 ++ leftK490 ++ leftK491 ++ leftK492 ++ leftK493 ++ leftK494 ++ leftK495 ++ leftK496 ++ leftK497 ++ leftK498 ++ leftK499 ++ leftK500) rightK := by
    rw [menu,if_neg (by decide),if_pos (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) piece48) piece49) piece50) piece51) piece52) piece53) piece54) piece55) piece56) piece57) piece58) piece59) piece60) piece61) piece62) piece63) piece64) piece65) piece66) piece67) piece68) piece69) piece70) piece71) piece72) piece73) piece74) piece75) piece76) piece77) piece78) piece79) piece80) piece81) piece82) piece83) piece84) piece85) piece86) piece87) piece88) piece89) piece90) piece91) piece92) piece93) piece94) piece95) piece96) piece97) piece98) piece99) piece100) piece101) piece102) piece103) piece104) piece105) piece106) piece107) piece108) piece109) piece110) piece111) piece112) piece113) piece114) piece115) piece116) piece117) piece118) piece119) piece120) piece121) piece122) piece123) piece124) piece125) piece126) piece127) piece128) piece129) piece130) piece131) piece132) piece133) piece134) piece135) piece136) piece137) piece138) piece139) piece140) piece141) piece142) piece143) piece144) piece145) piece146) piece147) piece148) piece149) piece150) piece151) piece152) piece153) piece154) piece155) piece156) piece157) piece158) piece159) piece160) piece161) piece162) piece163) piece164) piece165) piece166) piece167) piece168) piece169) piece170) piece171) piece172) piece173) piece174) piece175) piece176) piece177) piece178) piece179) piece180) piece181) piece182) piece183) piece184) piece185) piece186) piece187) piece188) piece189) piece190) piece191) piece192) piece193) piece194) piece195) piece196) piece197) piece198) piece199) piece200) piece201) piece202) piece203) piece204) piece205) piece206) piece207) piece208) piece209) piece210) piece211) piece212) piece213) piece214) piece215) piece216) piece217) piece218) piece219) piece220) piece221) piece222) piece223) piece224) piece225) piece226) piece227) piece228) piece229) piece230) piece231) piece232) piece233) piece234) piece235) piece236) piece237) piece238) piece239) piece240) piece241) piece242) piece243) piece244) piece245) piece246) piece247) piece248) piece249) piece250) piece251) piece252) piece253) piece254) piece255) piece256) piece257) piece258) piece259) piece260) piece261) piece262) piece263) piece264) piece265) piece266) piece267) piece268) piece269) piece270) piece271) piece272) piece273) piece274) piece275) piece276) piece277) piece278) piece279) piece280) piece281) piece282) piece283) piece284) piece285) piece286) piece287) piece288) piece289) piece290) piece291) piece292) piece293) piece294) piece295) piece296) piece297) piece298) piece299) piece300) piece301) piece302) piece303) piece304) piece305) piece306) piece307) piece308) piece309) piece310) piece311) piece312) piece313) piece314) piece315) piece316) piece317) piece318) piece319) piece320) piece321) piece322) piece323) piece324) piece325) piece326) piece327) piece328) piece329) piece330) piece331) piece332) piece333) piece334) piece335) piece336) piece337) piece338) piece339) piece340) piece341) piece342) piece343) piece344) piece345) piece346) piece347) piece348) piece349) piece350) piece351) piece352) piece353) piece354) piece355) piece356) piece357) piece358) piece359) piece360) piece361) piece362) piece363) piece364) piece365) piece366) piece367) piece368) piece369) piece370) piece371) piece372) piece373) piece374) piece375) piece376) piece377) piece378) piece379) piece380) piece381) piece382) piece383) piece384) piece385) piece386) piece387) piece388) piece389) piece390) piece391) piece392) piece393) piece394) piece395) piece396) piece397) piece398) piece399) piece400) piece401) piece402) piece403) piece404) piece405) piece406) piece407) piece408) piece409) piece410) piece411) piece412) piece413) piece414) piece415) piece416) piece417) piece418) piece419) piece420) piece421) piece422) piece423) piece424) piece425) piece426) piece427) piece428) piece429) piece430) piece431) piece432) piece433) piece434) piece435) piece436) piece437) piece438) piece439) piece440) piece441) piece442) piece443) piece444) piece445) piece446) piece447) piece448) piece449) piece450) piece451) piece452) piece453) piece454) piece455) piece456) piece457) piece458) piece459) piece460) piece461) piece462) piece463) piece464) piece465) piece466) piece467) piece468) piece469) piece470) piece471) piece472) piece473) piece474) piece475) piece476) piece477) piece478) piece479) piece480) piece481) piece482) piece483) piece484) piece485) piece486) piece487) piece488) piece489) piece490) piece491) piece492) piece493) piece494) piece495) piece496) piece497) piece498) piece499) piece500)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route9 : RoutedChart 9 2 :=
  completeChart _ _ _ _ _ (by decide) pass9 gridOK
end Q6TwoAxis.Mid25.D9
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl
    · exact reached (by decide) (by decide) D9.route9 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
