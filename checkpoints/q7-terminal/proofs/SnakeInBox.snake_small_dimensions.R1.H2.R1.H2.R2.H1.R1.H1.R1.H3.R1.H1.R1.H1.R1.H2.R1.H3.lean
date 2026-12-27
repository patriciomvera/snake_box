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
def chunk129_0 : List Item := [
(894,10,0x3db5eb7ff7dcf,[]),
(2686,8,0x56b377adeef358,[3373605696786301313]),
(17022,8,0x15aced497358,[]),
(66174,8,0x6b9dd6ff1cf77edabef,[]),
(524926,8,0x5aaf77bdde7b58,[]),
(4194942,8,0xacdfe77bfbef3dfeef58,[]),
(33555070,8,0x356acdeef5bdcb7b58,[]),
(67109502,8,0x3959baf5a7798,[3085384116727611777]),
(2147484286,8,0x56b3959fe74e9cacb58,[]),
(2926,4,0x667afdab7c7794,[]),
(9070,4,0x333ccf5af7ed5be394,[4234892737041301649]),
(17262,4,0x667aefed5be394,[]),
(66414,4,0x7374fb3ef,[]),
(525166,4,0x33ab57efc7794,[]),
(2098030,4,0x6673d5b5e97df8bfb94,[]),
(4195182,4,0x27aae7b1fbf18bf794,[])]
def chunk129_1 : List Item := [
(33555310,4,0x9eabec7b94,[]),
(67109742,4,0xcceddc7794,[]),
(268436334,4,0x17ccf56aca35dfdf4,[3082006416806543505]),
(2147484526,4,0x333ccf51cd65ac6394,[]),
(68206,4,0x1fdf3ddcd7ddfbe38c,[]),
(74350,4,0xdd38f7734e57ef87fb8c,[]),
(82542,4,0x7f779a7356fff75efef87f78c,[]),
(590446,4,0x7a9cd7fee7e38c,[]),
(2163310,4,0x7bbdc7735af7fee7e38c,[]),
(4260462,4,0x1fe77359effee7e38c,[]),
(33620590,4,0x79eee69cef638c,[]),
(67175022,4,0xea71dfee38c,[]),
(268501614,4,0x6deed3b7ffb9ec,[]),
(2147549806,4,0x1d4e3b9a7bdcad638c,[]),
(68458,2,0x3feeb3f7,[]),
(82794,2,0x1a5775bfe6bd9eff7,[])]
def chunk129_2 : List Item := [
(590698,2,0xff9deed3ef,[]),
(4260714,2,0x6cb9dccb5bfd392d2e39eefef,[]),
(33620842,2,0x7fef,[]),
(67175274,2,0x7fef,[]),
(2147550058,2,0x2bd6b1d25f98e7fa9362dec7bb4a,[]),
(2940,1,0x7355effbfacef1,[]),
(17276,1,0x7353dff7facef1,[]),
(66428,1,0x6b3ddfeb39efef,[]),
(525180,1,0x6bbfaf69ac53d5efdf1,[]),
(4195196,1,0x35ac67bbfd673dfdf1,[]),
(33555324,1,0x6ab3a4a73f7df1,[]),
(67109756,1,0x39dfd675efdf1,[]),
(2147484540,1,0xe6a559ea9c94df1,[]),
(68220,1,0x7d5eeb3bbceb3eec7f7,[]),
(82556,1,0x8cfbbfc6bd9ef7ad633ddc7f7,[]),
(590460,1,0x62a9ce6bdcefdda8e69cf77ef,[])]
def chunk129_3 : List Item := [
(4260476,1,0xc56f9ac67bb8ffef,[]),
(33620604,1,0x62b7e8ffef,[]),
(67175036,1,0x22aeb3bcf6f3d8ffef,[]),
(2147549820,1,0x1ad7378e76badcf4ed633495b95d4e2b529cf,[]),
(68460,1,0x3feeb3f7,[]),
(74604,1,0x2b5af6ff1aab5e9eff7,[]),
(82796,1,0x119f75bfc6bd9eff7,[]),
(590700,1,0x3dd67fceed3ef,[]),
(2163564,1,0xf325ad7b5bfd391cf25af6fef,[]),
(4260716,1,0x1eeb37c5e7bb8ffef,[]),
(33620844,1,0x1e67fef,[]),
(67175276,1,0x3dd67fef,[]),
(268501868,1,0x8aa7b67fef,[]),
(2147550060,1,0xd73bbe52b3ebbd4f36b38fbb4e3596f31cf,[]),
(33150,9,0xd6e39d637bc4730,[]),
(98430,8,0x3599af3a56b29,[])]
def chunk129_4 : List Item := [
(33587326,8,0x567ee7b58,[]),
(2147516542,8,0x2b59c674e565ab4738,[]),
(35182,4,0x359f76b5be394,[]),
(41326,4,0x9eb3e8d6bbbe394,[]),
(98670,4,0x1cad78c,[]),
(557422,4,0xd66beb6b5dce394,[]),
(2130286,4,0x13d67dad7738bfb94,[]),
(33587566,4,0x4f55f6394,[]),
(268468590,4,0xd6651ad6f4,[]),
(2147516782,4,0x9ea7accb51ce394,[]),
(100462,4,0x1acd7bbbe338f778c,[]),
(106606,4,0xa2f9acd7d7c2b59c7b8c,[]),
(622702,4,0x35ccfb5dce338f778c,[]),
(2195566,4,0x757cd6749ce38c,[]),
(33652846,4,0x517cd7b0aefb8c,[]),
(268533870,4,0x1acf771dcf76dd6ec,[])]
def chunk129_5 : List Item := [
(2147582062,4,0x3abe6bcbe6b2ad2738ce38c,[]),
(100714,2,0xe4f5edce5ef52d3d4e57,[]),
(115050,2,0x199ea9b9cb3bed2d3d4e57,[]),
(622954,2,0x7b8ee7aded77d4f7695bf3deb5f4a,[]),
(4292970,2,0x379dcf7aed652dcef9fe77b9df4a,[]),
(33653098,2,0x1edcf53d2bd69ea729e957,[]),
(67207530,2,0x29b9aa94b4a77,[]),
(2147582314,2,0x2969ba978d2f376a59e4fd49deccf6f4a,[]),
(50331774,8,0x7f4ce2a92a4bd2a2bef,[5522392265514583425,8109697056696996225,10129005136218852225,12719674432981476225]),
(2164260990,8,0x2759e9ccb4f2c6d233db1ebace5a6d23b7bad5cbd6ab4e397525b7b6b6d3d69,[]),
(16779630,4,0x3b7ed59f9fed5bf794,[]),
(16785774,4,0x3d7afe71b7bf6adf94,[]),
(16843118,4,0x1ddd3fddb3ef,[]),
(17301870,4,0xeeb2defed7adabf7f794,[]),
(18874734,4,0x1667e76d6dde97df7ffb94,[]),
(50332014,4,0x1ced59f9dabf7fb94,[])]
def chunk129_6 : List Item := [
(285213038,4,0x17afe76aca35dfdf4,[]),
(2164261230,4,0x3bbee76c5deaccb356aced5defdd8d77d96ead7f794,[3658434181731098769,6098787044872208529]),
(16845162,2,0xff6beeb3f7,[]),
(16859498,2,0xaaabda4a7bfdab2b66bd9eff7,[]),
(50397546,2,0x7fef,[]),
(83951978,2,0x7fef,[]),
(2164326762,2,0x159e59cb3972f569c6396fb31cf9a58f5ef4a,[]),
(167772286,8,0x396afaded7b98,[]),
(402653310,8,0x2d56d65ab4738,[]),
(134220142,4,0x3596dab7c7794,[]),
(134226286,4,0x5b9ae67d1abad5be394,[3658434183761133713]),
(134283630,4,0x729fe33ef,[]),
(134742382,4,0x399b55afc7794,[]),
(136315246,4,0x3399b35f8bfb94,[]),
(167772526,4,0x16e6abec7b94,[]),
(402653550,4,0x5736aca35735f4,[])]
def chunk129_7 : List Item := [
(2281701742,4,0x2dcd5799b5635955afc6394,[]),
(134220154,2,0x335cd79eb3a76be352,[]),
(134226298,2,0x335e3a76be352,[]),
(134234490,2,0x335e47b4eda76be352,[]),
(134283642,2,0x12fabef,[]),
(134742394,2,0x1b9ad796f39f8bfb52,[]),
(136315258,2,0x19e4ece7e352,[]),
(138412410,2,0x15e567173f1eedf52,[]),
(167772538,2,0x2bca6352,[]),
(201326970,2,0x19af2768f69db39f2,[]),
(402653562,2,0x66b58e352,[]),
(2281701754,2,0x3d9ae6bced734e6352,[6092031645315285125]),
(134285674,2,0xff6beeb3f7,[]),
(134291818,2,0x1e57ff7,[]),
(134300010,2,0x3d2e52aae77f2672c9af7f7,[]),
(167838058,2,0x7fef,[])]
def chunk129_8 : List Item := [
(201392490,2,0x7fef,[]),
(402719082,2,0x7fef,[]),
(2281767274,2,0x15eb58e92fd4e31cff712c5becc7bb4a,[]),
(134285688,1,0x6739e9479dff2cc9739eaf7f7,[]),
(134291832,1,0x1ff2bf7,[]),
(167838072,1,0x7fef,[]),
(402719096,1,0x7fef,[]),
(2281767288,1,0x946cc5b63e9c6356296d7d55e9adfe9fa6a7b729,[]),
(35630,4,0x1cada86,[]),
(41774,4,0xd5a86,[]),
(49966,4,0x9cf5de56d4,[]),
(99118,4,0x2ba652c6,[]),
(557870,4,0x2dcada86,[]),
(2130734,4,0x3dca52c6,[]),
(4227886,4,0xc7795a6a66,[]),
(33588014,4,0x1cada86,[])]
def chunk129_9 : List Item := [
(67142446,4,0x1cada86,[]),
(268469038,4,0xd52c6,[]),
(2147517230,4,0x1cada86,[]),
(100910,4,0xf69dee5986,[]),
(107054,4,0x73da6719af52c6,[]),
(115246,4,0xdeb8cf52c6,[]),
(623150,4,0x39eb69dee5986,[]),
(2196014,4,0xe7ada75986,[]),
(4293166,4,0x1c6e6bfdabb8c,[]),
(33653294,4,0x7b4ee5986,[]),
(67207726,4,0x14e59dee5986,[]),
(268534318,4,0x6f4cf52c6,[]),
(2147582510,4,0x1cf5b4e56bcee5986,[]),
(101162,2,0x7346,[]),
(115498,2,0x7346,[]),
(623402,2,0x346,[])]
def chunk129_10 : List Item := [
(4293418,2,0x7346,[]),
(33653546,2,0x7346,[]),
(67207978,2,0x6,[]),
(2147582762,2,0x7346,[]),
(35644,1,0x6ad5e4f52f5a56acef1,[]),
(49980,1,0x356af27a95a56acef1,[]),
(99132,1,0x4fd6ffb7eb5677,[]),
(557884,1,0x2dca7b54b5fdca7754b5eb1,[]),
(4227900,1,0x1ac729becab7c6a5ddde71,[]),
(33588028,1,0x6adcd4bd6acef1,[]),
(67142460,1,0x2d4efbbb9da96acef1,[]),
(2147517244,1,0x1ab6a92b56fc95e71,[]),
(100924,1,0x538cd7ad3d33fef77baf46d7,[]),
(115260,1,0x4fdbefbbb9c6dddf6bb9cab38eed7,[]),
(623164,1,0x77bbdc695eb6b8affa9cefad7,[]),
(4293180,1,0x13eefb5dcef8df758ff779adf1ddde71,[])]
def chunk129_11 : List Item := [
(33653308,1,0x4b4ad7ad357fd2f46d7,[]),
(67207740,1,0xa719eb7b9e66fbeec6d7,[]),
(2147582524,1,0x1a57adae698ad6f16bd34ed633495ab795e71,[]),
(101164,1,0xe579ca7ac6,[]),
(107308,1,0xe4b5ca7ac6,[]),
(115500,1,0x73b5f7235e52c6,[]),
(623404,1,0x3dced2bca7ac6,[]),
(2196268,1,0xe3bdedce9c67ac6,[]),
(4293420,1,0xe759dafb9ae31c6,[]),
(33653548,1,0xe579ca7ac6,[]),
(67207980,1,0x2bee52c6,[]),
(268534572,1,0x96a35a7ac6,[]),
(2147582764,1,0x1c957dce52c6,[]),
(8397614,4,0xe7b54b51c6,[]),
(8405806,4,0x9f33ad75b6df794,[]),
(8454958,4,0x3faa31c6,[])]
def chunk129_12 : List Item := [
(8913710,4,0x6a9ca31c6,[]),
(10486574,4,0x73daa729af31c6,[]),
(12583726,4,0x6b5c631c6,[]),
(41943854,4,0x6a9ca31c6,[]),
(75498286,4,0xce669ca31c6,[]),
(276824878,4,0x7b54f31c6,[]),
(2155873070,4,0x39ed525af5bdca31c6,[]),
(8456750,4,0x1a737fee3986,[]),
(8462894,4,0x3dc631c6,[]),
(8471086,4,0x1a6e38cdeb86,[]),
(10551854,4,0xed3986,[]),
(12649006,4,0x39da6f1cc,[]),
(42009134,4,0x737fee3986,[]),
(75563566,4,0x3bfee3986,[]),
(276890158,4,0x1a631c6,[]),
(2155938350,4,0x39bee3986,[])]
def chunk129_13 : List Item := [
(8457002,2,0x346,[]),
(8471338,2,0xde7f46,[]),
(8979242,2,0x6,[]),
(12649258,2,0x6,[]),
(42009386,2,0x6,[]),
(75563818,2,0x6,[]),
(2155938602,2,0x6,[]),
(8391484,1,0xe6b9d9ea5e76b92ffb3df39f1,[]),
(8454972,1,0xd7fced6772debfedf9cf,[]),
(8913724,1,0x1aeb394d79dc96b54ffbbaf39f1,[]),
(12583740,1,0x6b7edeb1dde5def6f58ff779db9f1,[]),
(41943868,1,0xd6d5a96bce96a5ff695af39f1,[]),
(75498300,1,0x73ace53cecfab4eb9f1,[]),
(2155873084,1,0x1cd525bd314ad4b5e76bdcf4e5ac6f2c539f1,[]),
(8456764,1,0xe759ae33cee33fed31cf,[]),
(8471100,1,0x7b79c6bfeb6f19f6f58eef368e31bd7bbbfeffbd63fdde62f,[])]
def chunk129_14 : List Item := [
(8979004,1,0x1d62b7cee95e72f1cd695ff29cf,[]),
(42009148,1,0xdb15de6f4af3b1cd695ff29cf,[]),
(75563580,1,0x29945f38c7719ff31cf,[]),
(2155938364,1,0xc777a62b3d6f33b5e94ee6b4af29cf,[]),
(8457004,1,0x39d677fc679c6,[]),
(8463148,1,0x39a8fb7ae6a9c679c6,[]),
(8471340,1,0xde5394b53adf72bca5a26,[14353676323586325699]),
(8979244,1,0x3aceff9c679c6,[]),
(10552108,1,0x3bb62b5c679c6,[]),
(12649260,1,0xcffb9ae31c6,[]),
(42009388,1,0x7b6ceff9c679c6,[]),
(75563820,1,0xeb3fee31c6,[]),
(276890412,1,0xf323a679c6,[]),
(2155938604,1,0x779cde94c537dce31c6,[5130374655475727555]),
(42286,4,0x5a86,[]),
(50478,4,0x13d4f3de56d4,[])]
def chunk129_15 : List Item := [
(99630,4,0x52c6,[]),
(2131246,4,0xa52c6,[]),
(4228398,4,0x18ef2b4d6666,[]),
(33588526,4,0xada86,[]),
(67142958,4,0xada86,[]),
(268469550,4,0x52c6,[]),
(2147517742,4,0xada86,[]),
(107566,4,0x32cc719cf52c6,[]),
(115758,4,0xdd394e678cf52c6,[]),
(2196526,4,0x6ad99d986,[]),
(4293678,4,0x19bde37996e7fdaf78c,[]),
(33653806,4,0x296e5986,[]),
(67208238,4,0x1d9f33ee5986,[]),
(268534830,4,0xccd9bf52c6,[]),
(2147583022,4,0xb4f996e64ec3bdee5986,[6357477116954816657]),
(50490,2,0x1caf33c8ced2,[])]
def chunk129_16 : List Item := [
(99642,2,0x1a9f2c6,[]),
(558394,2,0x735e94ac6,[]),
(4228410,2,0xe4672e66a6,[]),
(33588538,2,0x735e9da46,[]),
(67142970,2,0x9cac6,[]),
(268469562,2,0x35e9da46,[]),
(2147517754,2,0x735e9da46,[]),
(101434,2,0xe77539719ff4ac6,[]),
(115770,2,0x1cff771df6b395b66,[]),
(4293690,2,0x3fbff771df6b296e7dcf586,[]),
(33653818,2,0xe37539719ff4ac6,[]),
(67208250,2,0x739fe799de4ac6,[]),
(268534842,2,0x6bd394ac6,[]),
(2147583034,2,0xe375cf73d3933d8e4ac6,[]),
(101674,2,0x6,[]),
(107818,2,0x6,[])]
def chunk129_17 : List Item := [
(116010,2,0x366,[]),
(623914,2,0x6,[]),
(2196778,2,0x6,[]),
(4293930,2,0x1cef586,[]),
(33654058,2,0x6,[]),
(67208490,2,0x6,[]),
(268535082,2,0x6,[]),
(2147583274,2,0x6,[]),
(36156,1,0x67969d39eb5677c7731,[5670439307187192003]),
(42300,1,0x3969d39eb5677c6f31,[]),
(99644,1,0x1ccffd6eff9ddfad7,[]),
(558396,1,0xb7755ef316bf731,[]),
(2131260,1,0x16f6e76ef316bef31,[]),
(33588540,1,0x1ae5b9a9cbd6acef1,[5526332915204358339]),
(67142972,1,0xb4fb8edb31,[]),
(268469564,1,0xb5778ddb31,[])]
def chunk129_18 : List Item := [
(2147517756,1,0x33cb4af69d39895b31,[]),
(101436,1,0x377d1cc5b9e759cf5b9eb5f06f799cc7729,[]),
(107580,1,0x477e8e795fd19cf5b9eb5f1ee6329,[]),
(623676,1,0xdee5b9e69bde6329,[]),
(2196540,1,0x3639e37ace6329,[]),
(33653820,1,0x1bcde33d66f19ff6b92f5ae9,[]),
(67208252,1,0x75b9e35bdc7b29,[]),
(268534844,1,0x1ab7bf1cb67bc7b29,[]),
(2147583036,1,0x16eda396e7976b7ace6329,[6357477116954816643]),
(101676,1,0x3bca7ac6,[]),
(107820,1,0x1ca7ac6,[]),
(116012,1,0x73b5f7235e52c6,[]),
(623916,1,0x1ee769da7ac6,[]),
(2196780,1,0x1def6d2967ac6,[]),
(4293932,1,0x39cfe75de6e798f3fb9e526,[]),
(33654060,1,0x3bca7ac6,[])]
def chunk129_19 : List Item := [
(67208492,1,0xed2c6,[]),
(268535084,1,0x235a7ac6,[]),
(2147583276,1,0x73a9e52c6,[]),
(101688,1,0x1ddc672e7ac6,[]),
(107832,1,0x1ddc672e7ac6,[]),
(116024,1,0x6e3ddc6719cac6,[]),
(623928,1,0xcd39e4fbbdcf352e7ac6,[]),
(2196792,1,0x12d6e3397ac6,[]),
(4293944,1,0xf667cfe75de7773cc7fb9e526,[]),
(33654072,1,0x1ddc672e7ac6,[]),
(67208504,1,0x7672e7ac6,[]),
(268535096,1,0x6e33f4ac6,[]),
(2147583288,1,0x29adc67cf4ac6,[]),
(8455470,4,0xa31c6,[]),
(10487086,4,0x39acea9cf31c6,[]),
(12584238,4,0x14e673c631c6,[7796129809583476881])]
def chunk129_20 : List Item := [
(41944366,4,0x356e3a86,[]),
(75498798,4,0xde66dee3a86,[]),
(276825390,4,0x6b34db1c6,[]),
(2155873582,4,0x35ee6b36ccbd6e3a86,[6362243499851825297,7796129807440187537]),
(8463406,4,0x1dc73326,[12479546866009021073,6357477119093936273]),
(8471598,4,0x2f2dc778d63786,[]),
(42009646,4,0x1bc6b986,[]),
(75564078,4,0x1bc6b986,[]),
(276890670,4,0x6b986,[]),
(2155938862,4,0x1bc6b986,[]),
(8455482,2,0x1ff79c6,[]),
(12584250,2,0xe67f8d7d9beb65b76f26,[7796129809583476869,12180390642877631109]),
(41944378,2,0x16f5b56f3a46,[]),
(75498810,2,0x7292ef79eb49c6,[]),
(276825402,2,0x1ab7b5eb3a46,[]),
(2155873594,2,0x33ab53ddae59ca735eb3a46,[6362243499851825285])]
def chunk129_21 : List Item := [
(8471610,2,0xc772b4f12def1b9def3dd7fbb5b526,[]),
(42009658,2,0x1ce7a4e627c6,[]),
(75564090,2,0x6f79e93bccdf526,[]),
(276890682,2,0xfffd276d26,[]),
(2155938874,2,0xe619cf49d8e3126,[]),
(8457514,2,0xe33c6,[]),
(8463658,2,0x1ccefc6,[]),
(8471850,2,0xde35acf7286,[12057403464115436229]),
(8979754,2,0xe33c6,[]),
(10552618,2,0xe33c6,[]),
(12649770,2,0x73c9eed86,[]),
(42009898,2,0xe33c6,[]),
(75564330,2,0xe7986,[]),
(276890922,2,0x33c6,[]),
(2155939114,2,0x394e2586,[]),
(8455484,1,0x1cf3b9d6f79ff79cf,[])]
def chunk129_22 : List Item := [
(8914236,1,0x76756b729cf3bcd7e29cc7731,[]),
(10487100,1,0x3adcd539e735f8f4b5cc6f31,[]),
(41944380,1,0xed5b8df3a92ffbbc679d2f35f1,[]),
(75498812,1,0x2dc9f70ddf731,[]),
(276825404,1,0x76acf6ef0deef31,[]),
(2155873596,1,0xeead9b724dd5398e6331,[]),
(8457276,1,0x2397b73cf7f4def30e7f729,[]),
(8463420,1,0x7efda8e795ffbfadd7bcc7bce7ef29,[]),
(42009660,1,0x3af6f36cf33cd5b5e9,[]),
(75564092,1,0x1edcf1adee329,[]),
(276890684,1,0x6eded8e5adde329,[]),
(2155938876,1,0x6f5f1cb73c7bdace6329,[]),
(8457516,1,0x1cf73ace67bc679c6,[]),
(8463660,1,0x713edc69c679c6,[]),
(8471852,1,0xde756c6f77d6e526,[]),
(8979756,1,0xe73bc679c6,[])]
def chunk129_23 : List Item := [
(10552620,1,0xe753c679c6,[]),
(12649772,1,0xe77dcff52de31c6,[]),
(42009900,1,0xe73bc679c6,[]),
(75564332,1,0x73dce31c6,[]),
(276890924,1,0xefd2d679c6,[]),
(2155939116,1,0x1cf7289e31c6,[]),
(8457528,1,0x33a98ef5ee5bc9f763b8ca5fe79c6,[]),
(8463672,1,0x35edef72ff9c6,[]),
(8471864,1,0x6e39daf3d6ae796a63d5b77d6e526,[]),
(8979768,1,0xc737d4fba9dcbffe79c6,[]),
(10552632,1,0xd6d3edee5fe79c6,[]),
(12649784,1,0x3698ffac6efadca5c6,[]),
(42009912,1,0x693edee5fe79c6,[]),
(75564344,1,0x37d4fa32fb7bfe79c6,[]),
(276890936,1,0xda7db979c6,[]),
(2155939128,1,0x3719a63b8ca4de79c6,[])]
def chunk129_24 : List Item := [
(8487214,4,0x67bc,[]),
(41976110,4,0x39ab7286,[]),
(75530542,4,0x72bdb7286,[]),
(276857134,4,0x5a86,[]),
(2155905326,4,0x39ab7286,[]),
(8489258,2,0x1ee7b46,[]),
(8503594,2,0x67bccef46,[]),
(42041642,2,0x1ee7b46,[]),
(75596074,2,0xf7186,[]),
(2155970858,2,0x1ee7b46,[]),
(8487228,1,0x12debcadebcecaf7af2b7af3b29,[]),
(41976124,1,0x7352f695e74bd2f38d1,[]),
(75530556,1,0x2dc9f714df731,[]),
(2155905340,1,0x2dcb7354e4b58d6331,[]),
(8489260,1,0x1af713da7a3d679c6,[]),
(8495404,1,0x35ee53da679c6,[])]
def chunk129_25 : List Item := [
(8503596,1,0x1de27a9cf286,[]),
(42041644,1,0x17af713da7a3d679c6,[]),
(75596076,1,0x6f7dced3ac753ac76526,[]),
(276922668,1,0x5efd4f33cea799e76526,[]),
(2155970860,1,0x63dced22c753ac76526,[]),
(50364718,4,0x39eada86,[]),
(83919150,4,0x1cada86,[]),
(285245742,4,0x56964f746,[]),
(2164293934,4,0xe56d44f746,[]),
(50429998,4,0xd728bfebd673b8ef5986,[]),
(83984430,4,0xee6b4e7a935d9de75986,[]),
(285311022,4,0xff96cf52c6,[]),
(2164359214,4,0x3d9e527e5d9cbcb64ad7bdc75986,[6357477116938040465,3198736341724188305]),
(16877866,2,0xe7346,[]),
(16892202,2,0x98eb898f346,[]),
(17400106,2,0x7346,[])]
def chunk129_26 : List Item := [
(21070122,2,0x72aad4d86,[]),
(50430250,2,0x7346,[]),
(83984682,2,0x386,[]),
(2164359466,2,0x1ae7346,[]),
(50364732,1,0x277b6ebd9cbd6acef1,[]),
(83919164,1,0x2d4efb73b5677edb31,[]),
(2164293948,1,0x6b9ade5379db7aa56fadcaf395b31,[]),
(50430012,1,0x978dab396af5a6de2f4aff96ef5ae9,[]),
(83984444,1,0x1db39acf5aab6b2d7df729,[]),
(2164359228,1,0x2d7bcc4da959cb57acd5aad7eef29,[]),
(16877868,1,0xe5795a7ac6,[]),
(16884012,1,0x13a8f2b5a7ac6,[]),
(16892204,1,0x39dafb91ad2c6,[]),
(17400108,1,0x39eed2bca7ac6,[]),
(18972972,1,0x3514f1de4fb7adfe9c67ac6,[5952156245090906307,16432547421861600387]),
(21070124,1,0x1caf591affadaf78c72f73de526,[])]
def chunk129_27 : List Item := [
(50430252,1,0xe5795a7ac6,[]),
(83984684,1,0x2bee52c6,[]),
(285311276,1,0xaa635a7ac6,[]),
(2164359468,1,0x8f2326d7dcad2c6,[]),
(167805230,4,0x1cada86,[]),
(201359662,4,0x1cada86,[]),
(402686254,4,0xad2c6,[]),
(167870510,4,0x6acee5986,[]),
(201424942,4,0x14e66cee5986,[]),
(402751534,4,0x572cf52c6,[]),
(201359674,2,0xe4ac6,[]),
(402686266,2,0x9da46,[]),
(201424954,2,0x38af4ac6,[]),
(402751546,2,0x24dcd9de75946,[]),
(134318378,2,0x386,[]),
(134324522,2,0x386,[])]
def chunk129_28 : List Item := [
(134332714,2,0x386,[]),
(134840618,2,0x346,[]),
(136413482,2,0x386,[]),
(138510634,2,0x15e6986,[]),
(167870762,2,0x386,[]),
(201425194,2,0x6,[]),
(402751786,2,0x146,[]),
(2281799978,2,0x386,[]),
(167805244,1,0xd72dcd4bd6b56f1,[]),
(201359676,1,0x16a6331,[]),
(402686268,1,0x2d696331,[]),
(167870524,1,0x34ee4b4af5aaaf4b8ef5ae9,[]),
(201424956,1,0x1dc66329,[]),
(402751548,1,0x59ce56329,[]),
(134318380,1,0xe579ca7ac6,[]),
(134324524,1,0x72bca7ac6,[])]
def chunk129_29 : List Item := [
(134332716,1,0x73b5f7235e52c6,[]),
(134840620,1,0xed2bca7ac6,[]),
(136413484,1,0x71ded6a9c67ac6,[]),
(138510636,1,0x15e759dafb9feb7bc639bdae526,[]),
(167870764,1,0xe579ca7ac6,[]),
(201425196,1,0x2bee52c6,[]),
(402751788,1,0xaa635a7ac6,[]),
(2281799980,1,0x3926d7dce52c6,[]),
(134318392,1,0x539a97ac6,[]),
(134324536,1,0x4f5a97ac6,[]),
(134332728,1,0x9fb5cd4ac6,[]),
(134840632,1,0x693eef25a57ac6,[]),
(136413496,1,0xef4a7a97ac6,[]),
(138510648,1,0x34a8cfdae734a729bdae526,[]),
(167870776,1,0x4f5a97ac6,[]),
(201425208,1,0x13c97ac6,[])]
def chunk129_30 : List Item := [
(402751800,1,0x27ed4ac6,[]),
(2281799992,1,0xa4fdad4ac6,[]),
(1342210350,4,0x5a86,[]),
(1342275630,4,0x1aa65d3dd986,[]),
(1073842474,2,0x73a6,[]),
(1073856810,2,0x7366,[]),
(1074364714,2,0x3a6,[]),
(1078034730,2,0x4eaaef586,[]),
(1107394858,2,0x2b66,[]),
(1140949290,2,0x6,[]),
(3221324074,2,0x15cd6e26,[]),
(1107329340,1,0x5edaa6e53acef1,[]),
(1107394620,1,0xe2f4ab716a959755cee9,[]),
(1073842476,1,0x23dad2c6,[]),
(1073848620,1,0x11ad2c6,[]),
(1073856812,1,0x11ed791ad2c6,[])]
def chunk129_31 : List Item := [
(1074364716,1,0xe73b4ef239ad2c6,[]),
(1075937580,1,0x39aea7694b2c6,[]),
(1078034732,1,0x72b3cf3badcf3162f73de526,[]),
(1107394860,1,0x23dad2c6,[]),
(1140949292,1,0x11ed2c6,[]),
(1342275884,1,0x11ad2c6,[]),
(3221324076,1,0x98f52bad2c6,[]),
(8489738,2,0x12f7386,[]),
(8495882,2,0x7b86,[]),
(8504074,2,0x126f386,[]),
(9011978,2,0xaf7386,[]),
(10584842,2,0x7b86,[]),
(12681994,2,0x7386,[]),
(42042122,2,0xaf7386,[]),
(75596554,2,0x15f7386,[]),
(276923146,2,0x4946,[])]
def chunk129_32 : List Item := [
(2155971338,2,0xaf7386,[]),
(8495884,1,0x77385,[]),
(8504076,1,0x7785,[]),
(10584844,1,0x385,[]),
(12681996,1,0x7785,[]),
(42042124,1,0x77785,[]),
(75596556,1,0x7785,[]),
(276923148,1,0x1c5,[]),
(2155971340,1,0xe77785,[]),
(8489752,1,0x72d4e2b9ae4b4af3b45,[]),
(8495896,1,0x1c5ce39dda5ed2bbcc4673de95e72f3b9fb45,[]),
(8504088,1,0x2dcaf19be67bb95b9dac745,[]),
(9011992,1,0x2b2b7b4a6734af3b45,[]),
(10584856,1,0x38be677697b4a673119cf7ad2bce67b45,[]),
(12682008,1,0x33b57fb19cf7ed739a53b45,[]),
(42042136,1,0x5eed2f694c8cf7ad2bce67b45,[])]
def chunk129_33 : List Item := [
(75596568,1,0x538a8f15e777c5,[]),
(276923160,1,0x17bf5a5a57fb19efda53b3b9fb45,[]),
(2155971352,1,0x399eeeb1f5a5a5677cece3ed694e67b45,[]),
(8507658,2,0xe73daacba6,[]),
(12685578,2,0x2b9aaba6,[]),
(42045706,2,0x57ba6,[]),
(75600138,2,0x1eae7a6,[]),
(276926730,2,0x7946,[]),
(2155974922,2,0x15f2ba6,[]),
(8493336,1,0x59a9cf6beb37b5cc745,[]),
(9015576,1,0x3951cd9b6b57adca745,[]),
(42045720,1,0x37b72bda9277b56a5eb7b45,[]),
(276926744,1,0x119edbbeedb94fb45,[]),
(2155974936,1,0x371d394db2bbbaf5b94fb45,[]),
(58818826,2,0xae7b86,[]),
(92373258,2,0x156f3a6,[])]
def chunk129_34 : List Item := [
(293699850,2,0x3546,[]),
(2172748042,2,0x126ab86,[]),
(58818840,1,0x3765ef52f5953deb72d2bce5ebc5,[]),
(293699864,1,0x16a9ad9ed29cddcb4b56fda53bb9db53b5fb45,[]),
(2172748056,1,0x1c72d55eb14e6ee5a5ab7ed714eee795eb53b5fb45,[]),
(176259338,2,0xaf7386,[]),
(209813770,2,0xdf7386,[]),
(411140362,2,0x3546,[]),
(176259352,1,0x3b4e6a5eb2bace6b4af3a9c66bc5,[]),
(411140376,1,0x2d589f7358ad9ed29cdc53da9598b52fda53bb96a57dcfb45,[]),
(612466954,2,0xaf7386,[]),
(813793546,2,0x4946,[]),
(813793548,1,0x125,[]),
(578912536,1,0xdd92bdda5ed2a33deb72d2bce5fb45,[]),
(612466968,1,0x739b6db72962fc5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows129 := chunk129_0 ++ chunk129_1 ++ chunk129_2 ++ chunk129_3 ++ chunk129_4 ++ chunk129_5 ++ chunk129_6 ++ chunk129_7 ++ chunk129_8 ++ chunk129_9 ++ chunk129_10 ++ chunk129_11 ++ chunk129_12 ++ chunk129_13 ++ chunk129_14 ++ chunk129_15 ++ chunk129_16 ++ chunk129_17 ++ chunk129_18 ++ chunk129_19 ++ chunk129_20 ++ chunk129_21 ++ chunk129_22 ++ chunk129_23 ++ chunk129_24 ++ chunk129_25 ++ chunk129_26 ++ chunk129_27 ++ chunk129_28 ++ chunk129_29 ++ chunk129_30 ++ chunk129_31 ++ chunk129_32 ++ chunk129_33 ++ chunk129_34
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_0 : chunk129_0.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_1 : chunk129_1.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_2 : chunk129_2.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_3 : chunk129_3.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_4 : chunk129_4.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_5 : chunk129_5.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_6 : chunk129_6.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_7 : chunk129_7.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_8 : chunk129_8.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_9 : chunk129_9.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_10 : chunk129_10.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_11 : chunk129_11.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_12 : chunk129_12.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_13 : chunk129_13.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_14 : chunk129_14.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_15 : chunk129_15.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_16 : chunk129_16.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_17 : chunk129_17.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_18 : chunk129_18.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_19 : chunk129_19.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_20 : chunk129_20.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_21 : chunk129_21.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_22 : chunk129_22.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_23 : chunk129_23.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_24 : chunk129_24.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_25 : chunk129_25.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_26 : chunk129_26.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_27 : chunk129_27.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_28 : chunk129_28.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_29 : chunk129_29.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_30 : chunk129_30.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_31 : chunk129_31.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_32 : chunk129_32.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_33 : chunk129_33.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok129_34 : chunk129_34.all (routeTest 129) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows129 {l r : List Item}
    (a : l.all (routeTest 129)) (b : r.all (routeTest 129)) :
    (l ++ r).all (routeTest 129) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass129 : rows129.all (routeTest 129) :=
  (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 ok129_0 ok129_1) ok129_2) ok129_3) ok129_4) ok129_5) ok129_6) ok129_7) ok129_8) ok129_9) ok129_10) ok129_11) ok129_12) ok129_13) ok129_14) ok129_15) ok129_16) ok129_17) ok129_18) ok129_19) ok129_20) ok129_21) ok129_22) ok129_23) ok129_24) ok129_25) ok129_26) ok129_27) ok129_28) ok129_29) ok129_30) ok129_31) ok129_32) ok129_33) ok129_34)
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
namespace Q6TwoAxis.Mid25.D129
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso129 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1188042849057643992066403181222575463845865076140069127, 1530900852477531365737186836795318132733217603450245376, 1188042849057284302627717857701247585888146615805874439, 1530804487568174846533248043246226578850134311142214144, 1188139213967360200709027298292994895686666828782291463, 1530804487567815157094562719724898700892415850808019456, 1188139213967000511270341974771667017728948368448096775, 1529451041471011278576686140956149044131415009773801504, 1189492660064523768665589200583072430405386130150707239, 1529451041470651589138000817434821166173696549439606816, 1189492660064164079226903877061744552447667669816512551, 1529306494106436965612749965350519896370212380810463296, 1189637207429098081629525376188701578166588759114041415, 1529306494106077276174064641829192018412493920476268608, 1189637207428738392190840052667373700208870298779846727, 1526455054547535516735689985164735679171571149110297120, 1192488646987999530506585356374485795365229990814204455, 1526455054547175827297004661643407801213852688776102432, 1192488646987639841067900032853157917407511530480009767, 1526406872092677412414377926629525963251170272789184832, 1192536829442857634827897414909695511285630867135316295, 1526406872092317722975692603108198085293451812454990144, 1192536829442497945389212091388367633327912406801121607]
def leftIds := rows129.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 8], [1, 2, 4, 11], [1, 2, 4, 13], [1, 2, 4, 14], [1, 2, 4, 16], [1, 2, 4, 19], [1, 2, 4, 21], [1, 2, 4, 22], [1, 2, 4, 25], [1, 2, 4, 26], [1, 2, 4, 28], [1, 2, 4, 31], [1, 2, 8, 11], [1, 2, 8, 13], [1, 2, 8, 14], [1, 2, 8, 16], [1, 2, 8, 19], [1, 2, 8, 21], [1, 2, 8, 22], [1, 2, 8, 25], [1, 2, 8, 26], [1, 2, 8, 28], [1, 2, 8, 31], [1, 2, 11, 16], [1, 2, 13, 16], [1, 2, 14, 16], [1, 2, 16, 19], [1, 2, 16, 21], [1, 2, 16, 22], [1, 2, 16, 25], [1, 2, 16, 26], [1, 2, 16, 28], [1, 2, 16, 31], [1, 4, 8, 11], [1, 4, 8, 13], [1, 4, 8, 14], [1, 4, 8, 16], [1, 4, 8, 19], [1, 4, 8, 21], [1, 4, 8, 22], [1, 4, 8, 25], [1, 4, 8, 26], [1, 4, 8, 28], [1, 4, 8, 31], [1, 4, 11, 16], [1, 4, 13, 16], [1, 4, 14, 16], [1, 4, 16, 19], [1, 4, 16, 21], [1, 4, 16, 22], [1, 4, 16, 25], [1, 4, 16, 26], [1, 4, 16, 28], [1, 4, 16, 31], [1, 8, 11, 16], [1, 8, 13, 16], [1, 8, 14, 16], [1, 8, 16, 19], [1, 8, 16, 21], [1, 8, 16, 22], [1, 8, 16, 25], [1, 8, 16, 26], [1, 8, 16, 28], [1, 8, 16, 31], [2, 4, 8, 11], [2, 4, 8, 13], [2, 4, 8, 14], [2, 4, 8, 16], [2, 4, 8, 19], [2, 4, 8, 21], [2, 4, 8, 22], [2, 4, 8, 25], [2, 4, 8, 26], [2, 4, 8, 28], [2, 4, 8, 31], [2, 4, 11, 16], [2, 4, 13, 16], [2, 4, 14, 16], [2, 4, 16, 19], [2, 4, 16, 21], [2, 4, 16, 22], [2, 4, 16, 25], [2, 4, 16, 26], [2, 4, 16, 28], [2, 4, 16, 31], [2, 8, 11, 16], [2, 8, 13, 16], [2, 8, 14, 16], [2, 8, 16, 19], [2, 8, 16, 21], [2, 8, 16, 22], [2, 8, 16, 25], [2, 8, 16, 26], [2, 8, 16, 28], [2, 8, 16, 31], [4, 8, 11, 16], [4, 8, 13, 16], [4, 8, 14, 16], [4, 8, 16, 19], [4, 8, 16, 21], [4, 8, 16, 22], [4, 8, 16, 25], [4, 8, 16, 26], [4, 8, 16, 28], [4, 8, 16, 31]]
def leftK0 : List (List N) := [[3, 5, 6, 9], [3, 5, 6, 10]]
def leftK1 : List (List N) := [[3, 5, 6, 12], [3, 5, 6, 15]]
def leftK2 : List (List N) := [[3, 5, 6, 17], [3, 5, 6, 18]]
def leftK3 : List (List N) := [[3, 5, 6, 20], [3, 5, 6, 23]]
def leftK4 : List (List N) := [[3, 5, 6, 24], [3, 5, 6, 27]]
def leftK5 : List (List N) := [[3, 5, 6, 29], [3, 5, 6, 30]]
def leftK6 : List (List N) := [[3, 5, 9, 15], [3, 5, 9, 23]]
def leftK7 : List (List N) := [[3, 5, 10, 15], [3, 5, 10, 23]]
def leftK8 : List (List N) := [[3, 5, 12, 15], [3, 5, 12, 23]]
def leftK9 : List (List N) := [[3, 5, 15, 17], [3, 5, 15, 18]]
def leftK10 : List (List N) := [[3, 5, 15, 20], [3, 5, 15, 23]]
def leftK11 : List (List N) := [[3, 5, 15, 24], [3, 5, 15, 27]]
def leftK12 : List (List N) := [[3, 5, 15, 29], [3, 5, 15, 30]]
def leftK13 : List (List N) := [[3, 5, 17, 23], [3, 5, 18, 23]]
def leftK14 : List (List N) := [[3, 5, 20, 23], [3, 5, 23, 24]]
def leftK15 : List (List N) := [[3, 5, 23, 27], [3, 5, 23, 29]]
def leftK16 : List (List N) := [[3, 5, 23, 30], [3, 6, 9, 15]]
def leftK17 : List (List N) := [[3, 6, 9, 23], [3, 6, 10, 15]]
def leftK18 : List (List N) := [[3, 6, 10, 23], [3, 6, 12, 15]]
def leftK19 : List (List N) := [[3, 6, 12, 23], [3, 6, 15, 17]]
def leftK20 : List (List N) := [[3, 6, 15, 18], [3, 6, 15, 20]]
def leftK21 : List (List N) := [[3, 6, 15, 23], [3, 6, 15, 24]]
def leftK22 : List (List N) := [[3, 6, 15, 27], [3, 6, 15, 29]]
def leftK23 : List (List N) := [[3, 6, 15, 30], [3, 6, 17, 23]]
def leftK24 : List (List N) := [[3, 6, 18, 23], [3, 6, 20, 23]]
def leftK25 : List (List N) := [[3, 6, 23, 24], [3, 6, 23, 27]]
def leftK26 : List (List N) := [[3, 6, 23, 29], [3, 6, 23, 30]]
def leftK27 : List (List N) := [[3, 9, 15, 23], [3, 10, 15, 23]]
def leftK28 : List (List N) := [[3, 12, 15, 23], [3, 15, 17, 23]]
def leftK29 : List (List N) := [[3, 15, 18, 23], [3, 15, 20, 23]]
def leftK30 : List (List N) := [[3, 15, 23, 24], [3, 15, 23, 27]]
def leftK31 : List (List N) := [[3, 15, 23, 29], [3, 15, 23, 30]]
def leftK32 : List (List N) := [[5, 6, 9, 15], [5, 6, 9, 23]]
def leftK33 : List (List N) := [[5, 6, 10, 15], [5, 6, 10, 23]]
def leftK34 : List (List N) := [[5, 6, 12, 15], [5, 6, 12, 23]]
def leftK35 : List (List N) := [[5, 6, 15, 17], [5, 6, 15, 18]]
def leftK36 : List (List N) := [[5, 6, 15, 20], [5, 6, 15, 23]]
def leftK37 : List (List N) := [[5, 6, 15, 24], [5, 6, 15, 27]]
def leftK38 : List (List N) := [[5, 6, 15, 29], [5, 6, 15, 30]]
def leftK39 : List (List N) := [[5, 6, 17, 23], [5, 6, 18, 23]]
def leftK40 : List (List N) := [[5, 6, 20, 23], [5, 6, 23, 24]]
def leftK41 : List (List N) := [[5, 6, 23, 27], [5, 6, 23, 29]]
def leftK42 : List (List N) := [[5, 6, 23, 30], [5, 9, 15, 23]]
def leftK43 : List (List N) := [[5, 10, 15, 23], [5, 12, 15, 23]]
def leftK44 : List (List N) := [[5, 15, 17, 23], [5, 15, 18, 23]]
def leftK45 : List (List N) := [[5, 15, 20, 23], [5, 15, 23, 24]]
def leftK46 : List (List N) := [[5, 15, 23, 27], [5, 15, 23, 29]]
def leftK47 : List (List N) := [[5, 15, 23, 30], [6, 9, 15, 23]]
def leftK48 : List (List N) := [[6, 10, 15, 23], [6, 12, 15, 23]]
def leftK49 : List (List N) := [[6, 15, 17, 23], [6, 15, 18, 23]]
def leftK50 : List (List N) := [[6, 15, 20, 23], [6, 15, 23, 24]]
def leftK51 : List (List N) := [[6, 15, 23, 27], [6, 15, 23, 29]]
def leftK52 : List (List N) := [[6, 15, 23, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 129 false 4 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 129 true 4 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso129.all (fun t => decide (Rule 129 t)) := by decide +kernel
def clues0 := refs25 210 27 0x2000000c00de2200650b0000848014c2410000200010a00038300014100010000000100a00010400000000000200004101c20202014202020101010101018003b0c001585000341000020c003f090000820404040400c005214001709000182040804040804014000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso129 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 210 25 0x616181802121818070003838001c1801020e00010c000084800041030303030300800010a000084800041050505050500800bf090c0800030b0f0001090d00050003410000e0c000010001000001000000900028200004180010000000100000100010301010301010301024000f060001820a0808080a08080a01c000608181828182818182818181020101020100f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso129 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 210 27 0x83010100c00de2200650b0000848014c2418080200010a00038300014100818080808180a00010402020202020200004101c28282814242828181818181818003b0c001585000341000020c003f090000820505050500c005214001709000182050905050905014000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso129 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 210 25 0x6161c1c02121a1c070003838001c1801020e00010c000084800041038383838380800010a000084800041058585858580800bf090e0a02030b0f0201090d01050003410000e0c040414041404041404040900028200004180818080808180808180818381818381818381824000f060001820b0909090b09090b01c0006081c1c2c1c2c1c1c2c1c1c1424141424140f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso129 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 210 15 0x60400018587818084868082c015228000404140414040414040400001000100000001000001a0010000e261e1e0a221a1a181828182c1c1c28181810201010241414201010242c2424242c24242c24202820202028202020282000080000040c040008000c1c0c0c1c0c0c1c0c0c0818080818080808180808690000820000000000010000208040401000082840000000001010101c000208101010101004000082050500400020a000010001404041000001010101014141410
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso129 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 210 22 0x10242410100c2c5c2c04245424180001040404040404020000410181802002d040c04040404060606040404060e06060e06060e0606040c04040c0404040c0e80004103030303030080001041001010510030b0f0301090d010c0c0c0c0e0e0e0c0c0c040c04040e06060c04040e0e0e0e0e1280004104040404040080001041412121212120280004105050505050080001041616161616020006414000a08282828282c2c2c28282820202020242424202020242c2424242c24242c242028202020282020202827
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso129 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 210 29 0xc30711090d1101800042400c21a00b70c0062830000428000e0c00bf0600518b80000a8985878981898b8980888a8883800ea142e000037830202020880c00be1226000029820200004000612020000088282000000a08000800000608050000820000000000010000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso129 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 210 28 0x618380000a8a84868a8180176160000006c838009800000c018a0a26260002000f88002ec2c00000200ad120010830b80068a8a8b85878b83898b8b82888a83c006e0a1e2e2e00002a050005828989800480c001a081626260022220500178380034180000001404080007060000000007030705038000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso129 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 210 28 0x6183820b82020a8a88848688824018e0a2e2e080803000383802f4284c1002002b0a006d830201820202010018a0a080000558980134185c5c103454544c2c3c4c0c4c5c4c044454200021040f1717041515028003c104c1010244408000b050b13130411020008c34101004041408000706040404040303070101040000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso129 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 210 29 0x2a22121a2206262e2602222a220c0081860b80000de0c0c0c0c2203002f848980000a608040c04020000850103010080016080c0404060c04020c07003c8500004105c08345454542434541c4c5c5c1444545418181818182a0037050f1717020215028002c144c4c082406000d040b1313021111028008c340808081404140a000905020202020703070501040000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso129 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 210 19 0x2d4385c5c18040021040f1717061515028003c104c1818244408006b060b13130601800ac2400120c0c0c010004828031c14181818180600010900008201030100020003030303058989848888820202020589898204888881010101078b8b868a8a80000000078b8b80068a8a8884868881898b8980888a88830303030310000120c080808080c0c0c08080800000000040404000000040c040406060e02020a0008000006060e0025
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso129 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 210 22 0x54345454442434440c4c5c4c044454441e0007060060840884888880010000e0c00c70500040000040004040404048002c1400061008000006060e02020a08005f85000041054345454542434541c4c5c5c14445454101010101028000905130000130b1313091111110000110b131311091111170000000f17170d1515150f800ac24140414040007060700000007030705010505050000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso129 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 210 22 0x1562608080100618382020040192080009050062830982020200c005612020a010003830030c1c0c0c101006000109005f848082800200000002000002000985820985898984888888848208858989888488888b80078b878b8b868a8a8a80068a878b8b8a868a8a8884868881898b8980888a8890400120a06060e0006060e02020a02020a0c0000820000000000010000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso129 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 210 27 0x5878981898b8980888a88828020e1400650b0000848014c2418080200030901000001c18000a080c0404040c04003b85000041008545c2c3c5c1c4c5c5c1444545418181818182400030817020215018002c1808080844060007061313021101800843c081404040003080202020207020205038000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso129 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 210 28 0x5b86830300400120c2e2e0c0c2a04000284098300400d60c260c0c02001187030303008082814000e0c06060c02030000848031c24009e082e1a2a2a26161e2606262e2602222a0e0003830984888881010101078b8b868a8a834000e0c0c040c0c0c0c1626261222220b00138281808082810301400120a040c040406060e02020a020a00008201010101010100002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso129 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 210 24 0x170d1515170b0f170713171705111515078002414018a0c04040402006183810108808018a0c26040426030015848382808280c0016080e0404040e060e0a020a0a020b00008480004104c2c3c4c0c4c5c4c04445444080808080820000d0413091111170606170f17170d1515150606150f170980024144c1818182c4c4c2444444414002b090303060603030701010501010506030307030101050a00004240002080c0c0c0c0c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso129 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 210 22 0x4c2c3c4c0c4c5c4c0444544416000d0417020f170f17170d151515020d150f170780034100c0c1c080c0c1c040414040414040c0c1c0c040414081808080818080818084c2c184c2c4c4c244444442418442c4c5c00010402020202020200004102034340434541c4c3c3c14443434181818181824000308080f08080d020001c1c000610261010220300178400034182020201404080007060808080807030705038000424000208101010101004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso129 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 210 27 0x784068a868781878b838987878288868684000420a1e2e1e10101a05000782098404048881000160a16262610220400158480024181c0c1c2006003304080703070501028006458140414541c2c3c1c1424341416000108001585000341000020c003f090000820808080288080404040404028003e122020200e03000182040804040804014000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso129 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 210 31 0x30c1c2020341c0c1c5c0c00370a0f000009c182020204024080007060b081001000f41000020820101010101005005c86002cc140006081020101020100500358507880688068280828a8385878382848683c00420a1e201e20201a0500058288080480800120c161620201204001783800341840401440060005071010101007100705038000424000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso129 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 210 27 0x7880788068a868381838b83858783828486828480136082020121222202020201e2e1e1a200d0003830585898484810005612000d041007100501020002c10404040401c0c1c144014120001090000820785068a868680868a8389878782888686880808080805400420a1e2e1e14141a05000782098505048881000160a162626122204001584800241828000007060a0a0a0a070307050105048000424000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso129 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 210 32 0x5c860505004006e141e00001582000341000a20e1614241203001e82000041048144848282828282810000b04006182802d41000060814241414241405003585090789068a868280828a838587838284868400016081e2e1e1a241a05000483090900400120a161626121222050015848003410481c48140408000b0412121212070307051205048000424000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso129 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 210 22 0x16a1c1000005c86040484888505050501c0172181414141010101424141409005b8688000018e0a2414142010102424242409006283068a868280828a838587838284868288080808090909054000a0e1222101010101e2e1e1a2a1a0b000184040804040585898484888240002080a020a101010101007000383040804040804040804040388080803818382808282850000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso129 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 210 19 0x68a868680868a838987878288868683800120a00c307110911110f0808080380024144c2020202c4c4c244444441400b90c00058200304201c0c1c200600010900358504888784078b878b87868a868684068a878b8786868a868280828a8385878382848688400160816161026161626121222121210220d00008204080404080404080404038183838381838280828280828283818382828082840404040408c000208202020202004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso129 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 210 26 0x345434140414541c2c3c1c142434141c000b0409110f100f100f170f0d150d0d100d070001c182c2c40402c2c4c242444242416002b09050105010002c101c401c401c0c1c1404141440141800010900008205068781878b83898787828886868808080808048000610141e14141a0400048304800000610261414220300178400034182828281404080007060a0a0a0a07030705038000424000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso129 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 210 26 0x1761600010a00138505090480800020c003f09000082028909050505050501c004a1200b10600018205090505090501400d6141e241a241a0e060e2e0e161e0e0a121a0f00108289090484888909090907890789090683800120c161624241204001783800341848481448060005071212121207120705038000424000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso129 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 210 21 0x1e1a2a1a0e060e2e0e161e0e0a121a0a0f00038300304202c24244428080009050a120a0a0b0b130909110905002dc3400120a00c5060a120a0a120a0a120a0a071212120680004103c3454343c0c3c5c1c4c3c3c14443434484848484828000905130911110f0a0a0a0f170f0d150d0d070002c104c2828282c4c4c244444442416002b090703070a0703070501050501050a070307070501050a0000424000208141414141404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso129 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 210 21 0xad120a0d15010031418283c5c0400c10809000030c1c2c2c284c060001040a0a0a0a0a0200314180414140400c5060a120a0a120a0a120a0a0703070706801ac282c2c48482c2c4c242444242448442c2c4c2c2424443c483c483c5c3c345434344834483c5c3c3c3454341c0c1c5c1c2c3c1c14243468002b090712071207030705010505120512070307070501050a0000424000208242424242404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso129 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 210 12 0x17170f170f17170d151515150d150f1717150d151515090d15071317170511151510002a45000661200a9140f00000d0180004140002082e10102a2616262616262612222222122222162626221222221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a1a021a2a0e261e1e0a221a1a00000000003e0015828404038183838381838280828280828283818382828082858000208101010100610100210101010100c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso129 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 210 13 0x221222221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a1a021a2a0e261e1e0a221a1a24005888028280828000000000098b80088a834015e222e161e2e0e262e2e0a222a2a00001000061600021200101010100e101e0a101e0006820b8b878b878b8b868a8a8a8a868a878b83c001a0804042616262616262612222222122222162611001983810781010683818383838183828082828082828381838382808286400060c040404040404040207
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso129 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 210 9 0x6536170a0a01000ac1401522814000000820787878b878b87868a868686868a878b8787868a868781878b838987878288868685050505018505008485050505050b8001a0804041404061604021202141414140e141e0a141a0e060e0e0e060e0a020a0a020a0a0e060e0e0a020a0404040404262e04222a2616262616262612222222122222162642
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso129 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 210 6 0xaa7c0000004b8e84000018210020010000616060212021a1010100e1e1e0a1a1a0e060e0e0e060e0a020a0a020a0a0e060e0a0a020a2a0000002e262e2a222a2616262616262612222222122222162626221222221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a1a021a2a0e261e1e0a221a1a0069
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso129 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 210 5 0x2e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e2e2a1a2a2a2a121a2a0e262e2e0a222a2a20004d8d8000004013636020202100616060212021a101a100e1e1e0a1a1a0e060e0e0e060e0a020a0a020a0a0e060e0a0a020a2a102a2a2e262e2a222a2616262616262612222222122222162626221222221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a1a021a2a0e261e1e0a221a1a121200000616160212121a001a1a76
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso129 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 210 25 0xc3070c0c150909051103002ec2c00420c00c90400358306060040156261818010003830029458009e0a2e181a2a2a16160e2606162e1602122a0f001b82860604848886060606078b8b86060a838000e0c161626121204001584800241830000007060c0c0c0c030307010105048000424000208181818181804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso129 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 210 29 0xc30714140f140d140d01010511050031c14503c500400c1081400000241850240200b90c006d83018a0a0a00c00560c280000548a0023414503c503454340c0c1c4c0c2c3c0c04243420000b040f170f0d140d02800241850000007060b0b13090911028008c34505004041408000706141414140303070101040000424000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso129 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 210 23 0x30c1c30040414440800c108005d820030c1c000e1400a9140003850027468305030340c0c1c4c0c2c3c0c042434041e009b040022820a060a0607810001a080003080b0c0c09018000410000208280228281818181818080001840a0a0a0a018a0a0081c0002081818281828181828181828282828280e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso129 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 210 28 0x170e0d151509090511030b170b0109150908000dc143838242444383838383c5c5c3438541c000706006482000ac2400120c1c00000383028000192081c1c1c1c030000848000410583c58345434040414440c2c3c0c0424340438383838382c000b040f170f0d150d02800241858000007060b0b13090911028008c345858040414080007061616161603030701010400004240002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso129 (grid leftK35 rightK) clues35 := by decide +kernel
def clues36 := refs25 210 23 0x2e43038583804009706160e160e0f160e0d038003410000610161c1c120300008200004105804585838383838381000030816160101003241000020812221c1c2c1c1e2e1e1a2a1a181828181e2e1e181a2a1a02020a2206161e0602121a021c1c2c1c2c1c1c2c1c1c2c2c2c2c2c31000582070585898484888606060602800020a020a181818181c1c1c080005820b0181838080828a0a0a0a02800020a181828182c1c1c281818282828282c2c2c10
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso129 (grid leftK36 rightK) clues36 := by decide +kernel
def clues37 := refs25 210 21 0xb50e0002838031c142444303050300a000507006482003441001721800050701010501018033c1401522812221e181e2e1e2e1e1a2a1a1a181a2a1e2e1e1a1a2a1a02020a2206161e0602121a02220005820585858985858984848884848488834000208020a18181818180600058201818381818183808082808082808340002081818281828181828181828282828280e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso129 (grid leftK37 rightK) clues37 := by decide +kernel
def clues38 := refs25 210 26 0x54345454242414440c2c5c2c042454241e0009050911170c0c0c0f17170d151515060001c1801860e1616181803001584808280400120a0a000061838181838600c0002120001040d150d01010511030b0f0301090d010c0c0c0c0c098002c1024443c503c503c5c3c3454343450341c000b040b0b14130b0b130909110909141106800ac24041402000706030314140303070101050101058000424000208282828282804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso129 (grid leftK38 rightK) clues38 := by decide +kernel
def clues39 := refs25 210 26 0x3438542c2c1c4c0c2c5c2c042454241c0005070e170e0e15020002418383824040009060b0b0e0e09020008c340c3838380404140c002b060e0e0e0e0303070300004240002081e2c1a2a1a06060e2606161e0602121a021c1c1c1c1c150010828b0b0484888b0b0b0b078b078b0b0683800120c1616262c12040016840002c18585858040600070616161616030316010380004240002082c2c2c2c2c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso129 (grid leftK39 rightK) clues39 := by decide +kernel
def clues40 := refs25 210 23 0x2e43038583804000706003e84848700400121200cb08005f84808b0b00800121200cb0700558987868a8681818389818587818084868083c00120a161212221c1c2c1c1e2e1e1a2a1a1a0e00048285870707058589848488848280002080602020a1c1c1c1c1c08000482818b0b0b018183808082808280002081c1c2c1c2c1c1c2c1c1c2c2c2c2c2c0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso129 (grid leftK40 rightK) clues40 := by decide +kernel
def clues41 := refs25 210 20 0xf0e0f170f170f0d150d0d0d0d150f170f0f0d150d03030713030b0f0301090d0110003141824440200c3070b1300802b448040000c108030307030180004102c2c1c4c0c2c5c2c0424542438385838583838583838585858585834000d040b090911170e0e0e0f17170d1515150e0d0e0f17098002c102c2c38382c2c4c242444242416002b090303070e0303070101050101050e030307030101050a00004240002081c1c1c1c1c04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso129 (grid leftK41 rightK) clues41 := by decide +kernel
def clues42 := refs25 210 15 0x5858b0985858984848884848b0885858985848488878b078b078b87868a86868b068a878b8787868a868181838981858781808486808d40056120602020a030005820030c1c0c0c5858060001090000820985898985898984888888848888858989888488888b8b878b878b8b868a8a8a8a868a878b8b8a868a8a8884868881898b8980888a888b0b0b0b0b0e8005612020a0100058202018183818181838080828080828083800020808080808061608021208080808080d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso129 (grid leftK42 rightK) clues42 := by decide +kernel
def clues43 := refs25 210 14 0xce6a0808080808262e08222a0900548a0185858084848206020203820782820683c016e0812222e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e2e2a1a2a2a12120a2206162e1602122a2100058209860608860585858985858984848884848488848006e08020a01000582038606028606018183818181838080828080828084c00120818181818181618181208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso129 (grid leftK43 rightK) clues43 := by decide +kernel
def clues44 := refs25 210 11 0x985878981898b8980888a8882c015228000d040b13130b1313091111110911110b13070034414013e320c0c0c0c0a0c0c060004820585838981858b8580848a84830303030185830084c001a081c1c1c1c0616160212120c1c0c0c0e0c1e0a0a1a06060e0606060e02020a02020a0206060e0602020a0c0c0c0c0c262e0c222a1616162616162612122212121222161626161212222e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e57
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso129 (grid leftK44 rightK) clues44 := by decide +kernel
def clues45 := refs25 210 16 0x61838b868a8a8585838981c01562616000058880987070887010006e080602020a030057888387070287010000e0a12222e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e2e2a1a2a2a12120a2206162e1602122a121c1c1c1c1c161c1c2a00058200828202020209898b88888a858585898585898484888484848886400160812181818061616021212081808080e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece45 : Segment leftIds iso129 (grid leftK45 rightK) clues45 := by decide +kernel
def clues46 := refs25 210 13 0x22121a2206262e2602222a220b00538a898589898589898488888884888885898988848884c018e0a220000508c068206820387878286820018e0a12222e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e2e2a1a2a2a12120a2206162e1602122a12121202122600058200828882020209898b88888a8585858985858984848884848488864001608121218180616160212120a1808080e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece46 : Segment leftIds iso129 (grid leftK46 rightK) clues46 := by decide +kernel
def clues47 := refs25 210 9 0x2e2e1e2e1e2e2e1a2a2a2a2a1a2a1e2e2e2a1a2a2a12120a2206162e1602122a122000528b0888860889898b8881c013a3412221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a02020a2206161e0602121a02121218120616160212120a0a0a18300005820082880a080808098b88088a858585898585898484888484848886400160828282828061606021202202020200e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece47 : Segment leftIds iso129 (grid leftK47 rightK) clues47 := by decide +kernel
def clues48 := refs25 210 11 0x280828a838587838284868282c00fe52000104001b8204888787878b878b87868a868686868a878b8786868a86808082888185878180848680880808080185880084880808080803880802880803818383838183828082828082828381838282808292c0016082628282228161616261616261212221212122212001b82008280400160828282828062828022828282828280e281e0a281a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece48 : Segment leftIds iso129 (grid leftK48 rightK) clues48 := by decide +kernel
def clues49 := refs25 210 7 0x1818389818587818084868082c00fe520e1e0a0a1a06060e0606060e02020a02020a0206060e0602020a242c242424262e22222a2300648209090908890585858985858984848884848488858589858484888787878b878b87868a868686868a878b8787868a868381838b83858783828486828b0b0b0b018581808480910006e0824242424061624021224242424240e24240a24240e060e0e0e060e0a020a0a020a0a0e060e0e0a020a28
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece49 : Segment leftIds iso129 (grid leftK49 rightK) clues49 := by decide +kernel
def clues50 := refs25 210 16 0x618387868a868181838981c0156261600005689098b0b008006e080602020a030057888b0b038b07828b018000e0812221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a02020a2206161e0602121a022c2c2c2c062c2c290005820082880a080809898b88888a8585858985858984848884848488864001608022828280616060212020a2020200e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece50 : Segment leftIds iso129 (grid leftK50 rightK) clues50 := by decide +kernel
def clues51 := refs25 210 11 0x280828a838587838284868282c00f6560e060e0e0e060e0a020a0a020a0a0e060e0a0a020a2a20202a2e262e2a1c0063828800001821012221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a02020a2206161e0602121a020202021226000582008288888a0889898b88888a8585858985858984848884848488864001608020202280616060212020a0a0a1a0e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece51 : Segment leftIds iso129 (grid leftK51 rightK) clues51 := by decide +kernel
def clues52 := refs25 105 5 0x12221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a02020a2206161e0602121a02220005820082888a080809898b88888a8585858985858984848884848488864001608020228280616060212020a200a200e0e1e0a0a1a06060e0606060e02020a02020a0221
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece52 : Segment leftIds iso129 (grid leftK52 rightK) clues52 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 129 2 leftIds iso129 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44 ++ clues45 ++ clues46 ++ clues47 ++ clues48 ++ clues49 ++ clues50 ++ clues51 ++ clues52) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 129 2 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44 ++ leftK45 ++ leftK46 ++ leftK47 ++ leftK48 ++ leftK49 ++ leftK50 ++ leftK51 ++ leftK52) rightK := by
    rw [menu,if_neg (by decide),if_pos (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44) piece45) piece46) piece47) piece48) piece49) piece50) piece51) piece52)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route129 : RoutedChart 129 2 :=
  completeChart _ _ _ _ _ (by decide) pass129 gridOK
end Q6TwoAxis.Mid25.D129
namespace Q6TwoAxis.Mid25
def idsA : List Nat := [142639262, 142639390, 142641182, 142647326, 176193566, 411074590, 142639514, 142647578, 142655770, 142704922, 143163674, 144736538, 146833690, 411074842, 142705048, 142713112, 411140376, 545292574, 545294366, 545300510, 545308702, 578846750, 612401182, 813727774, 545292686, 545300750, 545308942, 545358094, 545816846, 547389710, 549486862, 578846990, 612401422, 813728014, 545294618, 545308954, 545358106, 545816858, 549486874, 612401434, 813728026, 545358218, 545360138, 545374474, 612466954, 813793546, 545358108, 545816860, 547389724, 549486876, 578847004, 612401436, 813728028, 545358220, 545360140, 545366284, 545374476, 578912524, 813793548, 545358232, 545360152, 612466968, 1610645790, 1610711070, 1644199966, 1879080990, 1610719246, 1879146510, 1610711322, 1611170074, 1614840090, 1610713114, 1677819930, 1611235608, 679510294, 679575828]
def tsA : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1530900663897394314649119918822676262572675626300905728, 1530900663896854780491091933540684445636097935799656704, 1530900286736041144156930112313408888378436290999556352, 1530900286735861299437587450552744949399577060832502016, 1530804487568174846533248043246226578850134311142214144, 1530804487567815157094562719724898700892415850808019456, 1530804204697429735743119681005271956672743654916918016, 1530804204696800279225420364842948170246736349332147200, 1530803827536076565250929874496004582478504319615568640, 1530803827535806798171915881855008674010215474364992512, 1530611569168245688721247567611417967050270368374217216, 1530611569167706154563219582329426150113692677872968192, 1530611474877997318457871446864433092991140149632455424, 1530611474877367861940172130702109306565132844047684608, 1530610909135967562719586737100532031699781146680517376, 1530610909135877640359915406220200062210351531596995584, 1530225732368027683658561292820472865492824022503856640, 1530225732367847838939218631059808926513964792336802304, 1530225638077779313395185172073487991433693803762094848, 1530225638077509546316171179432492082965404958511518720, 1530225449497102728149090268818854304336574136111506176, 1530225449497012805789418937938522334847144521027984384, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529450852890514538049933899462179296013154572290267168, 1529450852889975003891905914180187479076576881789018144, 1529450475729161367557744092952911921818915236988917792, 1529450475728981522838401431192247982840056006821863456, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1529306164090567669690933542736072837163256615214286944, 1529306164089893251993398561133583065992534502087755904, 1529305786929214499198743736226805462969017279912937568, 1529305786928899770939894078145643569756013627120601216, 1529113575706507807800749489715711284570348438042466368, 1529113575705968273642721504433719467633770747541217344, 1529113434271135252405685308595233973481653109929824352, 1529113434270460834708150326992744202310930996803293312, 1529112868529105496667400598831332912190294106977886304, 1529112868528970613127893602510834957956149684352604288, 1528727738906289802738063214924766183012902092172105792, 1528727738906109958018720553164102244034042862005051456, 1528727597470917247342999033804288871924206764059463776, 1528727597470602519084149375723126978711203111267127424, 1528727408890240662096904130549655184827087096408875104, 1528727408890105778557397134229157230592942673783593088, 1526455054547535516735689985164735679171571149110297120, 1526455054547175827297004661643407801213852688776102432, 1526454771676790405945561622923781056994180492885000992, 1526454771676160949427862306761457270568173187300230176, 1526454394515437235453371816414513682799941157583651616, 1526454394515167468374357823773517774331652312333075488, 1526406872092677412414377926629525963251170272789184832, 1526406872092317722975692603108198085293451812454990144, 1526406542076808116492561504015078904044214507193008480, 1526406542076133698795026522412589132873492394066477440, 1526406164915454946000371697505811529849975171891659104, 1526406164915140217741522039424649636636971519099322752, 1526117494492783675696377213177313045551374358637200192, 1526117494492154219178677897014989259125367053052429376, 1526117447347659490564689152803820608521809249266319968, 1526117447346985072867154171201330837351087136139788928, 1526116787315291442203356991412602703681890412489098336, 1526116787315246481023521325972436718937175604947338112, 1525731657692565670633690938386367943993928012766839616, 1525731657692295903554676945745372035525639167516263488, 1525731610547441485502002878012875506964362903395959392, 1525731610547126757243153219931713613751359250603623040, 1525731327676426607632860523130924976318683401920087136, 1525731327676381646453024857690758991573968594378326912, 1520462892120087252526945432087939201133622990299732512, 1520462892119547718368917446805947384197045299798483488, 1520462797829838882263569311340954327074492771557970720, 1520462797829209425745869995178630540648485465973199904, 1520462232087809126525284601577053265783133768606032672, 1520462232087719204165613270696721296293704153522510880, 1520414709665229148205633373552729485213222113978620224, 1520414709664689614047605388270737668276644423477371200, 1520414568229856592810569192432252174124526785865978208, 1520414568229182175113034210829762402953804672739447168, 1520414002487826837072284482668351112833167782914040160, 1520414002487691953532777486347853158599023360288758144, 1520318250465264569299633135735325179313290142594632512, 1520318250464635112781933819573001392887282837009861696, 1520318203320140384167945075361832742283725033223752288, 1520318203319465966470410093759342971113002920097221248, 1520317543287772335806612913970614837443806196446530656, 1520317543287727374626777248530448852699091388904770432, 1519739495264937561705603723548907526977120623789220672, 1519739495264847639345932392668575557487691008705698880, 1519739448119813376573915663175415089947555514418340448, 1519739448119678493034408666854917135713411091793058432, 1519739353829475083950868211548098246398995680593056864, 1519739353829430122771032546107932261654280873051296640, 1508478567264831034670771002413018367100008212344150560, 1508478567264651189951428340652354428121148982177096224, 1508478472974582664407394881666033493040877993602388768, 1508478472974312897328380889025037584572589148351812640, 1508478284393906079161299978411399805943758325951800096, 1508478284393816156801628647531067836454328710868278304, 1508430384809972930349458943877808651179607336023038272, 1508430384809793085630116282117144712200748105855983936, 1508430243374600374954394762757331340090912007910396256, 1508430243374285646695545104676169446877908355118059904, 1508430054793923789708299859502697652993792340259807584, 1508430054793788906168792863182199698759647917634525568, 1508333925610008351443458706060404345279675364639050560, 1508333925609738584364444713419408436811386519388474432, 1508333878464884166311770645686911908250110255268170336, 1508333878464569438052920987605750015037106602475833984, 1508333595593869288442628290804961377604430753792298080, 1508333595593824327262792625364795392859715946250537856, 1508141007209899348912115568664931794500952191703999296, 1508141007209809426552444237784599825011522576620477504, 1508140960064775163780427508291439357471387082333119072, 1508140960064640280240920511970941403237242659707837056, 1508140865774436871157380056664122513922827248507835488, 1508140865774391909977544391223956529178112440966075264, 1594688387997803182474866833663172927803058399269151, 1594688388357492621160190354991050885521518733234463, 1594876968494543709227108327632921046063495882774815, 1594876969034077867255093609624737982641186383765791, 1595254129847714201416914836900295240302831183665439, 1595254130027558920759576597564234219162061350691103, 1691053297714011825098983904082604768604811041491487, 1691053298073701263784307425410482726323271375456799, 1691336168459122615227346145037226945995467266755359, 1691336169088579132926662307361013372002772851264543, 1691713329812293107417152654304601140234802567645983, 1691713330082060186431145295300509608523647818189855, 1883971697643169637099459538891216568468753809431071, 1883971698182703795127444820883033505046444310422047, 1884065987891539900475580285876090627598972551189279, 1884065988520996418174896448199877053606278135698463, 1884631729921295638760290049777151918957975502611231, 1884631730011217998431620930109121408387590586129439, 2269808497861174699785734329836318125915099679103519, 2269808498041019419128396090500257104774329846129183, 2269902788109544963161855076821192185045318420861727, 2269902788379312042175847717817100653334163671405599, 2270091368786130209256758331454879282164986071393055, 2270091368876052568928089211786848771594601154911263, 3044499394877579781660886194160139487324112409907263, 3044499395237269220346209715488017445042572743872575, 3044687975374320308413127688129887605584549893412927, 3044687975913854466441112970121704542162240394403903, 3045065136727490800602934197397261799823885194303551, 3045065136907335519945595958061200778683115361329215, 3189046759451892745597061799789287248526741373241439, 3189046759811582184282385321117165206245201707206751, 3189376775321188667413484414236346455482506969385087, 3189376775995606364948466016726117626204620095654047, 3189753936674359159603290923503720649721842270275711, 3189753936989087418452949004665613862725495062579359, 3381965159381050557597537434597899048390684141181023, 3381965159920584715625522716589715984968374642171999, 3382106594753605952661718555075210137086012253819007, 3382106595428023650196700157564981307808125380087967, 3382672336783361690946428318976271428445015205240959, 3382672336918245230453424639474225662589437830518943, 3767801959599055620283812225543000605837030010853471, 3767801959778900339626473986206939584696260177879135, 3767943394971611015347993346020311694532358123491455, 3767943395286339274197651427182204907536010915795103, 3768131975648196261442896600653998791652025774022783, 3768131975783079800949892921151953025796448399300767, 6040486318353341622657041985573504447167973073404479, 6040486318713031061342365506901382404886433407369791, 6040769189098452412785404226528126624558629298668351, 6040769189727908930484720388851913050565934883177535, 6041146350451622904975210735795500818797964599558975, 6041146350721389983989203376791409287086809850102847, 6088668773211445943969100520783220367568849394516319, 6088668773571135382654424042111098325287309728481631, 6088998789080741865785523135230279574524614990659967, 6088998789755159563320504737720050745246728116928927, 6089375950433912357975329644497653768763950291550591, 6089375950748640616824987725659546981767603083854239, 6378046373105182661969813972996138067364763546436447, 6378046373734639179669130135319924493372069130945631, 6378093518229367793657874346488575096929872917316223, 6378093518903785491192855948978346267651986043585183, 6378753550597416154990035737706479936848709694014591, 6378753550642377334825701177872464681563517235774367, 6763883173323187724656088763941239624811109416108895, 6763883173592954803670081404937148093099954666652767, 6763930318447372856344149137433676654376218786988671, 6763930318762101115193807218595569867379871579292319, 6764213189462250725486504019384207300055720262796415, 6764213189507211905322169459550192044770527804556191, 12032648745801605831401595062369982485116131883883071, 12032648746341139989429580344361799421693822384874047, 12032743036049976094777715809354856544246350625641279, 12032743036679432612477031971678642970253656210150463, 12033308778079731833062425573255917835605353577063231, 12033308778169654192733756453587887325034968660581439, 12080831200659710152713653597579698405517008204994911, 12080831201199244310741638879571515342094698705985887, 12080972636032265547777834718057009494212336317632895, 12080972636706683245312816320546780664934449443901855, 12081538378062021286062544481958070785571339269054847, 12081538378196904825569540802456025019715761894332831, 12177290400624289058713891414984004305448979588975455, 12177290401253745576413207577307790731456285173484639, 12177337545748474190401951788476441335014088959855231, 12177337546422891887936933390966212505736202086124191, 12177997578116522551734113179694346174932925736553599, 12177997578161483731569778619860330919647733278313375, 12756045600951296652743303601401656641618498393613151, 12756045601041219012414634481733626131048113477131359, 12756092746075481784431363974894093671183607764492927, 12756092746210365323938360295392047905328030389770911, 12756187036413774407478815602210937219743441589769343, 12756187036458735587314481042376921964458249131529119, 24016973601057823687576024737290816518730909838547519, 24016973601237668406918686497954755497590140005573183, 24017067891306193950952145484275690577861128580305727, 24017067891575961029966138125271599046149973830849599, 24017256471982779197047048738909377674980796230837055, 24017256472072701556718379619241347164410411314355263, 24065156055915928008888083272500532439131786159659359, 24065156056095772728230745033164471417991016326685023, 24065297491288483403952264392977843527827114272297343, 24065297491603211662801922474139736740830767064600991, 24065486071965068650047167647611530624946781922828671, 24065486072099952189554163968109484859091204548106655, 24161615255880506914888321089904838339063757543639903, 24161615256150273993902313730900746807352602794183775, 24161662401004692046576381463397275368628866914519679, 24161662401319420305426039544559168581632519706823327, 24161945272019569915718736345347806014308368390327423, 24161945272064531095554401785513790759023175932087199, 24354533655989509446231458485377389117786930478605151, 24354533656079431805902789365709358607216545562123359, 24354580801113694577919518858869826147352039849484927, 24354580801248578117426515179367780381496462474762911, 24354675091451987200966970486186669695911873674761343, 24354675091496948380802635926352654440626681216521119]
open Stabilizer
def rhs : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 8], [1, 2, 4, 11], [1, 2, 4, 13], [1, 2, 4, 14], [1, 2, 4, 16], [1, 2, 4, 19], [1, 2, 4, 21], [1, 2, 4, 22], [1, 2, 4, 25], [1, 2, 4, 26], [1, 2, 4, 28], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 13], [1, 2, 8, 14], [1, 2, 8, 16], [1, 2, 8, 19], [1, 2, 8, 21], [1, 2, 8, 22], [1, 2, 8, 25], [1, 2, 8, 26], [1, 2, 8, 28], [1, 2, 11, 16], [1, 2, 13, 16], [1, 2, 14, 16], [1, 2, 16, 19], [1, 2, 16, 21], [1, 2, 16, 22], [1, 2, 16, 25], [1, 2, 16, 26], [1, 2, 16, 28], [1, 4, 7, 8], [1, 4, 7, 16], [1, 4, 8, 11], [1, 4, 8, 13], [1, 4, 8, 14], [1, 4, 8, 16], [1, 4, 8, 19], [1, 4, 8, 21], [1, 4, 8, 22], [1, 4, 8, 25], [1, 4, 8, 26], [1, 4, 8, 28], [1, 4, 11, 16], [1, 4, 13, 16], [1, 4, 14, 16], [1, 4, 16, 19], [1, 4, 16, 21], [1, 4, 16, 22], [1, 4, 16, 25], [1, 4, 16, 26], [1, 4, 16, 28], [1, 7, 8, 16], [1, 8, 11, 16], [1, 8, 13, 16], [1, 8, 14, 16], [1, 8, 16, 19], [1, 8, 16, 21], [1, 8, 16, 22], [1, 8, 16, 25], [1, 8, 16, 26], [1, 8, 16, 28], [2, 4, 7, 8], [2, 4, 7, 16], [2, 4, 8, 11], [2, 4, 8, 13], [2, 4, 8, 14], [2, 4, 8, 16], [2, 4, 8, 19], [2, 4, 8, 21], [2, 4, 8, 22], [2, 4, 8, 25], [2, 4, 8, 26], [2, 4, 8, 28], [2, 4, 11, 16], [2, 4, 13, 16], [2, 4, 14, 16], [2, 4, 16, 19], [2, 4, 16, 21], [2, 4, 16, 22], [2, 4, 16, 25], [2, 4, 16, 26], [2, 4, 16, 28], [2, 7, 8, 16], [2, 8, 11, 16], [2, 8, 13, 16], [2, 8, 14, 16], [2, 8, 16, 19], [2, 8, 16, 21], [2, 8, 16, 22], [2, 8, 16, 25], [2, 8, 16, 26], [2, 8, 16, 28], [4, 7, 8, 16], [4, 8, 11, 16], [4, 8, 13, 16], [4, 8, 14, 16], [4, 8, 16, 19], [4, 8, 16, 21], [4, 8, 16, 22], [4, 8, 16, 25], [4, 8, 16, 26], [4, 8, 16, 28]]
def L0 : List (List N) := [[3, 15, 23, 27], [3, 15, 23, 29], [3, 15, 23, 30], [3, 15, 27, 29], [3, 15, 27, 30], [3, 15, 29, 30], [3, 23, 27, 29], [3, 23, 27, 30], [3, 23, 29, 30], [3, 27, 29, 30], [5, 15, 23, 27], [5, 15, 23, 29], [5, 15, 23, 30], [5, 15, 27, 29], [5, 15, 27, 30]]
def L1 : List (List N) := [[5, 15, 29, 30], [5, 23, 27, 29], [5, 23, 27, 30], [5, 23, 29, 30], [5, 27, 29, 30], [6, 15, 23, 27], [6, 15, 23, 29], [6, 15, 23, 30], [6, 15, 27, 29], [6, 15, 27, 30], [6, 15, 29, 30], [6, 23, 27, 29], [6, 23, 27, 30], [6, 23, 29, 30], [6, 27, 29, 30]]
def L2 : List (List N) := [[9, 15, 23, 27], [9, 15, 23, 29], [9, 15, 23, 30], [9, 15, 27, 29], [9, 15, 27, 30], [9, 15, 29, 30], [9, 23, 27, 29], [9, 23, 27, 30], [9, 23, 29, 30], [9, 27, 29, 30], [10, 15, 23, 27], [10, 15, 23, 29], [10, 15, 23, 30], [10, 15, 27, 29], [10, 15, 27, 30]]
def L3 : List (List N) := [[10, 15, 29, 30], [10, 23, 27, 29], [10, 23, 27, 30], [10, 23, 29, 30], [10, 27, 29, 30], [12, 15, 23, 27], [12, 15, 23, 29], [12, 15, 23, 30], [12, 15, 27, 29], [12, 15, 27, 30], [12, 15, 29, 30], [12, 23, 27, 29], [12, 23, 27, 30], [12, 23, 29, 30], [12, 27, 29, 30]]
def L4 : List (List N) := [[15, 17, 23, 27], [15, 17, 23, 29], [15, 17, 23, 30], [15, 17, 27, 29], [15, 17, 27, 30], [15, 17, 29, 30], [15, 18, 23, 27], [15, 18, 23, 29], [15, 18, 23, 30], [15, 18, 27, 29], [15, 18, 27, 30], [15, 18, 29, 30], [15, 20, 23, 27], [15, 20, 23, 29], [15, 20, 23, 30]]
def L5 : List (List N) := [[15, 20, 27, 29], [15, 20, 27, 30], [15, 20, 29, 30], [15, 23, 24, 27], [15, 23, 24, 29], [15, 23, 24, 30], [15, 23, 27, 29], [15, 23, 27, 30], [15, 23, 29, 30], [15, 24, 27, 29], [15, 24, 27, 30], [15, 24, 29, 30], [15, 27, 29, 30], [17, 23, 27, 29], [17, 23, 27, 30]]
def L6 : List (List N) := [[17, 23, 29, 30], [17, 27, 29, 30], [18, 23, 27, 29], [18, 23, 27, 30], [18, 23, 29, 30], [18, 27, 29, 30], [20, 23, 27, 29], [20, 23, 27, 30], [20, 23, 29, 30], [20, 27, 29, 30], [23, 24, 27, 29], [23, 24, 27, 30], [23, 24, 29, 30], [23, 27, 29, 30], [24, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem LHS : pool 2147483649 false 4 = (L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem RHS : pool 2147483649 true 4 = rhs := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem mapsOK : tsA.all (fun t => decide (Rule 2147483649 t)) := by decide +kernel
def productA (l : List (List N)) := l.flatMap fun r => rhs.map (r ++ ·)
def blockA (l : List (List N)) := ∀ r ∈ l, ∃ H ∈ idsA, ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧ (∀ i : N, (2147483649 : Nat).testBit i.val = (2147483649 : Nat).testBit (F i).val) ∧ (∀ i : N, H.testBit i.val = true ↔ F i ∈ r)
def TestA (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM idsA tsA a.1 a.2)
instance (l : List (List N)) (refs : List Nat) : Decidable (TestA l refs) := by unfold TestA; infer_instance
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem blockOK (all : List (List N)) (refs : List Nat) (cert : TestA all refs) : blockA all := by
  intro l hl
  have auth := mapsOK
  obtain ⟨len,good⟩ := cert
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < (all.zip refs).length := by
    simpa only [List.length_zip,←len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change rowM idsA tsA all[i] refs[i] = true at h
  unfold rowM at h
  split at h
  next => contradiction
  next t ht =>
    obtain ⟨G,look,iso,port⟩ := Stabilizer.sound 2147483649 t (of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)))
    refine ⟨_,List.contains_iff_mem.mp h,G.symm,?_,?_,Stabilizer.image t G look _⟩
    · intro a b
      simpa only [G.apply_symm_apply] using iso (G.symm a) (G.symm b)
    · intro a
      simpa only [G.apply_symm_apply] using port (G.symm a)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R0 : List Nat := [0, 0, 0, 0, 24, 1, 1, 1, 25, 0, 24, 0, 2, 3, 2, 2, 26, 4, 4, 2, 26, 4, 28, 2, 5, 3, 27, 3, 3, 27, 5, 29, 3, 0, 1, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 1, 1, 3, 1, 1, 3, 3, 1, 4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 24, 25, 26, 24, 24, 24, 24, 24, 24, 26, 26, 24, 25, 25, 25, 27, 25, 25, 27, 27, 25, 28, 28, 28, 28, 29, 29, 29, 28, 28, 28, 0, 2, 0, 24, 3, 1, 25, 4, 28, 0, 232, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 237, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 236, 1, 1, 1, 1, 1, 233, 232, 0, 227, 0, 0, 0, 220, 0, 217, 0, 0, 1, 221, 1, 1, 226, 1, 216, 1, 1, 0, 0, 219, 0, 1, 218, 1, 216, 0, 0, 185, 184, 189, 179, 161, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 188, 178, 160, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 162, 0, 0, 0, 173, 131, 1, 172, 130, 168, 0, 148, 190, 24, 24, 24, 24, 25, 25, 25, 25, 24, 24, 24, 24, 25, 213, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 212, 25, 25, 25, 25, 25, 209, 208, 231, 203, 155, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 230, 202, 154, 25, 25, 25, 24, 24, 24, 24, 25, 25, 25, 222, 24, 24, 191, 190, 24, 24, 167, 24, 24, 24, 142, 24, 139, 24, 25, 25, 143, 25, 25, 166, 25, 138, 25, 24, 24, 24, 141, 25, 25, 140, 24, 138, 24, 24, 24, 173, 131, 25, 172, 130, 24, 126, 124, 239, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 229, 2, 2, 4, 4, 2, 2, 4, 4, 2, 4, 4, 4, 234, 4, 4, 4, 4, 4, 2, 2, 231, 225, 2, 2, 2, 220, 2, 217, 2, 2, 2, 221, 2, 4, 218, 2, 216, 4, 2, 4, 229, 219, 4, 4, 218, 4, 223, 4, 4, 191, 2, 183, 177, 159, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 164, 4, 4, 2, 4, 181, 4, 4, 186, 4, 4, 175, 157, 4, 2, 2, 171, 129, 4, 170, 2, 169, 127, 145, 215, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 187, 26, 26, 28, 28, 26, 26, 28, 28, 26, 28, 28, 28, 210, 28, 28, 28, 28, 28, 233, 26, 207, 201, 153, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 224, 26, 28, 28, 26, 28, 205, 28, 28, 228, 28, 28, 199, 151, 28, 26, 26, 189, 26, 165, 26, 26, 26, 142, 26, 139, 26, 26, 26, 143, 28, 26, 140, 28, 138, 26, 28, 187, 28, 141, 28, 28, 140, 28, 163, 28, 26, 26, 171, 129, 28, 26, 128, 169, 127, 121, 185, 0, 213, 203, 161, 0, 212, 202, 160, 0, 24, 0, 215, 214, 183, 201, 159, 2, 210, 2, 26, 199, 157, 2, 211, 0, 24, 210, 224, 164, 222, 162, 0, 209, 208, 207, 177, 153, 0, 0, 196, 0, 193, 2, 147, 0, 197, 155, 230, 196, 154, 216, 0, 148, 2, 205, 195, 153, 228, 218, 2, 193, 151, 145, 185, 184, 183, 177, 153, 24, 24, 24, 136, 26, 133, 123, 24, 179, 137, 188, 178, 136, 24, 138, 124, 26, 181, 177, 135, 186, 26, 140, 175, 133, 121, 185, 183, 171, 129, 0, 172, 130, 169, 127, 123, 238, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 235, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 3, 228, 3, 3, 5, 5, 3, 3, 3, 5, 219, 3, 3, 3, 220, 3, 217, 5, 3, 3, 221, 3, 230, 224, 3, 216, 3, 3, 5, 5, 219, 5, 228, 218, 5, 222, 5, 5, 3, 190, 5, 3, 165, 3, 3, 3, 3, 5, 5, 3, 3, 3, 3, 182, 176, 158, 3, 3, 3, 5, 187, 5, 5, 180, 5, 5, 174, 156, 5, 3, 5, 171, 3, 3, 170, 128, 168, 126, 144, 214, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 27, 211, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 27, 27, 186, 27, 27, 29, 29, 27, 27, 232, 29, 225, 27, 27, 27, 27, 27, 29, 29, 27, 27, 27, 27, 206, 200, 152, 27, 27, 27, 29, 229, 29, 29, 204, 29, 29, 198, 150, 29, 27, 27, 29, 27, 141, 27, 27, 27, 142, 29, 139, 27, 27, 27, 143, 188, 27, 164, 27, 138, 27, 29, 29, 29, 141, 186, 29, 140, 29, 162, 29, 27, 29, 27, 129, 27, 170, 128, 168, 126, 120, 184, 1, 213, 203, 161, 1, 212, 202, 160, 1, 25, 1, 215, 214, 211, 225, 165, 3, 210, 1, 25, 223, 163, 1, 211, 3, 27, 182, 200, 158, 198, 156, 3, 209, 208, 231, 197, 155, 1, 1, 196, 154, 217, 1, 149, 1, 197, 1, 206, 176, 152, 192, 3, 146, 3, 229, 219, 3, 204, 194, 152, 192, 150, 144, 185, 184, 189, 179, 137, 25, 25, 178, 136, 25, 139, 125, 25, 25, 137, 182, 176, 152, 27, 132, 122, 27, 187, 27, 141, 180, 176, 134, 174, 132, 120, 184, 1, 173, 131, 182, 170, 128, 168, 126, 122, 214, 4, 213, 227, 167, 5, 212, 226, 166, 4, 28, 4, 215, 214, 181, 201, 159, 4, 210, 4, 28, 199, 157, 4, 211, 5, 29, 180, 200, 158, 198, 156, 5, 233, 232, 207, 195, 153, 4, 4, 220, 4, 193, 151, 147, 5, 221, 5, 206, 194, 152, 192, 150, 146, 4, 205, 195, 4, 204, 194, 5, 174, 150, 144, 191, 190, 183, 177, 135, 28, 28, 28, 142, 175, 133, 123, 29, 29, 143, 182, 176, 134, 174, 132, 122, 28, 181, 28, 135, 180, 29, 134, 174, 150, 120, 4, 181, 171, 129, 180, 170, 128, 168, 126, 120, 238, 6, 6, 6, 6, 7, 7, 7, 7, 6, 6, 6, 239, 238, 237, 6, 6, 6, 234, 6, 6, 223, 6, 6, 235, 7, 7, 236, 7, 7, 222, 7, 7, 6, 7, 6, 227, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 226, 7, 7, 7, 7, 6, 229, 6, 6, 228, 7, 7, 222, 6, 6, 191, 190, 189, 179, 167, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 188, 178, 166, 7, 7, 7, 6, 187, 6, 141, 186, 7, 140, 174, 162, 6, 6, 6, 6, 6, 7, 7, 7, 6, 6, 148, 6, 6, 6, 6, 30, 7, 7, 7, 31, 6, 6, 30, 6, 7, 6, 12, 6, 6, 6, 6, 6, 12, 6, 12, 7, 7, 7, 7, 13, 7, 13, 7, 13, 12, 13, 12, 12, 36, 18, 12, 18, 36, 18, 12, 42, 13, 19, 37, 13, 13, 37, 19, 13, 43, 18, 18, 18, 18, 19, 19, 19, 18, 18, 18, 30, 31, 30, 36, 30, 30, 30, 30, 30, 36, 30, 36, 31, 31, 31, 31, 37, 31, 37, 31, 37, 6, 6, 12, 30, 7, 13, 31, 18, 6, 42, 42, 42, 42, 42, 43, 43, 43, 42, 42, 42, 184, 30, 30, 30, 30, 31, 31, 31, 31, 30, 30, 30, 215, 214, 213, 225, 165, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 212, 224, 164, 31, 31, 31, 30, 31, 30, 203, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 202, 31, 31, 31, 31, 30, 30, 30, 30, 31, 31, 31, 216, 30, 30, 185, 184, 30, 30, 161, 30, 30, 30, 136, 30, 30, 125, 31, 31, 137, 31, 31, 160, 31, 31, 124, 30, 187, 30, 141, 186, 31, 140, 30, 138, 120, 30, 30, 30, 131, 31, 31, 130, 30, 30, 124, 233, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 231, 225, 12, 12, 234, 12, 12, 223, 12, 12, 235, 12, 12, 228, 18, 12, 222, 12, 18, 12, 18, 12, 219, 12, 18, 12, 18, 12, 18, 12, 18, 18, 18, 18, 18, 220, 18, 18, 18, 18, 18, 229, 219, 18, 228, 18, 18, 217, 18, 18, 185, 12, 183, 177, 153, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 18, 154, 18, 12, 18, 12, 181, 12, 135, 180, 18, 12, 175, 151, 121, 18, 18, 171, 18, 18, 172, 18, 169, 18, 147, 191, 6, 213, 203, 167, 6, 212, 202, 166, 6, 6, 30, 215, 214, 183, 201, 159, 6, 210, 6, 6, 199, 157, 12, 211, 6, 165, 210, 224, 164, 222, 162, 6, 209, 208, 207, 177, 153, 12, 12, 196, 36, 193, 12, 147, 6, 197, 30, 230, 196, 154, 216, 6, 148, 12, 205, 195, 159, 228, 218, 12, 199, 151, 145, 191, 190, 183, 177, 159, 30, 30, 30, 142, 36, 133, 123, 189, 30, 143, 188, 178, 142, 30, 138, 124, 191, 181, 177, 135, 186, 6, 140, 175, 133, 121, 36, 183, 171, 129, 36, 172, 130, 169, 127, 123]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B0 : blockA (productA L0) := blockOK _ R0 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R1 : List Nat := [209, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 239, 36, 207, 201, 159, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 230, 42, 36, 42, 36, 42, 36, 42, 36, 173, 36, 42, 36, 42, 36, 42, 36, 42, 42, 42, 42, 42, 196, 42, 42, 42, 42, 42, 42, 195, 42, 42, 218, 42, 193, 42, 145, 36, 36, 36, 179, 155, 36, 36, 36, 136, 36, 36, 125, 36, 36, 137, 36, 42, 130, 42, 36, 124, 36, 181, 36, 135, 36, 42, 134, 175, 127, 121, 42, 42, 173, 131, 42, 42, 130, 42, 42, 149, 232, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 229, 19, 13, 13, 234, 13, 13, 223, 13, 19, 235, 13, 13, 230, 224, 13, 222, 13, 13, 19, 13, 19, 221, 19, 19, 19, 19, 19, 19, 19, 19, 13, 19, 13, 13, 218, 13, 19, 13, 19, 19, 229, 19, 19, 228, 218, 19, 216, 19, 19, 13, 184, 13, 19, 155, 13, 13, 13, 13, 19, 13, 19, 13, 13, 13, 182, 176, 152, 13, 13, 13, 13, 181, 19, 13, 180, 13, 134, 174, 150, 120, 19, 19, 173, 19, 19, 170, 19, 168, 19, 146, 190, 7, 213, 203, 167, 7, 212, 202, 166, 7, 7, 31, 215, 214, 211, 225, 165, 7, 210, 7, 164, 223, 163, 7, 211, 7, 7, 182, 200, 158, 198, 156, 13, 209, 208, 231, 197, 155, 13, 7, 196, 31, 217, 7, 149, 13, 197, 37, 206, 176, 152, 192, 13, 146, 13, 229, 219, 13, 204, 194, 158, 198, 150, 144, 191, 190, 189, 179, 143, 31, 188, 31, 142, 31, 139, 125, 31, 31, 143, 182, 176, 158, 37, 132, 122, 190, 187, 7, 141, 180, 176, 134, 174, 132, 120, 37, 37, 173, 131, 182, 170, 128, 168, 126, 122, 208, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 238, 231, 43, 37, 37, 37, 37, 37, 43, 37, 43, 37, 37, 37, 206, 200, 158, 37, 37, 37, 43, 37, 43, 197, 43, 43, 43, 43, 43, 43, 43, 43, 37, 43, 37, 37, 172, 37, 43, 37, 43, 43, 43, 219, 43, 43, 194, 43, 192, 43, 144, 37, 37, 37, 43, 131, 37, 37, 37, 136, 43, 37, 125, 37, 37, 137, 37, 178, 154, 37, 37, 124, 37, 37, 43, 135, 180, 37, 134, 174, 126, 120, 43, 43, 43, 131, 43, 172, 130, 43, 43, 148, 208, 18, 237, 203, 161, 19, 236, 202, 160, 18, 18, 42, 239, 238, 205, 201, 159, 18, 234, 18, 18, 199, 157, 145, 235, 19, 19, 204, 200, 158, 198, 156, 144, 209, 208, 207, 171, 153, 18, 18, 196, 42, 193, 18, 147, 19, 197, 43, 206, 170, 152, 192, 19, 146, 18, 205, 195, 18, 204, 194, 19, 168, 150, 144, 185, 184, 183, 177, 129, 42, 42, 42, 136, 169, 133, 123, 43, 43, 137, 182, 176, 128, 168, 132, 122, 18, 181, 171, 135, 180, 170, 134, 174, 126, 120, 42, 42, 171, 129, 43, 170, 128, 168, 126, 144, 214, 48, 48, 48, 48, 49, 49, 49, 49, 48, 48, 48, 215, 214, 213, 48, 48, 48, 210, 48, 48, 48, 163, 48, 211, 49, 49, 212, 49, 49, 49, 162, 49, 233, 232, 231, 227, 155, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 230, 226, 154, 49, 49, 49, 48, 229, 219, 48, 228, 218, 49, 222, 150, 48, 48, 49, 48, 48, 167, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 166, 49, 49, 49, 48, 187, 48, 48, 186, 49, 49, 48, 162, 48, 48, 48, 48, 48, 49, 49, 49, 48, 48, 124, 208, 54, 54, 54, 54, 55, 55, 55, 55, 54, 54, 54, 239, 238, 237, 225, 165, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 236, 224, 164, 55, 55, 55, 209, 208, 54, 203, 54, 54, 54, 196, 54, 54, 54, 149, 55, 197, 55, 55, 202, 55, 55, 55, 148, 54, 229, 219, 54, 228, 218, 55, 216, 54, 144, 54, 55, 54, 54, 161, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 160, 55, 55, 55, 54, 54, 54, 54, 55, 55, 55, 54, 138, 54, 54, 54, 173, 54, 55, 172, 55, 54, 54, 148, 48, 48, 48, 54, 48, 49, 49, 55, 49, 48, 48, 54, 48, 49, 48, 48, 72, 48, 48, 48, 48, 48, 72, 72, 49, 49, 49, 49, 49, 73, 49, 73, 73, 54, 55, 54, 54, 78, 54, 54, 54, 54, 54, 78, 78, 55, 55, 55, 55, 55, 79, 55, 79, 79, 48, 48, 54, 72, 49, 55, 73, 48, 96, 102, 72, 73, 72, 78, 72, 96, 72, 78, 96, 72, 96, 102, 73, 79, 97, 73, 79, 73, 73, 97, 103, 96, 96, 96, 96, 97, 97, 97, 96, 96, 96, 102, 102, 102, 102, 103, 103, 103, 102, 102, 102, 233, 48, 237, 227, 161, 48, 236, 226, 160, 48, 48, 54, 239, 238, 207, 201, 159, 48, 234, 48, 48, 199, 157, 72, 235, 225, 48, 234, 224, 164, 222, 162, 48, 233, 232, 207, 201, 153, 54, 54, 220, 54, 193, 78, 147, 231, 221, 54, 230, 220, 154, 216, 54, 148, 233, 205, 195, 153, 228, 218, 48, 193, 151, 145, 185, 184, 183, 177, 153, 72, 72, 78, 136, 72, 133, 123, 48, 54, 137, 188, 178, 136, 48, 138, 124, 72, 181, 201, 135, 186, 72, 140, 175, 157, 121, 78, 207, 171, 129, 78, 172, 130, 169, 127, 147, 191, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 189, 72, 165, 72, 210, 72, 72, 72, 163, 72, 211, 72, 72, 186, 72, 96, 72, 162, 96, 209, 72, 207, 177, 153, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 178, 96, 72, 96, 96, 72, 205, 195, 72, 204, 72, 96, 175, 151, 145, 72, 96, 72, 72, 141, 96, 72, 72, 96, 72, 96, 96, 96, 96, 96, 96, 96, 142, 96, 96, 96, 96, 187, 96, 141, 186, 96, 96, 96, 139, 96, 96, 96, 96, 129, 96, 96, 130, 96, 127, 123, 185, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 215, 78, 183, 201, 159, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 188, 78, 102, 78, 102, 102, 78, 78, 78, 179, 155, 78, 78, 196, 78, 78, 78, 149, 78, 197, 78, 78, 172, 102, 78, 102, 148, 78, 205, 195, 78, 78, 194, 102, 169, 151, 145, 78, 102, 78, 78, 131, 102, 78, 78, 102, 78, 102, 102, 102, 102, 102, 102, 102, 136, 102, 102, 102, 102, 102, 102, 135, 102, 102, 140, 102, 133, 121, 102, 102, 173, 131, 102, 172, 102, 102, 102, 125, 232, 49, 237, 227, 161, 49, 236, 226, 160, 49, 49, 55, 239, 238, 235, 225, 165, 49, 234, 224, 49, 223, 163, 49, 235, 49, 49, 206, 200, 158, 198, 156, 73, 233, 232, 231, 221, 155, 55, 230, 220, 55, 217, 55, 149, 55, 221, 55, 206, 200, 152, 192, 79, 146, 232, 229, 219, 49, 204, 194, 152, 192, 150, 144, 185, 184, 189, 179, 137, 73, 49, 55, 136, 49, 139, 125, 73, 79, 137, 182, 176, 152, 73, 132, 122, 73, 187, 73, 141, 180, 200, 134, 174, 156, 120, 79, 79, 173, 131, 206, 170, 128, 168, 126, 146, 190, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 187, 73, 97, 73, 210, 73, 73, 73, 163, 97, 211, 73, 73, 188, 73, 164, 73, 162, 73, 73, 208, 73, 179, 97, 73, 73, 73, 73, 73, 97, 97, 73, 73, 73, 206, 176, 152, 73, 73, 73, 73, 205, 73, 97, 204, 194, 73, 174, 150, 144, 97, 73, 97, 97, 143, 97, 97, 97, 97, 97, 97, 97, 73, 73, 97, 73, 73, 140, 73, 97, 97, 97, 187, 97, 97, 186, 97, 140, 97, 138, 97, 97, 97, 97, 131, 97, 97, 128, 97, 126, 122, 184, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 214, 189, 79, 103, 79, 79, 79, 79, 79, 103, 103, 79, 79, 79, 182, 200, 158, 79, 79, 79, 79, 79, 79, 173, 103, 79, 79, 196, 79, 79, 103, 149, 79, 197, 79, 79, 178, 154, 79, 79, 148, 79, 79, 195, 103, 204, 194, 79, 168, 150, 144, 103, 79, 103, 103, 137, 103, 103, 103, 103, 103, 103, 103, 79, 79, 103, 79, 79, 130, 79, 103, 103, 103, 103, 103, 141, 103, 103, 134, 103, 132, 120, 103, 103, 173, 103, 103, 172, 130, 103, 103, 124, 184, 96, 213, 203, 161, 97, 212, 202, 160, 96, 96, 102, 215, 214, 181, 201, 159, 96, 210, 96, 96, 199, 157, 121, 211, 97, 97, 180, 200, 158, 198, 156, 120, 209, 208, 207, 171, 153, 102, 102, 196, 102, 193, 127, 147, 103, 197, 103, 206, 170, 152, 192, 126, 146, 96, 205, 195, 129, 204, 194, 128, 168, 150, 144, 185, 184, 183, 177, 129, 96, 96, 102, 136, 96, 133, 123, 97, 103, 137, 182, 176, 128, 97, 132, 122, 96, 181, 96, 135, 180, 97, 134, 174, 126, 120, 102, 102, 171, 129, 103, 170, 128, 168, 126, 120]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B1 : blockA (productA L1) := blockOK _ R1 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R2 : List Nat := [239, 8, 237, 8, 8, 8, 236, 226, 8, 8, 8, 8, 8, 238, 235, 8, 8, 10, 10, 8, 8, 10, 10, 8, 235, 10, 10, 234, 224, 10, 10, 10, 10, 8, 232, 8, 225, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 230, 224, 8, 10, 10, 8, 10, 10, 10, 10, 10, 10, 10, 223, 10, 10, 191, 190, 189, 177, 165, 8, 8, 8, 8, 8, 8, 8, 8, 8, 143, 188, 176, 164, 10, 138, 8, 10, 187, 10, 10, 186, 10, 10, 175, 163, 10, 8, 8, 8, 8, 10, 8, 8, 10, 10, 145, 233, 14, 14, 227, 14, 14, 236, 226, 14, 14, 14, 14, 14, 238, 231, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 230, 224, 14, 20, 14, 20, 14, 232, 14, 221, 14, 20, 14, 20, 14, 20, 14, 20, 20, 221, 20, 230, 220, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 217, 20, 20, 185, 184, 183, 179, 155, 14, 14, 14, 14, 14, 14, 14, 14, 14, 137, 182, 178, 154, 20, 14, 124, 14, 14, 14, 14, 14, 20, 14, 20, 151, 20, 20, 20, 173, 20, 20, 172, 20, 169, 20, 149, 185, 8, 213, 203, 161, 8, 212, 202, 160, 8, 8, 14, 215, 214, 189, 201, 165, 8, 210, 8, 8, 199, 163, 32, 211, 8, 167, 212, 224, 164, 222, 162, 8, 209, 208, 207, 179, 155, 14, 14, 196, 14, 193, 38, 149, 14, 197, 161, 230, 202, 154, 216, 14, 148, 8, 205, 195, 32, 228, 218, 8, 193, 151, 145, 185, 184, 189, 179, 161, 32, 32, 38, 136, 32, 139, 125, 189, 179, 137, 188, 178, 136, 8, 138, 124, 191, 187, 32, 141, 186, 32, 140, 175, 139, 121, 185, 38, 173, 131, 38, 172, 130, 169, 127, 125, 8, 8, 8, 14, 8, 8, 8, 14, 8, 8, 8, 14, 8, 10, 8, 8, 32, 10, 10, 8, 8, 10, 34, 32, 10, 10, 10, 10, 16, 10, 16, 10, 16, 14, 20, 14, 14, 38, 20, 14, 20, 14, 20, 38, 44, 20, 20, 20, 22, 20, 20, 22, 22, 20, 16, 16, 22, 40, 16, 22, 16, 16, 40, 46, 32, 8, 32, 38, 32, 32, 32, 38, 32, 32, 32, 38, 8, 14, 32, 10, 20, 8, 16, 34, 44, 34, 34, 34, 34, 34, 40, 34, 40, 34, 40, 44, 44, 44, 44, 46, 44, 44, 46, 46, 44, 215, 32, 213, 227, 167, 32, 32, 32, 32, 32, 32, 32, 32, 34, 181, 32, 32, 34, 34, 32, 32, 34, 34, 32, 211, 34, 34, 210, 34, 34, 222, 162, 34, 32, 32, 32, 201, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 218, 32, 34, 34, 32, 34, 34, 34, 34, 34, 34, 34, 199, 34, 34, 32, 190, 183, 32, 159, 32, 32, 32, 32, 32, 133, 123, 32, 32, 143, 188, 32, 140, 34, 138, 122, 34, 181, 34, 135, 34, 34, 34, 34, 157, 121, 32, 32, 32, 129, 34, 32, 32, 34, 127, 121, 209, 38, 237, 203, 161, 38, 38, 38, 38, 38, 38, 38, 38, 38, 207, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 228, 44, 38, 44, 38, 44, 38, 44, 38, 171, 38, 44, 38, 44, 38, 44, 38, 44, 44, 197, 44, 44, 196, 44, 216, 44, 148, 44, 44, 44, 44, 44, 44, 44, 193, 44, 44, 38, 184, 38, 177, 153, 38, 38, 38, 38, 38, 133, 123, 38, 38, 137, 38, 178, 130, 44, 132, 124, 38, 38, 38, 135, 38, 44, 38, 44, 127, 121, 44, 44, 171, 129, 44, 44, 44, 44, 127, 147, 232, 16, 16, 22, 16, 16, 236, 226, 16, 16, 16, 22, 16, 238, 229, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 228, 224, 16, 222, 16, 16, 22, 232, 22, 219, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 230, 218, 22, 216, 22, 22, 16, 16, 22, 16, 16, 22, 16, 216, 16, 22, 16, 184, 16, 22, 153, 16, 16, 22, 16, 16, 16, 22, 16, 22, 16, 182, 176, 152, 16, 132, 122, 16, 181, 16, 16, 180, 16, 16, 174, 150, 16, 22, 22, 171, 22, 22, 170, 22, 168, 22, 144, 214, 10, 213, 227, 167, 10, 212, 226, 166, 10, 162, 10, 215, 214, 187, 201, 165, 10, 210, 10, 10, 199, 163, 34, 211, 10, 10, 180, 200, 158, 198, 156, 16, 233, 232, 207, 195, 153, 16, 10, 220, 10, 193, 34, 147, 16, 221, 16, 206, 200, 152, 192, 156, 146, 16, 205, 195, 40, 204, 194, 16, 174, 150, 144, 191, 190, 189, 177, 141, 34, 186, 34, 142, 34, 139, 123, 187, 10, 143, 182, 176, 134, 174, 132, 122, 34, 187, 34, 141, 180, 40, 134, 174, 156, 120, 40, 40, 171, 129, 180, 170, 128, 168, 126, 120, 208, 20, 237, 203, 161, 20, 236, 202, 160, 20, 20, 148, 239, 238, 205, 201, 159, 22, 234, 20, 20, 199, 157, 44, 235, 22, 22, 206, 200, 158, 198, 156, 146, 209, 208, 207, 173, 155, 20, 20, 196, 20, 193, 44, 149, 20, 197, 20, 206, 170, 152, 192, 22, 146, 22, 205, 195, 46, 204, 194, 22, 168, 150, 144, 185, 184, 183, 179, 131, 44, 44, 172, 136, 44, 133, 125, 20, 173, 137, 182, 176, 128, 168, 132, 122, 46, 181, 46, 135, 180, 170, 134, 174, 126, 120, 44, 44, 173, 131, 46, 170, 128, 168, 126, 146, 233, 40, 40, 46, 40, 40, 40, 46, 40, 40, 40, 46, 40, 40, 205, 40, 40, 40, 40, 40, 40, 40, 40, 40, 235, 40, 40, 204, 40, 40, 198, 156, 40, 46, 46, 46, 195, 46, 46, 46, 46, 46, 46, 46, 46, 46, 221, 46, 46, 194, 46, 192, 46, 146, 40, 40, 46, 40, 40, 46, 40, 169, 40, 46, 40, 40, 40, 46, 129, 40, 40, 46, 40, 40, 133, 123, 40, 46, 137, 182, 176, 128, 40, 132, 122, 40, 40, 40, 135, 40, 40, 40, 175, 151, 121, 46, 46, 46, 129, 46, 46, 46, 169, 127, 145, 215, 50, 213, 50, 50, 50, 212, 50, 166, 50, 50, 50, 50, 214, 211, 50, 50, 52, 52, 50, 50, 52, 52, 50, 211, 52, 52, 210, 52, 164, 52, 52, 52, 233, 232, 231, 225, 153, 50, 50, 50, 50, 50, 50, 50, 50, 221, 50, 230, 224, 152, 216, 52, 50, 52, 229, 52, 52, 228, 52, 52, 223, 151, 52, 50, 190, 50, 50, 165, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 188, 50, 164, 52, 52, 50, 52, 52, 52, 52, 52, 52, 52, 52, 163, 52, 50, 50, 50, 50, 52, 50, 50, 52, 52, 121, 209, 50, 237, 203, 161, 50, 236, 202, 160, 50, 50, 74, 239, 238, 231, 225, 159, 50, 234, 50, 50, 223, 157, 56, 235, 227, 50, 236, 224, 164, 222, 162, 50, 209, 208, 231, 203, 155, 56, 56, 196, 80, 217, 56, 149, 231, 197, 155, 230, 196, 154, 216, 50, 148, 233, 229, 219, 56, 228, 218, 56, 217, 151, 145, 185, 184, 183, 179, 155, 74, 74, 74, 136, 80, 133, 125, 74, 203, 137, 188, 178, 160, 74, 138, 124, 50, 181, 56, 135, 186, 50, 140, 175, 133, 121, 209, 80, 173, 131, 80, 172, 130, 169, 127, 149, 191, 74, 74, 74, 167, 74, 212, 74, 166, 74, 74, 74, 74, 214, 189, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 188, 74, 164, 74, 98, 98, 209, 208, 207, 179, 155, 74, 74, 74, 74, 74, 74, 74, 74, 197, 74, 206, 178, 154, 74, 98, 148, 74, 74, 74, 74, 74, 74, 98, 175, 98, 98, 74, 190, 74, 74, 143, 98, 74, 74, 98, 74, 98, 98, 98, 98, 143, 188, 98, 142, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 139, 98, 98, 98, 98, 131, 98, 98, 130, 98, 127, 125, 239, 56, 237, 227, 167, 56, 56, 56, 56, 56, 56, 56, 56, 58, 205, 56, 56, 58, 58, 56, 56, 58, 58, 56, 235, 58, 58, 234, 58, 58, 222, 162, 58, 56, 232, 207, 201, 56, 56, 56, 56, 56, 193, 56, 147, 56, 221, 56, 230, 218, 56, 216, 58, 146, 58, 205, 195, 58, 58, 58, 58, 199, 58, 145, 56, 56, 56, 56, 159, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 58, 56, 140, 58, 58, 56, 58, 58, 58, 58, 58, 58, 58, 58, 157, 58, 56, 56, 171, 56, 58, 56, 56, 169, 58, 145, 50, 50, 50, 50, 74, 50, 50, 50, 74, 50, 50, 74, 50, 52, 50, 56, 50, 52, 52, 50, 50, 58, 52, 56, 52, 52, 52, 52, 52, 76, 52, 76, 76, 56, 50, 56, 56, 80, 56, 56, 56, 80, 56, 56, 80, 50, 56, 74, 52, 50, 98, 58, 76, 104, 58, 58, 58, 58, 58, 58, 82, 58, 82, 82, 74, 98, 74, 80, 74, 98, 74, 74, 98, 80, 98, 104, 98, 98, 98, 100, 98, 98, 100, 100, 98, 76, 76, 82, 100, 76, 76, 100, 82, 76, 106, 104, 104, 104, 104, 106, 104, 104, 106, 106, 104]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B2 : blockA (productA L2) := blockOK _ R2 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R3 : List Nat := [185, 80, 213, 203, 161, 80, 80, 80, 80, 80, 80, 80, 80, 80, 183, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 186, 80, 104, 80, 104, 104, 80, 208, 80, 177, 153, 80, 80, 80, 80, 193, 80, 147, 80, 197, 80, 80, 172, 154, 192, 104, 148, 80, 80, 195, 80, 80, 80, 104, 169, 104, 145, 80, 104, 80, 80, 129, 104, 80, 80, 104, 80, 104, 104, 104, 104, 137, 104, 104, 136, 104, 138, 124, 104, 104, 104, 104, 104, 104, 104, 104, 133, 104, 104, 104, 171, 129, 104, 104, 104, 169, 104, 123, 238, 52, 237, 227, 167, 52, 236, 226, 166, 222, 52, 52, 239, 238, 229, 225, 159, 52, 234, 52, 52, 223, 157, 58, 235, 52, 52, 204, 200, 158, 198, 156, 76, 233, 232, 231, 219, 153, 58, 228, 220, 58, 217, 58, 147, 229, 221, 52, 206, 194, 152, 192, 150, 146, 58, 229, 219, 58, 204, 194, 82, 198, 150, 144, 191, 190, 183, 177, 135, 76, 52, 52, 142, 58, 133, 123, 76, 76, 143, 182, 176, 158, 198, 132, 122, 76, 181, 82, 135, 180, 76, 134, 174, 150, 120, 82, 82, 171, 129, 204, 170, 128, 168, 126, 144, 190, 76, 76, 76, 100, 76, 212, 76, 166, 76, 76, 100, 76, 214, 187, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 186, 76, 164, 76, 162, 76, 76, 208, 76, 177, 100, 76, 76, 76, 100, 76, 76, 100, 76, 76, 100, 206, 176, 152, 192, 76, 146, 76, 205, 76, 76, 204, 76, 76, 174, 150, 76, 100, 190, 100, 100, 141, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 188, 100, 140, 100, 138, 100, 76, 76, 76, 100, 76, 76, 100, 76, 138, 100, 100, 100, 100, 129, 100, 100, 128, 100, 126, 120, 184, 98, 213, 203, 161, 98, 212, 202, 160, 98, 98, 124, 215, 214, 181, 201, 159, 100, 210, 98, 98, 199, 157, 104, 211, 100, 100, 182, 200, 158, 198, 156, 122, 209, 208, 207, 173, 155, 104, 104, 196, 130, 193, 104, 149, 98, 197, 131, 206, 170, 152, 192, 126, 146, 106, 205, 195, 106, 204, 194, 128, 168, 150, 144, 185, 184, 183, 179, 131, 98, 98, 98, 136, 104, 133, 125, 98, 98, 137, 182, 176, 128, 100, 132, 122, 100, 181, 106, 135, 180, 100, 134, 174, 126, 120, 104, 104, 173, 131, 106, 170, 128, 168, 126, 122, 191, 82, 82, 82, 106, 82, 82, 82, 106, 82, 82, 106, 82, 82, 181, 82, 82, 82, 82, 82, 82, 82, 82, 82, 211, 82, 82, 180, 82, 82, 198, 156, 82, 82, 82, 82, 171, 106, 82, 82, 82, 106, 193, 82, 147, 82, 197, 106, 206, 170, 152, 192, 82, 146, 82, 82, 195, 82, 82, 82, 82, 175, 151, 145, 106, 106, 106, 106, 135, 106, 106, 106, 106, 106, 106, 106, 106, 106, 143, 106, 106, 134, 106, 132, 122, 82, 82, 82, 106, 82, 82, 106, 82, 127, 106, 106, 106, 171, 106, 106, 106, 106, 169, 127, 121, 215, 60, 213, 227, 167, 60, 212, 226, 166, 60, 84, 60, 215, 214, 213, 225, 165, 62, 210, 62, 86, 223, 163, 62, 211, 225, 165, 210, 224, 164, 222, 162, 60, 233, 232, 231, 225, 153, 60, 60, 220, 60, 217, 62, 147, 237, 221, 60, 230, 226, 154, 216, 60, 148, 239, 229, 219, 62, 228, 218, 62, 223, 151, 145, 191, 190, 189, 177, 165, 84, 84, 84, 142, 86, 139, 123, 213, 84, 143, 188, 178, 166, 84, 138, 124, 215, 187, 86, 141, 186, 86, 140, 175, 163, 121, 60, 62, 171, 129, 60, 172, 130, 169, 127, 123, 209, 60, 60, 203, 60, 60, 60, 202, 160, 60, 60, 60, 239, 238, 231, 225, 159, 60, 60, 60, 60, 60, 60, 60, 235, 60, 60, 230, 224, 158, 222, 60, 66, 60, 208, 60, 197, 60, 66, 60, 66, 60, 66, 60, 66, 66, 197, 66, 66, 196, 154, 66, 66, 66, 66, 66, 219, 66, 66, 218, 66, 217, 66, 145, 60, 184, 60, 60, 155, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 178, 154, 66, 60, 66, 60, 60, 60, 60, 60, 66, 60, 66, 127, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 149, 185, 84, 84, 84, 161, 84, 84, 202, 160, 84, 84, 84, 215, 214, 189, 201, 165, 84, 84, 84, 84, 84, 84, 84, 211, 84, 84, 188, 200, 164, 84, 162, 108, 84, 208, 84, 179, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 178, 154, 84, 108, 108, 84, 84, 84, 84, 84, 84, 108, 169, 108, 108, 84, 184, 84, 84, 137, 108, 84, 84, 108, 84, 108, 108, 108, 108, 137, 108, 178, 136, 108, 108, 108, 108, 108, 108, 141, 108, 108, 140, 108, 139, 121, 108, 108, 108, 108, 108, 108, 108, 108, 108, 125, 233, 62, 237, 227, 161, 62, 62, 62, 62, 62, 62, 62, 62, 238, 207, 201, 62, 62, 62, 62, 62, 199, 157, 62, 235, 62, 62, 228, 224, 62, 222, 156, 68, 62, 68, 62, 195, 62, 68, 62, 68, 62, 68, 62, 68, 68, 221, 68, 68, 220, 68, 216, 68, 148, 68, 205, 195, 68, 68, 68, 68, 193, 151, 68, 62, 62, 62, 62, 153, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 68, 130, 68, 62, 68, 62, 181, 62, 62, 62, 68, 62, 175, 151, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 147, 191, 86, 213, 203, 167, 86, 86, 86, 86, 86, 86, 86, 86, 214, 183, 86, 159, 86, 86, 86, 86, 199, 157, 86, 211, 86, 86, 186, 86, 164, 198, 162, 110, 86, 86, 86, 177, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 172, 110, 86, 110, 110, 86, 205, 86, 86, 86, 86, 110, 175, 151, 110, 86, 110, 86, 86, 135, 110, 86, 86, 110, 86, 110, 110, 110, 110, 143, 110, 110, 142, 110, 138, 124, 110, 181, 110, 135, 110, 110, 110, 175, 133, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 123, 60, 60, 60, 60, 84, 60, 60, 60, 84, 60, 84, 60, 62, 60, 62, 62, 86, 62, 62, 62, 86, 62, 86, 62, 62, 60, 84, 60, 66, 108, 68, 110, 90, 60, 66, 62, 60, 60, 66, 60, 66, 60, 68, 62, 66, 66, 66, 66, 66, 66, 90, 66, 90, 90, 68, 68, 68, 68, 68, 68, 92, 68, 92, 92, 84, 108, 86, 84, 84, 108, 84, 84, 108, 86, 110, 108, 108, 108, 108, 108, 114, 108, 114, 108, 114, 110, 110, 110, 110, 110, 116, 110, 116, 110, 116, 90, 92, 90, 114, 90, 90, 114, 92, 116, 90, 232, 66, 237, 227, 161, 66, 236, 226, 160, 216, 66, 66, 239, 238, 229, 225, 159, 68, 234, 218, 68, 223, 157, 68, 235, 219, 66, 204, 200, 158, 198, 156, 144, 233, 232, 231, 219, 153, 66, 66, 220, 66, 217, 68, 147, 66, 221, 66, 206, 194, 152, 192, 90, 146, 68, 229, 219, 68, 204, 194, 92, 192, 150, 144, 185, 184, 183, 177, 129, 90, 66, 66, 136, 68, 133, 123, 90, 90, 137, 182, 176, 152, 192, 132, 122, 92, 181, 92, 135, 180, 194, 134, 174, 150, 120, 90, 92, 171, 129, 90, 170, 128, 168, 126, 144, 190, 108, 213, 203, 167, 108, 212, 202, 166, 108, 138, 108, 215, 214, 187, 201, 165, 110, 210, 110, 140, 199, 163, 110, 211, 108, 141, 180, 200, 158, 198, 156, 120, 209, 208, 207, 171, 153, 114, 108, 196, 108, 193, 110, 147, 114, 197, 114, 206, 176, 152, 192, 132, 146, 116, 205, 195, 116, 204, 194, 134, 174, 150, 144, 191, 190, 189, 177, 141, 108, 108, 108, 142, 110, 139, 123, 108, 108, 143, 182, 176, 134, 114, 132, 122, 110, 187, 110, 141, 180, 116, 134, 174, 132, 120, 114, 116, 171, 129, 114, 170, 128, 168, 126, 120, 184, 90, 90, 90, 114, 90, 90, 202, 160, 90, 114, 90, 90, 214, 183, 90, 114, 90, 90, 90, 114, 90, 114, 90, 90, 90, 114, 182, 200, 158, 198, 156, 90, 90, 208, 90, 173, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 172, 154, 90, 90, 148, 90, 90, 195, 90, 90, 194, 90, 168, 90, 144, 114, 184, 114, 114, 131, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 178, 130, 114, 114, 124, 114, 114, 114, 135, 114, 114, 134, 114, 126, 120, 90, 90, 90, 114, 90, 90, 114, 90, 114, 124, 185, 92, 92, 92, 116, 92, 92, 92, 116, 92, 116, 92, 92, 92, 181, 92, 116, 92, 92, 92, 116, 199, 157, 92, 211, 92, 116, 180, 200, 158, 198, 156, 92, 92, 92, 92, 171, 92, 92, 92, 92, 92, 92, 92, 92, 92, 197, 92, 92, 170, 92, 192, 92, 146, 92, 205, 92, 92, 92, 92, 92, 169, 151, 145, 116, 116, 116, 116, 129, 116, 116, 116, 116, 116, 116, 116, 116, 116, 137, 116, 116, 128, 116, 132, 122, 116, 181, 116, 116, 116, 116, 116, 175, 127, 121, 92, 92, 92, 116, 92, 92, 116, 92, 116, 121]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B3 : blockA (productA L3) := blockOK _ R3 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R4 : List Nat := [238, 9, 237, 227, 9, 9, 236, 9, 9, 9, 9, 9, 239, 9, 235, 225, 11, 11, 234, 11, 11, 11, 11, 11, 11, 9, 9, 234, 9, 9, 11, 11, 9, 233, 9, 231, 225, 9, 9, 9, 9, 9, 11, 11, 9, 9, 9, 9, 9, 224, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 222, 11, 11, 191, 190, 189, 177, 165, 9, 9, 9, 142, 11, 139, 9, 9, 9, 9, 188, 176, 164, 9, 9, 9, 11, 187, 11, 11, 186, 11, 11, 174, 162, 11, 9, 11, 9, 9, 9, 9, 9, 11, 11, 144, 232, 15, 237, 227, 15, 15, 15, 226, 15, 15, 15, 15, 239, 15, 231, 225, 15, 15, 15, 15, 15, 21, 15, 21, 15, 15, 15, 230, 15, 15, 15, 15, 15, 233, 15, 231, 221, 21, 21, 21, 220, 21, 21, 21, 21, 15, 21, 15, 15, 220, 15, 21, 15, 21, 21, 21, 21, 21, 21, 21, 21, 216, 21, 21, 185, 184, 183, 179, 155, 15, 15, 15, 136, 21, 15, 125, 15, 15, 15, 182, 178, 154, 15, 15, 15, 15, 15, 21, 15, 15, 15, 15, 21, 150, 21, 21, 21, 173, 21, 21, 172, 21, 168, 21, 148, 184, 9, 213, 203, 161, 9, 212, 202, 160, 9, 9, 15, 215, 214, 213, 225, 165, 9, 210, 9, 166, 223, 163, 9, 211, 9, 9, 188, 200, 164, 198, 162, 33, 209, 208, 231, 203, 155, 15, 15, 196, 160, 217, 15, 149, 15, 197, 15, 206, 178, 154, 192, 39, 148, 9, 229, 219, 9, 204, 194, 33, 192, 150, 144, 185, 184, 189, 179, 137, 33, 188, 178, 136, 9, 139, 125, 33, 39, 137, 188, 178, 160, 33, 138, 124, 190, 187, 33, 141, 186, 33, 140, 174, 138, 120, 184, 39, 173, 131, 39, 172, 130, 168, 126, 124, 233, 17, 237, 227, 17, 17, 17, 23, 17, 17, 17, 23, 239, 17, 229, 225, 17, 17, 17, 17, 17, 223, 17, 17, 17, 17, 17, 228, 17, 17, 17, 17, 17, 233, 23, 231, 219, 23, 23, 23, 23, 23, 217, 23, 23, 23, 23, 23, 23, 218, 23, 23, 23, 23, 17, 17, 23, 17, 17, 23, 17, 217, 17, 23, 185, 17, 183, 177, 153, 17, 17, 23, 17, 17, 133, 123, 17, 23, 17, 17, 23, 152, 17, 17, 23, 17, 181, 17, 17, 180, 17, 17, 175, 151, 17, 23, 23, 171, 23, 23, 170, 23, 169, 23, 145, 215, 11, 213, 227, 167, 11, 212, 226, 166, 11, 163, 11, 215, 214, 181, 201, 159, 11, 210, 11, 11, 199, 157, 17, 211, 11, 11, 186, 200, 164, 198, 162, 35, 233, 232, 207, 201, 153, 17, 17, 220, 17, 193, 157, 147, 11, 221, 11, 206, 194, 152, 192, 35, 146, 17, 205, 195, 17, 204, 194, 41, 175, 151, 145, 191, 190, 183, 177, 135, 35, 186, 11, 142, 175, 133, 123, 187, 35, 143, 188, 176, 140, 35, 138, 122, 35, 181, 41, 135, 186, 35, 140, 175, 157, 121, 41, 181, 171, 129, 41, 170, 128, 169, 127, 121, 209, 21, 237, 203, 161, 21, 236, 202, 160, 21, 21, 149, 239, 238, 207, 201, 159, 23, 234, 23, 23, 199, 157, 147, 235, 21, 21, 204, 200, 158, 198, 156, 45, 209, 208, 207, 171, 153, 21, 21, 196, 21, 193, 23, 147, 21, 197, 21, 206, 172, 154, 192, 45, 148, 23, 205, 195, 23, 204, 194, 47, 169, 151, 145, 185, 184, 183, 177, 129, 45, 21, 172, 136, 169, 133, 123, 45, 173, 137, 182, 178, 130, 45, 132, 124, 47, 181, 171, 135, 180, 47, 134, 175, 127, 121, 45, 47, 171, 129, 45, 172, 130, 169, 127, 147, 214, 51, 213, 51, 167, 51, 212, 51, 51, 51, 51, 51, 215, 51, 211, 53, 165, 53, 210, 53, 53, 53, 53, 53, 53, 51, 51, 210, 51, 51, 53, 53, 51, 233, 232, 231, 225, 153, 51, 51, 220, 51, 217, 53, 51, 51, 51, 51, 230, 224, 152, 51, 51, 51, 53, 229, 53, 53, 228, 53, 53, 222, 150, 53, 191, 51, 189, 51, 165, 51, 51, 51, 51, 53, 53, 51, 51, 51, 51, 51, 51, 164, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 162, 53, 51, 53, 51, 51, 51, 51, 51, 53, 53, 120, 208, 51, 237, 203, 161, 51, 236, 202, 160, 51, 51, 75, 239, 238, 237, 225, 165, 51, 234, 226, 51, 223, 163, 51, 235, 51, 51, 230, 224, 158, 222, 156, 57, 209, 208, 231, 197, 155, 57, 230, 196, 154, 217, 51, 149, 57, 197, 81, 230, 202, 154, 216, 57, 148, 232, 229, 219, 57, 228, 218, 57, 216, 150, 144, 185, 184, 189, 179, 161, 75, 75, 202, 136, 75, 139, 125, 75, 75, 137, 182, 178, 154, 81, 132, 124, 51, 187, 51, 141, 180, 57, 134, 174, 132, 120, 208, 81, 173, 131, 81, 172, 130, 168, 126, 148, 190, 75, 213, 75, 167, 75, 75, 75, 166, 75, 75, 75, 215, 75, 189, 75, 165, 75, 75, 75, 75, 75, 99, 99, 75, 75, 75, 188, 75, 75, 75, 75, 75, 209, 208, 207, 179, 155, 75, 75, 196, 75, 75, 99, 149, 75, 75, 75, 206, 178, 154, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 174, 99, 99, 191, 75, 189, 99, 143, 99, 99, 99, 142, 99, 99, 99, 75, 75, 99, 75, 75, 142, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 138, 99, 99, 99, 99, 131, 99, 99, 130, 99, 126, 124, 239, 53, 237, 227, 167, 53, 236, 226, 166, 223, 53, 53, 239, 238, 205, 201, 159, 53, 234, 53, 53, 199, 157, 77, 235, 53, 53, 228, 224, 158, 222, 156, 59, 233, 232, 207, 195, 153, 59, 228, 220, 53, 193, 151, 147, 229, 221, 59, 230, 218, 152, 216, 59, 146, 59, 205, 195, 83, 228, 218, 59, 199, 151, 145, 191, 190, 183, 177, 159, 77, 77, 77, 142, 199, 133, 123, 53, 53, 143, 182, 176, 134, 59, 132, 122, 77, 181, 77, 135, 180, 83, 134, 175, 151, 121, 83, 205, 171, 129, 83, 170, 128, 169, 127, 145, 191, 77, 213, 77, 167, 77, 77, 77, 101, 77, 77, 101, 215, 77, 187, 77, 165, 77, 77, 77, 77, 77, 163, 77, 77, 77, 77, 186, 77, 77, 77, 77, 77, 209, 77, 207, 177, 153, 77, 77, 77, 101, 193, 77, 147, 77, 77, 101, 77, 176, 101, 77, 77, 101, 77, 205, 77, 77, 204, 77, 77, 175, 151, 77, 191, 101, 189, 101, 141, 101, 101, 101, 101, 101, 139, 101, 101, 101, 101, 101, 101, 140, 101, 101, 101, 77, 77, 77, 101, 77, 77, 101, 77, 139, 101, 101, 101, 101, 129, 101, 101, 128, 101, 127, 121, 185, 99, 213, 203, 161, 99, 212, 202, 160, 99, 99, 125, 215, 214, 183, 201, 159, 101, 210, 101, 101, 199, 157, 123, 211, 99, 99, 180, 200, 158, 198, 156, 105, 209, 208, 207, 171, 153, 105, 99, 196, 130, 193, 127, 147, 105, 197, 131, 206, 172, 154, 192, 105, 148, 107, 205, 195, 129, 204, 194, 107, 169, 151, 145, 185, 184, 183, 177, 129, 99, 99, 99, 136, 101, 133, 123, 99, 99, 137, 182, 178, 130, 105, 132, 124, 101, 181, 101, 135, 180, 107, 134, 175, 127, 121, 105, 107, 171, 129, 105, 172, 130, 169, 127, 123, 214, 61, 213, 227, 167, 61, 212, 226, 166, 61, 85, 61, 215, 214, 211, 225, 165, 63, 210, 224, 164, 223, 163, 61, 211, 63, 87, 212, 224, 164, 222, 162, 63, 233, 232, 231, 227, 155, 61, 236, 220, 61, 217, 61, 149, 61, 221, 61, 230, 224, 152, 216, 63, 146, 238, 229, 219, 63, 228, 218, 63, 222, 150, 144, 191, 190, 189, 179, 167, 85, 212, 85, 142, 85, 139, 125, 85, 85, 143, 188, 176, 164, 87, 138, 122, 214, 187, 87, 141, 186, 87, 140, 174, 162, 120, 61, 61, 173, 131, 63, 170, 128, 168, 126, 122, 208, 61, 61, 203, 161, 61, 61, 202, 61, 61, 61, 61, 239, 238, 231, 225, 159, 61, 234, 61, 61, 223, 61, 67, 61, 61, 61, 230, 224, 158, 61, 61, 61, 209, 61, 67, 197, 155, 67, 67, 196, 67, 67, 67, 67, 61, 67, 61, 61, 196, 61, 67, 61, 67, 67, 67, 219, 67, 67, 218, 67, 216, 67, 144, 185, 61, 61, 179, 155, 61, 61, 61, 61, 67, 61, 67, 61, 61, 61, 61, 61, 154, 61, 61, 61, 61, 61, 67, 61, 61, 61, 61, 67, 126, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 148, 184, 85, 85, 203, 161, 85, 85, 85, 160, 85, 85, 85, 215, 214, 189, 201, 165, 85, 210, 85, 85, 85, 163, 109, 85, 85, 85, 188, 200, 164, 85, 85, 85, 209, 85, 85, 179, 155, 85, 85, 85, 85, 85, 109, 109, 85, 85, 85, 85, 178, 85, 85, 85, 85, 85, 85, 85, 109, 85, 85, 85, 168, 109, 109, 185, 85, 109, 179, 137, 109, 109, 109, 136, 109, 109, 109, 85, 85, 109, 85, 85, 136, 85, 109, 109, 109, 109, 109, 141, 109, 109, 140, 109, 138, 120, 109, 109, 109, 109, 109, 109, 109, 109, 109, 124]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B4 : blockA (productA L4) := blockOK _ R4 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R5 : List Nat := [233, 67, 237, 227, 161, 67, 236, 226, 160, 217, 67, 67, 239, 238, 205, 201, 159, 69, 234, 218, 67, 199, 157, 145, 235, 219, 69, 228, 224, 158, 222, 156, 69, 233, 232, 207, 195, 153, 67, 67, 220, 67, 193, 91, 147, 67, 221, 67, 230, 218, 152, 216, 69, 146, 69, 205, 195, 93, 228, 218, 69, 193, 151, 145, 185, 184, 183, 177, 153, 91, 91, 91, 136, 193, 133, 123, 67, 67, 137, 182, 176, 128, 69, 132, 122, 93, 181, 195, 135, 180, 93, 134, 175, 151, 121, 91, 91, 171, 129, 93, 170, 128, 169, 127, 145, 191, 109, 213, 203, 167, 109, 212, 202, 166, 109, 139, 109, 215, 214, 181, 201, 159, 111, 210, 109, 140, 199, 157, 121, 211, 111, 141, 186, 200, 164, 198, 162, 111, 209, 208, 207, 177, 153, 115, 115, 196, 115, 193, 133, 147, 109, 197, 109, 206, 170, 152, 192, 111, 146, 117, 205, 195, 135, 204, 194, 117, 175, 151, 145, 191, 190, 183, 177, 135, 109, 109, 109, 142, 115, 133, 123, 109, 109, 143, 188, 176, 140, 111, 138, 122, 111, 181, 117, 135, 186, 111, 140, 175, 133, 121, 115, 115, 171, 129, 117, 170, 128, 169, 127, 121, 185, 91, 91, 203, 161, 91, 91, 91, 115, 91, 115, 91, 215, 91, 183, 201, 159, 91, 91, 91, 115, 199, 157, 91, 91, 91, 115, 182, 91, 115, 91, 115, 91, 209, 91, 91, 173, 155, 91, 91, 91, 91, 91, 91, 149, 91, 91, 91, 91, 172, 91, 91, 91, 91, 91, 91, 195, 91, 91, 194, 91, 169, 91, 145, 185, 115, 115, 179, 131, 115, 115, 115, 115, 115, 115, 125, 115, 115, 115, 115, 115, 130, 115, 115, 115, 115, 115, 115, 135, 115, 115, 134, 115, 127, 121, 91, 91, 91, 115, 91, 91, 115, 91, 115, 125, 214, 64, 213, 227, 167, 65, 212, 226, 166, 222, 162, 64, 215, 214, 211, 225, 165, 64, 210, 64, 88, 223, 163, 64, 211, 65, 89, 210, 224, 164, 222, 162, 65, 233, 232, 231, 225, 153, 64, 234, 220, 64, 217, 64, 147, 235, 221, 65, 230, 224, 152, 216, 65, 146, 64, 229, 219, 64, 228, 218, 65, 222, 150, 144, 191, 190, 189, 177, 165, 88, 210, 88, 142, 88, 139, 123, 211, 89, 143, 188, 176, 164, 89, 138, 122, 88, 187, 88, 141, 186, 89, 140, 174, 162, 120, 64, 64, 171, 129, 65, 170, 128, 168, 126, 120, 208, 70, 237, 203, 161, 71, 236, 202, 160, 216, 70, 148, 239, 238, 231, 225, 159, 70, 234, 220, 70, 223, 157, 70, 235, 221, 71, 230, 224, 158, 222, 156, 71, 209, 208, 231, 197, 155, 70, 70, 196, 94, 217, 70, 149, 71, 197, 95, 230, 196, 154, 216, 71, 148, 70, 229, 219, 70, 228, 218, 71, 216, 150, 144, 185, 184, 183, 179, 155, 94, 94, 196, 136, 94, 133, 125, 95, 197, 137, 182, 178, 154, 95, 132, 124, 70, 181, 70, 135, 180, 71, 134, 174, 126, 120, 94, 94, 173, 131, 95, 172, 130, 168, 126, 148, 184, 112, 213, 203, 161, 113, 212, 202, 160, 112, 138, 124, 215, 214, 189, 201, 165, 112, 210, 112, 142, 199, 163, 112, 211, 113, 143, 188, 200, 164, 198, 162, 113, 209, 208, 207, 179, 155, 118, 118, 196, 136, 193, 118, 149, 119, 197, 137, 206, 178, 154, 192, 119, 148, 112, 205, 195, 112, 204, 194, 113, 168, 150, 144, 185, 184, 189, 179, 137, 112, 112, 118, 136, 112, 139, 125, 113, 119, 137, 188, 178, 136, 113, 138, 124, 112, 187, 112, 141, 186, 113, 140, 174, 138, 120, 118, 118, 173, 131, 119, 172, 130, 168, 126, 124, 232, 0, 237, 227, 161, 1, 236, 226, 160, 216, 162, 148, 239, 238, 229, 225, 159, 4, 234, 218, 164, 223, 157, 145, 235, 219, 165, 228, 224, 158, 222, 156, 144, 233, 232, 231, 219, 153, 18, 228, 220, 154, 217, 151, 147, 229, 221, 155, 230, 218, 152, 216, 150, 146, 232, 229, 219, 153, 228, 218, 152, 216, 150, 144, 185, 184, 183, 177, 153, 0, 210, 196, 136, 193, 133, 123, 211, 197, 137, 182, 176, 152, 192, 132, 122, 214, 181, 195, 135, 180, 194, 134, 174, 150, 120, 208, 205, 171, 129, 204, 170, 128, 168, 126, 144, 190, 24, 213, 203, 167, 25, 212, 202, 166, 222, 138, 124, 215, 214, 187, 201, 165, 28, 210, 224, 140, 199, 163, 121, 211, 225, 141, 186, 200, 164, 198, 162, 120, 209, 208, 207, 177, 153, 24, 234, 196, 136, 193, 133, 147, 235, 197, 137, 206, 176, 152, 192, 132, 146, 238, 205, 195, 135, 204, 194, 134, 174, 150, 144, 191, 190, 189, 177, 141, 96, 186, 178, 142, 175, 139, 123, 187, 179, 143, 188, 176, 140, 174, 138, 122, 190, 187, 177, 141, 186, 176, 140, 174, 138, 120, 184, 181, 171, 129, 180, 170, 128, 168, 126, 120, 184, 30, 213, 203, 161, 31, 212, 202, 160, 216, 138, 124, 215, 214, 183, 201, 159, 30, 210, 220, 142, 199, 157, 123, 211, 221, 143, 182, 200, 158, 198, 156, 122, 209, 208, 207, 173, 155, 42, 230, 196, 130, 193, 127, 149, 231, 197, 131, 206, 172, 154, 192, 126, 148, 232, 205, 195, 129, 204, 194, 128, 168, 150, 144, 185, 184, 183, 179, 131, 102, 188, 172, 136, 169, 133, 125, 189, 173, 137, 182, 178, 130, 168, 132, 124, 190, 181, 171, 135, 180, 170, 134, 174, 126, 120, 184, 183, 173, 131, 182, 172, 130, 168, 126, 124, 233, 64, 237, 227, 161, 64, 236, 226, 64, 64, 64, 70, 64, 64, 205, 201, 159, 64, 64, 64, 64, 199, 64, 64, 235, 64, 64, 228, 64, 64, 222, 156, 64, 70, 70, 207, 195, 153, 70, 70, 70, 70, 193, 70, 70, 70, 221, 70, 70, 218, 70, 216, 70, 146, 64, 64, 70, 64, 64, 70, 64, 193, 64, 70, 64, 64, 183, 177, 153, 64, 64, 70, 64, 64, 64, 70, 64, 70, 64, 64, 70, 128, 64, 64, 70, 64, 64, 64, 64, 64, 64, 64, 64, 151, 64, 70, 70, 70, 70, 70, 70, 70, 70, 70, 145, 191, 88, 213, 203, 167, 88, 212, 88, 166, 88, 88, 112, 88, 88, 181, 201, 159, 88, 88, 88, 88, 88, 157, 88, 211, 88, 88, 186, 88, 88, 198, 162, 88, 88, 88, 207, 177, 153, 88, 88, 88, 112, 88, 88, 112, 88, 88, 112, 88, 170, 112, 88, 88, 112, 88, 88, 88, 88, 88, 88, 88, 175, 88, 88, 112, 112, 183, 177, 135, 112, 112, 112, 112, 112, 133, 112, 112, 112, 143, 112, 112, 140, 112, 138, 122, 88, 88, 88, 112, 88, 88, 112, 88, 133, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 121, 185, 94, 213, 203, 161, 94, 94, 202, 160, 94, 118, 94, 94, 94, 183, 201, 159, 94, 94, 94, 118, 94, 118, 94, 94, 94, 118, 180, 94, 118, 94, 118, 94, 94, 94, 207, 171, 153, 94, 94, 94, 94, 94, 94, 147, 94, 197, 94, 94, 172, 94, 192, 94, 148, 94, 94, 94, 94, 94, 94, 94, 169, 94, 94, 118, 118, 183, 177, 129, 118, 118, 118, 118, 118, 118, 123, 118, 118, 137, 118, 118, 130, 118, 132, 124, 118, 118, 118, 118, 118, 118, 118, 118, 127, 118, 94, 94, 94, 118, 94, 94, 118, 94, 118, 123, 185, 32, 213, 203, 161, 32, 212, 202, 160, 217, 139, 125, 215, 214, 181, 201, 159, 34, 210, 218, 140, 199, 157, 121, 211, 219, 141, 180, 200, 158, 198, 156, 120, 209, 208, 207, 171, 153, 44, 228, 196, 130, 193, 127, 147, 229, 197, 131, 206, 170, 152, 192, 126, 146, 233, 205, 195, 129, 204, 194, 128, 169, 151, 145, 185, 184, 183, 177, 129, 104, 186, 172, 136, 169, 133, 123, 187, 173, 137, 182, 176, 128, 168, 132, 122, 191, 181, 171, 135, 180, 170, 134, 175, 127, 121, 185, 181, 171, 129, 180, 170, 128, 169, 127, 121, 9, 9, 9, 15, 9, 9, 9, 15, 9, 9, 9, 15, 11, 9, 11, 17, 11, 11, 11, 11, 11, 17, 11, 17, 11, 9, 9, 9, 9, 33, 11, 35, 33, 21, 15, 23, 21, 21, 21, 21, 21, 21, 23, 23, 21, 15, 21, 15, 15, 15, 39, 21, 39, 45, 17, 17, 23, 17, 17, 23, 41, 17, 41, 47, 9, 33, 11, 21, 9, 33, 9, 15, 33, 17, 35, 45, 33, 39, 33, 33, 39, 33, 33, 33, 39, 35, 35, 41, 35, 35, 35, 35, 41, 35, 41, 45, 47, 45, 45, 45, 45, 45, 47, 47, 45, 214, 33, 33, 33, 33, 33, 212, 226, 166, 33, 33, 33, 35, 33, 211, 35, 35, 35, 210, 35, 35, 223, 163, 35, 35, 33, 33, 180, 33, 33, 35, 35, 33, 33, 33, 35, 219, 33, 33, 33, 33, 33, 35, 35, 33, 33, 33, 33, 33, 200, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35, 198, 35, 35, 191, 33, 189, 33, 141, 33, 33, 33, 142, 35, 139, 123, 33, 33, 33, 182, 33, 158, 33, 132, 122, 35, 35, 35, 35, 180, 35, 134, 35, 156, 120, 33, 35, 33, 33, 33, 33, 128, 35, 126, 120]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B5 : blockA (productA L5) := blockOK _ R5 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def R6 : List Nat := [208, 39, 39, 39, 39, 39, 236, 202, 160, 39, 39, 39, 39, 39, 229, 45, 39, 39, 39, 39, 39, 45, 39, 45, 39, 39, 39, 206, 39, 39, 39, 39, 39, 45, 39, 45, 197, 45, 45, 45, 196, 45, 217, 45, 149, 39, 45, 39, 39, 170, 39, 45, 39, 45, 45, 45, 45, 45, 45, 45, 45, 192, 45, 45, 185, 39, 39, 179, 131, 39, 39, 39, 136, 45, 133, 125, 39, 39, 39, 39, 176, 152, 39, 132, 122, 39, 39, 45, 39, 39, 39, 134, 45, 126, 120, 45, 45, 45, 45, 45, 170, 128, 45, 126, 146, 232, 41, 41, 47, 41, 41, 41, 47, 41, 41, 41, 47, 41, 41, 205, 41, 41, 41, 234, 41, 41, 199, 157, 41, 41, 41, 41, 204, 41, 41, 41, 41, 41, 47, 47, 47, 195, 47, 47, 47, 220, 47, 193, 47, 147, 47, 47, 47, 47, 194, 47, 47, 47, 47, 41, 41, 47, 41, 41, 47, 41, 168, 41, 47, 41, 41, 183, 177, 129, 41, 41, 47, 136, 41, 133, 123, 41, 47, 41, 41, 47, 128, 41, 132, 122, 41, 41, 41, 41, 41, 41, 134, 174, 150, 120, 47, 47, 47, 47, 47, 47, 128, 168, 126, 144, 238, 57, 57, 57, 57, 57, 236, 226, 166, 57, 57, 57, 59, 57, 235, 59, 59, 59, 234, 59, 59, 223, 163, 59, 59, 57, 57, 204, 57, 57, 59, 59, 57, 233, 57, 231, 219, 57, 57, 57, 220, 57, 217, 59, 147, 57, 57, 57, 206, 200, 57, 192, 57, 146, 59, 59, 59, 59, 204, 194, 59, 198, 59, 144, 57, 57, 59, 57, 141, 57, 57, 57, 57, 59, 59, 57, 57, 57, 57, 57, 57, 158, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 156, 59, 57, 59, 57, 57, 57, 170, 57, 168, 59, 144, 51, 51, 51, 51, 75, 51, 51, 51, 75, 51, 51, 75, 53, 51, 53, 53, 77, 53, 53, 53, 53, 53, 77, 77, 53, 51, 51, 51, 57, 51, 59, 53, 57, 51, 57, 53, 51, 99, 57, 51, 57, 75, 59, 77, 105, 57, 57, 81, 57, 57, 81, 57, 57, 81, 59, 59, 59, 83, 59, 59, 59, 59, 83, 83, 99, 75, 101, 99, 99, 99, 99, 99, 99, 101, 101, 99, 75, 75, 99, 75, 81, 75, 81, 99, 105, 77, 77, 77, 101, 77, 83, 101, 83, 77, 107, 105, 107, 105, 105, 105, 105, 105, 107, 107, 105, 184, 81, 81, 81, 81, 81, 212, 202, 160, 81, 81, 81, 81, 81, 187, 81, 105, 81, 81, 81, 81, 81, 105, 105, 81, 81, 81, 182, 81, 81, 81, 81, 81, 209, 81, 81, 173, 155, 81, 81, 196, 81, 193, 105, 149, 81, 81, 81, 81, 176, 152, 192, 81, 146, 81, 81, 81, 105, 81, 194, 81, 168, 105, 144, 105, 81, 105, 105, 137, 105, 105, 105, 136, 105, 139, 125, 81, 81, 105, 81, 81, 128, 81, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 132, 105, 105, 105, 105, 105, 105, 170, 128, 168, 105, 122, 190, 83, 83, 83, 107, 83, 83, 83, 107, 83, 83, 107, 83, 83, 181, 83, 83, 83, 210, 83, 83, 199, 157, 83, 83, 83, 83, 180, 83, 83, 83, 83, 83, 83, 83, 207, 171, 153, 83, 83, 196, 107, 193, 83, 147, 83, 83, 107, 83, 170, 107, 192, 83, 146, 83, 83, 83, 83, 83, 194, 83, 174, 150, 144, 107, 107, 107, 107, 135, 107, 107, 107, 142, 107, 133, 123, 107, 107, 107, 107, 107, 134, 107, 107, 107, 83, 83, 83, 107, 83, 83, 107, 83, 126, 107, 107, 107, 107, 107, 107, 170, 107, 168, 126, 120, 232, 63, 63, 63, 63, 63, 236, 226, 160, 63, 63, 63, 239, 63, 229, 225, 63, 63, 234, 63, 63, 223, 157, 69, 63, 63, 63, 206, 200, 63, 198, 156, 63, 69, 63, 69, 221, 69, 69, 69, 220, 69, 217, 69, 149, 63, 69, 63, 63, 194, 63, 69, 63, 69, 69, 69, 69, 69, 204, 194, 69, 192, 150, 69, 63, 63, 63, 69, 131, 63, 63, 63, 63, 69, 63, 69, 63, 63, 63, 63, 63, 152, 63, 63, 63, 63, 63, 69, 63, 180, 63, 63, 174, 150, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 146, 190, 87, 87, 87, 87, 87, 212, 202, 166, 87, 87, 87, 215, 87, 187, 87, 165, 87, 210, 87, 87, 199, 163, 111, 87, 87, 87, 182, 87, 158, 198, 156, 87, 87, 87, 87, 173, 111, 87, 87, 87, 87, 87, 111, 111, 87, 87, 87, 87, 176, 87, 87, 87, 87, 87, 87, 87, 111, 204, 87, 87, 174, 150, 111, 111, 87, 111, 111, 143, 111, 111, 111, 142, 111, 139, 125, 87, 87, 111, 87, 87, 134, 87, 111, 111, 111, 111, 111, 111, 180, 111, 134, 174, 132, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 122, 61, 61, 61, 61, 85, 61, 61, 61, 85, 61, 85, 61, 61, 63, 61, 67, 109, 63, 63, 61, 85, 69, 111, 91, 63, 63, 87, 63, 63, 87, 63, 87, 63, 67, 61, 67, 67, 91, 67, 67, 67, 67, 67, 91, 91, 61, 67, 61, 63, 61, 61, 69, 63, 67, 69, 69, 69, 93, 69, 69, 69, 69, 93, 93, 109, 85, 109, 115, 109, 109, 109, 109, 109, 115, 109, 115, 85, 85, 109, 87, 85, 85, 87, 111, 109, 111, 111, 117, 111, 111, 111, 111, 117, 111, 117, 91, 91, 91, 115, 93, 91, 115, 93, 117, 91, 184, 93, 93, 93, 117, 93, 93, 93, 117, 93, 117, 93, 93, 93, 181, 201, 159, 93, 210, 93, 117, 199, 157, 93, 93, 93, 117, 180, 93, 117, 198, 156, 93, 93, 93, 93, 171, 93, 93, 93, 196, 93, 193, 93, 147, 93, 93, 93, 93, 170, 93, 93, 93, 93, 93, 93, 93, 93, 204, 93, 93, 168, 150, 144, 117, 117, 117, 117, 129, 117, 117, 117, 136, 117, 133, 123, 117, 117, 117, 117, 117, 128, 117, 117, 117, 117, 117, 117, 117, 180, 117, 117, 174, 126, 120, 93, 93, 93, 117, 93, 93, 117, 93, 117, 120, 232, 65, 237, 227, 65, 65, 236, 226, 160, 65, 65, 71, 65, 65, 229, 65, 65, 65, 234, 65, 65, 223, 157, 65, 65, 65, 65, 204, 200, 158, 198, 65, 65, 71, 71, 71, 219, 71, 71, 71, 220, 71, 217, 71, 147, 71, 71, 71, 206, 194, 152, 192, 71, 71, 65, 65, 71, 65, 65, 71, 65, 192, 65, 71, 65, 65, 65, 71, 129, 65, 65, 71, 65, 65, 65, 71, 65, 71, 65, 182, 176, 152, 65, 65, 71, 65, 65, 65, 65, 65, 65, 65, 65, 150, 65, 71, 71, 71, 71, 71, 71, 71, 71, 71, 144, 190, 89, 213, 89, 167, 89, 212, 202, 166, 89, 89, 113, 89, 89, 187, 89, 89, 89, 210, 89, 89, 199, 163, 89, 89, 89, 89, 180, 200, 158, 89, 156, 89, 89, 89, 89, 171, 113, 89, 89, 89, 113, 89, 89, 113, 89, 89, 113, 206, 176, 152, 89, 89, 113, 89, 89, 89, 89, 89, 89, 89, 174, 89, 89, 113, 113, 113, 113, 141, 113, 113, 113, 142, 113, 139, 123, 113, 113, 113, 182, 176, 134, 113, 132, 113, 89, 89, 89, 113, 89, 89, 113, 89, 132, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 120, 184, 95, 95, 203, 161, 95, 212, 202, 160, 95, 119, 95, 95, 95, 181, 95, 119, 95, 95, 95, 119, 95, 119, 95, 95, 95, 119, 182, 200, 158, 95, 119, 95, 95, 95, 95, 173, 95, 95, 95, 196, 95, 193, 95, 149, 95, 95, 95, 206, 170, 152, 95, 95, 146, 95, 95, 95, 95, 95, 95, 95, 168, 95, 95, 119, 119, 119, 119, 131, 119, 119, 119, 136, 119, 133, 125, 119, 119, 119, 182, 176, 128, 119, 119, 122, 119, 119, 119, 119, 119, 119, 119, 119, 126, 119, 95, 95, 95, 119, 95, 95, 119, 95, 119, 122, 184, 33, 213, 203, 161, 33, 212, 202, 160, 216, 138, 124, 215, 214, 181, 201, 159, 35, 210, 218, 140, 199, 157, 121, 211, 219, 141, 180, 200, 158, 198, 156, 120, 209, 208, 207, 171, 153, 45, 228, 196, 130, 193, 127, 147, 229, 197, 131, 206, 170, 152, 192, 126, 146, 232, 205, 195, 129, 204, 194, 128, 168, 150, 144, 185, 184, 183, 177, 129, 105, 186, 172, 136, 169, 133, 123, 187, 173, 137, 182, 176, 128, 168, 132, 122, 190, 181, 171, 135, 180, 170, 134, 174, 126, 120, 184, 181, 171, 129, 180, 170, 128, 168, 126, 120, 64, 64, 64, 70, 112, 65, 65, 71, 113, 64, 88, 94, 64, 65, 64, 64, 88, 64, 64, 64, 88, 64, 88, 64, 65, 65, 89, 65, 65, 89, 65, 89, 65, 70, 71, 70, 70, 94, 70, 70, 70, 94, 70, 70, 94, 71, 71, 95, 71, 71, 95, 71, 71, 95, 64, 64, 70, 64, 65, 71, 65, 64, 64, 70, 112, 113, 112, 118, 112, 112, 112, 118, 112, 112, 112, 118, 113, 119, 113, 113, 119, 113, 113, 113, 119, 88, 88, 88, 112, 89, 89, 113, 88, 88, 112, 94, 94, 94, 118, 95, 95, 119, 94, 118, 94]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem B6 : blockA (productA L6) := blockOK _ R6 (by decide +kernel)
end Q6TwoAxis.Mid25
namespace Cert26.L.Pair25
def ap0 : List Item := [
(142639262,5,0x76b8eb708,[]),
(142639390,5,0x1c6f69cab7b0,[]),
(142641182,5,0x3b5c3708,[]),
(142647326,5,0x38eef2b8f7308,[]),
(176193566,5,0x15c3708,[]),
(411074590,5,0x15c3708,[]),
(142639514,2,0xaf38ed7ad2,[]),
(142647578,2,0x578ed7ad2,[]),
(142655770,2,0x5794e6ad2,[]),
(142704922,2,0x24a6e339d,[]),
(143163674,2,0x579af7ad2,[]),
(144736538,2,0x38ed7ad2,[]),
(146833690,2,0x39c77b52,[]),
(411074842,2,0x5ab476ad2,[]),
(142705048,1,0x724a8a79d,[]),
(142713112,1,0xa328d6c2ad48f39e,[]),
(411140376,1,0x1ab1973668f23cd96538d1eb5945e8f45c8f6538d5cb527d2f0793307b29c6cd5a5,[]),
(545292574,5,0x4754d6e5a96b70,[]),
(545294366,5,0x1ed571ed3708,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ap0_ok : ap0.all (passes 2147483649) := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def ap1 : List Item := [
(545300510,5,0x1dbd571bdeb08,[]),
(545308702,5,0x1bd571bd3708,[]),
(578846750,5,0x1ed571ed3708,[]),
(612401182,5,0x66b8cb708,[]),
(813727774,5,0x1bd571bd3708,[]),
(545292686,4,0x674ee7ad4,[]),
(545300750,4,0xce9dcf7ad4,[]),
(545308942,4,0x6752d72d4,[]),
(545358094,4,0xa6d2b5b,[]),
(545816846,4,0x69dcf7ad4,[]),
(547389710,4,0x675cf7ad4,[]),
(549486862,4,0x34ef7b94,[]),
(578846990,4,0x69dcf7ad4,[]),
(612401422,4,0x5b398d5dee7ad4,[]),
(813728014,4,0x34ef7ad4,[]),
(545294618,2,0x6f598fb52,[]),
(545308954,2,0x37acef52,[]),
(545358106,2,0xad2b5b,[]),
(545816858,2,0x19f7b52,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ap1_ok : ap1.all (passes 2147483649) := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def ap2 : List Item := [
(549486874,2,0x6f59def52,[]),
(612401434,2,0x32ef7ad2,[]),
(813728026,2,0x359def52,[]),
(545358218,2,0xf2b5cf79c6,[]),
(545360138,2,0x7a5ae79c6,[]),
(545374474,2,0x1ae6ac6,[]),
(612466954,2,0x15e735dc659c6,[]),
(813793546,2,0xf29cd5d9c6,[]),
(545358108,1,0x2b4c3275b,[]),
(545816860,1,0x6b5bd6f31,[]),
(547389724,1,0x5b5adef31,[]),
(549486876,1,0x35adef31,[]),
(578847004,1,0x354dd2b1,[]),
(612401436,1,0x66d3def31,[]),
(813728028,1,0x35adef31,[]),
(545358220,1,0x1675a8ca31a5,[]),
(545360140,1,0x59d6cb1a5,[]),
(545366284,1,0x59ce352a5,[]),
(545374476,1,0x6adaa55a5,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ap2_ok : ap2.all (passes 2147483649) := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def ap3 : List Item := [
(578912524,1,0x2d672ac6d31a5,[]),
(813793548,1,0xb38dbcd5a5,[]),
(545358232,1,0xd25465275b,[]),
(545360152,1,0x48d28eb5e,[]),
(612466968,1,0x6f2ec6f38ce6af7bca55bcd5a5,[]),
(1610645790,5,0x293ade333d6f0,[]),
(1610711070,5,0x275bb1333d6e8,[]),
(1644199966,5,0xae17bd3708,[]),
(1879080990,5,0x571bcb708,[]),
(1610719246,4,0xd670aaa9cc,[]),
(1879146510,4,0xd6549525ac,[]),
(1610711322,2,0x129ca77,[]),
(1611170074,2,0x2b9c6af5a5ed2,[]),
(1614840090,2,0x2b3def52,[]),
(1610713114,2,0x9e7789ef4a,[]),
(1677819930,2,0x13ce52cdb1ca,[]),
(1611235608,1,0x72b2e356ed56f2935ea5,[]),
(679510294,3,0x5a34714f8a5a738c9d0,[]),
(679575828,1,0x1daa71cab538e3,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ap3_ok : ap3.all (passes 2147483649) := by decide +kernel
end Cert26.L.Pair25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem mergeA (a b : List (List N)) (ha : blockA (productA a)) (hb : blockA (productA b)) :
    blockA (productA (a ++ b)) := by
  intro r hr
  rw [productA,List.flatMap_append,List.mem_append] at hr
  exact hr.elim (ha r) (hb r)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem normalizedA : blockA (menu 2147483649 2) := by
  rw [menu,if_neg (by decide),if_pos rfl]
  rw [options,LHS,RHS]
  exact (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ (mergeA _ _ B0 B1) B2) B3) B4) B5) B6)
def checkedA := ap0 ++ ap1 ++ ap2 ++ ap3
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem banksA : checkedA.all (passes 2147483649) := by
  simp only [checkedA,List.all_append,ap0_ok,ap1_ok,ap2_ok,ap3_ok,Bool.and_self]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem exactA : idsA = checkedA.map Prod.fst ∧ ∀ t ∈ checkedA, t.2.2.2 = [] := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem excludeA (x : X) (hx : ordered 26 x)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, (2147483649:Nat).testBit i.val = true ↔ doubl x (E i) = 1)
    (l : List N) (h : l ∈ menu 2147483649 2) (inl : ∀ i, i ∈ l ↔ hole x (E i) = 1) :
    False := by
  obtain ⟨H,hl,F,adj,fix,hit⟩ := normalizedA l h
  have hm : ∀ i, cell25 2147483649 H i = mass x (E (F i)) := by
    intro i
    have t := columnTypes 26 x hx (E (F i))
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
  rw [exactA.1] at hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  obtain ⟨lt,dis,ok⟩ := unpack banksA t ht
  obtain ⟨r,m,mem,_⟩ := layerRoot 26 x rfl hx 2147483649 t.1 (F.trans E)
    (fun i j => (congrArg (· = true) (adj i j)).to_iff.trans (hE _ _))
    hm (by decide) lt dis _ _ _ ok
  rw [exactA.2 t ht] at mem
  exact List.not_mem_nil mem
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem excludedSite : RoutedChart 2147483649 2 := by
  intro z _ p E hE l h x hx hd hl
  exact (excludeA x hx E hE hd l h hl).elim

end Q6TwoAxis.Mid25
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl
    · exact reached (by decide) (by decide) D129.route129 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) excludedSite z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
