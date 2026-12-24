import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
def chunk22_0 : List Item := [
(11241,10,0x673da,[]),
(15785,6,0x0,[]),
(19433,10,0x8423a,[]),
(23977,6,0x0,[]),
(27113,9,0x31a86a59,[]),
(27369,8,0x118634a,[]),
(27497,7,0x27f84251,[]),
(31913,6,0x0,[]),
(32041,6,0x0,[]),
(43497,9,0x18d4296f6a59,[]),
(59625,8,0x4a7286329,[]),
(59753,7,0x13cca71,[]),
(68585,10,0x53d1673da,[]),
(73129,6,0x0,[]),
(76265,9,0x75292bef7ae32dea6a59,[]),
(76521,8,0xd318a,[]),
(76649,7,0x3d29fbf39d95e73ff7,[]),
(81065,6,0x1b,[]),
(81193,6,0x0,[]),
(82921,10,0x6e378cf7a,[]),
(84713,8,0x11557b8e4bac,[]),
(84841,7,0x3bf9ca738bff7,[]),
(87465,6,0x1b,[]),
(89257,6,0x1d,[]),
(89385,6,0x0,[]),
(92521,7,0xdce3bceb738fe738bff7,[])]
def chunk22_1 : List Item := [
(92777,7,0x14d4a539bff7,[]),
(97321,6,0x1b,[]),
(100841,9,0xbd292e33b9,[]),
(108777,8,0x31ab318a,[]),
(108905,7,0x5253cd671,[]),
(125033,7,0x14dcbb3cd372cd671,[]),
(527337,10,0xe673da,[]),
(531881,6,0x0,[]),
(535017,9,0x258e6956f7299,[]),
(535273,8,0x18a,[]),
(535401,7,0x2b5ee560ab7b94,[]),
(539817,6,0x0,[]),
(539945,6,0x0,[]),
(541673,10,0x471c8febde537a,[]),
(543465,8,0x2bd8638c,[]),
(543593,7,0xfef2efaf794,[]),
(546217,6,0x0,[]),
(548009,6,0x0,[]),
(548137,6,0x0,[]),
(551145,8,0x3f486329,[]),
(551273,7,0x18c66f0cc797cd6328c394,[]),
(551529,7,0x5638a86394,[]),
(556073,6,0x0,[]),
(559593,9,0x933b9,[]),
(567529,8,0x18b418a,[]),
(567657,7,0x5bdce5ab4,[])]
def chunk22_2 : List Item := [
(583785,7,0x2b5c7218e5ab4,[]),
(590825,10,0xf3bd4673da,[]),
(592361,9,0x37b4673b9,[]),
(592617,8,0xd294c,[]),
(592745,7,0xfffbb7e3f8c,[]),
(595369,6,0x0,[]),
(597161,6,0x0,[]),
(597289,6,0x0,[]),
(600425,7,0x56bdccaadef3fbff5f94,[]),
(600681,7,0x14e7b5e7534a,[]),
(605225,6,0x0,[]),
(606953,8,0xd759ec758a,[]),
(607081,7,0x15a52bcb56978dfef,[]),
(608873,7,0xbaabd7fbfdbf2eac778c,[]),
(611497,6,0x31d,[]),
(611625,6,0x0,[]),
(613417,6,0x0,[]),
(623081,9,0xef3b4f2bb9,[]),
(624873,8,0x195252c,[]),
(625001,7,0x67feef2d5af78c,[]),
(632937,7,0x53dab534a,[]),
(1060265,6,0x0,[]),
(1068457,6,0x0,[]),
(1074601,6,0x0,[]),
(1076393,6,0x0,[]),
(1076521,6,0x0,[])]
def chunk22_3 : List Item := [
(1117609,6,0x6fbe,[]),
(1123753,6,0x5f7e,[]),
(1125673,6,0x1e,[]),
(1131945,6,0xcc7bb,[]),
(1133865,6,0x3f7,[]),
(1140009,6,0x3f7,[]),
(1576361,6,0x0,[]),
(1582505,6,0x0,[]),
(1584297,6,0x0,[]),
(1584425,6,0x0,[]),
(1590697,6,0x311,[]),
(1592489,6,0x18,[]),
(1592617,6,0x11,[]),
(1598633,6,0x18,[]),
(1598761,6,0x11,[]),
(1600553,6,0x18,[]),
(1641769,6,0x1e,[]),
(1647913,6,0x1e,[]),
(2100201,10,0x13673da,[]),
(2104745,6,0x0,[]),
(2116329,8,0x128638c,[]),
(2116457,7,0x4ef08ea348c352,[]),
(2120873,6,0x0,[]),
(2121001,6,0x0,[]),
(2132457,9,0xa7199,[11944447907322413590]),
(2165225,9,0x7fdbdebfbf4bfdf771eef199,[])]
def chunk22_4 : List Item := [
(2165481,8,0xd294c,[]),
(2165609,7,0x4b5ee79de93f8c,[]),
(2170025,6,0x0,[]),
(2170153,6,0x0,[]),
(2181737,7,0x2b78f5efed4b97bcbcaee38c,[14070952872969282710,14646850675185198230]),
(2186281,6,0x0,[]),
(2197737,8,0x32a4a92c,[]),
(2197865,7,0x12f72d2dfb8c,[]),
(2622441,10,0x3ce673da,[]),
(2623977,9,0x354a4bd8ef199,[]),
(2624233,8,0x14c,[]),
(2624361,7,0x1ed73cef3f8c,[]),
(2626985,6,0x0,[]),
(2628777,6,0x0,[]),
(2628905,6,0x0,[]),
(2631913,8,0x18b418a,[]),
(2632041,7,0xe673dacb2def7352,[]),
(2632297,7,0x31af3b4a,[]),
(2636841,6,0x0,[]),
(2638569,8,0x18a,[]),
(2638697,7,0x3549525f84b9ed5a5795fef,[16434519142578821270,15566437120465740950]),
(2640489,7,0x2a18c730aee38c,[]),
(2643113,6,0x0,[]),
(2643241,6,0x0,[]),
(2645033,6,0x0,[]),
(2648169,7,0x42738d7d30c6352,[])]
def chunk22_5 : List Item := [
(2654697,9,0x35464959,[]),
(2656489,8,0x292c,[]),
(2656617,7,0x396b7b8c,[]),
(2664553,7,0xd5b4a,[]),
(2687721,8,0x318a,[]),
(2687849,7,0x7b7fddb4e55fef,[]),
(2689641,7,0x53b5ee6b2a77b8c,[]),
(2692265,6,0x0,[]),
(2692393,6,0x0,[]),
(2694185,6,0x0,[]),
(2703977,7,0x3d8fc7294e7b48f71f47b34a,[]),
(2708521,6,0x0,[]),
(2719977,8,0x1962949,[]),
(2720105,7,0x6f56f6959fefdab6949,[]),
(2721897,7,0xeffdcb7b8c,[]),
(3149225,6,0x0,[]),
(3155369,6,0x0,[]),
(3157161,6,0x0,[]),
(3157289,6,0x0,[]),
(3163561,6,0x0,[]),
(3165353,6,0x0,[]),
(3165481,6,0x0,[]),
(3171625,6,0x0,[]),
(3173417,6,0x0,[]),
(3214633,6,0x1e,[]),
(3671465,6,0x0,[])]
def chunk22_6 : List Item := [
(3673385,6,0x0,[]),
(3679529,6,0x0,[]),
(3681321,6,0x0,[]),
(3687721,6,0xfdbd38,[1929397264229409366]),
(4197353,10,0x18f719a,[]),
(4201897,6,0x6630,[]),
(4205033,9,0x18c6a1866a59,[]),
(4205289,8,0x18a,[]),
(4205417,7,0x4ff2a4a11,[]),
(4209833,6,0x6630,[]),
(4209961,6,0x6630,[]),
(4211689,10,0x8cf7a,[]),
(4213481,8,0x118638c,[]),
(4213609,7,0x4ff2a4a11,[]),
(4216233,6,0x6630,[]),
(4218025,6,0x6630,[]),
(4218153,6,0x6630,[]),
(4221545,7,0x27f94a11,[]),
(4226089,6,0x6630,[]),
(4237545,8,0x8c18a,[]),
(4237673,7,0x4f3495671,[]),
(4260841,10,0x17fdc7bee337a,[]),
(4262633,8,0x35d5454c,[]),
(4262761,7,0x7e37ff7978bf8c,[]),
(4265385,6,0x36fcaeffeef29,[]),
(4267177,6,0x196f729,[])]
def chunk22_7 : List Item := [
(4267305,6,0x3af,[]),
(4270441,7,0xdff5bef3bb9df3bfd6f79ff31,[]),
(4270697,7,0x1bfc75dbc74a,[16439846276412523670,15571764254299443350]),
(4275241,6,0x467beebd18ceef,[5094911031068197206,5952846759882522966]),
(4276969,8,0x6b5d67f6a,[]),
(4277097,7,0x4e7ddce71bdfef,[]),
(4278889,7,0xaf7f1bffbcbc62ac778c,[]),
(4281513,6,0x13caeffeef29,[14318071409787185494,15176007138601511254]),
(4281641,6,0xfcdf29,[]),
(4283433,6,0xcdf29,[]),
(4302953,7,0x663a9c74a,[11900217853079996054,11032135830966915734]),
(4719593,10,0x148f19a,[]),
(4721385,8,0x14c,[]),
(4721513,7,0xe3f8c,[]),
(4724137,6,0x197f630,[]),
(4725929,6,0x6630,[]),
(4726057,6,0x3af,[]),
(4729065,8,0x3106330a,[]),
(4729193,7,0x18e639d8615ca675dad3f8a4331,[]),
(4729449,7,0x8f31aa474a,[]),
(4733993,6,0x6630,[]),
(4735721,8,0x330a,[]),
(4735849,7,0x5694a5637bf7ef,[]),
(4737641,7,0x2bd8638aee38c,[]),
(4740265,6,0xfe630,[]),
(4740393,6,0xcf630,[])]
def chunk22_8 : List Item := [
(4742185,6,0x6630,[]),
(4761705,7,0x471ac474a,[]),
(4784873,8,0x186758a,[]),
(4785001,7,0x57ac76b4e55fef,[]),
(4786793,7,0x46ffef1da6f78c,[]),
(4789417,6,0x3b96f729,[]),
(4789545,6,0xf,[]),
(4791337,6,0x3af,[]),
(4801129,7,0xc71bd7f19a7ff38ef11de334a,[]),
(4805673,6,0x3b96f729,[]),
(5246377,6,0x27dd,[9486219184137969750]),
(5252521,6,0x37dfc7b9de35e,[]),
(5254313,6,0x18,[]),
(5254441,6,0x35e,[]),
(5260713,6,0x3b99ef31,[14269286078873143894]),
(5262505,6,0xcc331,[]),
(5262633,6,0x3b99f731,[]),
(5268649,6,0x18ccf31,[]),
(5268777,6,0x3799ef31,[]),
(5270569,6,0x18cc331,[]),
(5311785,6,0xf,[]),
(5317929,6,0x6ef9dc75e,[]),
(5326121,6,0xfcdf29,[]),
(5768617,6,0xca5fd,[]),
(5770409,6,0x0,[]),
(5770537,6,0xf,[])]
def chunk22_9 : List Item := [
(5776681,6,0x1b8e35e,[2784582014949591126,7396127294814914646]),
(5778473,6,0x18,[]),
(5784873,6,0x1fbc6729,[]),
(5786665,6,0xc6729,[]),
(5792809,6,0x18ce329,[]),
(6293993,9,0x14de35894b18ef199,[4330954409346683414,11926433508812964374]),
(6294249,8,0x2b0c,[]),
(6294377,7,0x25b7c7928bf8c,[14629187020884976790]),
(6298793,6,0x6630,[]),
(6298921,6,0xdc7af,[5952846759880499286]),
(6310505,7,0x10c4758e4a2aee38c,[]),
(6315049,6,0x6630,[]),
(6326505,8,0x5270c,[]),
(6326633,7,0x9c7928c78c,[6493137427794965654,4330813671858328214]),
(6359657,7,0xc69eed2b987bb5a72b8c,[]),
(6364201,6,0x12f,[]),
(6391913,7,0x18ccf794f3295250c,[]),
(6816233,9,0xd2d9266959,[]),
(6816489,8,0x318a,[]),
(6816617,7,0x431a5634e55fef,[]),
(6818153,7,0x1aebfb98e71ccb5f1ea7dfebf8c,[]),
(6818409,7,0x23ac71df4638c,[]),
(6821033,6,0x230,[]),
(6821161,6,0xf,[]),
(6822953,6,0x12f,[]),
(6832745,7,0x1864798d7d186634a,[])]
def chunk22_10 : List Item := [
(6837289,6,0x2230,[]),
(6848745,8,0x62949,[]),
(6848873,7,0x1a97f1992b29,[]),
(6850665,7,0x8fe3894638c,[]),
(6881897,7,0x638f7719a7bb8f7334a,[]),
(6886441,6,0xf,[]),
(6914153,7,0x31a42b28d2149,[]),
(7341481,6,0x27bebf29,[]),
(7343401,6,0xf,[]),
(7349545,6,0x6f5e,[]),
(7351337,6,0x18,[]),
(7357737,6,0x7e729,[]),
(7359529,6,0x6729,[]),
(7865641,6,0x3ef,[]),
(16787945,9,0x1bd4e59,[]),
(16804073,8,0x149,[]),
(16804201,7,0x6f53966779cb31,[]),
(16845289,9,0x1b4a4bec67fb9,[]),
(16853353,7,0x1e567ce54adefcadef595e73ff7,[]),
(17304041,9,0xc67fb9,[]),
(17311977,8,0x18a,[]),
(17312105,7,0xab3ffee7eaab7b94,[]),
(17328233,7,0x9e2794,[]),
(17369449,7,0x7fddbf3feebf8c,[]),
(18876905,9,0x3feef199,[]),
(18942313,7,0x93afff73cef4bbff3f8c,[])]
def chunk22_11 : List Item := [
(19399145,9,0xc93159,[]),
(19401065,7,0x73bff3f8c,[]),
(19409001,7,0x6b4a,[]),
(20981993,8,0x18a,[]),
(20982121,7,0xdea72cd2709cb31,[]),
(21506153,7,0x323a6474a,[]),
(23071081,7,0xdcbafdbe3c7c7dfebf8c,[14557131625870304406,12394807869933666966]),
(23593321,7,0xcad3bcb54b4fd6b4dfef,[]),
(33557481,10,0x13673da,[]),
(33562025,6,0x0,[]),
(33565161,9,0x33dab7b52,[]),
(33565417,8,0x18a,[]),
(33565545,7,0x19cf6a14b7b52,[]),
(33569961,6,0x0,[]),
(33570089,6,0x0,[]),
(33571817,10,0x8cf7a,[]),
(33573609,8,0x2b8c,[]),
(33573737,7,0x1ee5bdd7f29a872f685352,[]),
(33576361,6,0x0,[]),
(33578153,6,0x0,[]),
(33578281,6,0x0,[]),
(33581289,8,0x188334a,[]),
(33581417,7,0xf72f0e5357872f685352,[]),
(33581673,7,0x198d3352,[]),
(33586217,6,0x0,[]),
(33589737,9,0x19ed3352,[])]
def chunk22_12 : List Item := [
(33597673,8,0x1ab418a,[]),
(33597801,7,0x5bdaa5a72,[]),
(33613929,7,0x27aa5a72,[]),
(33620969,10,0x79dea33da,[]),
(33622505,9,0x6956f7bd2e71ac,[]),
(33622761,8,0xd294c,[]),
(33622889,7,0x13fcfdcb578e63ff7,[]),
(33625513,6,0x0,[]),
(33627305,6,0x0,[]),
(33627433,6,0x0,[]),
(33630569,7,0x3daf395efcadef595e73ff7,[]),
(33630825,7,0x4d4af7e7ed5a6e53ff7,[]),
(33635369,6,0x0,[]),
(33637097,8,0x351bb36a,[]),
(33637225,7,0x9fe7adead393ff7,[]),
(33639017,7,0x67e7de5abc63ff7,[]),
(33641641,6,0x0,[]),
(33641769,6,0x0,[]),
(33643561,6,0x0,[]),
(33653225,9,0x329abd34a,[]),
(33655017,8,0x39ab294c,[]),
(33655145,7,0x12f72d5b7b8c,[]),
(33663081,7,0x53dab4f4a,[]),
(34079721,10,0x3ce673da,[7220642490255350806]),
(34081257,9,0x374ab7b94,[]),
(34081513,8,0x14c,[])]
def chunk22_13 : List Item := [
(34081641,7,0x7f394,[]),
(34084265,6,0x0,[]),
(34086057,6,0x0,[]),
(34086185,6,0x0,[]),
(34089193,8,0x31ab418a,[]),
(34089321,7,0x15af720ab7b94,[]),
(34089577,7,0x7394,[]),
(34094121,6,0x0,[]),
(34095849,8,0x18a,[]),
(34095977,7,0xabf95ebf94,[]),
(34097769,7,0x2bb8e2b94,[]),
(34100393,6,0x0,[]),
(34100521,6,0x0,[]),
(34102313,6,0x0,[]),
(34105449,7,0xad639882b94,[]),
(34111977,9,0xe2b94,[11079730390757564950]),
(34113769,8,0x31ab414c,[]),
(34113897,7,0x5bdce5ab4,[]),
(34121833,7,0x1ce5ab4,[]),
(34145001,8,0x318a,[]),
(34145129,7,0x29ed5b4e55fef,[]),
(34146665,7,0xfeffd7e5fbff3f8c,[]),
(34146921,7,0x7f7febf38c,[]),
(34149545,6,0x0,[]),
(34149673,6,0x0,[]),
(34151465,6,0x0,[])]
def chunk22_14 : List Item := [
(34161257,7,0x18fbfb94d5df47b34a,[]),
(34165801,6,0x0,[]),
(34177257,8,0x1a4b18a,[]),
(34177385,7,0xa7b56a7b4a,[]),
(34179177,7,0xff7dcb578c,[]),
(34606505,6,0x0,[]),
(34612649,6,0x0,[]),
(34614441,6,0x0,[]),
(34614569,6,0x0,[]),
(34620841,6,0x0,[]),
(34622633,6,0x0,[]),
(34622761,6,0x0,[]),
(34628777,6,0x0,[]),
(34628905,6,0x0,[]),
(34630697,6,0x0,[]),
(34669993,6,0x777e,[]),
(34671913,6,0x1e,[]),
(34678057,6,0x1e,[]),
(34686249,6,0x3f7,[]),
(35128745,6,0x0,[]),
(35130537,6,0x0,[]),
(35130665,6,0x0,[]),
(35136681,6,0x0,[]),
(35136809,6,0x0,[]),
(35138601,6,0x0,[]),
(35145001,6,0x11,[])]
def chunk22_15 : List Item := [
(35146793,6,0x18,[]),
(35152937,6,0x18,[]),
(35654121,9,0x67b5e83352,[]),
(35654377,8,0x14c,[]),
(35654505,7,0x673da7b352,[]),
(35658921,6,0x0,[]),
(35659049,6,0x0,[]),
(35670633,7,0xcd3352,[]),
(35675177,6,0x0,[]),
(35686633,8,0x1ab414c,[]),
(35686761,7,0x5bdad5a72,[]),
(35719529,7,0x12f73cef4bbff3f8c,[]),
(35719785,7,0x12d7b9e74b8c,[]),
(35724329,6,0x0,[]),
(35752041,7,0x4bdcb4b8c,[]),
(36176361,9,0xcf734cf696a,[]),
(36176617,8,0x18a,[]),
(36176745,7,0x6a9295b4e55fef,[]),
(36178281,7,0xf6b9e77bbff3f8c,[]),
(36178537,7,0x7b5cf3b8c,[]),
(36181161,6,0x0,[]),
(36181289,6,0x0,[]),
(36183081,6,0x0,[]),
(36186217,7,0x621ee6b08f734a,[]),
(36192873,7,0xcc7358e334a,[]),
(36197417,6,0x0,[])]
def chunk22_16 : List Item := [
(36208873,8,0x258a,[]),
(36209001,7,0x356b7b4a,[]),
(36210793,7,0xe5b8c,[]),
(36242025,7,0x31dcf6b8c77b4a,[]),
(36246569,6,0x0,[]),
(36274281,7,0xdffdab7b4a,[]),
(36701609,6,0x0,[]),
(36703401,6,0x0,[]),
(36703529,6,0x0,[]),
(36709673,6,0x0,[]),
(36711465,6,0x0,[]),
(36717865,6,0x0,[]),
(36719657,6,0x0,[]),
(37225769,6,0x0,[]),
(37749737,10,0x719a,[]),
(37751529,8,0x14c,[]),
(37751657,7,0xe3f8c,[]),
(37754281,6,0x6a30,[]),
(37756073,6,0x6a30,[]),
(37756201,6,0x3af,[]),
(37759209,8,0x18d418a,[]),
(37759337,7,0x2f467b50bb352acff1,[]),
(37759593,7,0x6b4a,[]),
(37764137,6,0x6a30,[]),
(37765865,8,0x18a,[]),
(37765993,7,0x139ce71bdfef,[])]
def chunk22_17 : List Item := [
(37767785,7,0x2b8aee38c,[]),
(37770409,6,0x6a30,[]),
(37770537,6,0x6a30,[]),
(37772329,6,0x6a30,[]),
(37791849,7,0xd4f4a,[]),
(37815017,8,0x35b6758a,[]),
(37815145,7,0x13a4a7bd4f4e55fef,[]),
(37816937,7,0xff6fc8df8c,[]),
(37819561,6,0xc7bffffb75f7ffff767ffd669,[]),
(37819689,6,0xf,[]),
(37821481,6,0x3af,[]),
(37831273,7,0x7b3fbbea377b34a,[]),
(37835817,6,0xbd6f3ade69,[]),
(38273769,8,0x318a,[]),
(38273897,7,0x568c76b4e55fef,[7220642490251156630]),
(38275689,7,0x738c,[]),
(38278313,6,0x6230,[]),
(38278441,6,0xf,[]),
(38280233,6,0x3af,[]),
(38283369,7,0x4394d6114c734a,[]),
(38290025,7,0x331ca6b98a334a,[]),
(38294569,6,0x6230,[]),
(38339177,7,0x7b8f7719a7bb8f7334a,[]),
(38343721,6,0xf,[]),
(38798761,6,0x7a5fd,[]),
(38800553,6,0x0,[])]
def chunk22_18 : List Item := [
(38800681,6,0xf,[]),
(38806697,6,0x18,[]),
(38806825,6,0x6f5e,[]),
(38808617,6,0x18,[]),
(38814889,6,0x18c6e78c75a9,[]),
(38815017,6,0x7f7af6de71,[]),
(38816809,6,0x631d6de71,[]),
(38822953,6,0x62f345e71,[]),
(39322921,6,0x3ef,[]),
(39324713,6,0x0,[]),
(39848297,7,0x23e7fb52e634e7cbbff3f8c,[]),
(39848553,7,0xd4b9a74b8c,[]),
(39853097,6,0x12f,[5808732671316271190]),
(39880809,7,0x272e4b8c,[]),
(40370537,7,0xf697a57b5b5b34afaf4b55fef,[]),
(40370793,7,0x14e634f7534a,[]),
(40375337,6,0xf,[]),
(40403049,7,0x118d534a,[]),
(40895785,6,0x3ef,[]),
(50334185,9,0xcf6a72,[]),
(50342121,8,0x418a,[]),
(50342249,7,0x31fff6a74b7b52,[]),
(50358377,7,0x20cd3352,[]),
(50397673,9,0x29ef7bce62f6cf696a,[]),
(50399593,7,0x6b9acf7e56ab58db55cd63ff7,[]),
(50856425,9,0x57b8d829b4,[])]
def chunk22_19 : List Item := [
(50858217,8,0x14c,[]),
(50858345,7,0x77fe7f394,[]),
(50866281,7,0x7394,[]),
(52431081,8,0x14c,[]),
(52431209,7,0xc7ffda7b352,[]),
(52953449,7,0xb2d52f7d72b31cb55fef,[]),
(54536297,7,0x6b4a,[]),
(67111913,10,0x84191,[]),
(67116457,6,0x0,[]),
(67119593,9,0xef31787299,[]),
(67119849,8,0x38c,[]),
(67119977,7,0x4ff0e4291,[]),
(67124393,6,0x0,[]),
(67124521,6,0x0,[]),
(67126249,10,0x4211,[]),
(67128041,8,0x11af78c,[]),
(67128169,7,0x27fe4291,[]),
(67130793,6,0x0,[]),
(67132585,6,0x0,[]),
(67132713,6,0x0,[]),
(67136105,7,0x4ff0e4291,[]),
(67140649,6,0x0,[]),
(67152105,8,0x38c,[]),
(67152233,7,0x279a5671,[]),
(67175401,10,0xf8f3deef1cc,[]),
(67177193,8,0xaef3ac,[])]
def chunk22_20 : List Item := [
(67177321,7,0x13fcfbcb578e63ff7,[]),
(67179945,6,0x0,[]),
(67181737,6,0x0,[]),
(67181865,6,0x0,[]),
(67185001,7,0x6798e67bfee3191f5aac73ff7,[]),
(67185257,7,0x558cfce3de5aae63ff7,[16169630298770293910]),
(67189801,6,0x0,[]),
(67191529,8,0x22aaf62aef3ac,[]),
(67191657,7,0x27f9ee738bff7,[]),
(67193449,7,0x67e7de5abc63ff7,[]),
(67196073,6,0x1d,[]),
(67196201,6,0x0,[]),
(67197993,6,0x0,[]),
(67217513,7,0x23cb578c,[]),
(67634153,10,0x7bbc73f94,[]),
(67635945,8,0x38c,[]),
(67636073,7,0x7f394,[]),
(67638697,6,0x0,[]),
(67640489,6,0x0,[]),
(67640617,6,0x0,[]),
(67643625,8,0x38c,[]),
(67643753,7,0x5fef7ffdcf3f94,[]),
(67644009,7,0x7394,[]),
(67648553,6,0x0,[]),
(67650281,8,0x460aaf78c,[]),
(67650409,7,0x2afef2f5ebf94,[])]
def chunk22_21 : List Item := [
(67652201,7,0x1f8ef2efaf794,[]),
(67654825,6,0x0,[]),
(67654953,6,0x0,[]),
(67656745,6,0x0,[]),
(67676265,7,0x1ce5ab4,[]),
(67699433,8,0x1d5754c,[]),
(67699561,7,0xad295b578e65fef,[]),
(67701353,7,0x7fbfdbf38c,[]),
(67703977,6,0x11,[]),
(67704105,6,0x0,[]),
(67705897,6,0x0,[]),
(67715689,7,0x575feff6fc7f78c,[]),
(67720233,6,0x11,[]),
(68160937,6,0x0,[]),
(68167081,6,0x0,[]),
(68168873,6,0x0,[]),
(68169001,6,0x0,[]),
(68175273,6,0x0,[13999070101230914134]),
(68177065,6,0x0,[]),
(68177193,6,0x0,[]),
(68183209,6,0x0,[]),
(68183337,6,0x0,[]),
(68185129,6,0x0,[]),
(68224425,6,0x27be,[]),
(68226345,6,0x17,[]),
(68232489,6,0x17,[])]
def chunk22_22 : List Item := [
(68240681,6,0x3f7,[]),
(68683177,6,0x27be,[]),
(68684969,6,0x0,[]),
(68685097,6,0xf,[]),
(68691113,6,0x0,[]),
(68691241,6,0x23e,[]),
(68693033,6,0x0,[]),
(68699433,6,0x331,[]),
(68701225,6,0x331,[]),
(68707369,6,0x331,[6505054484507460438]),
(69208553,9,0x7698ef199,[]),
(69208809,8,0x38c,[]),
(69208937,7,0x23c73f8c,[]),
(69213353,6,0x0,[]),
(69213481,6,0x0,[]),
(69225065,7,0xb5faf8f22fee38c,[]),
(69229609,6,0x0,[]),
(69241065,8,0xcc12c,[]),
(69241193,7,0x72d195b8c,[]),
(69273961,7,0x25febffebf3d2bdfdfebf8c,[]),
(69274217,7,0x97dfff5f9e95f8c,[]),
(69278761,6,0x0,[]),
(69306473,7,0x7fdcb4b8c,[]),
(69730793,9,0xfc71bff754fa7199,[]),
(69731049,8,0x14c,[]),
(69731177,7,0x1ca53f0a5b8e65fef,[16146359135171287190])]
def chunk22_23 : List Item := [
(69732713,7,0x1cf5fdfebf8c,[]),
(69732969,7,0x738c,[]),
(69735593,6,0x0,[]),
(69735721,6,0x0,[]),
(69737513,6,0x0,[]),
(69740649,7,0x738c,[]),
(69747305,7,0x14fe3f8c,[15566437120398632342]),
(69751849,6,0x0,[]),
(69763305,8,0x53189,[]),
(69763433,7,0x5a99a3329,[7084835212034906774]),
(69765225,7,0xe5b8c,[]),
(69796457,7,0x1eebffdcf5f8c,[]),
(69801001,6,0x0,[]),
(69828713,7,0x3bcb778cca396e2189,[]),
(70256041,6,0x0,[]),
(70257833,6,0x0,[]),
(70257961,6,0x0,[]),
(70264105,6,0x0,[]),
(70265897,6,0x0,[]),
(70272297,6,0x0,[]),
(70274089,6,0x0,[]),
(70780201,6,0xf,[]),
(71304169,10,0x85211,[]),
(71305961,8,0x38c,[]),
(71306089,7,0x27f87191,[]),
(71308713,6,0x7630,[])]
def chunk22_24 : List Item := [
(71310505,6,0x230,[]),
(71310633,6,0x3af,[]),
(71313641,8,0x638c,[]),
(71313769,7,0x1def3afe533de5692a4331,[]),
(71314025,7,0x27f87191,[15571764254232400022]),
(71318569,6,0x230,[]),
(71320297,8,0x11af78c,[]),
(71320425,7,0x13fce73bfdf1,[]),
(71322217,7,0x27f87191,[]),
(71324841,6,0x230,[]),
(71324969,6,0x230,[]),
(71326761,6,0x230,[]),
(71346281,7,0xab32ccd671,[]),
(71369449,8,0x1d5754c,[]),
(71369577,7,0xfce7de578e65fef,[]),
(71371369,7,0x3f1bffbcbc78c,[]),
(71373993,6,0xee729,[]),
(71374121,6,0xf,[]),
(71375913,6,0x3af,[]),
(71385705,7,0xaebff1ef2f17f78c,[]),
(71390249,6,0x6729,[]),
(71828201,8,0x14c,[]),
(71828329,7,0x15a578e65fef,[]),
(71830121,7,0x738c,[]),
(71832745,6,0x10,[]),
(71832873,6,0xf,[])]
def chunk22_25 : List Item := [
(71834665,6,0x3af,[]),
(71844457,7,0x575fc7f78c,[]),
(71849001,6,0x10,[]),
(71893609,7,0x237ff78e6f78c,[]),
(71898153,6,0xf,[]),
(72353193,6,0x25fd,[14097764463936186454]),
(72354985,6,0x0,[]),
(72355113,6,0xf,[]),
(72361129,6,0x9,[]),
(72361257,6,0x36f,[]),
(72363049,6,0x18,[2496633113775046998]),
(72369321,6,0x6729,[]),
(72369449,6,0xcbf31,[]),
(72371241,6,0x6731,[]),
(72377385,6,0xc6731,[]),
(72877353,6,0x3ef,[]),
(72879145,6,0x0,[]),
(73402985,7,0xc47989478c,[14629187020817868182]),
(73407529,6,0x12f,[]),
(73925225,7,0x111ce38ec478c,[]),
(73929769,6,0xf,[]),
(74450217,6,0x3ef,[14088757814437259350]),
(83896553,8,0x12c,[]),
(83896681,7,0xef2b4cd7f7ad331,[]),
(84420713,7,0x7394,[]),
(85985513,8,0x12c,[])]
def chunk22_26 : List Item := [
(85985641,7,0x73dfebf8c,[]),
(86507881,7,0x532b4f29f6d3dd5b1ab4dfef,[16145798384224475286]),
(88090729,7,0xccb331,[15571764254215623318]),
(100664297,10,0x7bbc73f94,[]),
(100665833,9,0x38dabf94,[]),
(100666089,8,0x38c,[]),
(100666217,7,0x7f394,[]),
(100668841,6,0x0,[]),
(100670633,6,0x0,[]),
(100670761,6,0x0,[]),
(100673769,8,0x38c,[]),
(100673897,7,0x17fbfdcf3f94,[]),
(100674153,7,0x7394,[]),
(100678697,6,0x0,[]),
(100680425,8,0x82b8c,[]),
(100680553,7,0xabf95ebf94,[]),
(100682345,7,0x7f795ebf94,[]),
(100684969,6,0x0,[]),
(100685097,6,0x0,[]),
(100686889,6,0x0,[]),
(100690025,7,0x108c31c82794,[]),
(100696553,9,0xe2b94,[]),
(100698345,8,0x38c,[]),
(100698473,7,0x2bce5ab4,[]),
(100706409,7,0x1ce5ab4,[]),
(100729321,9,0x1fee599b9aaefe314b,[])]
def chunk22_27 : List Item := [
(100729577,8,0x3aa7dd4c,[]),
(100729705,7,0x139ffbcb578e67eef,[]),
(100731241,7,0x71cd6779fef2d5e33bcb55cd63ff7,[]),
(100731497,7,0x3fdbf38c,[]),
(100734121,6,0x0,[]),
(100734249,6,0x0,[]),
(100736041,6,0x0,[]),
(100745833,7,0x9fe7de5abc63ff7,[]),
(100750377,6,0x0,[]),
(100761833,8,0x1c5252c,[]),
(100761961,7,0xf7796ad78c,[]),
(100763753,7,0xffbbcb578c,[]),
(101188073,9,0x778dffbb053f94,[]),
(101188329,8,0x14c,[]),
(101188457,7,0x2bc7728f,[]),
(101189865,8,0x38c,[]),
(101189993,7,0xbfbfd7f394,[]),
(101190249,7,0x738c,[]),
(101192873,6,0x0,[]),
(101193001,6,0x0,[]),
(101194793,6,0x0,[]),
(101197929,7,0x7394,[]),
(101204585,7,0x1fc53f94,[]),
(101209129,6,0x0,[]),
(101220585,8,0x292c,[]),
(101220713,7,0x2bce5ab4,[])]
def chunk22_28 : List Item := [
(101222505,7,0x1cb578c,[]),
(101253737,7,0x7fbfdbf38c,[]),
(101258281,6,0x0,[]),
(101285993,7,0xffbbcb578c,[]),
(101713321,6,0x0,[]),
(101715113,6,0x0,[]),
(101715241,6,0x0,[]),
(101721257,6,0x0,[]),
(101721385,6,0x0,[]),
(101723177,6,0x0,[]),
(101729449,6,0x8,[]),
(101729577,6,0x0,[]),
(101731369,6,0x0,[]),
(101737513,6,0x0,[]),
(101778729,6,0xf,[]),
(102237481,6,0xf,[]),
(102239273,6,0x0,[]),
(102245417,6,0x0,[]),
(102762729,8,0x638c,[]),
(102762857,7,0x17e3bbff3f8c,[]),
(102763113,7,0x2fcf3b8c,[]),
(102767657,6,0x0,[]),
(102795369,7,0xe5b8c,[]),
(103285097,7,0x2dc67b94ff28d4c1495dfef,[]),
(103285353,7,0x738c,[]),
(103289897,6,0x0,[])]
def chunk22_29 : List Item := [
(103317609,7,0xe5b8c,[]),
(103810345,6,0x0,[]),
(103812137,6,0x0,[]),
(104858345,8,0x14c,[]),
(104858473,7,0x273e578e65fef,[]),
(104860265,7,0x738c,[]),
(104862889,6,0x6230,[]),
(104863017,6,0xf,[]),
(104864809,6,0x3af,[]),
(104867945,7,0x17e238c,[]),
(104874601,7,0x14fe3f8c,[]),
(104879145,6,0x230,[]),
(104923753,7,0xff6fc8df8c,[]),
(104928297,6,0xf,[]),
(105382505,7,0x738c,[]),
(105387049,6,0xf,[]),
(105907497,6,0x3ef,[]),
(105909289,6,0x0,[]),
(105915433,6,0x9,[]),
(105923625,6,0x1f79bda9,[]),
(117441001,9,0xef1b5abdb4,[]),
(117442793,8,0x12c,[]),
(117442921,7,0x7bfd7f394,[]),
(117450857,7,0x7394,[]),
(117506409,7,0x1de5aad67da95257f6a6a95feef,[]),
(117965161,7,0x36d5a73f7ff78e6b68f,[])]
def chunk22_30 : List Item := [
(117966953,7,0x738c,[]),
(119539817,7,0x738c,[]),
(134228457,9,0x18d4259,[]),
(134242793,9,0x6159,[]),
(134244585,8,0xa4149,[]),
(134244713,7,0x63509661484b31,[]),
(134285801,9,0xa4a5c673b9,[10780109074111681046,7233401223080886806]),
(134291945,9,0x14953def3959,[]),
(134293865,7,0x7b9e7539cf7e559d637,[]),
(134308201,7,0x5d6324fe559d637,[]),
(134744553,9,0xd673b9,[]),
(134750697,9,0x25ef3959,[10503410375976043030]),
(134752489,8,0x18b418a,[]),
(134752617,7,0x2adee560ab7b94,[]),
(134766953,7,0x18c67108f318956328c394,[]),
(134768745,7,0x4c31cbdaa986394,[]),
(134809961,7,0xfffbb7e5ffeebf8c,[]),
(136317417,9,0x3d8ef199,[]),
(136323561,9,0xf3959,[]),
(136325353,8,0x18b418a,[]),
(136325481,7,0x339ed720cb7b52,[]),
(136339689,8,0xc4149,[]),
(136339817,7,0x269d2752,[]),
(136341609,7,0x2798d72c986352,[]),
(136382825,7,0x12bbddee79de95ffdf3f8c,[]),
(136388969,7,0x17d3f4a,[])]
def chunk22_31 : List Item := [
(136839657,9,0x39464959,[]),
(136841577,7,0xf73cef5ffdf3f8c,[]),
(136847721,7,0x1ee6bcef3f4a,[]),
(136849513,7,0x18863584634a,[]),
(138420713,9,0xf3959,[]),
(138422505,8,0x8c18a,[]),
(138422633,7,0x31ac4259c4e5494331,[]),
(138486121,7,0xf5c74f8bf4a,[]),
(138944873,7,0xa3f948ea8f8bf4a,[16289878387842259094]),
(138946665,7,0x84798d61188e34a,[]),
(140509673,9,0x159,[]),
(140511465,8,0xa4a70c,[]),
(140511593,7,0x312ebf1994798935f18dffeebf8c,[16286513882260481174,14052728467604808854,16430033135000666774,11890404711668171414]),
(140517737,7,0x1a8bf4a,[]),
(140519529,7,0x310d634a,[]),
(140533865,7,0x6729,[]),
(141033833,7,0x73196a7b9e31a9fabad5b52f,[]),
(167774697,9,0xcf6a12,[]),
(167780841,9,0x2e12,[]),
(167782633,8,0x3dcb418a,[]),
(167782761,7,0x19cf6a14b7b52,[]),
(167796969,8,0xa412a,[]),
(167797097,7,0x5a777ea76bbf52,[]),
(167798889,7,0xce635883352,[]),
(167838185,9,0x7bccf7a9a7316a,[]),
(167840105,7,0x38e6b3dcfcbdcb57fe7f197,[])]
def chunk22_32 : List Item := [
(167846249,7,0x1cb72bf3b5957,[]),
(168296937,9,0x57b8df2b94,[10503410375942496790]),
(168298729,8,0x1cb414c,[]),
(168298857,7,0xbffbe7f394,[]),
(168305001,7,0x52bdc7ab94,[]),
(168306793,7,0x3dcc4394,[]),
(169869801,9,0x398bf3212,[11944447907154676246]),
(169871593,8,0x31cb414c,[]),
(169871721,7,0x673da7b352,[]),
(169877737,8,0x31cb418a,[]),
(169877865,7,0x7eb52,[]),
(169879657,7,0x7b9ac4352,[]),
(169893993,7,0x6b52,[]),
(170393961,7,0xb394ce7bee5b94f,[]),
(171974889,8,0x18e418a,[]),
(171975017,7,0xd3f4a,[]),
(171976809,7,0x621ac734a,[]),
(174063977,7,0x4dca64bee5b94f,[5772711020997063830]),
(174065769,7,0xc4b9844b8c,[16430033134967112598,11890404711634617238]),
(201335273,9,0x5e0c83159,[]),
(201337065,8,0x38c,[]),
(201337193,7,0xef3afe5330e72f585331,[]),
(201400681,7,0x4d6a629dfaceb1fda6b57aca77df7,[]),
(201859433,7,0x56fff3f9e53f94,[]),
(201861225,7,0x7394,[]),
(203424233,9,0xef199,[])]
def chunk22_33 : List Item := [
(203426025,8,0xe412c,[]),
(203426153,7,0x23c75ffeebf8c,[]),
(203432169,8,0x3149,[]),
(203432297,7,0x1356671fa60b55ed0629cf,[]),
(203434089,7,0x23cc238c,[]),
(203448425,7,0x6729,[]),
(203948393,7,0x532d4f29f57bad5b52f,[16146919885967105174,16145798384107034774]),
(205529449,7,0x2b063f3053f31,[]),
(205531241,7,0x18e333883331,[]),
(234881513,9,0xef1b053f94,[]),
(234883305,8,0x38c,[]),
(234883433,7,0xbffdd7f394,[]),
(234889449,8,0x7b968318a,[]),
(234889577,7,0x56fff3f9e53f94,[]),
(234891369,7,0x7394,[]),
(234905705,7,0x5e0abc149e621052794,[]),
(234946921,7,0x3bcb578cff3bc7359fef2d5ef1cd67eef,[]),
(235405673,7,0x72d5a73fff778e6f28f,[]),
(235407465,7,0x738c,[]),
(236978537,7,0xe5b8cfbb92bffdc7358f,[]),
(236980329,7,0x3afcc238c,[]),
(236986473,7,0x3afcb438cb3f8e6310a,[]),
(239083625,7,0x6390471957f1ccbb10a,[]),
(268438505,10,0x5994b7fda,[]),
(268443049,6,0x0,[]),
(268454633,8,0x8334a,[])]
def chunk22_34 : List Item := [
(268454761,7,0x4ff784251,[]),
(268459177,6,0x0,[]),
(268459305,6,0x0,[]),
(268470761,9,0x2aa657b9,[]),
(268503529,9,0xbfb74bcaffab3b9,[]),
(268503785,8,0x3516458a,[]),
(268503913,7,0x9fe7ed2aac73ff7,[]),
(268508329,6,0x0,[]),
(268508457,6,0x0,[]),
(268520041,7,0x19f9f6738bff7,[]),
(268524585,6,0x0,[]),
(268536041,8,0x1962989,[]),
(268536169,7,0xecf3dcd671,[]),
(268960745,10,0xf39ffffb7a,[]),
(268962281,9,0xdd5594affb9,[]),
(268962537,8,0x18a,[]),
(268962665,7,0x15a569ed2aac75fef,[]),
(268965289,6,0x0,[]),
(268967081,6,0x0,[]),
(268967209,6,0x0,[]),
(268970217,8,0x634a,[]),
(268970345,7,0x2f2c6bcfbea59a6a57a4331,[]),
(268970601,7,0x23af3b4a,[]),
(268975145,6,0x0,[]),
(268976873,8,0x118334a,[]),
(268977001,7,0x15a5694ad6378dfef,[])]
def chunk22_35 : List Item := [
(268978793,7,0x14a57f2bd211,[]),
(268981417,6,0x0,[]),
(268981545,6,0x0,[]),
(268983337,6,0x0,[]),
(268986473,7,0x215ac671054b31,[]),
(268993001,9,0x4959,[]),
(268994793,8,0x3149,[]),
(268994921,7,0x295ce6b1,[]),
(269002857,7,0xd5b4a,[]),
(269026025,8,0x34f63d8a,[]),
(269026153,7,0x2b4a559ed5b4e55fef,[]),
(269027689,7,0x198f5b4aff294b1beee53dafaac6dfef,[]),
(269027945,7,0x14fb1fff5f5ea5f4a,[]),
(269030569,6,0x11,[]),
(269030697,6,0x0,[]),
(269032489,6,0x0,[]),
(269042281,7,0xc7d3ed7fa97d7914bbf4a,[]),
(269046825,6,0x11,[]),
(269058281,8,0x1962949,[]),
(269058409,7,0xff735a7729,[]),
(269060201,7,0x7fb9ad329,[]),
(269487529,6,0x0,[]),
(269493673,6,0x0,[]),
(269495465,6,0x0,[]),
(269495593,6,0x0,[]),
(269501865,6,0x0,[])]
def chunk22_36 : List Item := [
(269503657,6,0x0,[]),
(269503785,6,0x0,[]),
(269509801,6,0x0,[]),
(269509929,6,0x0,[]),
(269511721,6,0x0,[]),
(269552937,6,0x17,[]),
(269559081,6,0x17,[]),
(269567273,6,0x3f7,[]),
(270009769,6,0x3d3e,[]),
(270011561,6,0x0,[]),
(270011689,6,0x2ef,[]),
(270017833,6,0x23e,[]),
(270019625,6,0x0,[]),
(270026025,6,0x11,[]),
(270027817,6,0x11,[]),
(270033961,6,0x11,[]),
(270535145,9,0x1bd415894199,[]),
(270535401,8,0x18a,[]),
(270535529,7,0x4efff3f5e63f52,[]),
(270539945,6,0x0,[]),
(270540073,6,0x0,[]),
(270551657,7,0x106635183352,[]),
(270556201,6,0x0,[]),
(270567657,8,0x3149,[]),
(270567785,7,0x27ad5a72,[]),
(270600809,7,0x7fbfbbeb4a,[])]
def chunk22_37 : List Item := [
(270605353,6,0x0,[]),
(270633065,7,0x6a599cb29,[]),
(271059305,7,0x1666ad297f52976ccee5394db2c6dfef,[]),
(271059561,7,0x6b4a,[]),
(271064105,6,0x0,[]),
(271091817,7,0x2d2ccb29,[]),
(271582633,6,0x0,[]),
(271584553,6,0x0,[]),
(271590697,6,0x0,[]),
(271592489,6,0x0,[]),
(271598889,6,0x0,[]),
(271600681,6,0x0,[]),
(272106793,6,0xf,[]),
(272632553,8,0x18a,[]),
(272632681,7,0x13fce73bfdf1,[]),
(272637097,6,0x230,[]),
(272637225,6,0x3af,[]),
(272648809,7,0x27f94a11,[]),
(272653353,6,0x230,[]),
(272697961,7,0x1bfc75dbc74a,[]),
(272702505,6,0x12f,[]),
(273154793,8,0x116458a,[]),
(273154921,7,0x15a476c76b4e55fef,[]),
(273156713,7,0xc4758a474a,[]),
(273159337,6,0x230,[]),
(273159465,6,0xf,[])]
def chunk22_38 : List Item := [
(273161257,6,0x12f,[]),
(273164393,7,0x63198eb08c474a,[]),
(273171049,7,0x31f88eb148bf4a,[]),
(273175593,6,0x230,[]),
(273220201,7,0x55cfd3aab73f4a,[]),
(273224745,6,0xf,[]),
(273679785,6,0x13dbf29,[]),
(273681577,6,0x10,[]),
(273681705,6,0xea7af,[]),
(273687721,6,0x4f29,[]),
(273687849,6,0x6f6f,[]),
(273689641,6,0x209,[]),
(273696041,6,0x6731,[]),
(273697833,6,0x6731,[]),
(273703977,6,0xde731,[]),
(274203945,6,0x3ef,[14088757814237505622]),
(274205737,6,0x0,[]),
(274729321,7,0x33338ff798c9db9f7298272c6dfef,[]),
(274729577,7,0x6b4a,[]),
(274734121,6,0x12f,[]),
(274761833,7,0xccf29,[]),
(275776809,6,0x3ef,[]),
(285215209,9,0xacd94affb9,[]),
(285280617,7,0x3b94a58dfd58d95671a7669ed6ac6bff7,[]),
(285737449,9,0x6959,[]),
(285739241,8,0x149,[])]
def chunk22_39 : List Item := [
(285739369,7,0xab1b4ac7fdca52c6d2a9ed6ac6dfef,[]),
(285747305,7,0x6b4a,[]),
(287312233,7,0x1667efff3f5e63f52,[]),
(301992425,9,0x3ecf6bd783352,[]),
(301992681,8,0x18a,[]),
(301992809,7,0x4efff3f5e63f52,[]),
(301997225,6,0x0,[]),
(301997353,6,0x0,[]),
(302008937,7,0x16bbd9a83352,[]),
(302013481,6,0x0,[]),
(302024937,8,0x1ab418a,[]),
(302025065,7,0x27ad5a72,[]),
(302057833,7,0x29ccab1bfb335ab4e558d9ccb76ac6bff7,[]),
(302058089,7,0x27f9b3dab4f4e53ff7,[]),
(302062633,6,0x0,[]),
(302090345,7,0x7fdab4f4a,[]),
(302514665,9,0x418ff2f4cf696a,[]),
(302514921,8,0x18a,[]),
(302515049,7,0x2b5d5b4e55fef,[]),
(302516457,8,0x31ab418a,[]),
(302516585,7,0x1666b5697d4e6558dad9ccb76ac6dfef,[]),
(302516841,7,0x2faf3b4a,[]),
(302519465,6,0x0,[]),
(302519593,6,0x0,[]),
(302521385,6,0x0,[]),
(302524521,7,0x3afac234a,[])]
def chunk22_40 : List Item := [
(302531177,7,0xc7df51bbf4a,[]),
(302535721,6,0x0,[]),
(302547177,8,0x312a,[]),
(302547305,7,0x356a5b4a,[]),
(302549097,7,0xd5b4a,[]),
(302580329,7,0x51fff5f5ea5f4a,[]),
(302584873,6,0x0,[]),
(302612585,7,0x7fdab534a,[]),
(303039913,6,0x0,[]),
(303041705,6,0x0,[]),
(303041833,6,0x0,[]),
(303047849,6,0x0,[]),
(303047977,6,0x0,[]),
(303049769,6,0x0,[]),
(303056041,6,0x0,[]),
(303056169,6,0x0,[]),
(303057961,6,0x0,[]),
(303064105,6,0x0,[]),
(303564073,6,0xf,[]),
(303565865,6,0x0,[]),
(304089449,7,0x1667efff3f5e63f52,[]),
(304089705,7,0x6b52,[]),
(304094249,6,0x0,[]),
(304121961,7,0x1ad5a72,[]),
(305136937,6,0x0,[]),
(306186857,7,0x6b4a,[])]
def chunk22_41 : List Item := [
(306191401,6,0x12f,[]),
(306709097,7,0x2888e9cea474a,[]),
(306713641,6,0xf,[]),
(307234089,6,0x3ef,[]),
(307235881,6,0x0,[]),
(307242025,6,0x9,[]),
(318769385,8,0x18a,[]),
(318769513,7,0x1667efff3f5e63f52,[]),
(319291753,7,0x2965aa5f5fb4e5a976a59cb55fef,[]),
(319293545,7,0x6b4a,[]),
(335545321,10,0x85e11,[]),
(335547113,8,0x105414c,[]),
(335547241,7,0x4ff3fcef1,[]),
(335549865,6,0x0,[]),
(335551657,6,0x0,[]),
(335551785,6,0x0,[]),
(335554793,8,0x18862f062b29,[]),
(335554921,7,0x27bff773be67b9fe559df31,[]),
(335555177,7,0x27f9aa53fcef1,[16169630298501923990,14436857148135035030]),
(335559721,6,0x0,[]),
(335561449,8,0x106418a,[]),
(335561577,7,0x4ff3fcef1,[]),
(335563369,7,0x4fecfcef1,[]),
(335565993,6,0x0,[]),
(335566121,6,0x0,[]),
(335567913,6,0x0,[])]
def chunk22_42 : List Item := [
(335587433,7,0x4f2acd671,[]),
(335610601,8,0xf63d8a,[]),
(335610729,7,0x4e7f5a98a77eef,[]),
(335612521,7,0x4ff3b55ae63ff7,[]),
(335615145,6,0x0,[]),
(335615273,6,0x0,[]),
(335617065,6,0x0,[]),
(335626857,7,0x13fce738bff7,[]),
(335631401,6,0x0,[]),
(336069353,8,0xf63d8a,[]),
(336069481,7,0x56955a98a75fef,[]),
(336071273,7,0x20a73ead7bdcc,[]),
(336073897,6,0x0,[]),
(336074025,6,0x0,[]),
(336075817,6,0x0,[]),
(336078953,7,0x88331783159c420c55f31,[]),
(336085609,7,0xad2b4a56b1bdfef,[]),
(336090153,6,0x0,[]),
(336134761,7,0xad2957596e55fef,[]),
(336139305,6,0x0,[]),
(336594345,6,0x0,[]),
(336596137,6,0x0,[]),
(336596265,6,0x0,[]),
(336602281,6,0x0,[]),
(336602409,6,0x0,[]),
(336604201,6,0x0,[])]
def chunk22_43 : List Item := [
(336610473,6,0x0,[]),
(336610601,6,0x0,[]),
(336612393,6,0x0,[]),
(336618537,6,0x0,[]),
(336659753,6,0xf,[]),
(337118505,6,0xf,[]),
(337120297,6,0x0,[]),
(337126441,6,0x9,[]),
(337643753,8,0x31986189,[]),
(337643881,7,0x7599cce3fee5304b1b294fb94db2c6dfef,[]),
(337644137,7,0x420a73e6d7bdcc,[]),
(337648681,6,0x0,[]),
(337676393,7,0xccf29,[]),
(338166121,7,0xbcaf2975172fb1725e5ddde5ab4dfef,[16217855977993967766,14485082827627078806]),
(338166377,7,0x292a4bf27596e55fef,[14413585984535963030,16146359134902851990]),
(338170921,6,0x0,[]),
(338198633,7,0xa5a59a4b29,[]),
(338691369,6,0x0,[]),
(338693161,6,0x0,[]),
(339739369,8,0xf63d8a,[]),
(339739497,7,0x139fe73bfe2f,[]),
(339741289,7,0x9fe1794191,[]),
(339743913,6,0x230,[]),
(339744041,6,0xf,[]),
(339745833,6,0x12f,[]),
(339748969,7,0x106418ace21062b31,[])]
def chunk22_44 : List Item := [
(339755625,7,0x13fce73bfdf1,[]),
(339760169,6,0x230,[]),
(339804777,7,0x3f39cd6e55fef,[]),
(339809321,6,0xf,[]),
(340263529,7,0x15a396e55fef,[]),
(340268073,6,0xf,[]),
(340788521,6,0x3ef,[]),
(340790313,6,0x0,[]),
(340796457,6,0x329,[]),
(340804649,6,0x6729,[]),
(352331881,7,0x420c82b3062b31,[16169630298485147286,14436857148118258326]),
(354420841,7,0x6729,[]),
(369099241,9,0x6de0c736f4829d09bd4b,[]),
(369099497,8,0xf63d8a,[]),
(369099625,7,0x4e7f5a98a77eef,[]),
(369101033,8,0x2ab04ffb78292c,[]),
(369101161,7,0x2ae6558dfb18d8d5ccb76ac6bff7,[]),
(369101417,7,0x9fe6eb55ae63ff7,[]),
(369104041,6,0x0,[]),
(369104169,6,0x0,[]),
(369105961,6,0x0,[]),
(369109097,7,0xc5314eb32cc57e6a6299eb4eca73ff7,[]),
(369115753,7,0x13fce738bff7,[]),
(369120297,6,0x0,[]),
(369131753,8,0x62949,[]),
(369131881,7,0x1395671,[])]
def chunk22_45 : List Item := [
(369133673,7,0x11b56ac,[]),
(369164649,7,0x2b19fda95fda95feef,[]),
(369164905,7,0x4e7fb4d6e57eef,[]),
(369169449,6,0x0,[]),
(369197161,7,0xace69,[]),
(369623401,7,0x36d5a37ed4ada95dfef,[]),
(369623657,7,0x2b57596e55fef,[]),
(369625193,7,0xfdaad7b5305250c,[]),
(369628201,6,0x0,[]),
(369655913,7,0x295952a9,[]),
(370148521,6,0x0,[]),
(370148649,6,0x0,[]),
(370150441,6,0x0,[]),
(370156585,6,0x0,[]),
(370164777,6,0x0,[]),
(371198057,7,0x97ecd7b5305250c,[]),
(373293673,7,0x27374d6e55fef,[]),
(373298217,6,0xf,[]),
(385876201,8,0x2949,[]),
(385876329,7,0x5cab38fda95fda95feef,[]),
(385878121,7,0x6b9ac4fe36ab58db55cd63ff7,[]),
(402655721,9,0xbd60ca57b9,[]),
(402661865,9,0xf3959,[]),
(402663657,8,0x6412a,[]),
(402663785,7,0xc6af09661384b31,[]),
(402677993,8,0x9c149,[])]
def chunk22_46 : List Item := [
(402678121,7,0x26acab31,[]),
(402679913,7,0xa8633882b31,[]),
(402719209,9,0x3e4cf7559,[]),
(402721129,7,0xee529637f5636758fea9ed6ac6fdf7,[]),
(402727273,7,0x1cb72bf3b5957,[]),
(403177961,9,0x1d6f559,[]),
(403179753,8,0x3149,[]),
(403179881,7,0x15636958fe97ff729bd609ab1af,[]),
(403186025,7,0x23a73f4a,[]),
(403187817,7,0x23ac234a,[]),
(404750825,9,0x159,[]),
(404752617,8,0x3149,[]),
(404752745,7,0x5afff3f5e63f52,[]),
(404758761,8,0x6412a,[]),
(404758889,7,0x7eb52,[]),
(404760681,7,0x6b52,[]),
(404775017,7,0x6b52,[]),
(405274985,7,0x12cb53ed4bed5b52f,[]),
(406855913,8,0x6412a,[]),
(406856041,7,0x26acab31,[]),
(406857833,7,0xc2b3882b31,[16439846276009936534]),
(408945001,7,0x4da9547ed5b52f,[]),
(408946793,7,0xacab29,[]),
(436208105,9,0x398b7be12,[]),
(436209897,8,0x2e9b418a,[]),
(436210025,7,0x5afff3f5e63f52,[])]
def chunk22_47 : List Item := [
(436216041,8,0x6412a,[]),
(436216169,7,0x107eb52,[]),
(436217961,7,0x6b52,[]),
(436232297,7,0x6b52,[]),
(436273513,7,0x27672bee5b95f7596e57eef,[]),
(436732265,7,0x52ce54bee5b94f,[]),
(436734057,7,0x825eebeb08b3f4a,[]),
(438305129,7,0x1d3b4beb73a4f,[]),
(438306921,7,0xb3f504bf52,[]),
(438313065,7,0x6b4a,[]),
(440410217,7,0x6b4a,[]),
(469770473,8,0x64149,[]),
(469770601,7,0x159daefcce7753f31,[]),
(469772393,7,0x2f06418ace21062b31,[16169630298367706774]),
(471859561,7,0x26d4fdb05b52f,[]),
(471861353,7,0x1053f2a73f29,[]),
(471867497,7,0x6729,[]),
(503316713,8,0x65e0abc149,[]),
(503316841,7,0x36758fd696fd696feef,[]),
(503318633,7,0xd7358a4fe36ad597,[]),
(503324777,7,0x396e57e7645957,[]),
(2147486697,10,0xf719a,[]),
(2147491241,6,0x0,[]),
(2147494377,9,0x635066a59,[]),
(2147494633,8,0x18a,[]),
(2147494761,7,0x270d4251,[])]
def chunk22_48 : List Item := [
(2147499177,6,0x0,[]),
(2147499305,6,0x0,[]),
(2147501033,10,0x8cf7a,[]),
(2147502825,8,0x118638c,[]),
(2147502953,7,0x1384251,[]),
(2147505577,6,0x0,[]),
(2147507369,6,0x0,[]),
(2147507497,6,0x0,[]),
(2147510505,8,0x27286329,[]),
(2147510633,7,0x31a86a5986a9384b31,[]),
(2147510889,7,0x13d4251,[]),
(2147515433,6,0x0,[]),
(2147518953,9,0x199,[]),
(2147526889,8,0x8c18a,[]),
(2147527017,7,0x13cca71,[]),
(2147543145,7,0x4f19cca71,[]),
(2147550185,10,0x6523ef719a,[]),
(2147551721,9,0x1b4a4bbdef199,[]),
(2147551977,8,0xd294c,[]),
(2147552105,7,0x946fcabf8c,[]),
(2147554729,6,0x379,[]),
(2147556521,6,0x338,[]),
(2147556649,6,0x0,[]),
(2147559785,7,0x18d7acca5f52cdef3d5f5394b31,[]),
(2147560041,7,0x3291beb4a,[]),
(2147564585,6,0x0,[])]
def chunk22_49 : List Item := [
(2147566313,8,0x3516336a,[]),
(2147566441,7,0x1494e7ad4e51,[]),
(2147568233,7,0x54a37e46eaee38c,[]),
(2147570857,6,0x338,[]),
(2147570985,6,0x379,[]),
(2147572777,6,0x338,[]),
(2147582441,9,0x6a9b96d59,[]),
(2147584233,8,0x195252c,[]),
(2147584361,7,0x4796acbb1f578c,[]),
(2147592297,7,0x23ab4f4a,[]),
(2148008937,10,0x1e7719a,[]),
(2148010473,9,0xdef199,[]),
(2148010729,8,0x14c,[]),
(2148010857,7,0x157f394,[]),
(2148013481,6,0x0,[]),
(2148015273,6,0x0,[]),
(2148015401,6,0x0,[]),
(2148018409,8,0x18b418a,[]),
(2148018537,7,0x15af73d682b94,[]),
(2148018793,7,0x7394,[]),
(2148023337,6,0x0,[]),
(2148025065,8,0x18a,[]),
(2148025193,7,0x2afef235ebf94,[]),
(2148026985,7,0xaee38a86394,[]),
(2148029609,6,0x0,[]),
(2148029737,6,0x0,[])]
def chunk22_50 : List Item := [
(2148031529,6,0x0,[]),
(2148034665,7,0x139c72a986394,[]),
(2148041193,9,0x4959,[]),
(2148042985,8,0x292c,[]),
(2148043113,7,0x15e5ab4,[]),
(2148051049,7,0xe5ab4,[]),
(2148074217,8,0xd318a,[]),
(2148074345,7,0x3fdca6bcea3f4a,[]),
(2148075881,7,0x7badbf3ddabf8c,[]),
(2148076137,7,0xbf38c,[]),
(2148078761,6,0x0,[]),
(2148078889,6,0x0,[]),
(2148080681,6,0x0,[]),
(2148090473,7,0x63fb8f729ae3e9dc334a,[]),
(2148095017,6,0x0,[]),
(2148106473,8,0x1962949,[]),
(2148106601,7,0x5335a7729,[]),
(2148108393,7,0xb578c,[]),
(2148535721,6,0x0,[]),
(2148541865,6,0x0,[]),
(2148543657,6,0x0,[]),
(2148543785,6,0x0,[]),
(2148550057,6,0x0,[]),
(2148551849,6,0x0,[]),
(2148551977,6,0x0,[]),
(2148557993,6,0x0,[])]
def chunk22_51 : List Item := [
(2148558121,6,0x0,[]),
(2148559913,6,0x0,[]),
(2148599209,6,0x253e,[]),
(2148601129,6,0x2fe,[]),
(2148607273,6,0x2fe,[]),
(2148615465,6,0x1b7,[]),
(2149057961,6,0x0,[]),
(2149059753,6,0x0,[]),
(2149059881,6,0x0,[]),
(2149065897,6,0x0,[]),
(2149066025,6,0x0,[]),
(2149067817,6,0x0,[]),
(2149074217,6,0x11,[]),
(2149076009,6,0x18,[]),
(2149082153,6,0x18,[]),
(2149583337,9,0x5318ef199,[]),
(2149583593,8,0x14c,[]),
(2149583721,7,0x7bdc66bd683352,[]),
(2149588137,6,0x0,[]),
(2149588265,6,0x0,[]),
(2149599849,7,0x198d3352,[]),
(2149604393,6,0x0,[]),
(2149615849,8,0x292c,[]),
(2149615977,7,0xcd5a72,[]),
(2149648745,7,0x27def6a5cf3bd2f3f8c,[]),
(2149649001,7,0x1ed4b9e74b8c,[])]
def chunk22_52 : List Item := [
(2149653545,6,0x0,[]),
(2149681257,7,0x25cb4b8c,[]),
(2150105577,9,0xd516c96959,[]),
(2150105833,8,0x18a,[]),
(2150105961,7,0x1ec735e73f4a,[]),
(2150107497,7,0xf635cf3a52b3f8c,[]),
(2150107753,7,0x31cf3b8c,[]),
(2150110377,6,0x0,[]),
(2150110505,6,0x0,[]),
(2150112297,6,0x0,[]),
(2150115433,7,0x18863584634a,[]),
(2150122089,7,0x663586634a,[]),
(2150126633,6,0x0,[]),
(2150138089,8,0x62949,[]),
(2150138217,7,0x5a5992b29,[]),
(2150140009,7,0x5b8c,[]),
(2150171241,7,0x18ee7b5e7534a,[]),
(2150175785,6,0x0,[]),
(2150203497,7,0x2c8d2b3662149,[]),
(2150630825,6,0x0,[]),
(2150632617,6,0x0,[]),
(2150632745,6,0x0,[]),
(2150638889,6,0x0,[]),
(2150640681,6,0x0,[]),
(2150647081,6,0x0,[]),
(2150648873,6,0x0,[])]
def chunk22_53 : List Item := [
(2151154985,6,0x0,[]),
(2151678953,10,0x719a,[]),
(2151680745,8,0x14c,[]),
(2151680873,7,0x270af191,[]),
(2151683497,6,0x6630,[]),
(2151685289,6,0x6630,[]),
(2151685417,6,0x6630,[]),
(2151688425,8,0x8c18a,[]),
(2151688553,7,0x631a8619a96718d4e5494331,[]),
(2151688809,7,0x1386951,[]),
(2151693353,6,0x6630,[]),
(2151695081,8,0x18a,[]),
(2151695209,7,0x1394a11,[]),
(2151697001,7,0x1387191,[]),
(2151699625,6,0x6630,[]),
(2151699753,6,0x6630,[]),
(2151701545,6,0x6630,[]),
(2151721065,7,0x158cd671,[]),
(2151744233,8,0x3516458a,[]),
(2151744361,7,0xdc7578bf4a,[]),
(2151746153,7,0x763cbc78c,[]),
(2151748777,6,0x195ef29,[]),
(2151748905,6,0xf,[]),
(2151750697,6,0x652f,[]),
(2151760489,7,0x7b371d5e3dc334a,[]),
(2151765033,6,0x32bddf29,[])]
def chunk22_54 : List Item := [
(2152202985,8,0x318a,[]),
(2152203113,7,0xa47548bf4a,[]),
(2152204905,7,0x738c,[]),
(2152207529,6,0x6630,[]),
(2152207657,6,0xf,[]),
(2152209449,6,0x6630,[]),
(2152212585,7,0x4238d61188e34a,[]),
(2152219241,7,0x191c6a916634a,[]),
(2152223785,6,0x6630,[]),
(2152268393,7,0x638f7719a7bb9c7334a,[]),
(2152272937,6,0xf,[]),
(2152727977,6,0x137f729,[]),
(2152729769,6,0x0,[]),
(2152729897,6,0x3af,[262847697039007830]),
(2152735913,6,0x18,[]),
(2152736041,6,0x1b7e35e,[]),
(2152737833,6,0x18,[]),
(2152744105,6,0x6729,[]),
(2152744233,6,0x199bf31,[]),
(2152746025,6,0x6731,[]),
(2152752169,6,0xc6731,[]),
(2153252137,6,0x772f,[]),
(2153253929,6,0x0,[]),
(2153777513,7,0xc4b198f3126e2518bf8c,[]),
(2153777769,7,0x8eb1c9478c,[]),
(2153782313,6,0x6630,[])]
def chunk22_55 : List Item := [
(2153810025,7,0x238e478c,[]),
(2154299753,7,0x6f52d633a5c94c53f29,[]),
(2154300009,7,0x11e634e4634a,[]),
(2154304553,6,0xf,[]),
(2154332265,7,0x231946329,[]),
(2154825001,6,0x26f,[]),
(2164263401,9,0xef199,[]),
(2164271337,8,0x18a,[]),
(2164271465,7,0x6f53966709cb31,[]),
(2164287593,7,0xacab31,[]),
(2164326889,9,0x6d6cdc99b73159,[]),
(2164328809,7,0x232ec6fcabf8c,[]),
(2164785641,9,0x3159,[]),
(2164787433,8,0x12c,[]),
(2164787561,7,0x157f394,[]),
(2164795497,7,0x7394,[]),
(2166360297,8,0x12c,[]),
(2166360425,7,0x1ee335eb3352,[]),
(2166882665,7,0x18f9664a53f29,[]),
(2168465513,7,0xacab31,[]),
(2181039081,10,0x719a,[]),
(2181040617,9,0x19a83352,[]),
(2181040873,8,0x14c,[]),
(2181041001,7,0x3dc66bd683352,[]),
(2181043625,6,0x0,[]),
(2181045417,6,0x0,[])]
def chunk22_56 : List Item := [
(2181045545,6,0x0,[]),
(2181048553,8,0x31ab418a,[]),
(2181048681,7,0xcf6bd683352,[]),
(2181048937,7,0x6b52,[]),
(2181053481,6,0x0,[]),
(2181055209,8,0x18a,[]),
(2181055337,7,0x1fa63f52,[]),
(2181057129,7,0xcd3352,[]),
(2181059753,6,0x0,[]),
(2181059881,6,0x0,[]),
(2181061673,6,0x0,[]),
(2181064809,7,0x6635883352,[]),
(2181071337,9,0xd3352,[]),
(2181073129,8,0x1ab414c,[]),
(2181073257,7,0x19aa5a72,[]),
(2181081193,7,0x1aa5a72,[]),
(2181104105,9,0x3de67bd4d6fcd6696a,[]),
(2181104361,8,0xd318a,[]),
(2181104489,7,0x3e97d3f4a,[]),
(2181106025,7,0x251f4afcabf8c,[]),
(2181106281,7,0x12bf38c,[]),
(2181108905,6,0x0,[]),
(2181109033,6,0x0,[]),
(2181110825,6,0x0,[]),
(2181120617,7,0x18fa5f4fbb34a,[]),
(2181125161,6,0x0,[])]
def chunk22_57 : List Item := [
(2181136617,8,0x1a4b18a,[]),
(2181136745,7,0x53569b34a,[]),
(2181138537,7,0x25cb578c,[]),
(2181562857,9,0x2b8df2b94,[]),
(2181563113,8,0x18a,[]),
(2181563241,7,0x7f394,[]),
(2181564649,8,0x31ab414c,[]),
(2181564777,7,0x157f394,[]),
(2181565033,7,0x738c,[]),
(2181567657,6,0x0,[]),
(2181567785,6,0x0,[]),
(2181569577,6,0x0,[]),
(2181572713,7,0x635cc4394,[]),
(2181579369,7,0xae2b94,[]),
(2181583913,6,0x0,[]),
(2181595369,8,0x258a,[]),
(2181595497,7,0xae5ab4,[]),
(2181597289,7,0xb578c,[]),
(2181628521,7,0x1ee535e7534a,[]),
(2181633065,6,0x0,[]),
(2181660777,7,0x29ab534a,[]),
(2182088105,6,0x0,[]),
(2182089897,6,0x0,[]),
(2182090025,6,0x0,[]),
(2182096041,6,0x0,[]),
(2182096169,6,0x0,[])]
def chunk22_58 : List Item := [
(2182097961,6,0x0,[]),
(2182104233,6,0x0,[]),
(2182104361,6,0x0,[]),
(2182106153,6,0x0,[]),
(2182112297,6,0x0,[]),
(2182153513,6,0x1fe,[]),
(2182612265,6,0x0,[]),
(2182614057,6,0x0,[]),
(2182620201,6,0x0,[]),
(2183137513,8,0x31ab414c,[]),
(2183137641,7,0x7bdc66bd683352,[]),
(2183137897,7,0x35cf3b8c,[]),
(2183142441,6,0x0,[]),
(2183170153,7,0x95b8c,[]),
(2183659881,7,0x3dcd79cc63f4a,[]),
(2183660137,7,0x639af3b4a,[]),
(2183664681,6,0x0,[]),
(2183692393,7,0x5b4a,[]),
(2184185129,6,0x0,[]),
(2184186921,6,0x0,[]),
(2185233129,8,0x18a,[]),
(2185233257,7,0xd3f4a,[]),
(2185235049,7,0x738c,[]),
(2185237673,6,0x6a30,[]),
(2185237801,6,0xf,[]),
(2185239593,6,0x6a30,[])]
def chunk22_59 : List Item := [
(2185242729,7,0x1885348c734a,[]),
(2185249385,7,0xcd334a,[]),
(2185253929,6,0x6a30,[]),
(2185298537,7,0x3a3abc74a,[]),
(2185303081,6,0xf,[]),
(2185757289,7,0xe535c7534a,[]),
(2185761833,6,0xf,[]),
(2186282281,6,0xf,[]),
(2186284073,6,0x0,[]),
(2186290217,6,0x18,[]),
(2186298409,6,0x62f3c3da9,[]),
(2197815785,9,0x334b83172,[]),
(2197817577,8,0x14c,[]),
(2197817705,7,0x1ee335eb3352,[]),
(2197825641,7,0x6b52,[]),
(2197881193,7,0x513e7d2fa627d763f4a,[]),
(2198339945,7,0x14a7f394,[]),
(2198341737,7,0x738c,[]),
(2199914601,7,0x738c,[]),
(2214593513,10,0x4211,[]),
(2214595305,8,0x38c,[]),
(2214595433,7,0x275e4291,[]),
(2214598057,6,0x0,[]),
(2214599849,6,0x0,[]),
(2214599977,6,0x0,[]),
(2214602985,8,0x38c,[])]
def chunk22_60 : List Item := [
(2214603113,7,0xc7317872998739585331,[]),
(2214603369,7,0x13e4291,[]),
(2214607913,6,0x0,[]),
(2214609641,8,0x82b8c,[]),
(2214609769,7,0x275e4291,[]),
(2214611561,7,0x13e4291,[]),
(2214614185,6,0x0,[]),
(2214614313,6,0x0,[]),
(2214616105,6,0x0,[]),
(2214635625,7,0x5599a5671,[]),
(2214658793,8,0x3915454c,[]),
(2214658921,7,0x7637e3f8c,[]),
(2214660713,7,0x3b1bf38c,[]),
(2214663337,6,0x0,[]),
(2214663465,6,0x0,[]),
(2214665257,6,0x0,[]),
(2214675049,7,0x3d5d8df8f5778c,[]),
(2214679593,6,0x0,[]),
(2215117545,8,0x14c,[]),
(2215117673,7,0x7f394,[]),
(2215119465,7,0x738c,[]),
(2215122089,6,0x0,[]),
(2215122217,6,0x0,[]),
(2215124009,6,0x0,[]),
(2215127145,7,0x7394,[]),
(2215133801,7,0xf5771c7ab94,[])]
def chunk22_61 : List Item := [
(2215138345,6,0x0,[]),
(2215182953,7,0xbf38c,[]),
(2215187497,6,0x0,[]),
(2215642537,6,0x0,[]),
(2215644329,6,0x0,[]),
(2215644457,6,0x0,[]),
(2215650473,6,0x0,[]),
(2215650601,6,0x0,[]),
(2215652393,6,0x0,[]),
(2215658665,6,0x0,[]),
(2215658793,6,0x0,[]),
(2215660585,6,0x0,[]),
(2215666729,6,0x0,[]),
(2215707945,6,0xf,[]),
(2216166697,6,0xf,[]),
(2216168489,6,0x0,[]),
(2216174633,6,0x0,[]),
(2216691945,8,0x18cc12c,[]),
(2216692073,7,0x8f1d2b3f8c,[]),
(2216692329,7,0x23cf3b8c,[]),
(2216696873,6,0x0,[]),
(2216724585,7,0xe5b8c,[]),
(2217214313,7,0x614fe532fe368c63f29,[]),
(2217214569,7,0x738c,[]),
(2217219113,6,0x0,[]),
(2217246825,7,0x2d4cd329,[])]
def chunk22_62 : List Item := [
(2217739561,6,0x0,[]),
(2217741353,6,0x0,[]),
(2218787561,8,0x14c,[]),
(2218787689,7,0x1387191,[]),
(2218789481,7,0x738c,[]),
(2218792105,6,0x230,[]),
(2218792233,6,0xf,[]),
(2218794025,6,0x230,[]),
(2218797161,7,0x18e333883331,[]),
(2218803817,7,0x1387191,[]),
(2218808361,6,0x230,[]),
(2218852969,7,0x763cbc78c,[]),
(2218857513,6,0xf,[]),
(2219311721,7,0x738c,[]),
(2219316265,6,0xf,[]),
(2219836713,6,0xf,[]),
(2219838505,6,0x0,[]),
(2219844649,6,0x9,[]),
(2219852841,6,0x6729,[]),
(2231380073,7,0xccb331,[]),
(2233469033,7,0x738c,[]),
(2248147433,9,0xec15c6be157ab94,[]),
(2248147689,8,0x14c,[]),
(2248147817,7,0x7f394,[]),
(2248149225,8,0x38c,[]),
(2248149353,7,0x2b07f394,[])]
def chunk22_63 : List Item := [
(2248149609,7,0x738c,[]),
(2248152233,6,0x0,[]),
(2248152361,6,0x0,[]),
(2248154153,6,0x0,[]),
(2248157289,7,0x7394,[]),
(2248163945,7,0x3d5c7ab94,[]),
(2248168489,6,0x0,[]),
(2248179945,8,0x292c,[]),
(2248180073,7,0x2bce5ab4,[]),
(2248181865,7,0x1cb578c,[]),
(2248212841,7,0x362f6ae51bf149bd66a4bf8c,[]),
(2248213097,7,0x251bf38c,[]),
(2248217641,6,0x0,[]),
(2248245353,7,0x4a3cb578c,[]),
(2248671593,7,0xa4c1497f394,[]),
(2248671849,7,0x738c,[]),
(2248673385,7,0x738c,[]),
(2248676393,6,0x0,[]),
(2248704105,7,0xb578c,[]),
(2249196713,6,0x0,[]),
(2249196841,6,0x0,[]),
(2249198633,6,0x0,[]),
(2249204777,6,0x0,[]),
(2249212969,6,0x0,[]),
(2250246249,7,0x611cc238c,[]),
(2252341865,7,0x738c,[])]
def chunk22_64 : List Item := [
(2252346409,6,0xf,[]),
(2264924393,8,0x12c,[]),
(2264924521,7,0xa4c1497f394,[]),
(2264926313,7,0x738c,[]),
(2281703913,9,0xef199,[]),
(2281710057,9,0xc3959,[]),
(2281711849,8,0x8c18a,[]),
(2281711977,7,0x63509661484b31,[]),
(2281726185,8,0xa4149,[]),
(2281726313,7,0xacab31,[]),
(2281728105,7,0x15cc66b286331,[]),
(2281767401,9,0x319263159,[]),
(2281769321,7,0x12ec6fcabf8c,[7089881968193217686,7233401220933403286]),
(2281775465,7,0x46fab3f4a,[]),
(2282226153,9,0xeb559,[]),
(2282227945,8,0x292c,[]),
(2282228073,7,0x157f394,[]),
(2282234217,7,0x7bda573d682b94,[7364583953212349590]),
(2282236009,7,0x31cc4394,[]),
(2283799017,9,0x159,[]),
(2283800809,8,0x292c,[]),
(2283800937,7,0x7bdc66bd683352,[]),
(2283806953,8,0x312a,[]),
(2283807081,7,0x167eb52,[]),
(2283808873,7,0x31ac4352,[]),
(2283823209,7,0x6b52,[])]
def chunk22_65 : List Item := [
(2284323177,7,0x3f949669253f29,[]),
(2285904105,8,0x312a,[]),
(2285904233,7,0x26acab31,[]),
(2285906025,7,0x5731962b31,[]),
(2287993193,7,0x1953f29,[]),
(2287994985,7,0x11463984478c,[]),
(2315256297,9,0xe62e12,[]),
(2315258089,8,0x1cb414c,[]),
(2315258217,7,0x3dc66bd683352,[]),
(2315264233,8,0x31cb418a,[]),
(2315264361,7,0x167eb52,[]),
(2315266153,7,0x639ac4352,[]),
(2315280489,7,0x6b52,[]),
(2315321705,7,0x52fa63f4a,[]),
(2315780457,7,0xa7f394,[7220503949508582550]),
(2315782249,7,0x738c,[]),
(2317353321,7,0xc7eb52,[]),
(2317355113,7,0x31cc238c,[]),
(2317361257,7,0x6b4a,[]),
(2319458409,7,0x6b4a,[]),
(2348818665,8,0x3149,[]),
(2348818793,7,0x20c7ab307ab31,[]),
(2348820585,7,0xe333883331,[]),
(2350907753,7,0x1963f29,[]),
(2350909545,7,0x23cc238c,[]),
(2350915689,7,0x6729,[])]
def chunk22_66 : List Item := [
(2382364905,8,0x292c,[]),
(2382365033,7,0x1497f394,[]),
(2382366825,7,0x738c,[]),
(2382372969,7,0x3d3cc4394,[]),
(2415921641,9,0xbc15894199,[]),
(2415921897,8,0x18a,[]),
(2415922025,7,0x270d4251,[]),
(2415926441,6,0x0,[]),
(2415926569,6,0x0,[]),
(2415938153,7,0x270d4251,[]),
(2415942697,6,0x0,[]),
(2415954153,8,0x3149,[]),
(2415954281,7,0x279cca71,[]),
(2415987049,7,0xf6aca7bd99ed5ec64b7495f31,[]),
(2415987305,7,0x5291beb4a,[]),
(2415991849,6,0x0,[]),
(2416019561,7,0x259acf29,[]),
(2416443881,9,0x3adc6959,[]),
(2416444137,8,0x18a,[]),
(2416444265,7,0x475e73f4a,[]),
(2416445673,8,0x3149,[]),
(2416445801,7,0x36f053deccd60f64b31,[]),
(2416446057,7,0x23af3b4a,[]),
(2416448681,6,0x0,[]),
(2416448809,6,0x0,[]),
(2416450601,6,0x0,[])]
def chunk22_67 : List Item := [
(2416453737,7,0x23ac234a,[]),
(2416460393,7,0x3d91d5e2f6634a,[]),
(2416464937,6,0x0,[]),
(2416476393,8,0x3149,[]),
(2416476521,7,0x19aab29,[]),
(2416478313,7,0xcd729,[]),
(2416509545,7,0x1eebf9d4d79c8bd34a,[]),
(2416514089,6,0x0,[]),
(2416541801,7,0x2299ad329,[]),
(2416969129,6,0x0,[]),
(2416970921,6,0x0,[]),
(2416971049,6,0x0,[]),
(2416977065,6,0x0,[]),
(2416977193,6,0x0,[]),
(2416978985,6,0x0,[]),
(2416985257,6,0x0,[]),
(2416985385,6,0x0,[]),
(2416987177,6,0x0,[]),
(2416993321,6,0x0,[]),
(2417493289,6,0xf,[]),
(2417495081,6,0x0,[]),
(2418018665,7,0x104bdecd5a107b352,[]),
(2418018921,7,0x6b52,[]),
(2418023465,6,0x0,[]),
(2418051177,7,0xd5a72,[]),
(2419066153,6,0x0,[])]
def chunk22_68 : List Item := [
(2420116073,7,0x1386951,[]),
(2420120617,6,0x230,[]),
(2420638313,7,0xc4758a474a,[]),
(2420642857,6,0xf,[]),
(2421163305,6,0x26f,[]),
(2421165097,6,0x0,[]),
(2421171241,6,0x329,[]),
(2432698601,8,0x149,[]),
(2432698729,7,0x1053deccf6b57b331,[]),
(2433220969,7,0x32a53f29,[]),
(2433222761,7,0x6729,[]),
(2449475817,8,0x31ab418a,[]),
(2449475945,7,0x83decd7ad07b352,[]),
(2449476201,7,0x6b52,[]),
(2449480745,6,0x0,[]),
(2449508457,7,0x1ad5a72,[]),
(2449998185,7,0x1e76bce6260c4bf4a,[]),
(2449998441,7,0x79daf3b4a,[]),
(2449999977,7,0x621846b087a74a,[]),
(2450002985,6,0x0,[]),
(2450030697,7,0xd5b4a,[]),
(2450523433,6,0x0,[]),
(2450525225,6,0x0,[]),
(2450531369,6,0x0,[]),
(2450539561,6,0x0,[]),
(2466252905,7,0x6b52,[])]
def chunk22_69 : List Item := [
(2483028713,8,0xf63d8a,[]),
(2483028841,7,0x273539f1,[]),
(2483030633,7,0x270bc191,[]),
(2483033257,6,0x0,[]),
(2483033385,6,0x0,[]),
(2483035177,6,0x0,[]),
(2483038313,7,0x18bc198bc18ace21062b31,[]),
(2483044969,7,0x272bca11,[]),
(2483049513,6,0x0,[]),
(2483094121,7,0x5ecf731ee4398a,[]),
(2483098665,6,0x0,[]),
(2483552873,7,0x5a0f731ee4398a,[]),
(2483557417,6,0x0,[]),
(2484077737,6,0x0,[]),
(2484077865,6,0x0,[]),
(2484079657,6,0x0,[]),
(2484085801,6,0x0,[]),
(2484093993,6,0x0,[]),
(2485127273,7,0x6218467087ab29,[]),
(2487222889,7,0x4e17a4151,[]),
(2487227433,6,0xf,[]),
(2516582633,8,0x2f065e0abc149,[]),
(2516582761,7,0x14d5cab38c20d4c16f,[]),
(2516583017,7,0x8da0f731ee4398a,[]),
(2516584553,7,0x2558a2f1835305250c,[]),
(2516587561,6,0x0,[])]
def chunk22_70 : List Item := [
(2516615273,7,0x12ace69,[]),
(2517632041,6,0x0,[]),
(2533359721,7,0x109ad4b42d49,[]),
(2550137321,9,0x159,[]),
(2550139113,8,0x3149,[]),
(2550139241,7,0x1053deccca107b331,[]),
(2550145257,8,0x6412a,[]),
(2550145385,7,0x26acab31,[]),
(2550147177,7,0xc2b3882b31,[]),
(2550161513,7,0x6731,[]),
(2550202729,7,0x4af953f29,[]),
(2550661481,7,0xf967ad53f29,[]),
(2550663273,7,0x54b3842b29,[]),
(2552234345,7,0x97eb52,[]),
(2552236137,7,0x9d2752,[]),
(2552242281,7,0x6b4a,[]),
(2554339433,7,0x6b4a,[]),
(2583691497,8,0x312a,[]),
(2583691625,7,0x31307eb52,[]),
(2583693417,7,0x3d3ac4352,[]),
(2583699561,7,0x6b4a,[]),
(2617253993,7,0x6731,[]),
(2650800233,7,0x13841e852d507a909,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows22 := chunk22_0 ++ chunk22_1 ++ chunk22_2 ++ chunk22_3 ++ chunk22_4 ++ chunk22_5 ++ chunk22_6 ++ chunk22_7 ++ chunk22_8 ++ chunk22_9 ++ chunk22_10 ++ chunk22_11 ++ chunk22_12 ++ chunk22_13 ++ chunk22_14 ++ chunk22_15 ++ chunk22_16 ++ chunk22_17 ++ chunk22_18 ++ chunk22_19 ++ chunk22_20 ++ chunk22_21 ++ chunk22_22 ++ chunk22_23 ++ chunk22_24 ++ chunk22_25 ++ chunk22_26 ++ chunk22_27 ++ chunk22_28 ++ chunk22_29 ++ chunk22_30 ++ chunk22_31 ++ chunk22_32 ++ chunk22_33 ++ chunk22_34 ++ chunk22_35 ++ chunk22_36 ++ chunk22_37 ++ chunk22_38 ++ chunk22_39 ++ chunk22_40 ++ chunk22_41 ++ chunk22_42 ++ chunk22_43 ++ chunk22_44 ++ chunk22_45 ++ chunk22_46 ++ chunk22_47 ++ chunk22_48 ++ chunk22_49 ++ chunk22_50 ++ chunk22_51 ++ chunk22_52 ++ chunk22_53 ++ chunk22_54 ++ chunk22_55 ++ chunk22_56 ++ chunk22_57 ++ chunk22_58 ++ chunk22_59 ++ chunk22_60 ++ chunk22_61 ++ chunk22_62 ++ chunk22_63 ++ chunk22_64 ++ chunk22_65 ++ chunk22_66 ++ chunk22_67 ++ chunk22_68 ++ chunk22_69 ++ chunk22_70
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_0 : chunk22_0.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_1 : chunk22_1.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_2 : chunk22_2.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_3 : chunk22_3.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_4 : chunk22_4.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_5 : chunk22_5.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_6 : chunk22_6.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_7 : chunk22_7.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_8 : chunk22_8.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_9 : chunk22_9.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_10 : chunk22_10.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_11 : chunk22_11.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_12 : chunk22_12.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_13 : chunk22_13.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_14 : chunk22_14.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_15 : chunk22_15.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_16 : chunk22_16.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_17 : chunk22_17.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_18 : chunk22_18.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_19 : chunk22_19.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_20 : chunk22_20.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_21 : chunk22_21.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_22 : chunk22_22.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_23 : chunk22_23.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_24 : chunk22_24.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_25 : chunk22_25.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_26 : chunk22_26.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_27 : chunk22_27.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_28 : chunk22_28.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_29 : chunk22_29.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_30 : chunk22_30.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_31 : chunk22_31.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_32 : chunk22_32.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_33 : chunk22_33.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_34 : chunk22_34.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_35 : chunk22_35.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_36 : chunk22_36.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_37 : chunk22_37.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_38 : chunk22_38.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_39 : chunk22_39.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_40 : chunk22_40.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_41 : chunk22_41.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_42 : chunk22_42.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_43 : chunk22_43.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_44 : chunk22_44.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_45 : chunk22_45.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_46 : chunk22_46.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_47 : chunk22_47.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_48 : chunk22_48.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_49 : chunk22_49.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_50 : chunk22_50.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_51 : chunk22_51.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_52 : chunk22_52.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_53 : chunk22_53.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_54 : chunk22_54.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_55 : chunk22_55.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_56 : chunk22_56.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_57 : chunk22_57.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_58 : chunk22_58.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_59 : chunk22_59.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_60 : chunk22_60.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_61 : chunk22_61.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_62 : chunk22_62.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_63 : chunk22_63.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_64 : chunk22_64.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_65 : chunk22_65.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_66 : chunk22_66.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_67 : chunk22_67.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_68 : chunk22_68.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_69 : chunk22_69.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok22_70 : chunk22_70.all (routeTest 22) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows22 {l r : List Item}
    (a : l.all (routeTest 22)) (b : r.all (routeTest 22)) :
    (l ++ r).all (routeTest 22) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass22 : rows22.all (routeTest 22) :=
  (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 ok22_0 ok22_1) ok22_2) ok22_3) ok22_4) ok22_5) ok22_6) ok22_7) ok22_8) ok22_9) ok22_10) ok22_11) ok22_12) ok22_13) ok22_14) ok22_15) ok22_16) ok22_17) ok22_18) ok22_19) ok22_20) ok22_21) ok22_22) ok22_23) ok22_24) ok22_25) ok22_26) ok22_27) ok22_28) ok22_29) ok22_30) ok22_31) ok22_32) ok22_33) ok22_34) ok22_35) ok22_36) ok22_37) ok22_38) ok22_39) ok22_40) ok22_41) ok22_42) ok22_43) ok22_44) ok22_45) ok22_46) ok22_47) ok22_48) ok22_49) ok22_50) ok22_51) ok22_52) ok22_53) ok22_54) ok22_55) ok22_56) ok22_57) ok22_58) ok22_59) ok22_60) ok22_61) ok22_62) ok22_63) ok22_64) ok22_65) ok22_66) ok22_67) ok22_68) ok22_69) ok22_70)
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
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso22 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1530804487568174846533248043246226578850134311142214144, 1530804487567815157094562719724898700892415850808019456, 1529451041471011278576686140956149044131415009773801504, 1529451041470651589138000817434821166173696549439606816, 1529306494106436965612749965350519896370212380810463296, 1529306494106077276174064641829192018412493920476268608, 1526455054547535516735689985164735679171571149110297120, 1526455054547175827297004661643407801213852688776102432, 1526406872092677412414377926629525963251170272789184832, 1526406872092317722975692603108198085293451812454990144]
def leftIds := rows22.map Prod.fst
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def tree : Keys := (.fork 269027689 (.fork 38280233 (.fork 5326121 (.fork 2624361 (.fork 595369 (.fork 100841 (.fork 76265 (.fork 31913 (.fork 23977 (.fork 15785 (.tip 11241) (.fork 19433 (.tip 15785) (.tip 19433))) (.fork 27369 (.fork 27113 (.tip 23977) (.tip 27113)) (.fork 27497 (.tip 27369) (.tip 27497)))) (.fork 59625 (.fork 32041 (.tip 31913) (.fork 43497 (.tip 32041) (.tip 43497))) (.fork 68585 (.fork 59753 (.tip 59625) (.tip 59753)) (.fork 73129 (.tip 68585) (.tip 73129))))) (.fork 84841 (.fork 81065 (.fork 76521 (.tip 76265) (.fork 76649 (.tip 76521) (.tip 76649))) (.fork 82921 (.fork 81193 (.tip 81065) (.tip 81193)) (.fork 84713 (.tip 82921) (.tip 84713)))) (.fork 89385 (.fork 87465 (.tip 84841) (.fork 89257 (.tip 87465) (.tip 89257))) (.fork 92777 (.fork 92521 (.tip 89385) (.tip 92521)) (.fork 97321 (.tip 92777) (.tip 97321)))))) (.fork 546217 (.fork 535273 (.fork 125033 (.fork 108777 (.tip 100841) (.fork 108905 (.tip 108777) (.tip 108905))) (.fork 531881 (.fork 527337 (.tip 125033) (.tip 527337)) (.fork 535017 (.tip 531881) (.tip 535017)))) (.fork 539945 (.fork 535401 (.tip 535273) (.fork 539817 (.tip 535401) (.tip 539817))) (.fork 543465 (.fork 541673 (.tip 539945) (.tip 541673)) (.fork 543593 (.tip 543465) (.tip 543593))))) (.fork 559593 (.fork 551145 (.fork 548009 (.tip 546217) (.fork 548137 (.tip 548009) (.tip 548137))) (.fork 551529 (.fork 551273 (.tip 551145) (.tip 551273)) (.fork 556073 (.tip 551529) (.tip 556073)))) (.fork 590825 (.fork 567657 (.fork 567529 (.tip 559593) (.tip 567529)) (.fork 583785 (.tip 567657) (.tip 583785))) (.fork 592617 (.fork 592361 (.tip 590825) (.tip 592361)) (.fork 592745 (.tip 592617) (.tip 592745))))))) (.fork 1584297 (.fork 625001 (.fork 607081 (.fork 600425 (.fork 597161 (.tip 595369) (.fork 597289 (.tip 597161) (.tip 597289))) (.fork 605225 (.fork 600681 (.tip 600425) (.tip 600681)) (.fork 606953 (.tip 605225) (.tip 606953)))) (.fork 611625 (.fork 608873 (.tip 607081) (.fork 611497 (.tip 608873) (.tip 611497))) (.fork 623081 (.fork 613417 (.tip 611625) (.tip 613417)) (.fork 624873 (.tip 623081) (.tip 624873))))) (.fork 1117609 (.fork 1068457 (.fork 632937 (.tip 625001) (.fork 1060265 (.tip 632937) (.tip 1060265))) (.fork 1076393 (.fork 1074601 (.tip 1068457) (.tip 1074601)) (.fork 1076521 (.tip 1076393) (.tip 1076521)))) (.fork 1133865 (.fork 1125673 (.fork 1123753 (.tip 1117609) (.tip 1123753)) (.fork 1131945 (.tip 1125673) (.tip 1131945))) (.fork 1576361 (.fork 1140009 (.tip 1133865) (.tip 1140009)) (.fork 1582505 (.tip 1576361) (.tip 1582505)))))) (.fork 2120873 (.fork 1600553 (.fork 1592489 (.fork 1584425 (.tip 1584297) (.fork 1590697 (.tip 1584425) (.tip 1590697))) (.fork 1598633 (.fork 1592617 (.tip 1592489) (.tip 1592617)) (.fork 1598761 (.tip 1598633) (.tip 1598761)))) (.fork 2100201 (.fork 1641769 (.tip 1600553) (.fork 1647913 (.tip 1641769) (.tip 1647913))) (.fork 2116329 (.fork 2104745 (.tip 2100201) (.tip 2104745)) (.fork 2116457 (.tip 2116329) (.tip 2116457))))) (.fork 2170153 (.fork 2165225 (.fork 2121001 (.tip 2120873) (.fork 2132457 (.tip 2121001) (.tip 2132457))) (.fork 2165609 (.fork 2165481 (.tip 2165225) (.tip 2165481)) (.fork 2170025 (.tip 2165609) (.tip 2170025)))) (.fork 2197865 (.fork 2186281 (.fork 2181737 (.tip 2170153) (.tip 2181737)) (.fork 2197737 (.tip 2186281) (.tip 2197737))) (.fork 2623977 (.fork 2622441 (.tip 2197865) (.tip 2622441)) (.fork 2624233 (.tip 2623977) (.tip 2624233)))))))) (.fork 4218153 (.fork 2720105 (.fork 2648169 (.fork 2636841 (.fork 2628905 (.fork 2626985 (.tip 2624361) (.fork 2628777 (.tip 2626985) (.tip 2628777))) (.fork 2632041 (.fork 2631913 (.tip 2628905) (.tip 2631913)) (.fork 2632297 (.tip 2632041) (.tip 2632297)))) (.fork 2640489 (.fork 2638569 (.tip 2636841) (.fork 2638697 (.tip 2638569) (.tip 2638697))) (.fork 2643241 (.fork 2643113 (.tip 2640489) (.tip 2643113)) (.fork 2645033 (.tip 2643241) (.tip 2645033))))) (.fork 2689641 (.fork 2656617 (.fork 2654697 (.tip 2648169) (.fork 2656489 (.tip 2654697) (.tip 2656489))) (.fork 2687721 (.fork 2664553 (.tip 2656617) (.tip 2664553)) (.fork 2687849 (.tip 2687721) (.tip 2687849)))) (.fork 2694185 (.fork 2692265 (.tip 2689641) (.fork 2692393 (.tip 2692265) (.tip 2692393))) (.fork 2708521 (.fork 2703977 (.tip 2694185) (.tip 2703977)) (.fork 2719977 (.tip 2708521) (.tip 2719977)))))) (.fork 3679529 (.fork 3165353 (.fork 3155369 (.fork 2721897 (.tip 2720105) (.fork 3149225 (.tip 2721897) (.tip 3149225))) (.fork 3157289 (.fork 3157161 (.tip 3155369) (.tip 3157161)) (.fork 3163561 (.tip 3157289) (.tip 3163561)))) (.fork 3173417 (.fork 3165481 (.tip 3165353) (.fork 3171625 (.tip 3165481) (.tip 3171625))) (.fork 3671465 (.fork 3214633 (.tip 3173417) (.tip 3214633)) (.fork 3673385 (.tip 3671465) (.tip 3673385))))) (.fork 4205417 (.fork 4197353 (.fork 3681321 (.tip 3679529) (.fork 3687721 (.tip 3681321) (.tip 3687721))) (.fork 4205033 (.fork 4201897 (.tip 4197353) (.tip 4201897)) (.fork 4205289 (.tip 4205033) (.tip 4205289)))) (.fork 4213481 (.fork 4209961 (.fork 4209833 (.tip 4205417) (.tip 4209833)) (.fork 4211689 (.tip 4209961) (.tip 4211689))) (.fork 4216233 (.fork 4213609 (.tip 4213481) (.tip 4213609)) (.fork 4218025 (.tip 4216233) (.tip 4218025))))))) (.fork 4729449 (.fork 4276969 (.fork 4262761 (.fork 4237545 (.fork 4221545 (.tip 4218153) (.fork 4226089 (.tip 4221545) (.tip 4226089))) (.fork 4260841 (.fork 4237673 (.tip 4237545) (.tip 4237673)) (.fork 4262633 (.tip 4260841) (.tip 4262633)))) (.fork 4267305 (.fork 4265385 (.tip 4262761) (.fork 4267177 (.tip 4265385) (.tip 4267177))) (.fork 4270697 (.fork 4270441 (.tip 4267305) (.tip 4270441)) (.fork 4275241 (.tip 4270697) (.tip 4275241))))) (.fork 4719593 (.fork 4281513 (.fork 4277097 (.tip 4276969) (.fork 4278889 (.tip 4277097) (.tip 4278889))) (.fork 4283433 (.fork 4281641 (.tip 4281513) (.tip 4281641)) (.fork 4302953 (.tip 4283433) (.tip 4302953)))) (.fork 4725929 (.fork 4721513 (.fork 4721385 (.tip 4719593) (.tip 4721385)) (.fork 4724137 (.tip 4721513) (.tip 4724137))) (.fork 4729065 (.fork 4726057 (.tip 4725929) (.tip 4726057)) (.fork 4729193 (.tip 4729065) (.tip 4729193)))))) (.fork 4791337 (.fork 4742185 (.fork 4735849 (.fork 4733993 (.tip 4729449) (.fork 4735721 (.tip 4733993) (.tip 4735721))) (.fork 4740265 (.fork 4737641 (.tip 4735849) (.tip 4737641)) (.fork 4740393 (.tip 4740265) (.tip 4740393)))) (.fork 4785001 (.fork 4761705 (.tip 4742185) (.fork 4784873 (.tip 4761705) (.tip 4784873))) (.fork 4789417 (.fork 4786793 (.tip 4785001) (.tip 4786793)) (.fork 4789545 (.tip 4789417) (.tip 4789545))))) (.fork 5260713 (.fork 5246377 (.fork 4801129 (.tip 4791337) (.fork 4805673 (.tip 4801129) (.tip 4805673))) (.fork 5254313 (.fork 5252521 (.tip 5246377) (.tip 5252521)) (.fork 5254441 (.tip 5254313) (.tip 5254441)))) (.fork 5268777 (.fork 5262633 (.fork 5262505 (.tip 5260713) (.tip 5262505)) (.fork 5268649 (.tip 5262633) (.tip 5268649))) (.fork 5311785 (.fork 5270569 (.tip 5268777) (.tip 5270569)) (.fork 5317929 (.tip 5311785) (.tip 5317929))))))))) (.fork 34094121 (.fork 19401065 (.fork 6822953 (.fork 6310505 (.fork 5786665 (.fork 5770537 (.fork 5768617 (.tip 5326121) (.fork 5770409 (.tip 5768617) (.tip 5770409))) (.fork 5778473 (.fork 5776681 (.tip 5770537) (.tip 5776681)) (.fork 5784873 (.tip 5778473) (.tip 5784873)))) (.fork 6294249 (.fork 5792809 (.tip 5786665) (.fork 6293993 (.tip 5792809) (.tip 6293993))) (.fork 6298793 (.fork 6294377 (.tip 6294249) (.tip 6294377)) (.fork 6298921 (.tip 6298793) (.tip 6298921))))) (.fork 6816233 (.fork 6326633 (.fork 6315049 (.tip 6310505) (.fork 6326505 (.tip 6315049) (.tip 6326505))) (.fork 6364201 (.fork 6359657 (.tip 6326633) (.tip 6359657)) (.fork 6391913 (.tip 6364201) (.tip 6391913)))) (.fork 6818153 (.fork 6816489 (.tip 6816233) (.fork 6816617 (.tip 6816489) (.tip 6816617))) (.fork 6821033 (.fork 6818409 (.tip 6818153) (.tip 6818409)) (.fork 6821161 (.tip 6821033) (.tip 6821161)))))) (.fork 7359529 (.fork 6886441 (.fork 6848745 (.fork 6832745 (.tip 6822953) (.fork 6837289 (.tip 6832745) (.tip 6837289))) (.fork 6850665 (.fork 6848873 (.tip 6848745) (.tip 6848873)) (.fork 6881897 (.tip 6850665) (.tip 6881897)))) (.fork 7343401 (.fork 6914153 (.tip 6886441) (.fork 7341481 (.tip 6914153) (.tip 7341481))) (.fork 7351337 (.fork 7349545 (.tip 7343401) (.tip 7349545)) (.fork 7357737 (.tip 7351337) (.tip 7357737))))) (.fork 17304041 (.fork 16804073 (.fork 7865641 (.tip 7359529) (.fork 16787945 (.tip 7865641) (.tip 16787945))) (.fork 16845289 (.fork 16804201 (.tip 16804073) (.tip 16804201)) (.fork 16853353 (.tip 16845289) (.tip 16853353)))) (.fork 17369449 (.fork 17312105 (.fork 17311977 (.tip 17304041) (.tip 17311977)) (.fork 17328233 (.tip 17312105) (.tip 17328233))) (.fork 18942313 (.fork 18876905 (.tip 17369449) (.tip 18876905)) (.fork 19399145 (.tip 18942313) (.tip 19399145))))))) (.fork 33622505 (.fork 33571817 (.fork 33557481 (.fork 20982121 (.fork 19409001 (.tip 19401065) (.fork 20981993 (.tip 19409001) (.tip 20981993))) (.fork 23071081 (.fork 21506153 (.tip 20982121) (.tip 21506153)) (.fork 23593321 (.tip 23071081) (.tip 23593321)))) (.fork 33565417 (.fork 33562025 (.tip 33557481) (.fork 33565161 (.tip 33562025) (.tip 33565161))) (.fork 33569961 (.fork 33565545 (.tip 33565417) (.tip 33565545)) (.fork 33570089 (.tip 33569961) (.tip 33570089))))) (.fork 33581417 (.fork 33576361 (.fork 33573609 (.tip 33571817) (.fork 33573737 (.tip 33573609) (.tip 33573737))) (.fork 33578281 (.fork 33578153 (.tip 33576361) (.tip 33578153)) (.fork 33581289 (.tip 33578281) (.tip 33581289)))) (.fork 33597673 (.fork 33586217 (.fork 33581673 (.tip 33581417) (.tip 33581673)) (.fork 33589737 (.tip 33586217) (.tip 33589737))) (.fork 33613929 (.fork 33597801 (.tip 33597673) (.tip 33597801)) (.fork 33620969 (.tip 33613929) (.tip 33620969)))))) (.fork 33643561 (.fork 33630825 (.fork 33625513 (.fork 33622761 (.tip 33622505) (.fork 33622889 (.tip 33622761) (.tip 33622889))) (.fork 33627433 (.fork 33627305 (.tip 33625513) (.tip 33627305)) (.fork 33630569 (.tip 33627433) (.tip 33630569)))) (.fork 33637225 (.fork 33635369 (.tip 33630825) (.fork 33637097 (.tip 33635369) (.tip 33637097))) (.fork 33641641 (.fork 33639017 (.tip 33637225) (.tip 33639017)) (.fork 33641769 (.tip 33641641) (.tip 33641769))))) (.fork 34081513 (.fork 33655145 (.fork 33653225 (.tip 33643561) (.fork 33655017 (.tip 33653225) (.tip 33655017))) (.fork 34079721 (.fork 33663081 (.tip 33655145) (.tip 33663081)) (.fork 34081257 (.tip 34079721) (.tip 34081257)))) (.fork 34086185 (.fork 34084265 (.fork 34081641 (.tip 34081513) (.tip 34081641)) (.fork 34086057 (.tip 34084265) (.tip 34086057))) (.fork 34089321 (.fork 34089193 (.tip 34086185) (.tip 34089193)) (.fork 34089577 (.tip 34089321) (.tip 34089577)))))))) (.fork 35719785 (.fork 34620841 (.fork 34146665 (.fork 34105449 (.fork 34097769 (.fork 34095849 (.tip 34094121) (.fork 34095977 (.tip 34095849) (.tip 34095977))) (.fork 34100521 (.fork 34100393 (.tip 34097769) (.tip 34100393)) (.fork 34102313 (.tip 34100521) (.tip 34102313)))) (.fork 34113897 (.fork 34111977 (.tip 34105449) (.fork 34113769 (.tip 34111977) (.tip 34113769))) (.fork 34145001 (.fork 34121833 (.tip 34113897) (.tip 34121833)) (.fork 34145129 (.tip 34145001) (.tip 34145129))))) (.fork 34177257 (.fork 34149673 (.fork 34146921 (.tip 34146665) (.fork 34149545 (.tip 34146921) (.tip 34149545))) (.fork 34161257 (.fork 34151465 (.tip 34149673) (.tip 34151465)) (.fork 34165801 (.tip 34161257) (.tip 34165801)))) (.fork 34606505 (.fork 34177385 (.tip 34177257) (.fork 34179177 (.tip 34177385) (.tip 34179177))) (.fork 34614441 (.fork 34612649 (.tip 34606505) (.tip 34612649)) (.fork 34614569 (.tip 34614441) (.tip 34614569)))))) (.fork 35136809 (.fork 34671913 (.fork 34628777 (.fork 34622633 (.tip 34620841) (.fork 34622761 (.tip 34622633) (.tip 34622761))) (.fork 34630697 (.fork 34628905 (.tip 34628777) (.tip 34628905)) (.fork 34669993 (.tip 34630697) (.tip 34669993)))) (.fork 35128745 (.fork 34678057 (.tip 34671913) (.fork 34686249 (.tip 34678057) (.tip 34686249))) (.fork 35130665 (.fork 35130537 (.tip 35128745) (.tip 35130537)) (.fork 35136681 (.tip 35130665) (.tip 35136681))))) (.fork 35654505 (.fork 35146793 (.fork 35138601 (.tip 35136809) (.fork 35145001 (.tip 35138601) (.tip 35145001))) (.fork 35654121 (.fork 35152937 (.tip 35146793) (.tip 35152937)) (.fork 35654377 (.tip 35654121) (.tip 35654377)))) (.fork 35675177 (.fork 35659049 (.fork 35658921 (.tip 35654505) (.tip 35658921)) (.fork 35670633 (.tip 35659049) (.tip 35670633))) (.fork 35686761 (.fork 35686633 (.tip 35675177) (.tip 35686633)) (.fork 35719529 (.tip 35686761) (.tip 35719529))))))) (.fork 37751529 (.fork 36208873 (.fork 36178537 (.fork 36176361 (.fork 35724329 (.tip 35719785) (.fork 35752041 (.tip 35724329) (.tip 35752041))) (.fork 36176745 (.fork 36176617 (.tip 36176361) (.tip 36176617)) (.fork 36178281 (.tip 36176745) (.tip 36178281)))) (.fork 36183081 (.fork 36181161 (.tip 36178537) (.fork 36181289 (.tip 36181161) (.tip 36181289))) (.fork 36192873 (.fork 36186217 (.tip 36183081) (.tip 36186217)) (.fork 36197417 (.tip 36192873) (.tip 36197417))))) (.fork 36703401 (.fork 36242025 (.fork 36209001 (.tip 36208873) (.fork 36210793 (.tip 36209001) (.tip 36210793))) (.fork 36274281 (.fork 36246569 (.tip 36242025) (.tip 36246569)) (.fork 36701609 (.tip 36274281) (.tip 36701609)))) (.fork 36717865 (.fork 36709673 (.fork 36703529 (.tip 36703401) (.tip 36703529)) (.fork 36711465 (.tip 36709673) (.tip 36711465))) (.fork 37225769 (.fork 36719657 (.tip 36717865) (.tip 36719657)) (.fork 37749737 (.tip 37225769) (.tip 37749737)))))) (.fork 37772329 (.fork 37759593 (.fork 37756073 (.fork 37751657 (.tip 37751529) (.fork 37754281 (.tip 37751657) (.tip 37754281))) (.fork 37759209 (.fork 37756201 (.tip 37756073) (.tip 37756201)) (.fork 37759337 (.tip 37759209) (.tip 37759337)))) (.fork 37765993 (.fork 37764137 (.tip 37759593) (.fork 37765865 (.tip 37764137) (.tip 37765865))) (.fork 37770409 (.fork 37767785 (.tip 37765993) (.tip 37767785)) (.fork 37770537 (.tip 37770409) (.tip 37770537))))) (.fork 37821481 (.fork 37815145 (.fork 37791849 (.tip 37772329) (.fork 37815017 (.tip 37791849) (.tip 37815017))) (.fork 37819561 (.fork 37816937 (.tip 37815145) (.tip 37816937)) (.fork 37819689 (.tip 37819561) (.tip 37819689)))) (.fork 38273897 (.fork 37835817 (.fork 37831273 (.tip 37821481) (.tip 37831273)) (.fork 38273769 (.tip 37835817) (.tip 38273769))) (.fork 38278313 (.fork 38275689 (.tip 38273897) (.tip 38275689)) (.fork 38278441 (.tip 38278313) (.tip 38278441)))))))))) (.fork 100680425 (.fork 68685097 (.fork 67152233 (.fork 50342121 (.fork 38816809 (.fork 38800553 (.fork 38294569 (.fork 38283369 (.tip 38280233) (.fork 38290025 (.tip 38283369) (.tip 38290025))) (.fork 38343721 (.fork 38339177 (.tip 38294569) (.tip 38339177)) (.fork 38798761 (.tip 38343721) (.tip 38798761)))) (.fork 38806825 (.fork 38800681 (.tip 38800553) (.fork 38806697 (.tip 38800681) (.tip 38806697))) (.fork 38814889 (.fork 38808617 (.tip 38806825) (.tip 38808617)) (.fork 38815017 (.tip 38814889) (.tip 38815017))))) (.fork 39880809 (.fork 39324713 (.fork 38822953 (.tip 38816809) (.fork 39322921 (.tip 38822953) (.tip 39322921))) (.fork 39848553 (.fork 39848297 (.tip 39324713) (.tip 39848297)) (.fork 39853097 (.tip 39848553) (.tip 39853097)))) (.fork 40375337 (.fork 40370537 (.tip 39880809) (.fork 40370793 (.tip 40370537) (.tip 40370793))) (.fork 40895785 (.fork 40403049 (.tip 40375337) (.tip 40403049)) (.fork 50334185 (.tip 40895785) (.tip 50334185)))))) (.fork 67116457 (.fork 50858345 (.fork 50397673 (.fork 50342249 (.tip 50342121) (.fork 50358377 (.tip 50342249) (.tip 50358377))) (.fork 50856425 (.fork 50399593 (.tip 50397673) (.tip 50399593)) (.fork 50858217 (.tip 50856425) (.tip 50858217)))) (.fork 52431209 (.fork 50866281 (.tip 50858345) (.fork 52431081 (.tip 50866281) (.tip 52431081))) (.fork 54536297 (.fork 52953449 (.tip 52431209) (.tip 52953449)) (.fork 67111913 (.tip 54536297) (.tip 67111913))))) (.fork 67128041 (.fork 67119977 (.fork 67119593 (.tip 67116457) (.fork 67119849 (.tip 67119593) (.tip 67119849))) (.fork 67124521 (.fork 67124393 (.tip 67119977) (.tip 67124393)) (.fork 67126249 (.tip 67124521) (.tip 67126249)))) (.fork 67132713 (.fork 67130793 (.fork 67128169 (.tip 67128041) (.tip 67128169)) (.fork 67132585 (.tip 67130793) (.tip 67132585))) (.fork 67140649 (.fork 67136105 (.tip 67132713) (.tip 67136105)) (.fork 67152105 (.tip 67140649) (.tip 67152105))))))) (.fork 67652201 (.fork 67196201 (.fork 67185001 (.fork 67177321 (.fork 67175401 (.tip 67152233) (.fork 67177193 (.tip 67175401) (.tip 67177193))) (.fork 67181737 (.fork 67179945 (.tip 67177321) (.tip 67179945)) (.fork 67181865 (.tip 67181737) (.tip 67181865)))) (.fork 67191529 (.fork 67185257 (.tip 67185001) (.fork 67189801 (.tip 67185257) (.tip 67189801))) (.fork 67193449 (.fork 67191657 (.tip 67191529) (.tip 67191657)) (.fork 67196073 (.tip 67193449) (.tip 67196073))))) (.fork 67640489 (.fork 67634153 (.fork 67197993 (.tip 67196201) (.fork 67217513 (.tip 67197993) (.tip 67217513))) (.fork 67636073 (.fork 67635945 (.tip 67634153) (.tip 67635945)) (.fork 67638697 (.tip 67636073) (.tip 67638697)))) (.fork 67644009 (.fork 67643625 (.fork 67640617 (.tip 67640489) (.tip 67640617)) (.fork 67643753 (.tip 67643625) (.tip 67643753))) (.fork 67650281 (.fork 67648553 (.tip 67644009) (.tip 67648553)) (.fork 67650409 (.tip 67650281) (.tip 67650409)))))) (.fork 68167081 (.fork 67701353 (.fork 67656745 (.fork 67654825 (.tip 67652201) (.fork 67654953 (.tip 67654825) (.tip 67654953))) (.fork 67699433 (.fork 67676265 (.tip 67656745) (.tip 67676265)) (.fork 67699561 (.tip 67699433) (.tip 67699561)))) (.fork 67705897 (.fork 67703977 (.tip 67701353) (.fork 67704105 (.tip 67703977) (.tip 67704105))) (.fork 67720233 (.fork 67715689 (.tip 67705897) (.tip 67715689)) (.fork 68160937 (.tip 67720233) (.tip 68160937))))) (.fork 68183337 (.fork 68175273 (.fork 68168873 (.tip 68167081) (.fork 68169001 (.tip 68168873) (.tip 68169001))) (.fork 68177193 (.fork 68177065 (.tip 68175273) (.tip 68177065)) (.fork 68183209 (.tip 68177193) (.tip 68183209)))) (.fork 68232489 (.fork 68224425 (.fork 68185129 (.tip 68183337) (.tip 68185129)) (.fork 68226345 (.tip 68224425) (.tip 68226345))) (.fork 68683177 (.fork 68240681 (.tip 68232489) (.tip 68240681)) (.fork 68684969 (.tip 68683177) (.tip 68684969)))))))) (.fork 71322217 (.fork 69740649 (.fork 69241065 (.fork 69208553 (.fork 68693033 (.fork 68691113 (.tip 68685097) (.fork 68691241 (.tip 68691113) (.tip 68691241))) (.fork 68701225 (.fork 68699433 (.tip 68693033) (.tip 68699433)) (.fork 68707369 (.tip 68701225) (.tip 68707369)))) (.fork 69213353 (.fork 69208809 (.tip 69208553) (.fork 69208937 (.tip 69208809) (.tip 69208937))) (.fork 69225065 (.fork 69213481 (.tip 69213353) (.tip 69213481)) (.fork 69229609 (.tip 69225065) (.tip 69229609))))) (.fork 69731049 (.fork 69274217 (.fork 69241193 (.tip 69241065) (.fork 69273961 (.tip 69241193) (.tip 69273961))) (.fork 69306473 (.fork 69278761 (.tip 69274217) (.tip 69278761)) (.fork 69730793 (.tip 69306473) (.tip 69730793)))) (.fork 69732969 (.fork 69731177 (.tip 69731049) (.fork 69732713 (.tip 69731177) (.tip 69732713))) (.fork 69735721 (.fork 69735593 (.tip 69732969) (.tip 69735593)) (.fork 69737513 (.tip 69735721) (.tip 69737513)))))) (.fork 70272297 (.fork 69801001 (.fork 69763305 (.fork 69747305 (.tip 69740649) (.fork 69751849 (.tip 69747305) (.tip 69751849))) (.fork 69765225 (.fork 69763433 (.tip 69763305) (.tip 69763433)) (.fork 69796457 (.tip 69765225) (.tip 69796457)))) (.fork 70257833 (.fork 69828713 (.tip 69801001) (.fork 70256041 (.tip 69828713) (.tip 70256041))) (.fork 70264105 (.fork 70257961 (.tip 70257833) (.tip 70257961)) (.fork 70265897 (.tip 70264105) (.tip 70265897))))) (.fork 71310505 (.fork 71304169 (.fork 70274089 (.tip 70272297) (.fork 70780201 (.tip 70274089) (.tip 70780201))) (.fork 71306089 (.fork 71305961 (.tip 71304169) (.tip 71305961)) (.fork 71308713 (.tip 71306089) (.tip 71308713)))) (.fork 71314025 (.fork 71313641 (.fork 71310633 (.tip 71310505) (.tip 71310633)) (.fork 71313769 (.tip 71313641) (.tip 71313769))) (.fork 71320297 (.fork 71318569 (.tip 71314025) (.tip 71318569)) (.fork 71320425 (.tip 71320297) (.tip 71320425))))))) (.fork 72369321 (.fork 71828329 (.fork 71371369 (.fork 71326761 (.fork 71324841 (.tip 71322217) (.fork 71324969 (.tip 71324841) (.tip 71324969))) (.fork 71369449 (.fork 71346281 (.tip 71326761) (.tip 71346281)) (.fork 71369577 (.tip 71369449) (.tip 71369577)))) (.fork 71375913 (.fork 71373993 (.tip 71371369) (.fork 71374121 (.tip 71373993) (.tip 71374121))) (.fork 71390249 (.fork 71385705 (.tip 71375913) (.tip 71385705)) (.fork 71828201 (.tip 71390249) (.tip 71828201))))) (.fork 71893609 (.fork 71832873 (.fork 71830121 (.tip 71828329) (.fork 71832745 (.tip 71830121) (.tip 71832745))) (.fork 71844457 (.fork 71834665 (.tip 71832873) (.tip 71834665)) (.fork 71849001 (.tip 71844457) (.tip 71849001)))) (.fork 72355113 (.fork 72353193 (.fork 71898153 (.tip 71893609) (.tip 71898153)) (.fork 72354985 (.tip 72353193) (.tip 72354985))) (.fork 72361257 (.fork 72361129 (.tip 72355113) (.tip 72361129)) (.fork 72363049 (.tip 72361257) (.tip 72363049)))))) (.fork 85985513 (.fork 73407529 (.fork 72377385 (.fork 72369449 (.tip 72369321) (.fork 72371241 (.tip 72369449) (.tip 72371241))) (.fork 72879145 (.fork 72877353 (.tip 72377385) (.tip 72877353)) (.fork 73402985 (.tip 72879145) (.tip 73402985)))) (.fork 74450217 (.fork 73925225 (.tip 73407529) (.fork 73929769 (.tip 73925225) (.tip 73929769))) (.fork 83896681 (.fork 83896553 (.tip 74450217) (.tip 83896553)) (.fork 84420713 (.tip 83896681) (.tip 84420713))))) (.fork 100666217 (.fork 88090729 (.fork 85985641 (.tip 85985513) (.fork 86507881 (.tip 85985641) (.tip 86507881))) (.fork 100665833 (.fork 100664297 (.tip 88090729) (.tip 100664297)) (.fork 100666089 (.tip 100665833) (.tip 100666089)))) (.fork 100673769 (.fork 100670633 (.fork 100668841 (.tip 100666217) (.tip 100668841)) (.fork 100670761 (.tip 100670633) (.tip 100670761))) (.fork 100674153 (.fork 100673897 (.tip 100673769) (.tip 100673897)) (.fork 100678697 (.tip 100674153) (.tip 100678697))))))))) (.fork 136388969 (.fork 102762857 (.fork 101189993 (.fork 100731241 (.fork 100696553 (.fork 100684969 (.fork 100680553 (.tip 100680425) (.fork 100682345 (.tip 100680553) (.tip 100682345))) (.fork 100686889 (.fork 100685097 (.tip 100684969) (.tip 100685097)) (.fork 100690025 (.tip 100686889) (.tip 100690025)))) (.fork 100706409 (.fork 100698345 (.tip 100696553) (.fork 100698473 (.tip 100698345) (.tip 100698473))) (.fork 100729577 (.fork 100729321 (.tip 100706409) (.tip 100729321)) (.fork 100729705 (.tip 100729577) (.tip 100729705))))) (.fork 100761833 (.fork 100734249 (.fork 100731497 (.tip 100731241) (.fork 100734121 (.tip 100731497) (.tip 100734121))) (.fork 100745833 (.fork 100736041 (.tip 100734249) (.tip 100736041)) (.fork 100750377 (.tip 100745833) (.tip 100750377)))) (.fork 101188073 (.fork 100761961 (.tip 100761833) (.fork 100763753 (.tip 100761961) (.tip 100763753))) (.fork 101188457 (.fork 101188329 (.tip 101188073) (.tip 101188329)) (.fork 101189865 (.tip 101188457) (.tip 101189865)))))) (.fork 101713321 (.fork 101209129 (.fork 101193001 (.fork 101190249 (.tip 101189993) (.fork 101192873 (.tip 101190249) (.tip 101192873))) (.fork 101197929 (.fork 101194793 (.tip 101193001) (.tip 101194793)) (.fork 101204585 (.tip 101197929) (.tip 101204585)))) (.fork 101222505 (.fork 101220585 (.tip 101209129) (.fork 101220713 (.tip 101220585) (.tip 101220713))) (.fork 101258281 (.fork 101253737 (.tip 101222505) (.tip 101253737)) (.fork 101285993 (.tip 101258281) (.tip 101285993))))) (.fork 101729577 (.fork 101721257 (.fork 101715113 (.tip 101713321) (.fork 101715241 (.tip 101715113) (.tip 101715241))) (.fork 101723177 (.fork 101721385 (.tip 101721257) (.tip 101721385)) (.fork 101729449 (.tip 101723177) (.tip 101729449)))) (.fork 102237481 (.fork 101737513 (.fork 101731369 (.tip 101729577) (.tip 101731369)) (.fork 101778729 (.tip 101737513) (.tip 101778729))) (.fork 102245417 (.fork 102239273 (.tip 102237481) (.tip 102239273)) (.fork 102762729 (.tip 102245417) (.tip 102762729))))))) (.fork 117442921 (.fork 104863017 (.fork 103317609 (.fork 102795369 (.fork 102763113 (.tip 102762857) (.fork 102767657 (.tip 102763113) (.tip 102767657))) (.fork 103285353 (.fork 103285097 (.tip 102795369) (.tip 103285097)) (.fork 103289897 (.tip 103285353) (.tip 103289897)))) (.fork 104858345 (.fork 103810345 (.tip 103317609) (.fork 103812137 (.tip 103810345) (.tip 103812137))) (.fork 104860265 (.fork 104858473 (.tip 104858345) (.tip 104858473)) (.fork 104862889 (.tip 104860265) (.tip 104862889))))) (.fork 105382505 (.fork 104874601 (.fork 104864809 (.tip 104863017) (.fork 104867945 (.tip 104864809) (.tip 104867945))) (.fork 104923753 (.fork 104879145 (.tip 104874601) (.tip 104879145)) (.fork 104928297 (.tip 104923753) (.tip 104928297)))) (.fork 105915433 (.fork 105907497 (.fork 105387049 (.tip 105382505) (.tip 105387049)) (.fork 105909289 (.tip 105907497) (.tip 105909289))) (.fork 117441001 (.fork 105923625 (.tip 105915433) (.tip 105923625)) (.fork 117442793 (.tip 117441001) (.tip 117442793)))))) (.fork 134744553 (.fork 134242793 (.fork 117965161 (.fork 117450857 (.tip 117442921) (.fork 117506409 (.tip 117450857) (.tip 117506409))) (.fork 119539817 (.fork 117966953 (.tip 117965161) (.tip 117966953)) (.fork 134228457 (.tip 119539817) (.tip 134228457)))) (.fork 134285801 (.fork 134244585 (.tip 134242793) (.fork 134244713 (.tip 134244585) (.tip 134244713))) (.fork 134293865 (.fork 134291945 (.tip 134285801) (.tip 134291945)) (.fork 134308201 (.tip 134293865) (.tip 134308201))))) (.fork 136317417 (.fork 134752617 (.fork 134750697 (.tip 134744553) (.fork 134752489 (.tip 134750697) (.tip 134752489))) (.fork 134768745 (.fork 134766953 (.tip 134752617) (.tip 134766953)) (.fork 134809961 (.tip 134768745) (.tip 134809961)))) (.fork 136339689 (.fork 136325353 (.fork 136323561 (.tip 136317417) (.tip 136323561)) (.fork 136325481 (.tip 136325353) (.tip 136325481))) (.fork 136341609 (.fork 136339817 (.tip 136339689) (.tip 136339817)) (.fork 136382825 (.tip 136341609) (.tip 136382825)))))))) (.fork 203448425 (.fork 168298729 (.fork 140517737 (.fork 138422633 (.fork 136847721 (.fork 136839657 (.tip 136388969) (.fork 136841577 (.tip 136839657) (.tip 136841577))) (.fork 138420713 (.fork 136849513 (.tip 136847721) (.tip 136849513)) (.fork 138422505 (.tip 138420713) (.tip 138422505)))) (.fork 138946665 (.fork 138486121 (.tip 138422633) (.fork 138944873 (.tip 138486121) (.tip 138944873))) (.fork 140511465 (.fork 140509673 (.tip 138946665) (.tip 140509673)) (.fork 140511593 (.tip 140511465) (.tip 140511593))))) (.fork 167782761 (.fork 141033833 (.fork 140519529 (.tip 140517737) (.fork 140533865 (.tip 140519529) (.tip 140533865))) (.fork 167780841 (.fork 167774697 (.tip 141033833) (.tip 167774697)) (.fork 167782633 (.tip 167780841) (.tip 167782633)))) (.fork 167838185 (.fork 167797097 (.fork 167796969 (.tip 167782761) (.tip 167796969)) (.fork 167798889 (.tip 167797097) (.tip 167798889))) (.fork 167846249 (.fork 167840105 (.tip 167838185) (.tip 167840105)) (.fork 168296937 (.tip 167846249) (.tip 168296937)))))) (.fork 171976809 (.fork 169877737 (.fork 168306793 (.fork 168298857 (.tip 168298729) (.fork 168305001 (.tip 168298857) (.tip 168305001))) (.fork 169871593 (.fork 169869801 (.tip 168306793) (.tip 169869801)) (.fork 169871721 (.tip 169871593) (.tip 169871721)))) (.fork 169893993 (.fork 169877865 (.tip 169877737) (.fork 169879657 (.tip 169877865) (.tip 169879657))) (.fork 171974889 (.fork 170393961 (.tip 169893993) (.tip 170393961)) (.fork 171975017 (.tip 171974889) (.tip 171975017))))) (.fork 201859433 (.fork 201335273 (.fork 174063977 (.tip 171976809) (.fork 174065769 (.tip 174063977) (.tip 174065769))) (.fork 201337193 (.fork 201337065 (.tip 201335273) (.tip 201337065)) (.fork 201400681 (.tip 201337193) (.tip 201400681)))) (.fork 203426153 (.fork 203424233 (.fork 201861225 (.tip 201859433) (.tip 201861225)) (.fork 203426025 (.tip 203424233) (.tip 203426025))) (.fork 203432297 (.fork 203432169 (.tip 203426153) (.tip 203432169)) (.fork 203434089 (.tip 203432297) (.tip 203434089))))))) (.fork 268508457 (.fork 236978537 (.fork 234889449 (.fork 205531241 (.fork 203948393 (.tip 203448425) (.fork 205529449 (.tip 203948393) (.tip 205529449))) (.fork 234883305 (.fork 234881513 (.tip 205531241) (.tip 234881513)) (.fork 234883433 (.tip 234883305) (.tip 234883433)))) (.fork 234905705 (.fork 234889577 (.tip 234889449) (.fork 234891369 (.tip 234889577) (.tip 234891369))) (.fork 235405673 (.fork 234946921 (.tip 234905705) (.tip 234946921)) (.fork 235407465 (.tip 235405673) (.tip 235407465))))) (.fork 268454761 (.fork 239083625 (.fork 236980329 (.tip 236978537) (.fork 236986473 (.tip 236980329) (.tip 236986473))) (.fork 268443049 (.fork 268438505 (.tip 239083625) (.tip 268438505)) (.fork 268454633 (.tip 268443049) (.tip 268454633)))) (.fork 268503529 (.fork 268459305 (.fork 268459177 (.tip 268454761) (.tip 268459177)) (.fork 268470761 (.tip 268459305) (.tip 268470761))) (.fork 268503913 (.fork 268503785 (.tip 268503529) (.tip 268503785)) (.fork 268508329 (.tip 268503913) (.tip 268508329)))))) (.fork 268970601 (.fork 268962537 (.fork 268536041 (.fork 268520041 (.tip 268508457) (.fork 268524585 (.tip 268520041) (.tip 268524585))) (.fork 268960745 (.fork 268536169 (.tip 268536041) (.tip 268536169)) (.fork 268962281 (.tip 268960745) (.tip 268962281)))) (.fork 268967081 (.fork 268962665 (.tip 268962537) (.fork 268965289 (.tip 268962665) (.tip 268965289))) (.fork 268970217 (.fork 268967209 (.tip 268967081) (.tip 268967209)) (.fork 268970345 (.tip 268970217) (.tip 268970345))))) (.fork 268983337 (.fork 268977001 (.fork 268975145 (.tip 268970601) (.fork 268976873 (.tip 268975145) (.tip 268976873))) (.fork 268981417 (.fork 268978793 (.tip 268977001) (.tip 268978793)) (.fork 268981545 (.tip 268981417) (.tip 268981545)))) (.fork 268994921 (.fork 268993001 (.fork 268986473 (.tip 268983337) (.tip 268986473)) (.fork 268994793 (.tip 268993001) (.tip 268994793))) (.fork 269026025 (.fork 269002857 (.tip 268994921) (.tip 269002857)) (.fork 269026153 (.tip 269026025) (.tip 269026153))))))))))) (.fork 2151683497 (.fork 340790313 (.fork 302519465 (.fork 272637225 (.fork 270026025 (.fork 269501865 (.fork 269058281 (.fork 269030697 (.fork 269027945 (.tip 269027689) (.fork 269030569 (.tip 269027945) (.tip 269030569))) (.fork 269042281 (.fork 269032489 (.tip 269030697) (.tip 269032489)) (.fork 269046825 (.tip 269042281) (.tip 269046825)))) (.fork 269487529 (.fork 269058409 (.tip 269058281) (.fork 269060201 (.tip 269058409) (.tip 269060201))) (.fork 269495465 (.fork 269493673 (.tip 269487529) (.tip 269493673)) (.fork 269495593 (.tip 269495465) (.tip 269495593))))) (.fork 269559081 (.fork 269509801 (.fork 269503657 (.tip 269501865) (.fork 269503785 (.tip 269503657) (.tip 269503785))) (.fork 269511721 (.fork 269509929 (.tip 269509801) (.tip 269509929)) (.fork 269552937 (.tip 269511721) (.tip 269552937)))) (.fork 270011561 (.fork 269567273 (.tip 269559081) (.fork 270009769 (.tip 269567273) (.tip 270009769))) (.fork 270017833 (.fork 270011689 (.tip 270011561) (.tip 270011689)) (.fork 270019625 (.tip 270017833) (.tip 270019625)))))) (.fork 270633065 (.fork 270540073 (.fork 270535145 (.fork 270027817 (.tip 270026025) (.fork 270033961 (.tip 270027817) (.tip 270033961))) (.fork 270535529 (.fork 270535401 (.tip 270535145) (.tip 270535401)) (.fork 270539945 (.tip 270535529) (.tip 270539945)))) (.fork 270567657 (.fork 270551657 (.tip 270540073) (.fork 270556201 (.tip 270551657) (.tip 270556201))) (.fork 270600809 (.fork 270567785 (.tip 270567657) (.tip 270567785)) (.fork 270605353 (.tip 270600809) (.tip 270605353))))) (.fork 271590697 (.fork 271064105 (.fork 271059305 (.tip 270633065) (.fork 271059561 (.tip 271059305) (.tip 271059561))) (.fork 271582633 (.fork 271091817 (.tip 271064105) (.tip 271091817)) (.fork 271584553 (.tip 271582633) (.tip 271584553)))) (.fork 272106793 (.fork 271598889 (.fork 271592489 (.tip 271590697) (.tip 271592489)) (.fork 271600681 (.tip 271598889) (.tip 271600681))) (.fork 272632681 (.fork 272632553 (.tip 272106793) (.tip 272632553)) (.fork 272637097 (.tip 272632681) (.tip 272637097))))))) (.fork 274734121 (.fork 273220201 (.fork 273156713 (.fork 272697961 (.fork 272648809 (.tip 272637225) (.fork 272653353 (.tip 272648809) (.tip 272653353))) (.fork 273154793 (.fork 272702505 (.tip 272697961) (.tip 272702505)) (.fork 273154921 (.tip 273154793) (.tip 273154921)))) (.fork 273161257 (.fork 273159337 (.tip 273156713) (.fork 273159465 (.tip 273159337) (.tip 273159465))) (.fork 273171049 (.fork 273164393 (.tip 273161257) (.tip 273164393)) (.fork 273175593 (.tip 273171049) (.tip 273175593))))) (.fork 273689641 (.fork 273681577 (.fork 273224745 (.tip 273220201) (.fork 273679785 (.tip 273224745) (.tip 273679785))) (.fork 273687721 (.fork 273681705 (.tip 273681577) (.tip 273681705)) (.fork 273687849 (.tip 273687721) (.tip 273687849)))) (.fork 274203945 (.fork 273697833 (.fork 273696041 (.tip 273689641) (.tip 273696041)) (.fork 273703977 (.tip 273697833) (.tip 273703977))) (.fork 274729321 (.fork 274205737 (.tip 274203945) (.tip 274205737)) (.fork 274729577 (.tip 274729321) (.tip 274729577)))))) (.fork 301997353 (.fork 285739369 (.fork 285215209 (.fork 274761833 (.tip 274734121) (.fork 275776809 (.tip 274761833) (.tip 275776809))) (.fork 285737449 (.fork 285280617 (.tip 285215209) (.tip 285280617)) (.fork 285739241 (.tip 285737449) (.tip 285739241)))) (.fork 301992425 (.fork 285747305 (.tip 285739369) (.fork 287312233 (.tip 285747305) (.tip 287312233))) (.fork 301992809 (.fork 301992681 (.tip 301992425) (.tip 301992681)) (.fork 301997225 (.tip 301992809) (.tip 301997225))))) (.fork 302062633 (.fork 302024937 (.fork 302008937 (.tip 301997353) (.fork 302013481 (.tip 302008937) (.tip 302013481))) (.fork 302057833 (.fork 302025065 (.tip 302024937) (.tip 302025065)) (.fork 302058089 (.tip 302057833) (.tip 302058089)))) (.fork 302515049 (.fork 302514665 (.fork 302090345 (.tip 302062633) (.tip 302090345)) (.fork 302514921 (.tip 302514665) (.tip 302514921))) (.fork 302516585 (.fork 302516457 (.tip 302515049) (.tip 302516457)) (.fork 302516841 (.tip 302516585) (.tip 302516841)))))))) (.fork 335610601 (.fork 305136937 (.fork 303041833 (.fork 302547305 (.fork 302524521 (.fork 302519593 (.tip 302519465) (.fork 302521385 (.tip 302519593) (.tip 302521385))) (.fork 302535721 (.fork 302531177 (.tip 302524521) (.tip 302531177)) (.fork 302547177 (.tip 302535721) (.tip 302547177)))) (.fork 302584873 (.fork 302549097 (.tip 302547305) (.fork 302580329 (.tip 302549097) (.tip 302580329))) (.fork 303039913 (.fork 302612585 (.tip 302584873) (.tip 302612585)) (.fork 303041705 (.tip 303039913) (.tip 303041705))))) (.fork 303064105 (.fork 303049769 (.fork 303047849 (.tip 303041833) (.fork 303047977 (.tip 303047849) (.tip 303047977))) (.fork 303056169 (.fork 303056041 (.tip 303049769) (.tip 303056041)) (.fork 303057961 (.tip 303056169) (.tip 303057961)))) (.fork 304089449 (.fork 303564073 (.tip 303064105) (.fork 303565865 (.tip 303564073) (.tip 303565865))) (.fork 304094249 (.fork 304089705 (.tip 304089449) (.tip 304089705)) (.fork 304121961 (.tip 304094249) (.tip 304121961)))))) (.fork 335547241 (.fork 307242025 (.fork 306709097 (.fork 306186857 (.tip 305136937) (.fork 306191401 (.tip 306186857) (.tip 306191401))) (.fork 307234089 (.fork 306713641 (.tip 306709097) (.tip 306713641)) (.fork 307235881 (.tip 307234089) (.tip 307235881)))) (.fork 319291753 (.fork 318769385 (.tip 307242025) (.fork 318769513 (.tip 318769385) (.tip 318769513))) (.fork 335545321 (.fork 319293545 (.tip 319291753) (.tip 319293545)) (.fork 335547113 (.tip 335545321) (.tip 335547113))))) (.fork 335559721 (.fork 335551785 (.fork 335549865 (.tip 335547241) (.fork 335551657 (.tip 335549865) (.tip 335551657))) (.fork 335554921 (.fork 335554793 (.tip 335551785) (.tip 335554793)) (.fork 335555177 (.tip 335554921) (.tip 335555177)))) (.fork 335565993 (.fork 335561577 (.fork 335561449 (.tip 335559721) (.tip 335561449)) (.fork 335563369 (.tip 335561577) (.tip 335563369))) (.fork 335567913 (.fork 335566121 (.tip 335565993) (.tip 335566121)) (.fork 335587433 (.tip 335567913) (.tip 335587433))))))) (.fork 336659753 (.fork 336078953 (.fork 335631401 (.fork 335615145 (.fork 335610729 (.tip 335610601) (.fork 335612521 (.tip 335610729) (.tip 335612521))) (.fork 335617065 (.fork 335615273 (.tip 335615145) (.tip 335615273)) (.fork 335626857 (.tip 335617065) (.tip 335626857)))) (.fork 336071273 (.fork 336069353 (.tip 335631401) (.fork 336069481 (.tip 336069353) (.tip 336069481))) (.fork 336074025 (.fork 336073897 (.tip 336071273) (.tip 336073897)) (.fork 336075817 (.tip 336074025) (.tip 336075817))))) (.fork 336596265 (.fork 336134761 (.fork 336085609 (.tip 336078953) (.fork 336090153 (.tip 336085609) (.tip 336090153))) (.fork 336594345 (.fork 336139305 (.tip 336134761) (.tip 336139305)) (.fork 336596137 (.tip 336594345) (.tip 336596137)))) (.fork 336610473 (.fork 336602409 (.fork 336602281 (.tip 336596265) (.tip 336602281)) (.fork 336604201 (.tip 336602409) (.tip 336604201))) (.fork 336612393 (.fork 336610601 (.tip 336610473) (.tip 336610601)) (.fork 336618537 (.tip 336612393) (.tip 336618537)))))) (.fork 338693161 (.fork 337648681 (.fork 337126441 (.fork 337118505 (.tip 336659753) (.fork 337120297 (.tip 337118505) (.tip 337120297))) (.fork 337643881 (.fork 337643753 (.tip 337126441) (.tip 337643753)) (.fork 337644137 (.tip 337643881) (.tip 337644137)))) (.fork 338166377 (.fork 337676393 (.tip 337648681) (.fork 338166121 (.tip 337676393) (.tip 338166121))) (.fork 338198633 (.fork 338170921 (.tip 338166377) (.tip 338170921)) (.fork 338691369 (.tip 338198633) (.tip 338691369))))) (.fork 339748969 (.fork 339741289 (.fork 339739369 (.tip 338693161) (.fork 339739497 (.tip 339739369) (.tip 339739497))) (.fork 339744041 (.fork 339743913 (.tip 339741289) (.tip 339743913)) (.fork 339745833 (.tip 339744041) (.tip 339745833)))) (.fork 339809321 (.fork 339760169 (.fork 339755625 (.tip 339748969) (.tip 339755625)) (.fork 339804777 (.tip 339760169) (.tip 339804777))) (.fork 340268073 (.fork 340263529 (.tip 339809321) (.tip 340263529)) (.fork 340788521 (.tip 340268073) (.tip 340788521))))))))) (.fork 2147551977 (.fork 404752745 (.fork 369655913 (.fork 369109097 (.fork 369099625 (.fork 352331881 (.fork 340796457 (.tip 340790313) (.fork 340804649 (.tip 340796457) (.tip 340804649))) (.fork 369099241 (.fork 354420841 (.tip 352331881) (.tip 354420841)) (.fork 369099497 (.tip 369099241) (.tip 369099497)))) (.fork 369101417 (.fork 369101033 (.tip 369099625) (.fork 369101161 (.tip 369101033) (.tip 369101161))) (.fork 369104169 (.fork 369104041 (.tip 369101417) (.tip 369104041)) (.fork 369105961 (.tip 369104169) (.tip 369105961))))) (.fork 369164905 (.fork 369131753 (.fork 369115753 (.tip 369109097) (.fork 369120297 (.tip 369115753) (.tip 369120297))) (.fork 369133673 (.fork 369131881 (.tip 369131753) (.tip 369131881)) (.fork 369164649 (.tip 369133673) (.tip 369164649)))) (.fork 369623401 (.fork 369169449 (.tip 369164905) (.fork 369197161 (.tip 369169449) (.tip 369197161))) (.fork 369625193 (.fork 369623657 (.tip 369623401) (.tip 369623657)) (.fork 369628201 (.tip 369625193) (.tip 369628201)))))) (.fork 402663657 (.fork 373293673 (.fork 370150441 (.fork 370148521 (.tip 369655913) (.fork 370148649 (.tip 370148521) (.tip 370148649))) (.fork 370164777 (.fork 370156585 (.tip 370150441) (.tip 370156585)) (.fork 371198057 (.tip 370164777) (.tip 371198057)))) (.fork 385876329 (.fork 373298217 (.tip 373293673) (.fork 385876201 (.tip 373298217) (.tip 385876201))) (.fork 402655721 (.fork 385878121 (.tip 385876329) (.tip 385878121)) (.fork 402661865 (.tip 402655721) (.tip 402661865))))) (.fork 402727273 (.fork 402678121 (.fork 402663785 (.tip 402663657) (.fork 402677993 (.tip 402663785) (.tip 402677993))) (.fork 402719209 (.fork 402679913 (.tip 402678121) (.tip 402679913)) (.fork 402721129 (.tip 402719209) (.tip 402721129)))) (.fork 403186025 (.fork 403179753 (.fork 403177961 (.tip 402727273) (.tip 403177961)) (.fork 403179881 (.tip 403179753) (.tip 403179881))) (.fork 404750825 (.fork 403187817 (.tip 403186025) (.tip 403187817)) (.fork 404752617 (.tip 404750825) (.tip 404752617))))))) (.fork 471861353 (.fork 436216041 (.fork 406856041 (.fork 404760681 (.fork 404758761 (.tip 404752745) (.fork 404758889 (.tip 404758761) (.tip 404758889))) (.fork 405274985 (.fork 404775017 (.tip 404760681) (.tip 404775017)) (.fork 406855913 (.tip 405274985) (.tip 406855913)))) (.fork 408946793 (.fork 406857833 (.tip 406856041) (.fork 408945001 (.tip 406857833) (.tip 408945001))) (.fork 436209897 (.fork 436208105 (.tip 408946793) (.tip 436208105)) (.fork 436210025 (.tip 436209897) (.tip 436210025))))) (.fork 438305129 (.fork 436232297 (.fork 436216169 (.tip 436216041) (.fork 436217961 (.tip 436216169) (.tip 436217961))) (.fork 436732265 (.fork 436273513 (.tip 436232297) (.tip 436273513)) (.fork 436734057 (.tip 436732265) (.tip 436734057)))) (.fork 469770473 (.fork 438313065 (.fork 438306921 (.tip 438305129) (.tip 438306921)) (.fork 440410217 (.tip 438313065) (.tip 440410217))) (.fork 469772393 (.fork 469770601 (.tip 469770473) (.tip 469770601)) (.fork 471859561 (.tip 469772393) (.tip 471859561)))))) (.fork 2147502825 (.fork 2147491241 (.fork 503316841 (.fork 471867497 (.tip 471861353) (.fork 503316713 (.tip 471867497) (.tip 503316713))) (.fork 503324777 (.fork 503318633 (.tip 503316841) (.tip 503318633)) (.fork 2147486697 (.tip 503324777) (.tip 2147486697)))) (.fork 2147494761 (.fork 2147494377 (.tip 2147491241) (.fork 2147494633 (.tip 2147494377) (.tip 2147494633))) (.fork 2147499305 (.fork 2147499177 (.tip 2147494761) (.tip 2147499177)) (.fork 2147501033 (.tip 2147499305) (.tip 2147501033))))) (.fork 2147510889 (.fork 2147507369 (.fork 2147502953 (.tip 2147502825) (.fork 2147505577 (.tip 2147502953) (.tip 2147505577))) (.fork 2147510505 (.fork 2147507497 (.tip 2147507369) (.tip 2147507497)) (.fork 2147510633 (.tip 2147510505) (.tip 2147510633)))) (.fork 2147527017 (.fork 2147518953 (.fork 2147515433 (.tip 2147510889) (.tip 2147515433)) (.fork 2147526889 (.tip 2147518953) (.tip 2147526889))) (.fork 2147550185 (.fork 2147543145 (.tip 2147527017) (.tip 2147543145)) (.fork 2147551721 (.tip 2147550185) (.tip 2147551721)))))))) (.fork 2148551977 (.fork 2148025065 (.fork 2147582441 (.fork 2147564585 (.fork 2147556521 (.fork 2147552105 (.tip 2147551977) (.fork 2147554729 (.tip 2147552105) (.tip 2147554729))) (.fork 2147559785 (.fork 2147556649 (.tip 2147556521) (.tip 2147556649)) (.fork 2147560041 (.tip 2147559785) (.tip 2147560041)))) (.fork 2147568233 (.fork 2147566313 (.tip 2147564585) (.fork 2147566441 (.tip 2147566313) (.tip 2147566441))) (.fork 2147570985 (.fork 2147570857 (.tip 2147568233) (.tip 2147570857)) (.fork 2147572777 (.tip 2147570985) (.tip 2147572777))))) (.fork 2148010857 (.fork 2147592297 (.fork 2147584233 (.tip 2147582441) (.fork 2147584361 (.tip 2147584233) (.tip 2147584361))) (.fork 2148010473 (.fork 2148008937 (.tip 2147592297) (.tip 2148008937)) (.fork 2148010729 (.tip 2148010473) (.tip 2148010729)))) (.fork 2148018409 (.fork 2148015273 (.fork 2148013481 (.tip 2148010857) (.tip 2148013481)) (.fork 2148015401 (.tip 2148015273) (.tip 2148015401))) (.fork 2148018793 (.fork 2148018537 (.tip 2148018409) (.tip 2148018537)) (.fork 2148023337 (.tip 2148018793) (.tip 2148023337)))))) (.fork 2148076137 (.fork 2148041193 (.fork 2148029609 (.fork 2148025193 (.tip 2148025065) (.fork 2148026985 (.tip 2148025193) (.tip 2148026985))) (.fork 2148031529 (.fork 2148029737 (.tip 2148029609) (.tip 2148029737)) (.fork 2148034665 (.tip 2148031529) (.tip 2148034665)))) (.fork 2148051049 (.fork 2148042985 (.tip 2148041193) (.fork 2148043113 (.tip 2148042985) (.tip 2148043113))) (.fork 2148074345 (.fork 2148074217 (.tip 2148051049) (.tip 2148074217)) (.fork 2148075881 (.tip 2148074345) (.tip 2148075881))))) (.fork 2148106601 (.fork 2148080681 (.fork 2148078761 (.tip 2148076137) (.fork 2148078889 (.tip 2148078761) (.tip 2148078889))) (.fork 2148095017 (.fork 2148090473 (.tip 2148080681) (.tip 2148090473)) (.fork 2148106473 (.tip 2148095017) (.tip 2148106473)))) (.fork 2148543657 (.fork 2148535721 (.fork 2148108393 (.tip 2148106601) (.tip 2148108393)) (.fork 2148541865 (.tip 2148535721) (.tip 2148541865))) (.fork 2148550057 (.fork 2148543785 (.tip 2148543657) (.tip 2148543785)) (.fork 2148551849 (.tip 2148550057) (.tip 2148551849))))))) (.fork 2149681257 (.fork 2149074217 (.fork 2148615465 (.fork 2148559913 (.fork 2148557993 (.tip 2148551977) (.fork 2148558121 (.tip 2148557993) (.tip 2148558121))) (.fork 2148601129 (.fork 2148599209 (.tip 2148559913) (.tip 2148599209)) (.fork 2148607273 (.tip 2148601129) (.tip 2148607273)))) (.fork 2149059881 (.fork 2149057961 (.tip 2148615465) (.fork 2149059753 (.tip 2149057961) (.tip 2149059753))) (.fork 2149066025 (.fork 2149065897 (.tip 2149059881) (.tip 2149065897)) (.fork 2149067817 (.tip 2149066025) (.tip 2149067817))))) (.fork 2149588265 (.fork 2149583337 (.fork 2149076009 (.tip 2149074217) (.fork 2149082153 (.tip 2149076009) (.tip 2149082153))) (.fork 2149583721 (.fork 2149583593 (.tip 2149583337) (.tip 2149583593)) (.fork 2149588137 (.tip 2149583721) (.tip 2149588137)))) (.fork 2149615977 (.fork 2149604393 (.fork 2149599849 (.tip 2149588265) (.tip 2149599849)) (.fork 2149615849 (.tip 2149604393) (.tip 2149615849))) (.fork 2149649001 (.fork 2149648745 (.tip 2149615977) (.tip 2149648745)) (.fork 2149653545 (.tip 2149649001) (.tip 2149653545)))))) (.fork 2150140009 (.fork 2150110505 (.fork 2150105961 (.fork 2150105577 (.tip 2149681257) (.fork 2150105833 (.tip 2150105577) (.tip 2150105833))) (.fork 2150107753 (.fork 2150107497 (.tip 2150105961) (.tip 2150107497)) (.fork 2150110377 (.tip 2150107753) (.tip 2150110377)))) (.fork 2150122089 (.fork 2150112297 (.tip 2150110505) (.fork 2150115433 (.tip 2150112297) (.tip 2150115433))) (.fork 2150138089 (.fork 2150126633 (.tip 2150122089) (.tip 2150126633)) (.fork 2150138217 (.tip 2150138089) (.tip 2150138217))))) (.fork 2150638889 (.fork 2150203497 (.fork 2150171241 (.tip 2150140009) (.fork 2150175785 (.tip 2150171241) (.tip 2150175785))) (.fork 2150632617 (.fork 2150630825 (.tip 2150203497) (.tip 2150630825)) (.fork 2150632745 (.tip 2150632617) (.tip 2150632745)))) (.fork 2151154985 (.fork 2150647081 (.fork 2150640681 (.tip 2150638889) (.tip 2150640681)) (.fork 2150648873 (.tip 2150647081) (.tip 2150648873))) (.fork 2151680745 (.fork 2151678953 (.tip 2151154985) (.tip 2151678953)) (.fork 2151680873 (.tip 2151680745) (.tip 2151680873)))))))))) (.fork 2217739561 (.fork 2181595369 (.fork 2164287593 (.fork 2152212585 (.fork 2151744233 (.fork 2151695081 (.fork 2151688425 (.fork 2151685289 (.tip 2151683497) (.fork 2151685417 (.tip 2151685289) (.tip 2151685417))) (.fork 2151688809 (.fork 2151688553 (.tip 2151688425) (.tip 2151688553)) (.fork 2151693353 (.tip 2151688809) (.tip 2151693353)))) (.fork 2151699625 (.fork 2151695209 (.tip 2151695081) (.fork 2151697001 (.tip 2151695209) (.tip 2151697001))) (.fork 2151701545 (.fork 2151699753 (.tip 2151699625) (.tip 2151699753)) (.fork 2151721065 (.tip 2151701545) (.tip 2151721065))))) (.fork 2151765033 (.fork 2151748777 (.fork 2151744361 (.tip 2151744233) (.fork 2151746153 (.tip 2151744361) (.tip 2151746153))) (.fork 2151750697 (.fork 2151748905 (.tip 2151748777) (.tip 2151748905)) (.fork 2151760489 (.tip 2151750697) (.tip 2151760489)))) (.fork 2152204905 (.fork 2152202985 (.tip 2151765033) (.fork 2152203113 (.tip 2152202985) (.tip 2152203113))) (.fork 2152207657 (.fork 2152207529 (.tip 2152204905) (.tip 2152207529)) (.fork 2152209449 (.tip 2152207657) (.tip 2152209449)))))) (.fork 2152752169 (.fork 2152729897 (.fork 2152268393 (.fork 2152219241 (.tip 2152212585) (.fork 2152223785 (.tip 2152219241) (.tip 2152223785))) (.fork 2152727977 (.fork 2152272937 (.tip 2152268393) (.tip 2152272937)) (.fork 2152729769 (.tip 2152727977) (.tip 2152729769)))) (.fork 2152737833 (.fork 2152735913 (.tip 2152729897) (.fork 2152736041 (.tip 2152735913) (.tip 2152736041))) (.fork 2152744233 (.fork 2152744105 (.tip 2152737833) (.tip 2152744105)) (.fork 2152746025 (.tip 2152744233) (.tip 2152746025))))) (.fork 2154299753 (.fork 2153777513 (.fork 2153252137 (.tip 2152752169) (.fork 2153253929 (.tip 2153252137) (.tip 2153253929))) (.fork 2153782313 (.fork 2153777769 (.tip 2153777513) (.tip 2153777769)) (.fork 2153810025 (.tip 2153782313) (.tip 2153810025)))) (.fork 2154825001 (.fork 2154304553 (.fork 2154300009 (.tip 2154299753) (.tip 2154300009)) (.fork 2154332265 (.tip 2154304553) (.tip 2154332265))) (.fork 2164271337 (.fork 2164263401 (.tip 2154825001) (.tip 2164263401)) (.fork 2164271465 (.tip 2164271337) (.tip 2164271465))))))) (.fork 2181071337 (.fork 2181041001 (.fork 2166360297 (.fork 2164785641 (.fork 2164326889 (.tip 2164287593) (.fork 2164328809 (.tip 2164326889) (.tip 2164328809))) (.fork 2164787561 (.fork 2164787433 (.tip 2164785641) (.tip 2164787433)) (.fork 2164795497 (.tip 2164787561) (.tip 2164795497)))) (.fork 2168465513 (.fork 2166360425 (.tip 2166360297) (.fork 2166882665 (.tip 2166360425) (.tip 2166882665))) (.fork 2181040617 (.fork 2181039081 (.tip 2168465513) (.tip 2181039081)) (.fork 2181040873 (.tip 2181040617) (.tip 2181040873))))) (.fork 2181053481 (.fork 2181045545 (.fork 2181043625 (.tip 2181041001) (.fork 2181045417 (.tip 2181043625) (.tip 2181045417))) (.fork 2181048681 (.fork 2181048553 (.tip 2181045545) (.tip 2181048553)) (.fork 2181048937 (.tip 2181048681) (.tip 2181048937)))) (.fork 2181059753 (.fork 2181055337 (.fork 2181055209 (.tip 2181053481) (.tip 2181055209)) (.fork 2181057129 (.tip 2181055337) (.tip 2181057129))) (.fork 2181061673 (.fork 2181059881 (.tip 2181059753) (.tip 2181059881)) (.fork 2181064809 (.tip 2181061673) (.tip 2181064809)))))) (.fork 2181136617 (.fork 2181106025 (.fork 2181081193 (.fork 2181073129 (.tip 2181071337) (.fork 2181073257 (.tip 2181073129) (.tip 2181073257))) (.fork 2181104361 (.fork 2181104105 (.tip 2181081193) (.tip 2181104105)) (.fork 2181104489 (.tip 2181104361) (.tip 2181104489)))) (.fork 2181109033 (.fork 2181106281 (.tip 2181106025) (.fork 2181108905 (.tip 2181106281) (.tip 2181108905))) (.fork 2181120617 (.fork 2181110825 (.tip 2181109033) (.tip 2181110825)) (.fork 2181125161 (.tip 2181120617) (.tip 2181125161))))) (.fork 2181564777 (.fork 2181562857 (.fork 2181136745 (.tip 2181136617) (.fork 2181138537 (.tip 2181136745) (.tip 2181138537))) (.fork 2181563241 (.fork 2181563113 (.tip 2181562857) (.tip 2181563113)) (.fork 2181564649 (.tip 2181563241) (.tip 2181564649)))) (.fork 2181569577 (.fork 2181567657 (.fork 2181565033 (.tip 2181564777) (.tip 2181565033)) (.fork 2181567785 (.tip 2181567657) (.tip 2181567785))) (.fork 2181579369 (.fork 2181572713 (.tip 2181569577) (.tip 2181572713)) (.fork 2181583913 (.tip 2181579369) (.tip 2181583913)))))))) (.fork 2214595305 (.fork 2183692393 (.fork 2182106153 (.fork 2182089897 (.fork 2181628521 (.fork 2181595497 (.tip 2181595369) (.fork 2181597289 (.tip 2181595497) (.tip 2181597289))) (.fork 2181660777 (.fork 2181633065 (.tip 2181628521) (.tip 2181633065)) (.fork 2182088105 (.tip 2181660777) (.tip 2182088105)))) (.fork 2182096169 (.fork 2182090025 (.tip 2182089897) (.fork 2182096041 (.tip 2182090025) (.tip 2182096041))) (.fork 2182104233 (.fork 2182097961 (.tip 2182096169) (.tip 2182097961)) (.fork 2182104361 (.tip 2182104233) (.tip 2182104361))))) (.fork 2183137641 (.fork 2182612265 (.fork 2182112297 (.tip 2182106153) (.fork 2182153513 (.tip 2182112297) (.tip 2182153513))) (.fork 2182620201 (.fork 2182614057 (.tip 2182612265) (.tip 2182614057)) (.fork 2183137513 (.tip 2182620201) (.tip 2183137513)))) (.fork 2183170153 (.fork 2183137897 (.tip 2183137641) (.fork 2183142441 (.tip 2183137897) (.tip 2183142441))) (.fork 2183660137 (.fork 2183659881 (.tip 2183170153) (.tip 2183659881)) (.fork 2183664681 (.tip 2183660137) (.tip 2183664681)))))) (.fork 2185757289 (.fork 2185237801 (.fork 2185233129 (.fork 2184185129 (.tip 2183692393) (.fork 2184186921 (.tip 2184185129) (.tip 2184186921))) (.fork 2185235049 (.fork 2185233257 (.tip 2185233129) (.tip 2185233257)) (.fork 2185237673 (.tip 2185235049) (.tip 2185237673)))) (.fork 2185249385 (.fork 2185239593 (.tip 2185237801) (.fork 2185242729 (.tip 2185239593) (.tip 2185242729))) (.fork 2185298537 (.fork 2185253929 (.tip 2185249385) (.tip 2185253929)) (.fork 2185303081 (.tip 2185298537) (.tip 2185303081))))) (.fork 2197817577 (.fork 2186284073 (.fork 2185761833 (.tip 2185757289) (.fork 2186282281 (.tip 2185761833) (.tip 2186282281))) (.fork 2186298409 (.fork 2186290217 (.tip 2186284073) (.tip 2186290217)) (.fork 2197815785 (.tip 2186298409) (.tip 2197815785)))) (.fork 2198339945 (.fork 2197825641 (.fork 2197817705 (.tip 2197817577) (.tip 2197817705)) (.fork 2197881193 (.tip 2197825641) (.tip 2197881193))) (.fork 2199914601 (.fork 2198341737 (.tip 2198339945) (.tip 2198341737)) (.fork 2214593513 (.tip 2199914601) (.tip 2214593513))))))) (.fork 2215124009 (.fork 2214616105 (.fork 2214603369 (.fork 2214599849 (.fork 2214595433 (.tip 2214595305) (.fork 2214598057 (.tip 2214595433) (.tip 2214598057))) (.fork 2214602985 (.fork 2214599977 (.tip 2214599849) (.tip 2214599977)) (.fork 2214603113 (.tip 2214602985) (.tip 2214603113)))) (.fork 2214609769 (.fork 2214607913 (.tip 2214603369) (.fork 2214609641 (.tip 2214607913) (.tip 2214609641))) (.fork 2214614185 (.fork 2214611561 (.tip 2214609769) (.tip 2214611561)) (.fork 2214614313 (.tip 2214614185) (.tip 2214614313))))) (.fork 2214665257 (.fork 2214658921 (.fork 2214635625 (.tip 2214616105) (.fork 2214658793 (.tip 2214635625) (.tip 2214658793))) (.fork 2214663337 (.fork 2214660713 (.tip 2214658921) (.tip 2214660713)) (.fork 2214663465 (.tip 2214663337) (.tip 2214663465)))) (.fork 2215117673 (.fork 2214679593 (.fork 2214675049 (.tip 2214665257) (.tip 2214675049)) (.fork 2215117545 (.tip 2214679593) (.tip 2215117545))) (.fork 2215122089 (.fork 2215119465 (.tip 2215117673) (.tip 2215119465)) (.fork 2215122217 (.tip 2215122089) (.tip 2215122217)))))) (.fork 2215660585 (.fork 2215644329 (.fork 2215138345 (.fork 2215127145 (.tip 2215124009) (.fork 2215133801 (.tip 2215127145) (.tip 2215133801))) (.fork 2215187497 (.fork 2215182953 (.tip 2215138345) (.tip 2215182953)) (.fork 2215642537 (.tip 2215187497) (.tip 2215642537)))) (.fork 2215650601 (.fork 2215644457 (.tip 2215644329) (.fork 2215650473 (.tip 2215644457) (.tip 2215650473))) (.fork 2215658665 (.fork 2215652393 (.tip 2215650601) (.tip 2215652393)) (.fork 2215658793 (.tip 2215658665) (.tip 2215658793))))) (.fork 2216692073 (.fork 2216166697 (.fork 2215666729 (.tip 2215660585) (.fork 2215707945 (.tip 2215666729) (.tip 2215707945))) (.fork 2216174633 (.fork 2216168489 (.tip 2216166697) (.tip 2216168489)) (.fork 2216691945 (.tip 2216174633) (.tip 2216691945)))) (.fork 2217214313 (.fork 2216696873 (.fork 2216692329 (.tip 2216692073) (.tip 2216692329)) (.fork 2216724585 (.tip 2216696873) (.tip 2216724585))) (.fork 2217219113 (.fork 2217214569 (.tip 2217214313) (.tip 2217214569)) (.fork 2217246825 (.tip 2217219113) (.tip 2217246825))))))))) (.fork 2415954153 (.fork 2281710057 (.fork 2248152361 (.fork 2219316265 (.fork 2218794025 (.fork 2218787689 (.fork 2217741353 (.tip 2217739561) (.fork 2218787561 (.tip 2217741353) (.tip 2218787561))) (.fork 2218792105 (.fork 2218789481 (.tip 2218787689) (.tip 2218789481)) (.fork 2218792233 (.tip 2218792105) (.tip 2218792233)))) (.fork 2218808361 (.fork 2218797161 (.tip 2218794025) (.fork 2218803817 (.tip 2218797161) (.tip 2218803817))) (.fork 2218857513 (.fork 2218852969 (.tip 2218808361) (.tip 2218852969)) (.fork 2219311721 (.tip 2218857513) (.tip 2219311721))))) (.fork 2248147433 (.fork 2219844649 (.fork 2219836713 (.tip 2219316265) (.fork 2219838505 (.tip 2219836713) (.tip 2219838505))) (.fork 2231380073 (.fork 2219852841 (.tip 2219844649) (.tip 2219852841)) (.fork 2233469033 (.tip 2231380073) (.tip 2233469033)))) (.fork 2248149225 (.fork 2248147689 (.tip 2248147433) (.fork 2248147817 (.tip 2248147689) (.tip 2248147817))) (.fork 2248149609 (.fork 2248149353 (.tip 2248149225) (.tip 2248149353)) (.fork 2248152233 (.tip 2248149609) (.tip 2248152233)))))) (.fork 2248673385 (.fork 2248181865 (.fork 2248163945 (.fork 2248154153 (.tip 2248152361) (.fork 2248157289 (.tip 2248154153) (.tip 2248157289))) (.fork 2248179945 (.fork 2248168489 (.tip 2248163945) (.tip 2248168489)) (.fork 2248180073 (.tip 2248179945) (.tip 2248180073)))) (.fork 2248217641 (.fork 2248212841 (.tip 2248181865) (.fork 2248213097 (.tip 2248212841) (.tip 2248213097))) (.fork 2248671593 (.fork 2248245353 (.tip 2248217641) (.tip 2248245353)) (.fork 2248671849 (.tip 2248671593) (.tip 2248671849))))) (.fork 2249212969 (.fork 2249196713 (.fork 2248676393 (.tip 2248673385) (.fork 2248704105 (.tip 2248676393) (.tip 2248704105))) (.fork 2249198633 (.fork 2249196841 (.tip 2249196713) (.tip 2249196841)) (.fork 2249204777 (.tip 2249198633) (.tip 2249204777)))) (.fork 2264924393 (.fork 2252341865 (.fork 2250246249 (.tip 2249212969) (.tip 2250246249)) (.fork 2252346409 (.tip 2252341865) (.tip 2252346409))) (.fork 2264926313 (.fork 2264924521 (.tip 2264924393) (.tip 2264924521)) (.fork 2281703913 (.tip 2264926313) (.tip 2281703913))))))) (.fork 2315258217 (.fork 2283799017 (.fork 2281769321 (.fork 2281726185 (.fork 2281711849 (.tip 2281710057) (.fork 2281711977 (.tip 2281711849) (.tip 2281711977))) (.fork 2281728105 (.fork 2281726313 (.tip 2281726185) (.tip 2281726313)) (.fork 2281767401 (.tip 2281728105) (.tip 2281767401)))) (.fork 2282227945 (.fork 2281775465 (.tip 2281769321) (.fork 2282226153 (.tip 2281775465) (.tip 2282226153))) (.fork 2282234217 (.fork 2282228073 (.tip 2282227945) (.tip 2282228073)) (.fork 2282236009 (.tip 2282234217) (.tip 2282236009))))) (.fork 2284323177 (.fork 2283806953 (.fork 2283800809 (.tip 2283799017) (.fork 2283800937 (.tip 2283800809) (.tip 2283800937))) (.fork 2283808873 (.fork 2283807081 (.tip 2283806953) (.tip 2283807081)) (.fork 2283823209 (.tip 2283808873) (.tip 2283823209)))) (.fork 2287993193 (.fork 2285904233 (.fork 2285904105 (.tip 2284323177) (.tip 2285904105)) (.fork 2285906025 (.tip 2285904233) (.tip 2285906025))) (.fork 2315256297 (.fork 2287994985 (.tip 2287993193) (.tip 2287994985)) (.fork 2315258089 (.tip 2315256297) (.tip 2315258089)))))) (.fork 2348820585 (.fork 2315782249 (.fork 2315266153 (.fork 2315264233 (.tip 2315258217) (.fork 2315264361 (.tip 2315264233) (.tip 2315264361))) (.fork 2315321705 (.fork 2315280489 (.tip 2315266153) (.tip 2315280489)) (.fork 2315780457 (.tip 2315321705) (.tip 2315780457)))) (.fork 2317361257 (.fork 2317353321 (.tip 2315782249) (.fork 2317355113 (.tip 2317353321) (.tip 2317355113))) (.fork 2348818665 (.fork 2319458409 (.tip 2317361257) (.tip 2319458409)) (.fork 2348818793 (.tip 2348818665) (.tip 2348818793))))) (.fork 2382372969 (.fork 2350915689 (.fork 2350907753 (.tip 2348820585) (.fork 2350909545 (.tip 2350907753) (.tip 2350909545))) (.fork 2382365033 (.fork 2382364905 (.tip 2350915689) (.tip 2382364905)) (.fork 2382366825 (.tip 2382365033) (.tip 2382366825)))) (.fork 2415926441 (.fork 2415921897 (.fork 2415921641 (.tip 2382372969) (.tip 2415921641)) (.fork 2415922025 (.tip 2415921897) (.tip 2415922025))) (.fork 2415938153 (.fork 2415926569 (.tip 2415926441) (.tip 2415926569)) (.fork 2415942697 (.tip 2415938153) (.tip 2415942697)))))))) (.fork 2449998441 (.fork 2416978985 (.fork 2416450601 (.fork 2416444137 (.fork 2415987305 (.fork 2415954281 (.tip 2415954153) (.fork 2415987049 (.tip 2415954281) (.tip 2415987049))) (.fork 2416019561 (.fork 2415991849 (.tip 2415987305) (.tip 2415991849)) (.fork 2416443881 (.tip 2416019561) (.tip 2416443881)))) (.fork 2416445801 (.fork 2416444265 (.tip 2416444137) (.fork 2416445673 (.tip 2416444265) (.tip 2416445673))) (.fork 2416448681 (.fork 2416446057 (.tip 2416445801) (.tip 2416446057)) (.fork 2416448809 (.tip 2416448681) (.tip 2416448809))))) (.fork 2416509545 (.fork 2416464937 (.fork 2416453737 (.tip 2416450601) (.fork 2416460393 (.tip 2416453737) (.tip 2416460393))) (.fork 2416476521 (.fork 2416476393 (.tip 2416464937) (.tip 2416476393)) (.fork 2416478313 (.tip 2416476521) (.tip 2416478313)))) (.fork 2416970921 (.fork 2416541801 (.fork 2416514089 (.tip 2416509545) (.tip 2416514089)) (.fork 2416969129 (.tip 2416541801) (.tip 2416969129))) (.fork 2416977065 (.fork 2416971049 (.tip 2416970921) (.tip 2416971049)) (.fork 2416977193 (.tip 2416977065) (.tip 2416977193)))))) (.fork 2420638313 (.fork 2418018665 (.fork 2416987177 (.fork 2416985257 (.tip 2416978985) (.fork 2416985385 (.tip 2416985257) (.tip 2416985385))) (.fork 2417493289 (.fork 2416993321 (.tip 2416987177) (.tip 2416993321)) (.fork 2417495081 (.tip 2417493289) (.tip 2417495081)))) (.fork 2418051177 (.fork 2418018921 (.tip 2418018665) (.fork 2418023465 (.tip 2418018921) (.tip 2418023465))) (.fork 2420116073 (.fork 2419066153 (.tip 2418051177) (.tip 2419066153)) (.fork 2420120617 (.tip 2420116073) (.tip 2420120617))))) (.fork 2433220969 (.fork 2421165097 (.fork 2420642857 (.tip 2420638313) (.fork 2421163305 (.tip 2420642857) (.tip 2421163305))) (.fork 2432698601 (.fork 2421171241 (.tip 2421165097) (.tip 2421171241)) (.fork 2432698729 (.tip 2432698601) (.tip 2432698729)))) (.fork 2449476201 (.fork 2449475817 (.fork 2433222761 (.tip 2433220969) (.tip 2433222761)) (.fork 2449475945 (.tip 2449475817) (.tip 2449475945))) (.fork 2449508457 (.fork 2449480745 (.tip 2449476201) (.tip 2449480745)) (.fork 2449998185 (.tip 2449508457) (.tip 2449998185))))))) (.fork 2487227433 (.fork 2483035177 (.fork 2450539561 (.fork 2450030697 (.fork 2449999977 (.tip 2449998441) (.fork 2450002985 (.tip 2449999977) (.tip 2450002985))) (.fork 2450525225 (.fork 2450523433 (.tip 2450030697) (.tip 2450523433)) (.fork 2450531369 (.tip 2450525225) (.tip 2450531369)))) (.fork 2483028841 (.fork 2466252905 (.tip 2450539561) (.fork 2483028713 (.tip 2466252905) (.tip 2483028713))) (.fork 2483033257 (.fork 2483030633 (.tip 2483028841) (.tip 2483030633)) (.fork 2483033385 (.tip 2483033257) (.tip 2483033385))))) (.fork 2483557417 (.fork 2483049513 (.fork 2483038313 (.tip 2483035177) (.fork 2483044969 (.tip 2483038313) (.tip 2483044969))) (.fork 2483098665 (.fork 2483094121 (.tip 2483049513) (.tip 2483094121)) (.fork 2483552873 (.tip 2483098665) (.tip 2483552873)))) (.fork 2484085801 (.fork 2484077865 (.fork 2484077737 (.tip 2483557417) (.tip 2484077737)) (.fork 2484079657 (.tip 2484077865) (.tip 2484079657))) (.fork 2485127273 (.fork 2484093993 (.tip 2484085801) (.tip 2484093993)) (.fork 2487222889 (.tip 2485127273) (.tip 2487222889)))))) (.fork 2550147177 (.fork 2517632041 (.fork 2516583017 (.fork 2516582633 (.tip 2487227433) (.fork 2516582761 (.tip 2516582633) (.tip 2516582761))) (.fork 2516587561 (.fork 2516584553 (.tip 2516583017) (.tip 2516584553)) (.fork 2516615273 (.tip 2516587561) (.tip 2516615273)))) (.fork 2550139113 (.fork 2533359721 (.tip 2517632041) (.fork 2550137321 (.tip 2533359721) (.tip 2550137321))) (.fork 2550145257 (.fork 2550139241 (.tip 2550139113) (.tip 2550139241)) (.fork 2550145385 (.tip 2550145257) (.tip 2550145385))))) (.fork 2552242281 (.fork 2550661481 (.fork 2550161513 (.tip 2550147177) (.fork 2550202729 (.tip 2550161513) (.tip 2550202729))) (.fork 2552234345 (.fork 2550663273 (.tip 2550661481) (.tip 2550663273)) (.fork 2552236137 (.tip 2552234345) (.tip 2552236137)))) (.fork 2583693417 (.fork 2583691497 (.fork 2554339433 (.tip 2552242281) (.tip 2554339433)) (.fork 2583691625 (.tip 2583691497) (.tip 2583691625))) (.fork 2617253993 (.fork 2583699561 (.tip 2583693417) (.tip 2583699561)) (.fork 2650800233 (.tip 2617253993) (.tip 2650800233))))))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem treeOK : tree.vals = leftIds := by decide +kernel
def right0j0 : List (List N) := [[7, 8, 11, 13, 14], [7, 8, 11, 13, 16], [7, 8, 11, 13, 19], [7, 8, 11, 13, 21], [7, 8, 11, 13, 22], [7, 8, 11, 13, 25], [7, 8, 11, 13, 26], [7, 8, 11, 13, 28], [7, 8, 11, 13, 31], [7, 8, 11, 14, 16], [7, 8, 11, 14, 19], [7, 8, 11, 14, 21], [7, 8, 11, 14, 22], [7, 8, 11, 14, 25], [7, 8, 11, 14, 26], [7, 8, 11, 14, 28], [7, 8, 11, 14, 31], [7, 8, 11, 16, 19], [7, 8, 11, 16, 21], [7, 8, 11, 16, 22], [7, 8, 11, 16, 25], [7, 8, 11, 16, 26], [7, 8, 11, 16, 28], [7, 8, 11, 16, 31], [7, 8, 11, 19, 21], [7, 8, 11, 19, 22], [7, 8, 11, 19, 25], [7, 8, 11, 19, 26], [7, 8, 11, 19, 28], [7, 8, 11, 19, 31], [7, 8, 11, 21, 22], [7, 8, 11, 21, 25], [7, 8, 11, 21, 26], [7, 8, 11, 21, 28], [7, 8, 11, 21, 31], [7, 8, 11, 22, 25], [7, 8, 11, 22, 26], [7, 8, 11, 22, 28], [7, 8, 11, 22, 31], [7, 8, 11, 25, 26], [7, 8, 11, 25, 28], [7, 8, 11, 25, 31], [7, 8, 11, 26, 28], [7, 8, 11, 26, 31], [7, 8, 11, 28, 31], [7, 8, 13, 14, 16], [7, 8, 13, 14, 19], [7, 8, 13, 14, 21], [7, 8, 13, 14, 22], [7, 8, 13, 14, 25], [7, 8, 13, 14, 26], [7, 8, 13, 14, 28], [7, 8, 13, 14, 31], [7, 8, 13, 16, 19], [7, 8, 13, 16, 21], [7, 8, 13, 16, 22], [7, 8, 13, 16, 25], [7, 8, 13, 16, 26], [7, 8, 13, 16, 28], [7, 8, 13, 16, 31], [7, 8, 13, 19, 21], [7, 8, 13, 19, 22], [7, 8, 13, 19, 25], [7, 8, 13, 19, 26], [7, 8, 13, 19, 28], [7, 8, 13, 19, 31], [7, 8, 13, 21, 22], [7, 8, 13, 21, 25], [7, 8, 13, 21, 26], [7, 8, 13, 21, 28], [7, 8, 13, 21, 31], [7, 8, 13, 22, 25], [7, 8, 13, 22, 26], [7, 8, 13, 22, 28], [7, 8, 13, 22, 31], [7, 8, 13, 25, 26], [7, 8, 13, 25, 28], [7, 8, 13, 25, 31], [7, 8, 13, 26, 28], [7, 8, 13, 26, 31], [7, 8, 13, 28, 31], [7, 8, 14, 16, 19], [7, 8, 14, 16, 21], [7, 8, 14, 16, 22], [7, 8, 14, 16, 25], [7, 8, 14, 16, 26], [7, 8, 14, 16, 28], [7, 8, 14, 16, 31], [7, 8, 14, 19, 21], [7, 8, 14, 19, 22], [7, 8, 14, 19, 25], [7, 8, 14, 19, 26], [7, 8, 14, 19, 28], [7, 8, 14, 19, 31], [7, 8, 14, 21, 22], [7, 8, 14, 21, 25], [7, 8, 14, 21, 26], [7, 8, 14, 21, 28], [7, 8, 14, 21, 31], [7, 8, 14, 22, 25], [7, 8, 14, 22, 26], [7, 8, 14, 22, 28], [7, 8, 14, 22, 31], [7, 8, 14, 25, 26], [7, 8, 14, 25, 28], [7, 8, 14, 25, 31], [7, 8, 14, 26, 28], [7, 8, 14, 26, 31], [7, 8, 14, 28, 31], [7, 8, 16, 19, 21], [7, 8, 16, 19, 22], [7, 8, 16, 19, 25], [7, 8, 16, 19, 26], [7, 8, 16, 19, 28], [7, 8, 16, 19, 31], [7, 8, 16, 21, 22], [7, 8, 16, 21, 25], [7, 8, 16, 21, 26], [7, 8, 16, 21, 28], [7, 8, 16, 21, 31], [7, 8, 16, 22, 25], [7, 8, 16, 22, 26], [7, 8, 16, 22, 28], [7, 8, 16, 22, 31], [7, 8, 16, 25, 26], [7, 8, 16, 25, 28], [7, 8, 16, 25, 31], [7, 8, 16, 26, 28], [7, 8, 16, 26, 31], [7, 8, 16, 28, 31], [7, 8, 19, 21, 22], [7, 8, 19, 21, 25], [7, 8, 19, 21, 26], [7, 8, 19, 21, 28], [7, 8, 19, 21, 31], [7, 8, 19, 22, 25], [7, 8, 19, 22, 26], [7, 8, 19, 22, 28], [7, 8, 19, 22, 31], [7, 8, 19, 25, 26], [7, 8, 19, 25, 28], [7, 8, 19, 25, 31], [7, 8, 19, 26, 28], [7, 8, 19, 26, 31], [7, 8, 19, 28, 31], [7, 8, 21, 22, 25], [7, 8, 21, 22, 26], [7, 8, 21, 22, 28], [7, 8, 21, 22, 31], [7, 8, 21, 25, 26], [7, 8, 21, 25, 28], [7, 8, 21, 25, 31], [7, 8, 21, 26, 28], [7, 8, 21, 26, 31], [7, 8, 21, 28, 31], [7, 8, 22, 25, 26], [7, 8, 22, 25, 28], [7, 8, 22, 25, 31], [7, 8, 22, 26, 28], [7, 8, 22, 26, 31], [7, 8, 22, 28, 31], [7, 8, 25, 26, 28], [7, 8, 25, 26, 31], [7, 8, 25, 28, 31], [7, 8, 26, 28, 31], [7, 11, 13, 14, 16], [7, 11, 13, 14, 19], [7, 11, 13, 14, 21], [7, 11, 13, 14, 22], [7, 11, 13, 14, 25], [7, 11, 13, 14, 26], [7, 11, 13, 14, 28], [7, 11, 13, 14, 31], [7, 11, 13, 16, 19], [7, 11, 13, 16, 21], [7, 11, 13, 16, 22], [7, 11, 13, 16, 25], [7, 11, 13, 16, 26], [7, 11, 13, 16, 28], [7, 11, 13, 16, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 25], [7, 11, 13, 19, 26], [7, 11, 13, 19, 28], [7, 11, 13, 19, 31], [7, 11, 13, 21, 22], [7, 11, 13, 21, 25], [7, 11, 13, 21, 26], [7, 11, 13, 21, 28], [7, 11, 13, 21, 31], [7, 11, 13, 22, 25], [7, 11, 13, 22, 26], [7, 11, 13, 22, 28], [7, 11, 13, 22, 31], [7, 11, 13, 25, 26], [7, 11, 13, 25, 28], [7, 11, 13, 25, 31], [7, 11, 13, 26, 28], [7, 11, 13, 26, 31], [7, 11, 13, 28, 31], [7, 11, 14, 16, 19], [7, 11, 14, 16, 21], [7, 11, 14, 16, 22], [7, 11, 14, 16, 25], [7, 11, 14, 16, 26], [7, 11, 14, 16, 28], [7, 11, 14, 16, 31], [7, 11, 14, 19, 21], [7, 11, 14, 19, 22], [7, 11, 14, 19, 25], [7, 11, 14, 19, 26], [7, 11, 14, 19, 28], [7, 11, 14, 19, 31], [7, 11, 14, 21, 22], [7, 11, 14, 21, 25], [7, 11, 14, 21, 26], [7, 11, 14, 21, 28], [7, 11, 14, 21, 31], [7, 11, 14, 22, 25], [7, 11, 14, 22, 26], [7, 11, 14, 22, 28], [7, 11, 14, 22, 31], [7, 11, 14, 25, 26], [7, 11, 14, 25, 28], [7, 11, 14, 25, 31], [7, 11, 14, 26, 28], [7, 11, 14, 26, 31], [7, 11, 14, 28, 31], [7, 11, 16, 19, 21], [7, 11, 16, 19, 22], [7, 11, 16, 19, 25], [7, 11, 16, 19, 26], [7, 11, 16, 19, 28], [7, 11, 16, 19, 31], [7, 11, 16, 21, 22], [7, 11, 16, 21, 25], [7, 11, 16, 21, 26], [7, 11, 16, 21, 28], [7, 11, 16, 21, 31]]
def right0j240 : List (List N) := [[7, 11, 16, 22, 25], [7, 11, 16, 22, 26], [7, 11, 16, 22, 28], [7, 11, 16, 22, 31], [7, 11, 16, 25, 26], [7, 11, 16, 25, 28], [7, 11, 16, 25, 31], [7, 11, 16, 26, 28], [7, 11, 16, 26, 31], [7, 11, 16, 28, 31], [7, 11, 19, 21, 22], [7, 11, 19, 21, 25], [7, 11, 19, 21, 26], [7, 11, 19, 21, 28], [7, 11, 19, 21, 31], [7, 11, 19, 22, 25], [7, 11, 19, 22, 26], [7, 11, 19, 22, 28], [7, 11, 19, 22, 31], [7, 11, 19, 25, 26], [7, 11, 19, 25, 28], [7, 11, 19, 25, 31], [7, 11, 19, 26, 28], [7, 11, 19, 26, 31], [7, 11, 19, 28, 31], [7, 11, 21, 22, 25], [7, 11, 21, 22, 26], [7, 11, 21, 22, 28], [7, 11, 21, 22, 31], [7, 11, 21, 25, 26], [7, 11, 21, 25, 28], [7, 11, 21, 25, 31], [7, 11, 21, 26, 28], [7, 11, 21, 26, 31], [7, 11, 21, 28, 31], [7, 11, 22, 25, 26], [7, 11, 22, 25, 28], [7, 11, 22, 25, 31], [7, 11, 22, 26, 28], [7, 11, 22, 26, 31], [7, 11, 22, 28, 31], [7, 11, 25, 26, 28], [7, 11, 25, 26, 31], [7, 11, 25, 28, 31], [7, 11, 26, 28, 31], [7, 13, 14, 16, 19], [7, 13, 14, 16, 21], [7, 13, 14, 16, 22], [7, 13, 14, 16, 25], [7, 13, 14, 16, 26], [7, 13, 14, 16, 28], [7, 13, 14, 16, 31], [7, 13, 14, 19, 21], [7, 13, 14, 19, 22], [7, 13, 14, 19, 25], [7, 13, 14, 19, 26], [7, 13, 14, 19, 28], [7, 13, 14, 19, 31], [7, 13, 14, 21, 22], [7, 13, 14, 21, 25], [7, 13, 14, 21, 26], [7, 13, 14, 21, 28], [7, 13, 14, 21, 31], [7, 13, 14, 22, 25], [7, 13, 14, 22, 26], [7, 13, 14, 22, 28], [7, 13, 14, 22, 31], [7, 13, 14, 25, 26], [7, 13, 14, 25, 28], [7, 13, 14, 25, 31], [7, 13, 14, 26, 28], [7, 13, 14, 26, 31], [7, 13, 14, 28, 31], [7, 13, 16, 19, 21], [7, 13, 16, 19, 22], [7, 13, 16, 19, 25], [7, 13, 16, 19, 26], [7, 13, 16, 19, 28], [7, 13, 16, 19, 31], [7, 13, 16, 21, 22], [7, 13, 16, 21, 25], [7, 13, 16, 21, 26], [7, 13, 16, 21, 28], [7, 13, 16, 21, 31], [7, 13, 16, 22, 25], [7, 13, 16, 22, 26], [7, 13, 16, 22, 28], [7, 13, 16, 22, 31], [7, 13, 16, 25, 26], [7, 13, 16, 25, 28], [7, 13, 16, 25, 31], [7, 13, 16, 26, 28], [7, 13, 16, 26, 31], [7, 13, 16, 28, 31], [7, 13, 19, 21, 22], [7, 13, 19, 21, 25], [7, 13, 19, 21, 26], [7, 13, 19, 21, 28], [7, 13, 19, 21, 31], [7, 13, 19, 22, 25], [7, 13, 19, 22, 26], [7, 13, 19, 22, 28], [7, 13, 19, 22, 31], [7, 13, 19, 25, 26], [7, 13, 19, 25, 28], [7, 13, 19, 25, 31], [7, 13, 19, 26, 28], [7, 13, 19, 26, 31], [7, 13, 19, 28, 31], [7, 13, 21, 22, 25], [7, 13, 21, 22, 26], [7, 13, 21, 22, 28], [7, 13, 21, 22, 31], [7, 13, 21, 25, 26], [7, 13, 21, 25, 28], [7, 13, 21, 25, 31], [7, 13, 21, 26, 28], [7, 13, 21, 26, 31], [7, 13, 21, 28, 31], [7, 13, 22, 25, 26], [7, 13, 22, 25, 28], [7, 13, 22, 25, 31], [7, 13, 22, 26, 28], [7, 13, 22, 26, 31], [7, 13, 22, 28, 31], [7, 13, 25, 26, 28], [7, 13, 25, 26, 31], [7, 13, 25, 28, 31], [7, 13, 26, 28, 31], [7, 14, 16, 19, 21], [7, 14, 16, 19, 22], [7, 14, 16, 19, 25], [7, 14, 16, 19, 26], [7, 14, 16, 19, 28], [7, 14, 16, 19, 31], [7, 14, 16, 21, 22], [7, 14, 16, 21, 25], [7, 14, 16, 21, 26], [7, 14, 16, 21, 28], [7, 14, 16, 21, 31], [7, 14, 16, 22, 25], [7, 14, 16, 22, 26], [7, 14, 16, 22, 28], [7, 14, 16, 22, 31], [7, 14, 16, 25, 26], [7, 14, 16, 25, 28], [7, 14, 16, 25, 31], [7, 14, 16, 26, 28], [7, 14, 16, 26, 31], [7, 14, 16, 28, 31], [7, 14, 19, 21, 22], [7, 14, 19, 21, 25], [7, 14, 19, 21, 26], [7, 14, 19, 21, 28], [7, 14, 19, 21, 31], [7, 14, 19, 22, 25], [7, 14, 19, 22, 26], [7, 14, 19, 22, 28], [7, 14, 19, 22, 31], [7, 14, 19, 25, 26], [7, 14, 19, 25, 28], [7, 14, 19, 25, 31], [7, 14, 19, 26, 28], [7, 14, 19, 26, 31], [7, 14, 19, 28, 31], [7, 14, 21, 22, 25], [7, 14, 21, 22, 26], [7, 14, 21, 22, 28], [7, 14, 21, 22, 31], [7, 14, 21, 25, 26], [7, 14, 21, 25, 28], [7, 14, 21, 25, 31], [7, 14, 21, 26, 28], [7, 14, 21, 26, 31], [7, 14, 21, 28, 31], [7, 14, 22, 25, 26], [7, 14, 22, 25, 28], [7, 14, 22, 25, 31], [7, 14, 22, 26, 28], [7, 14, 22, 26, 31], [7, 14, 22, 28, 31], [7, 14, 25, 26, 28], [7, 14, 25, 26, 31], [7, 14, 25, 28, 31], [7, 14, 26, 28, 31], [7, 16, 19, 21, 22], [7, 16, 19, 21, 25], [7, 16, 19, 21, 26], [7, 16, 19, 21, 28], [7, 16, 19, 21, 31], [7, 16, 19, 22, 25], [7, 16, 19, 22, 26], [7, 16, 19, 22, 28], [7, 16, 19, 22, 31], [7, 16, 19, 25, 26], [7, 16, 19, 25, 28], [7, 16, 19, 25, 31], [7, 16, 19, 26, 28], [7, 16, 19, 26, 31], [7, 16, 19, 28, 31], [7, 16, 21, 22, 25], [7, 16, 21, 22, 26], [7, 16, 21, 22, 28], [7, 16, 21, 22, 31], [7, 16, 21, 25, 26], [7, 16, 21, 25, 28], [7, 16, 21, 25, 31], [7, 16, 21, 26, 28], [7, 16, 21, 26, 31], [7, 16, 21, 28, 31], [7, 16, 22, 25, 26], [7, 16, 22, 25, 28], [7, 16, 22, 25, 31], [7, 16, 22, 26, 28], [7, 16, 22, 26, 31], [7, 16, 22, 28, 31], [7, 16, 25, 26, 28], [7, 16, 25, 26, 31], [7, 16, 25, 28, 31], [7, 16, 26, 28, 31], [7, 19, 21, 22, 25], [7, 19, 21, 22, 26], [7, 19, 21, 22, 28], [7, 19, 21, 22, 31], [7, 19, 21, 25, 26], [7, 19, 21, 25, 28], [7, 19, 21, 25, 31], [7, 19, 21, 26, 28], [7, 19, 21, 26, 31], [7, 19, 21, 28, 31], [7, 19, 22, 25, 26], [7, 19, 22, 25, 28], [7, 19, 22, 25, 31], [7, 19, 22, 26, 28], [7, 19, 22, 26, 31], [7, 19, 22, 28, 31], [7, 19, 25, 26, 28], [7, 19, 25, 26, 31], [7, 19, 25, 28, 31], [7, 19, 26, 28, 31]]
def right0j480 : List (List N) := [[7, 21, 22, 25, 26], [7, 21, 22, 25, 28], [7, 21, 22, 25, 31], [7, 21, 22, 26, 28], [7, 21, 22, 26, 31], [7, 21, 22, 28, 31], [7, 21, 25, 26, 28], [7, 21, 25, 26, 31], [7, 21, 25, 28, 31], [7, 21, 26, 28, 31], [7, 22, 25, 26, 28], [7, 22, 25, 26, 31], [7, 22, 25, 28, 31], [7, 22, 26, 28, 31], [7, 25, 26, 28, 31], [8, 11, 13, 14, 16], [8, 11, 13, 14, 19], [8, 11, 13, 14, 21], [8, 11, 13, 14, 22], [8, 11, 13, 14, 25], [8, 11, 13, 14, 26], [8, 11, 13, 14, 28], [8, 11, 13, 14, 31], [8, 11, 13, 16, 19], [8, 11, 13, 16, 21], [8, 11, 13, 16, 22], [8, 11, 13, 16, 25], [8, 11, 13, 16, 26], [8, 11, 13, 16, 28], [8, 11, 13, 16, 31], [8, 11, 13, 19, 21], [8, 11, 13, 19, 22], [8, 11, 13, 19, 25], [8, 11, 13, 19, 26], [8, 11, 13, 19, 28], [8, 11, 13, 19, 31], [8, 11, 13, 21, 22], [8, 11, 13, 21, 25], [8, 11, 13, 21, 26], [8, 11, 13, 21, 28], [8, 11, 13, 21, 31], [8, 11, 13, 22, 25], [8, 11, 13, 22, 26], [8, 11, 13, 22, 28], [8, 11, 13, 22, 31], [8, 11, 13, 25, 26], [8, 11, 13, 25, 28], [8, 11, 13, 25, 31], [8, 11, 13, 26, 28], [8, 11, 13, 26, 31], [8, 11, 13, 28, 31], [8, 11, 14, 16, 19], [8, 11, 14, 16, 21], [8, 11, 14, 16, 22], [8, 11, 14, 16, 25], [8, 11, 14, 16, 26], [8, 11, 14, 16, 28], [8, 11, 14, 16, 31], [8, 11, 14, 19, 21], [8, 11, 14, 19, 22], [8, 11, 14, 19, 25], [8, 11, 14, 19, 26], [8, 11, 14, 19, 28], [8, 11, 14, 19, 31], [8, 11, 14, 21, 22], [8, 11, 14, 21, 25], [8, 11, 14, 21, 26], [8, 11, 14, 21, 28], [8, 11, 14, 21, 31], [8, 11, 14, 22, 25], [8, 11, 14, 22, 26], [8, 11, 14, 22, 28], [8, 11, 14, 22, 31], [8, 11, 14, 25, 26], [8, 11, 14, 25, 28], [8, 11, 14, 25, 31], [8, 11, 14, 26, 28], [8, 11, 14, 26, 31], [8, 11, 14, 28, 31], [8, 11, 16, 19, 21], [8, 11, 16, 19, 22], [8, 11, 16, 19, 25], [8, 11, 16, 19, 26], [8, 11, 16, 19, 28], [8, 11, 16, 19, 31], [8, 11, 16, 21, 22], [8, 11, 16, 21, 25], [8, 11, 16, 21, 26], [8, 11, 16, 21, 28], [8, 11, 16, 21, 31], [8, 11, 16, 22, 25], [8, 11, 16, 22, 26], [8, 11, 16, 22, 28], [8, 11, 16, 22, 31], [8, 11, 16, 25, 26], [8, 11, 16, 25, 28], [8, 11, 16, 25, 31], [8, 11, 16, 26, 28], [8, 11, 16, 26, 31], [8, 11, 16, 28, 31], [8, 11, 19, 21, 22], [8, 11, 19, 21, 25], [8, 11, 19, 21, 26], [8, 11, 19, 21, 28], [8, 11, 19, 21, 31], [8, 11, 19, 22, 25], [8, 11, 19, 22, 26], [8, 11, 19, 22, 28], [8, 11, 19, 22, 31], [8, 11, 19, 25, 26], [8, 11, 19, 25, 28], [8, 11, 19, 25, 31], [8, 11, 19, 26, 28], [8, 11, 19, 26, 31], [8, 11, 19, 28, 31], [8, 11, 21, 22, 25], [8, 11, 21, 22, 26], [8, 11, 21, 22, 28], [8, 11, 21, 22, 31], [8, 11, 21, 25, 26], [8, 11, 21, 25, 28], [8, 11, 21, 25, 31], [8, 11, 21, 26, 28], [8, 11, 21, 26, 31], [8, 11, 21, 28, 31], [8, 11, 22, 25, 26], [8, 11, 22, 25, 28], [8, 11, 22, 25, 31], [8, 11, 22, 26, 28], [8, 11, 22, 26, 31], [8, 11, 22, 28, 31], [8, 11, 25, 26, 28], [8, 11, 25, 26, 31], [8, 11, 25, 28, 31], [8, 11, 26, 28, 31], [8, 13, 14, 16, 19], [8, 13, 14, 16, 21], [8, 13, 14, 16, 22], [8, 13, 14, 16, 25], [8, 13, 14, 16, 26], [8, 13, 14, 16, 28], [8, 13, 14, 16, 31], [8, 13, 14, 19, 21], [8, 13, 14, 19, 22], [8, 13, 14, 19, 25], [8, 13, 14, 19, 26], [8, 13, 14, 19, 28], [8, 13, 14, 19, 31], [8, 13, 14, 21, 22], [8, 13, 14, 21, 25], [8, 13, 14, 21, 26], [8, 13, 14, 21, 28], [8, 13, 14, 21, 31], [8, 13, 14, 22, 25], [8, 13, 14, 22, 26], [8, 13, 14, 22, 28], [8, 13, 14, 22, 31], [8, 13, 14, 25, 26], [8, 13, 14, 25, 28], [8, 13, 14, 25, 31], [8, 13, 14, 26, 28], [8, 13, 14, 26, 31], [8, 13, 14, 28, 31], [8, 13, 16, 19, 21], [8, 13, 16, 19, 22], [8, 13, 16, 19, 25], [8, 13, 16, 19, 26], [8, 13, 16, 19, 28], [8, 13, 16, 19, 31], [8, 13, 16, 21, 22], [8, 13, 16, 21, 25], [8, 13, 16, 21, 26], [8, 13, 16, 21, 28], [8, 13, 16, 21, 31], [8, 13, 16, 22, 25], [8, 13, 16, 22, 26], [8, 13, 16, 22, 28], [8, 13, 16, 22, 31], [8, 13, 16, 25, 26], [8, 13, 16, 25, 28], [8, 13, 16, 25, 31], [8, 13, 16, 26, 28], [8, 13, 16, 26, 31], [8, 13, 16, 28, 31], [8, 13, 19, 21, 22], [8, 13, 19, 21, 25], [8, 13, 19, 21, 26], [8, 13, 19, 21, 28], [8, 13, 19, 21, 31], [8, 13, 19, 22, 25], [8, 13, 19, 22, 26], [8, 13, 19, 22, 28], [8, 13, 19, 22, 31], [8, 13, 19, 25, 26], [8, 13, 19, 25, 28], [8, 13, 19, 25, 31], [8, 13, 19, 26, 28], [8, 13, 19, 26, 31], [8, 13, 19, 28, 31], [8, 13, 21, 22, 25], [8, 13, 21, 22, 26], [8, 13, 21, 22, 28], [8, 13, 21, 22, 31], [8, 13, 21, 25, 26], [8, 13, 21, 25, 28], [8, 13, 21, 25, 31], [8, 13, 21, 26, 28], [8, 13, 21, 26, 31], [8, 13, 21, 28, 31], [8, 13, 22, 25, 26], [8, 13, 22, 25, 28], [8, 13, 22, 25, 31], [8, 13, 22, 26, 28], [8, 13, 22, 26, 31], [8, 13, 22, 28, 31], [8, 13, 25, 26, 28], [8, 13, 25, 26, 31], [8, 13, 25, 28, 31], [8, 13, 26, 28, 31], [8, 14, 16, 19, 21], [8, 14, 16, 19, 22], [8, 14, 16, 19, 25], [8, 14, 16, 19, 26], [8, 14, 16, 19, 28], [8, 14, 16, 19, 31], [8, 14, 16, 21, 22], [8, 14, 16, 21, 25], [8, 14, 16, 21, 26], [8, 14, 16, 21, 28], [8, 14, 16, 21, 31], [8, 14, 16, 22, 25], [8, 14, 16, 22, 26], [8, 14, 16, 22, 28], [8, 14, 16, 22, 31], [8, 14, 16, 25, 26], [8, 14, 16, 25, 28], [8, 14, 16, 25, 31], [8, 14, 16, 26, 28], [8, 14, 16, 26, 31], [8, 14, 16, 28, 31]]
def right0j720 : List (List N) := [[8, 14, 19, 21, 22], [8, 14, 19, 21, 25], [8, 14, 19, 21, 26], [8, 14, 19, 21, 28], [8, 14, 19, 21, 31], [8, 14, 19, 22, 25], [8, 14, 19, 22, 26], [8, 14, 19, 22, 28], [8, 14, 19, 22, 31], [8, 14, 19, 25, 26], [8, 14, 19, 25, 28], [8, 14, 19, 25, 31], [8, 14, 19, 26, 28], [8, 14, 19, 26, 31], [8, 14, 19, 28, 31], [8, 14, 21, 22, 25], [8, 14, 21, 22, 26], [8, 14, 21, 22, 28], [8, 14, 21, 22, 31], [8, 14, 21, 25, 26], [8, 14, 21, 25, 28], [8, 14, 21, 25, 31], [8, 14, 21, 26, 28], [8, 14, 21, 26, 31], [8, 14, 21, 28, 31], [8, 14, 22, 25, 26], [8, 14, 22, 25, 28], [8, 14, 22, 25, 31], [8, 14, 22, 26, 28], [8, 14, 22, 26, 31], [8, 14, 22, 28, 31], [8, 14, 25, 26, 28], [8, 14, 25, 26, 31], [8, 14, 25, 28, 31], [8, 14, 26, 28, 31], [8, 16, 19, 21, 22], [8, 16, 19, 21, 25], [8, 16, 19, 21, 26], [8, 16, 19, 21, 28], [8, 16, 19, 21, 31], [8, 16, 19, 22, 25], [8, 16, 19, 22, 26], [8, 16, 19, 22, 28], [8, 16, 19, 22, 31], [8, 16, 19, 25, 26], [8, 16, 19, 25, 28], [8, 16, 19, 25, 31], [8, 16, 19, 26, 28], [8, 16, 19, 26, 31], [8, 16, 19, 28, 31], [8, 16, 21, 22, 25], [8, 16, 21, 22, 26], [8, 16, 21, 22, 28], [8, 16, 21, 22, 31], [8, 16, 21, 25, 26], [8, 16, 21, 25, 28], [8, 16, 21, 25, 31], [8, 16, 21, 26, 28], [8, 16, 21, 26, 31], [8, 16, 21, 28, 31], [8, 16, 22, 25, 26], [8, 16, 22, 25, 28], [8, 16, 22, 25, 31], [8, 16, 22, 26, 28], [8, 16, 22, 26, 31], [8, 16, 22, 28, 31], [8, 16, 25, 26, 28], [8, 16, 25, 26, 31], [8, 16, 25, 28, 31], [8, 16, 26, 28, 31], [8, 19, 21, 22, 25], [8, 19, 21, 22, 26], [8, 19, 21, 22, 28], [8, 19, 21, 22, 31], [8, 19, 21, 25, 26], [8, 19, 21, 25, 28], [8, 19, 21, 25, 31], [8, 19, 21, 26, 28], [8, 19, 21, 26, 31], [8, 19, 21, 28, 31], [8, 19, 22, 25, 26], [8, 19, 22, 25, 28], [8, 19, 22, 25, 31], [8, 19, 22, 26, 28], [8, 19, 22, 26, 31], [8, 19, 22, 28, 31], [8, 19, 25, 26, 28], [8, 19, 25, 26, 31], [8, 19, 25, 28, 31], [8, 19, 26, 28, 31], [8, 21, 22, 25, 26], [8, 21, 22, 25, 28], [8, 21, 22, 25, 31], [8, 21, 22, 26, 28], [8, 21, 22, 26, 31], [8, 21, 22, 28, 31], [8, 21, 25, 26, 28], [8, 21, 25, 26, 31], [8, 21, 25, 28, 31], [8, 21, 26, 28, 31], [8, 22, 25, 26, 28], [8, 22, 25, 26, 31], [8, 22, 25, 28, 31], [8, 22, 26, 28, 31], [8, 25, 26, 28, 31], [11, 13, 14, 16, 19], [11, 13, 14, 16, 21], [11, 13, 14, 16, 22], [11, 13, 14, 16, 25], [11, 13, 14, 16, 26], [11, 13, 14, 16, 28], [11, 13, 14, 16, 31], [11, 13, 14, 19, 21], [11, 13, 14, 19, 22], [11, 13, 14, 19, 25], [11, 13, 14, 19, 26], [11, 13, 14, 19, 28], [11, 13, 14, 19, 31], [11, 13, 14, 21, 22], [11, 13, 14, 21, 25], [11, 13, 14, 21, 26], [11, 13, 14, 21, 28], [11, 13, 14, 21, 31], [11, 13, 14, 22, 25], [11, 13, 14, 22, 26], [11, 13, 14, 22, 28], [11, 13, 14, 22, 31], [11, 13, 14, 25, 26], [11, 13, 14, 25, 28], [11, 13, 14, 25, 31], [11, 13, 14, 26, 28], [11, 13, 14, 26, 31], [11, 13, 14, 28, 31], [11, 13, 16, 19, 21], [11, 13, 16, 19, 22], [11, 13, 16, 19, 25], [11, 13, 16, 19, 26], [11, 13, 16, 19, 28], [11, 13, 16, 19, 31], [11, 13, 16, 21, 22], [11, 13, 16, 21, 25], [11, 13, 16, 21, 26], [11, 13, 16, 21, 28], [11, 13, 16, 21, 31], [11, 13, 16, 22, 25], [11, 13, 16, 22, 26], [11, 13, 16, 22, 28], [11, 13, 16, 22, 31], [11, 13, 16, 25, 26], [11, 13, 16, 25, 28], [11, 13, 16, 25, 31], [11, 13, 16, 26, 28], [11, 13, 16, 26, 31], [11, 13, 16, 28, 31], [11, 13, 19, 21, 22], [11, 13, 19, 21, 25], [11, 13, 19, 21, 26], [11, 13, 19, 21, 28], [11, 13, 19, 21, 31], [11, 13, 19, 22, 25], [11, 13, 19, 22, 26], [11, 13, 19, 22, 28], [11, 13, 19, 22, 31], [11, 13, 19, 25, 26], [11, 13, 19, 25, 28], [11, 13, 19, 25, 31], [11, 13, 19, 26, 28], [11, 13, 19, 26, 31], [11, 13, 19, 28, 31], [11, 13, 21, 22, 25], [11, 13, 21, 22, 26], [11, 13, 21, 22, 28], [11, 13, 21, 22, 31], [11, 13, 21, 25, 26], [11, 13, 21, 25, 28], [11, 13, 21, 25, 31], [11, 13, 21, 26, 28], [11, 13, 21, 26, 31], [11, 13, 21, 28, 31], [11, 13, 22, 25, 26], [11, 13, 22, 25, 28], [11, 13, 22, 25, 31], [11, 13, 22, 26, 28], [11, 13, 22, 26, 31], [11, 13, 22, 28, 31], [11, 13, 25, 26, 28], [11, 13, 25, 26, 31], [11, 13, 25, 28, 31], [11, 13, 26, 28, 31], [11, 14, 16, 19, 21], [11, 14, 16, 19, 22], [11, 14, 16, 19, 25], [11, 14, 16, 19, 26], [11, 14, 16, 19, 28], [11, 14, 16, 19, 31], [11, 14, 16, 21, 22], [11, 14, 16, 21, 25], [11, 14, 16, 21, 26], [11, 14, 16, 21, 28], [11, 14, 16, 21, 31], [11, 14, 16, 22, 25], [11, 14, 16, 22, 26], [11, 14, 16, 22, 28], [11, 14, 16, 22, 31], [11, 14, 16, 25, 26], [11, 14, 16, 25, 28], [11, 14, 16, 25, 31], [11, 14, 16, 26, 28], [11, 14, 16, 26, 31], [11, 14, 16, 28, 31], [11, 14, 19, 21, 22], [11, 14, 19, 21, 25], [11, 14, 19, 21, 26], [11, 14, 19, 21, 28], [11, 14, 19, 21, 31], [11, 14, 19, 22, 25], [11, 14, 19, 22, 26], [11, 14, 19, 22, 28], [11, 14, 19, 22, 31], [11, 14, 19, 25, 26], [11, 14, 19, 25, 28], [11, 14, 19, 25, 31], [11, 14, 19, 26, 28], [11, 14, 19, 26, 31], [11, 14, 19, 28, 31], [11, 14, 21, 22, 25], [11, 14, 21, 22, 26], [11, 14, 21, 22, 28], [11, 14, 21, 22, 31], [11, 14, 21, 25, 26], [11, 14, 21, 25, 28], [11, 14, 21, 25, 31], [11, 14, 21, 26, 28], [11, 14, 21, 26, 31], [11, 14, 21, 28, 31], [11, 14, 22, 25, 26], [11, 14, 22, 25, 28], [11, 14, 22, 25, 31], [11, 14, 22, 26, 28], [11, 14, 22, 26, 31]]
def right0j960 : List (List N) := [[11, 14, 22, 28, 31], [11, 14, 25, 26, 28], [11, 14, 25, 26, 31], [11, 14, 25, 28, 31], [11, 14, 26, 28, 31], [11, 16, 19, 21, 22], [11, 16, 19, 21, 25], [11, 16, 19, 21, 26], [11, 16, 19, 21, 28], [11, 16, 19, 21, 31], [11, 16, 19, 22, 25], [11, 16, 19, 22, 26], [11, 16, 19, 22, 28], [11, 16, 19, 22, 31], [11, 16, 19, 25, 26], [11, 16, 19, 25, 28], [11, 16, 19, 25, 31], [11, 16, 19, 26, 28], [11, 16, 19, 26, 31], [11, 16, 19, 28, 31], [11, 16, 21, 22, 25], [11, 16, 21, 22, 26], [11, 16, 21, 22, 28], [11, 16, 21, 22, 31], [11, 16, 21, 25, 26], [11, 16, 21, 25, 28], [11, 16, 21, 25, 31], [11, 16, 21, 26, 28], [11, 16, 21, 26, 31], [11, 16, 21, 28, 31], [11, 16, 22, 25, 26], [11, 16, 22, 25, 28], [11, 16, 22, 25, 31], [11, 16, 22, 26, 28], [11, 16, 22, 26, 31], [11, 16, 22, 28, 31], [11, 16, 25, 26, 28], [11, 16, 25, 26, 31], [11, 16, 25, 28, 31], [11, 16, 26, 28, 31], [11, 19, 21, 22, 25], [11, 19, 21, 22, 26], [11, 19, 21, 22, 28], [11, 19, 21, 22, 31], [11, 19, 21, 25, 26], [11, 19, 21, 25, 28], [11, 19, 21, 25, 31], [11, 19, 21, 26, 28], [11, 19, 21, 26, 31], [11, 19, 21, 28, 31], [11, 19, 22, 25, 26], [11, 19, 22, 25, 28], [11, 19, 22, 25, 31], [11, 19, 22, 26, 28], [11, 19, 22, 26, 31], [11, 19, 22, 28, 31], [11, 19, 25, 26, 28], [11, 19, 25, 26, 31], [11, 19, 25, 28, 31], [11, 19, 26, 28, 31], [11, 21, 22, 25, 26], [11, 21, 22, 25, 28], [11, 21, 22, 25, 31], [11, 21, 22, 26, 28], [11, 21, 22, 26, 31], [11, 21, 22, 28, 31], [11, 21, 25, 26, 28], [11, 21, 25, 26, 31], [11, 21, 25, 28, 31], [11, 21, 26, 28, 31], [11, 22, 25, 26, 28], [11, 22, 25, 26, 31], [11, 22, 25, 28, 31], [11, 22, 26, 28, 31], [11, 25, 26, 28, 31], [13, 14, 16, 19, 21], [13, 14, 16, 19, 22], [13, 14, 16, 19, 25], [13, 14, 16, 19, 26], [13, 14, 16, 19, 28], [13, 14, 16, 19, 31], [13, 14, 16, 21, 22], [13, 14, 16, 21, 25], [13, 14, 16, 21, 26], [13, 14, 16, 21, 28], [13, 14, 16, 21, 31], [13, 14, 16, 22, 25], [13, 14, 16, 22, 26], [13, 14, 16, 22, 28], [13, 14, 16, 22, 31], [13, 14, 16, 25, 26], [13, 14, 16, 25, 28], [13, 14, 16, 25, 31], [13, 14, 16, 26, 28], [13, 14, 16, 26, 31], [13, 14, 16, 28, 31], [13, 14, 19, 21, 22], [13, 14, 19, 21, 25], [13, 14, 19, 21, 26], [13, 14, 19, 21, 28], [13, 14, 19, 21, 31], [13, 14, 19, 22, 25], [13, 14, 19, 22, 26], [13, 14, 19, 22, 28], [13, 14, 19, 22, 31], [13, 14, 19, 25, 26], [13, 14, 19, 25, 28], [13, 14, 19, 25, 31], [13, 14, 19, 26, 28], [13, 14, 19, 26, 31], [13, 14, 19, 28, 31], [13, 14, 21, 22, 25], [13, 14, 21, 22, 26], [13, 14, 21, 22, 28], [13, 14, 21, 22, 31], [13, 14, 21, 25, 26], [13, 14, 21, 25, 28], [13, 14, 21, 25, 31], [13, 14, 21, 26, 28], [13, 14, 21, 26, 31], [13, 14, 21, 28, 31], [13, 14, 22, 25, 26], [13, 14, 22, 25, 28], [13, 14, 22, 25, 31], [13, 14, 22, 26, 28], [13, 14, 22, 26, 31], [13, 14, 22, 28, 31], [13, 14, 25, 26, 28], [13, 14, 25, 26, 31], [13, 14, 25, 28, 31], [13, 14, 26, 28, 31], [13, 16, 19, 21, 22], [13, 16, 19, 21, 25], [13, 16, 19, 21, 26], [13, 16, 19, 21, 28], [13, 16, 19, 21, 31], [13, 16, 19, 22, 25], [13, 16, 19, 22, 26], [13, 16, 19, 22, 28], [13, 16, 19, 22, 31], [13, 16, 19, 25, 26], [13, 16, 19, 25, 28], [13, 16, 19, 25, 31], [13, 16, 19, 26, 28], [13, 16, 19, 26, 31], [13, 16, 19, 28, 31], [13, 16, 21, 22, 25], [13, 16, 21, 22, 26], [13, 16, 21, 22, 28], [13, 16, 21, 22, 31], [13, 16, 21, 25, 26], [13, 16, 21, 25, 28], [13, 16, 21, 25, 31], [13, 16, 21, 26, 28], [13, 16, 21, 26, 31], [13, 16, 21, 28, 31], [13, 16, 22, 25, 26], [13, 16, 22, 25, 28], [13, 16, 22, 25, 31], [13, 16, 22, 26, 28], [13, 16, 22, 26, 31], [13, 16, 22, 28, 31], [13, 16, 25, 26, 28], [13, 16, 25, 26, 31], [13, 16, 25, 28, 31], [13, 16, 26, 28, 31], [13, 19, 21, 22, 25], [13, 19, 21, 22, 26], [13, 19, 21, 22, 28], [13, 19, 21, 22, 31], [13, 19, 21, 25, 26], [13, 19, 21, 25, 28], [13, 19, 21, 25, 31], [13, 19, 21, 26, 28], [13, 19, 21, 26, 31], [13, 19, 21, 28, 31], [13, 19, 22, 25, 26], [13, 19, 22, 25, 28], [13, 19, 22, 25, 31], [13, 19, 22, 26, 28], [13, 19, 22, 26, 31], [13, 19, 22, 28, 31], [13, 19, 25, 26, 28], [13, 19, 25, 26, 31], [13, 19, 25, 28, 31], [13, 19, 26, 28, 31], [13, 21, 22, 25, 26], [13, 21, 22, 25, 28], [13, 21, 22, 25, 31], [13, 21, 22, 26, 28], [13, 21, 22, 26, 31], [13, 21, 22, 28, 31], [13, 21, 25, 26, 28], [13, 21, 25, 26, 31], [13, 21, 25, 28, 31], [13, 21, 26, 28, 31], [13, 22, 25, 26, 28], [13, 22, 25, 26, 31], [13, 22, 25, 28, 31], [13, 22, 26, 28, 31], [13, 25, 26, 28, 31], [14, 16, 19, 21, 22], [14, 16, 19, 21, 25], [14, 16, 19, 21, 26], [14, 16, 19, 21, 28], [14, 16, 19, 21, 31], [14, 16, 19, 22, 25], [14, 16, 19, 22, 26], [14, 16, 19, 22, 28], [14, 16, 19, 22, 31], [14, 16, 19, 25, 26], [14, 16, 19, 25, 28], [14, 16, 19, 25, 31], [14, 16, 19, 26, 28], [14, 16, 19, 26, 31], [14, 16, 19, 28, 31], [14, 16, 21, 22, 25], [14, 16, 21, 22, 26], [14, 16, 21, 22, 28], [14, 16, 21, 22, 31], [14, 16, 21, 25, 26], [14, 16, 21, 25, 28], [14, 16, 21, 25, 31], [14, 16, 21, 26, 28], [14, 16, 21, 26, 31], [14, 16, 21, 28, 31], [14, 16, 22, 25, 26], [14, 16, 22, 25, 28], [14, 16, 22, 25, 31], [14, 16, 22, 26, 28], [14, 16, 22, 26, 31], [14, 16, 22, 28, 31], [14, 16, 25, 26, 28], [14, 16, 25, 26, 31], [14, 16, 25, 28, 31], [14, 16, 26, 28, 31], [14, 19, 21, 22, 25], [14, 19, 21, 22, 26], [14, 19, 21, 22, 28], [14, 19, 21, 22, 31]]
def right0j1200 : List (List N) := [[14, 19, 21, 25, 26], [14, 19, 21, 25, 28], [14, 19, 21, 25, 31], [14, 19, 21, 26, 28], [14, 19, 21, 26, 31], [14, 19, 21, 28, 31], [14, 19, 22, 25, 26], [14, 19, 22, 25, 28], [14, 19, 22, 25, 31], [14, 19, 22, 26, 28], [14, 19, 22, 26, 31], [14, 19, 22, 28, 31], [14, 19, 25, 26, 28], [14, 19, 25, 26, 31], [14, 19, 25, 28, 31], [14, 19, 26, 28, 31], [14, 21, 22, 25, 26], [14, 21, 22, 25, 28], [14, 21, 22, 25, 31], [14, 21, 22, 26, 28], [14, 21, 22, 26, 31], [14, 21, 22, 28, 31], [14, 21, 25, 26, 28], [14, 21, 25, 26, 31], [14, 21, 25, 28, 31], [14, 21, 26, 28, 31], [14, 22, 25, 26, 28], [14, 22, 25, 26, 31], [14, 22, 25, 28, 31], [14, 22, 26, 28, 31], [14, 25, 26, 28, 31], [16, 19, 21, 22, 25], [16, 19, 21, 22, 26], [16, 19, 21, 22, 28], [16, 19, 21, 22, 31], [16, 19, 21, 25, 26], [16, 19, 21, 25, 28], [16, 19, 21, 25, 31], [16, 19, 21, 26, 28], [16, 19, 21, 26, 31], [16, 19, 21, 28, 31], [16, 19, 22, 25, 26], [16, 19, 22, 25, 28], [16, 19, 22, 25, 31], [16, 19, 22, 26, 28], [16, 19, 22, 26, 31], [16, 19, 22, 28, 31], [16, 19, 25, 26, 28], [16, 19, 25, 26, 31], [16, 19, 25, 28, 31], [16, 19, 26, 28, 31], [16, 21, 22, 25, 26], [16, 21, 22, 25, 28], [16, 21, 22, 25, 31], [16, 21, 22, 26, 28], [16, 21, 22, 26, 31], [16, 21, 22, 28, 31], [16, 21, 25, 26, 28], [16, 21, 25, 26, 31], [16, 21, 25, 28, 31], [16, 21, 26, 28, 31], [16, 22, 25, 26, 28], [16, 22, 25, 26, 31], [16, 22, 25, 28, 31], [16, 22, 26, 28, 31], [16, 25, 26, 28, 31], [19, 21, 22, 25, 26], [19, 21, 22, 25, 28], [19, 21, 22, 25, 31], [19, 21, 22, 26, 28], [19, 21, 22, 26, 31], [19, 21, 22, 28, 31], [19, 21, 25, 26, 28], [19, 21, 25, 26, 31], [19, 21, 25, 28, 31], [19, 21, 26, 28, 31], [19, 22, 25, 26, 28], [19, 22, 25, 26, 31], [19, 22, 25, 28, 31], [19, 22, 26, 28, 31], [19, 25, 26, 28, 31], [21, 22, 25, 26, 28], [21, 22, 25, 26, 31], [21, 22, 25, 28, 31], [21, 22, 26, 28, 31], [21, 25, 26, 28, 31], [22, 25, 26, 28, 31]]
def rightK0 := right0j0 ++ right0j240 ++ right0j480 ++ right0j720 ++ right0j960 ++ right0j1200
def leftK0 : List (List N) := [[0, 3, 5, 6]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK0 : pool 22 false 4 = (leftK0) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK0 : pool 22 true 5 = rightK0 := by decide +kernel
def right1j0 : List (List N) := [[7, 8, 11, 13], [7, 8, 11, 14], [7, 8, 11, 16], [7, 8, 11, 19], [7, 8, 11, 21], [7, 8, 11, 22], [7, 8, 11, 25], [7, 8, 11, 26], [7, 8, 11, 28], [7, 8, 11, 31], [7, 8, 13, 14], [7, 8, 13, 16], [7, 8, 13, 19], [7, 8, 13, 21], [7, 8, 13, 22], [7, 8, 13, 25], [7, 8, 13, 26], [7, 8, 13, 28], [7, 8, 13, 31], [7, 8, 14, 16], [7, 8, 14, 19], [7, 8, 14, 21], [7, 8, 14, 22], [7, 8, 14, 25], [7, 8, 14, 26], [7, 8, 14, 28], [7, 8, 14, 31], [7, 8, 16, 19], [7, 8, 16, 21], [7, 8, 16, 22], [7, 8, 16, 25], [7, 8, 16, 26], [7, 8, 16, 28], [7, 8, 16, 31], [7, 8, 19, 21], [7, 8, 19, 22], [7, 8, 19, 25], [7, 8, 19, 26], [7, 8, 19, 28], [7, 8, 19, 31], [7, 8, 21, 22], [7, 8, 21, 25], [7, 8, 21, 26], [7, 8, 21, 28], [7, 8, 21, 31], [7, 8, 22, 25], [7, 8, 22, 26], [7, 8, 22, 28], [7, 8, 22, 31], [7, 8, 25, 26], [7, 8, 25, 28], [7, 8, 25, 31], [7, 8, 26, 28], [7, 8, 26, 31], [7, 8, 28, 31], [7, 11, 13, 14], [7, 11, 13, 16], [7, 11, 13, 19], [7, 11, 13, 21], [7, 11, 13, 22], [7, 11, 13, 25], [7, 11, 13, 26], [7, 11, 13, 28], [7, 11, 13, 31], [7, 11, 14, 16], [7, 11, 14, 19], [7, 11, 14, 21], [7, 11, 14, 22], [7, 11, 14, 25], [7, 11, 14, 26], [7, 11, 14, 28], [7, 11, 14, 31], [7, 11, 16, 19], [7, 11, 16, 21], [7, 11, 16, 22], [7, 11, 16, 25], [7, 11, 16, 26], [7, 11, 16, 28], [7, 11, 16, 31], [7, 11, 19, 21], [7, 11, 19, 22], [7, 11, 19, 25], [7, 11, 19, 26], [7, 11, 19, 28], [7, 11, 19, 31], [7, 11, 21, 22], [7, 11, 21, 25], [7, 11, 21, 26], [7, 11, 21, 28], [7, 11, 21, 31], [7, 11, 22, 25], [7, 11, 22, 26], [7, 11, 22, 28], [7, 11, 22, 31], [7, 11, 25, 26], [7, 11, 25, 28], [7, 11, 25, 31], [7, 11, 26, 28], [7, 11, 26, 31], [7, 11, 28, 31], [7, 13, 14, 16], [7, 13, 14, 19], [7, 13, 14, 21], [7, 13, 14, 22], [7, 13, 14, 25], [7, 13, 14, 26], [7, 13, 14, 28], [7, 13, 14, 31], [7, 13, 16, 19], [7, 13, 16, 21], [7, 13, 16, 22], [7, 13, 16, 25], [7, 13, 16, 26], [7, 13, 16, 28], [7, 13, 16, 31], [7, 13, 19, 21], [7, 13, 19, 22], [7, 13, 19, 25], [7, 13, 19, 26], [7, 13, 19, 28], [7, 13, 19, 31], [7, 13, 21, 22], [7, 13, 21, 25], [7, 13, 21, 26], [7, 13, 21, 28], [7, 13, 21, 31], [7, 13, 22, 25], [7, 13, 22, 26], [7, 13, 22, 28], [7, 13, 22, 31], [7, 13, 25, 26], [7, 13, 25, 28], [7, 13, 25, 31], [7, 13, 26, 28], [7, 13, 26, 31], [7, 13, 28, 31], [7, 14, 16, 19], [7, 14, 16, 21], [7, 14, 16, 22], [7, 14, 16, 25], [7, 14, 16, 26], [7, 14, 16, 28], [7, 14, 16, 31], [7, 14, 19, 21], [7, 14, 19, 22], [7, 14, 19, 25], [7, 14, 19, 26], [7, 14, 19, 28], [7, 14, 19, 31], [7, 14, 21, 22], [7, 14, 21, 25], [7, 14, 21, 26], [7, 14, 21, 28], [7, 14, 21, 31], [7, 14, 22, 25], [7, 14, 22, 26], [7, 14, 22, 28], [7, 14, 22, 31], [7, 14, 25, 26], [7, 14, 25, 28], [7, 14, 25, 31], [7, 14, 26, 28], [7, 14, 26, 31], [7, 14, 28, 31], [7, 16, 19, 21], [7, 16, 19, 22], [7, 16, 19, 25], [7, 16, 19, 26], [7, 16, 19, 28], [7, 16, 19, 31], [7, 16, 21, 22], [7, 16, 21, 25], [7, 16, 21, 26], [7, 16, 21, 28], [7, 16, 21, 31], [7, 16, 22, 25], [7, 16, 22, 26], [7, 16, 22, 28], [7, 16, 22, 31], [7, 16, 25, 26], [7, 16, 25, 28], [7, 16, 25, 31], [7, 16, 26, 28], [7, 16, 26, 31], [7, 16, 28, 31], [7, 19, 21, 22], [7, 19, 21, 25], [7, 19, 21, 26], [7, 19, 21, 28], [7, 19, 21, 31], [7, 19, 22, 25], [7, 19, 22, 26], [7, 19, 22, 28], [7, 19, 22, 31], [7, 19, 25, 26], [7, 19, 25, 28], [7, 19, 25, 31], [7, 19, 26, 28], [7, 19, 26, 31], [7, 19, 28, 31], [7, 21, 22, 25], [7, 21, 22, 26], [7, 21, 22, 28], [7, 21, 22, 31], [7, 21, 25, 26], [7, 21, 25, 28], [7, 21, 25, 31], [7, 21, 26, 28], [7, 21, 26, 31], [7, 21, 28, 31], [7, 22, 25, 26], [7, 22, 25, 28], [7, 22, 25, 31], [7, 22, 26, 28], [7, 22, 26, 31], [7, 22, 28, 31], [7, 25, 26, 28], [7, 25, 26, 31], [7, 25, 28, 31], [7, 26, 28, 31], [8, 11, 13, 14], [8, 11, 13, 16], [8, 11, 13, 19], [8, 11, 13, 21], [8, 11, 13, 22], [8, 11, 13, 25], [8, 11, 13, 26], [8, 11, 13, 28], [8, 11, 13, 31], [8, 11, 14, 16], [8, 11, 14, 19], [8, 11, 14, 21], [8, 11, 14, 22], [8, 11, 14, 25], [8, 11, 14, 26], [8, 11, 14, 28], [8, 11, 14, 31], [8, 11, 16, 19], [8, 11, 16, 21], [8, 11, 16, 22]]
def right1j240 : List (List N) := [[8, 11, 16, 25], [8, 11, 16, 26], [8, 11, 16, 28], [8, 11, 16, 31], [8, 11, 19, 21], [8, 11, 19, 22], [8, 11, 19, 25], [8, 11, 19, 26], [8, 11, 19, 28], [8, 11, 19, 31], [8, 11, 21, 22], [8, 11, 21, 25], [8, 11, 21, 26], [8, 11, 21, 28], [8, 11, 21, 31], [8, 11, 22, 25], [8, 11, 22, 26], [8, 11, 22, 28], [8, 11, 22, 31], [8, 11, 25, 26], [8, 11, 25, 28], [8, 11, 25, 31], [8, 11, 26, 28], [8, 11, 26, 31], [8, 11, 28, 31], [8, 13, 14, 16], [8, 13, 14, 19], [8, 13, 14, 21], [8, 13, 14, 22], [8, 13, 14, 25], [8, 13, 14, 26], [8, 13, 14, 28], [8, 13, 14, 31], [8, 13, 16, 19], [8, 13, 16, 21], [8, 13, 16, 22], [8, 13, 16, 25], [8, 13, 16, 26], [8, 13, 16, 28], [8, 13, 16, 31], [8, 13, 19, 21], [8, 13, 19, 22], [8, 13, 19, 25], [8, 13, 19, 26], [8, 13, 19, 28], [8, 13, 19, 31], [8, 13, 21, 22], [8, 13, 21, 25], [8, 13, 21, 26], [8, 13, 21, 28], [8, 13, 21, 31], [8, 13, 22, 25], [8, 13, 22, 26], [8, 13, 22, 28], [8, 13, 22, 31], [8, 13, 25, 26], [8, 13, 25, 28], [8, 13, 25, 31], [8, 13, 26, 28], [8, 13, 26, 31], [8, 13, 28, 31], [8, 14, 16, 19], [8, 14, 16, 21], [8, 14, 16, 22], [8, 14, 16, 25], [8, 14, 16, 26], [8, 14, 16, 28], [8, 14, 16, 31], [8, 14, 19, 21], [8, 14, 19, 22], [8, 14, 19, 25], [8, 14, 19, 26], [8, 14, 19, 28], [8, 14, 19, 31], [8, 14, 21, 22], [8, 14, 21, 25], [8, 14, 21, 26], [8, 14, 21, 28], [8, 14, 21, 31], [8, 14, 22, 25], [8, 14, 22, 26], [8, 14, 22, 28], [8, 14, 22, 31], [8, 14, 25, 26], [8, 14, 25, 28], [8, 14, 25, 31], [8, 14, 26, 28], [8, 14, 26, 31], [8, 14, 28, 31], [8, 16, 19, 21], [8, 16, 19, 22], [8, 16, 19, 25], [8, 16, 19, 26], [8, 16, 19, 28], [8, 16, 19, 31], [8, 16, 21, 22], [8, 16, 21, 25], [8, 16, 21, 26], [8, 16, 21, 28], [8, 16, 21, 31], [8, 16, 22, 25], [8, 16, 22, 26], [8, 16, 22, 28], [8, 16, 22, 31], [8, 16, 25, 26], [8, 16, 25, 28], [8, 16, 25, 31], [8, 16, 26, 28], [8, 16, 26, 31], [8, 16, 28, 31], [8, 19, 21, 22], [8, 19, 21, 25], [8, 19, 21, 26], [8, 19, 21, 28], [8, 19, 21, 31], [8, 19, 22, 25], [8, 19, 22, 26], [8, 19, 22, 28], [8, 19, 22, 31], [8, 19, 25, 26], [8, 19, 25, 28], [8, 19, 25, 31], [8, 19, 26, 28], [8, 19, 26, 31], [8, 19, 28, 31], [8, 21, 22, 25], [8, 21, 22, 26], [8, 21, 22, 28], [8, 21, 22, 31], [8, 21, 25, 26], [8, 21, 25, 28], [8, 21, 25, 31], [8, 21, 26, 28], [8, 21, 26, 31], [8, 21, 28, 31], [8, 22, 25, 26], [8, 22, 25, 28], [8, 22, 25, 31], [8, 22, 26, 28], [8, 22, 26, 31], [8, 22, 28, 31], [8, 25, 26, 28], [8, 25, 26, 31], [8, 25, 28, 31], [8, 26, 28, 31], [11, 13, 14, 16], [11, 13, 14, 19], [11, 13, 14, 21], [11, 13, 14, 22], [11, 13, 14, 25], [11, 13, 14, 26], [11, 13, 14, 28], [11, 13, 14, 31], [11, 13, 16, 19], [11, 13, 16, 21], [11, 13, 16, 22], [11, 13, 16, 25], [11, 13, 16, 26], [11, 13, 16, 28], [11, 13, 16, 31], [11, 13, 19, 21], [11, 13, 19, 22], [11, 13, 19, 25], [11, 13, 19, 26], [11, 13, 19, 28], [11, 13, 19, 31], [11, 13, 21, 22], [11, 13, 21, 25], [11, 13, 21, 26], [11, 13, 21, 28], [11, 13, 21, 31], [11, 13, 22, 25], [11, 13, 22, 26], [11, 13, 22, 28], [11, 13, 22, 31], [11, 13, 25, 26], [11, 13, 25, 28], [11, 13, 25, 31], [11, 13, 26, 28], [11, 13, 26, 31], [11, 13, 28, 31], [11, 14, 16, 19], [11, 14, 16, 21], [11, 14, 16, 22], [11, 14, 16, 25], [11, 14, 16, 26], [11, 14, 16, 28], [11, 14, 16, 31], [11, 14, 19, 21], [11, 14, 19, 22], [11, 14, 19, 25], [11, 14, 19, 26], [11, 14, 19, 28], [11, 14, 19, 31], [11, 14, 21, 22], [11, 14, 21, 25], [11, 14, 21, 26], [11, 14, 21, 28], [11, 14, 21, 31], [11, 14, 22, 25], [11, 14, 22, 26], [11, 14, 22, 28], [11, 14, 22, 31], [11, 14, 25, 26], [11, 14, 25, 28], [11, 14, 25, 31], [11, 14, 26, 28], [11, 14, 26, 31], [11, 14, 28, 31], [11, 16, 19, 21], [11, 16, 19, 22], [11, 16, 19, 25], [11, 16, 19, 26], [11, 16, 19, 28], [11, 16, 19, 31], [11, 16, 21, 22], [11, 16, 21, 25], [11, 16, 21, 26], [11, 16, 21, 28], [11, 16, 21, 31], [11, 16, 22, 25], [11, 16, 22, 26], [11, 16, 22, 28], [11, 16, 22, 31], [11, 16, 25, 26], [11, 16, 25, 28], [11, 16, 25, 31], [11, 16, 26, 28], [11, 16, 26, 31], [11, 16, 28, 31], [11, 19, 21, 22], [11, 19, 21, 25], [11, 19, 21, 26], [11, 19, 21, 28], [11, 19, 21, 31], [11, 19, 22, 25], [11, 19, 22, 26], [11, 19, 22, 28], [11, 19, 22, 31], [11, 19, 25, 26]]
def right1j480 : List (List N) := [[11, 19, 25, 28], [11, 19, 25, 31], [11, 19, 26, 28], [11, 19, 26, 31], [11, 19, 28, 31], [11, 21, 22, 25], [11, 21, 22, 26], [11, 21, 22, 28], [11, 21, 22, 31], [11, 21, 25, 26], [11, 21, 25, 28], [11, 21, 25, 31], [11, 21, 26, 28], [11, 21, 26, 31], [11, 21, 28, 31], [11, 22, 25, 26], [11, 22, 25, 28], [11, 22, 25, 31], [11, 22, 26, 28], [11, 22, 26, 31], [11, 22, 28, 31], [11, 25, 26, 28], [11, 25, 26, 31], [11, 25, 28, 31], [11, 26, 28, 31], [13, 14, 16, 19], [13, 14, 16, 21], [13, 14, 16, 22], [13, 14, 16, 25], [13, 14, 16, 26], [13, 14, 16, 28], [13, 14, 16, 31], [13, 14, 19, 21], [13, 14, 19, 22], [13, 14, 19, 25], [13, 14, 19, 26], [13, 14, 19, 28], [13, 14, 19, 31], [13, 14, 21, 22], [13, 14, 21, 25], [13, 14, 21, 26], [13, 14, 21, 28], [13, 14, 21, 31], [13, 14, 22, 25], [13, 14, 22, 26], [13, 14, 22, 28], [13, 14, 22, 31], [13, 14, 25, 26], [13, 14, 25, 28], [13, 14, 25, 31], [13, 14, 26, 28], [13, 14, 26, 31], [13, 14, 28, 31], [13, 16, 19, 21], [13, 16, 19, 22], [13, 16, 19, 25], [13, 16, 19, 26], [13, 16, 19, 28], [13, 16, 19, 31], [13, 16, 21, 22], [13, 16, 21, 25], [13, 16, 21, 26], [13, 16, 21, 28], [13, 16, 21, 31], [13, 16, 22, 25], [13, 16, 22, 26], [13, 16, 22, 28], [13, 16, 22, 31], [13, 16, 25, 26], [13, 16, 25, 28], [13, 16, 25, 31], [13, 16, 26, 28], [13, 16, 26, 31], [13, 16, 28, 31], [13, 19, 21, 22], [13, 19, 21, 25], [13, 19, 21, 26], [13, 19, 21, 28], [13, 19, 21, 31], [13, 19, 22, 25], [13, 19, 22, 26], [13, 19, 22, 28], [13, 19, 22, 31], [13, 19, 25, 26], [13, 19, 25, 28], [13, 19, 25, 31], [13, 19, 26, 28], [13, 19, 26, 31], [13, 19, 28, 31], [13, 21, 22, 25], [13, 21, 22, 26], [13, 21, 22, 28], [13, 21, 22, 31], [13, 21, 25, 26], [13, 21, 25, 28], [13, 21, 25, 31], [13, 21, 26, 28], [13, 21, 26, 31], [13, 21, 28, 31], [13, 22, 25, 26], [13, 22, 25, 28], [13, 22, 25, 31], [13, 22, 26, 28], [13, 22, 26, 31], [13, 22, 28, 31], [13, 25, 26, 28], [13, 25, 26, 31], [13, 25, 28, 31], [13, 26, 28, 31], [14, 16, 19, 21], [14, 16, 19, 22], [14, 16, 19, 25], [14, 16, 19, 26], [14, 16, 19, 28], [14, 16, 19, 31], [14, 16, 21, 22], [14, 16, 21, 25], [14, 16, 21, 26], [14, 16, 21, 28], [14, 16, 21, 31], [14, 16, 22, 25], [14, 16, 22, 26], [14, 16, 22, 28], [14, 16, 22, 31], [14, 16, 25, 26], [14, 16, 25, 28], [14, 16, 25, 31], [14, 16, 26, 28], [14, 16, 26, 31], [14, 16, 28, 31], [14, 19, 21, 22], [14, 19, 21, 25], [14, 19, 21, 26], [14, 19, 21, 28], [14, 19, 21, 31], [14, 19, 22, 25], [14, 19, 22, 26], [14, 19, 22, 28], [14, 19, 22, 31], [14, 19, 25, 26], [14, 19, 25, 28], [14, 19, 25, 31], [14, 19, 26, 28], [14, 19, 26, 31], [14, 19, 28, 31], [14, 21, 22, 25], [14, 21, 22, 26], [14, 21, 22, 28], [14, 21, 22, 31], [14, 21, 25, 26], [14, 21, 25, 28], [14, 21, 25, 31], [14, 21, 26, 28], [14, 21, 26, 31], [14, 21, 28, 31], [14, 22, 25, 26], [14, 22, 25, 28], [14, 22, 25, 31], [14, 22, 26, 28], [14, 22, 26, 31], [14, 22, 28, 31], [14, 25, 26, 28], [14, 25, 26, 31], [14, 25, 28, 31], [14, 26, 28, 31], [16, 19, 21, 22], [16, 19, 21, 25], [16, 19, 21, 26], [16, 19, 21, 28], [16, 19, 21, 31], [16, 19, 22, 25], [16, 19, 22, 26], [16, 19, 22, 28], [16, 19, 22, 31], [16, 19, 25, 26], [16, 19, 25, 28], [16, 19, 25, 31], [16, 19, 26, 28], [16, 19, 26, 31], [16, 19, 28, 31], [16, 21, 22, 25], [16, 21, 22, 26], [16, 21, 22, 28], [16, 21, 22, 31], [16, 21, 25, 26], [16, 21, 25, 28], [16, 21, 25, 31], [16, 21, 26, 28], [16, 21, 26, 31], [16, 21, 28, 31], [16, 22, 25, 26], [16, 22, 25, 28], [16, 22, 25, 31], [16, 22, 26, 28], [16, 22, 26, 31], [16, 22, 28, 31], [16, 25, 26, 28], [16, 25, 26, 31], [16, 25, 28, 31], [16, 26, 28, 31], [19, 21, 22, 25], [19, 21, 22, 26], [19, 21, 22, 28], [19, 21, 22, 31], [19, 21, 25, 26], [19, 21, 25, 28], [19, 21, 25, 31], [19, 21, 26, 28], [19, 21, 26, 31], [19, 21, 28, 31], [19, 22, 25, 26], [19, 22, 25, 28], [19, 22, 25, 31], [19, 22, 26, 28], [19, 22, 26, 31], [19, 22, 28, 31], [19, 25, 26, 28], [19, 25, 26, 31], [19, 25, 28, 31], [19, 26, 28, 31], [21, 22, 25, 26], [21, 22, 25, 28], [21, 22, 25, 31], [21, 22, 26, 28], [21, 22, 26, 31], [21, 22, 28, 31], [21, 25, 26, 28], [21, 25, 26, 31], [21, 25, 28, 31], [21, 26, 28, 31], [22, 25, 26, 28], [22, 25, 26, 31], [22, 25, 28, 31], [22, 26, 28, 31], [25, 26, 28, 31]]
def rightK1 := right1j0 ++ right1j240 ++ right1j480
def leftK1 : List (List N) := [[0, 3, 5, 6, 9]]
def leftK2 : List (List N) := [[0, 3, 5, 6, 10]]
def leftK3 : List (List N) := [[0, 3, 5, 6, 12]]
def leftK4 : List (List N) := [[0, 3, 5, 6, 15]]
def leftK5 : List (List N) := [[0, 3, 5, 6, 17]]
def leftK6 : List (List N) := [[0, 3, 5, 6, 18]]
def leftK7 : List (List N) := [[0, 3, 5, 6, 20]]
def leftK8 : List (List N) := [[0, 3, 5, 6, 23]]
def leftK9 : List (List N) := [[0, 3, 5, 6, 24]]
def leftK10 : List (List N) := [[0, 3, 5, 6, 27]]
def leftK11 : List (List N) := [[0, 3, 5, 6, 29]]
def leftK12 : List (List N) := [[0, 3, 5, 6, 30]]
def leftK13 : List (List N) := [[0, 3, 5, 10, 12]]
def leftK14 : List (List N) := [[0, 3, 5, 10, 20]]
def leftK15 : List (List N) := [[0, 3, 5, 12, 18]]
def leftK16 : List (List N) := [[0, 3, 5, 18, 20]]
def leftK17 : List (List N) := [[0, 3, 6, 9, 12]]
def leftK18 : List (List N) := [[0, 3, 6, 9, 20]]
def leftK19 : List (List N) := [[0, 3, 6, 12, 17]]
def leftK20 : List (List N) := [[0, 3, 6, 17, 20]]
def leftK21 : List (List N) := [[0, 5, 6, 9, 10]]
def leftK22 : List (List N) := [[0, 5, 6, 9, 18]]
def leftK23 : List (List N) := [[0, 5, 6, 10, 17]]
def leftK24 : List (List N) := [[0, 5, 6, 17, 18]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK1 : pool 22 false 5 = (leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK1 : pool 22 true 4 = rightK1 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso22.all (fun t => decide (Rule 22 t)) := by decide +kernel
def clue0j0 := refs25 240 25 0x400000003007783040200401d20a000801000c82000000000200014000a080800005c8383010083030503050303024000e0800f1040600000241018000085070807050100064142028202028282828282020202018005d05006f8404020202020200828482828481828100000001000001000001010101010000000000000081808084818080030200040100008401000005040404050403010301010103030503000202000000020402020001000000030204000100048584848183980001208060606060e02020a020a0210081008080810101013
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j0 : Segment leftIds iso22 (grid leftK0 right0j0) clue0j0 := fromIndex treeOK (by decide +kernel)
def clue0j240 := refs25 240 15 0x484848480c02e20a02020100b18205838082000000048204820202018000000180038385838002020000000282878024e080c0c0c0c140c1206000282058585858183818183808080808281830505030303050505801ba0a0606060606040056820485848483838383858282828284808301010103058583030303010301010103838383810080808109c00f20a0a020202120a120a0a0a060202020602020e0a02120602021612121216120e060e0606060e0e160e020a0a0202020a120a0a0206020202101410101410101014100e14140e0e0e16161616100a100a0a0a12121212020602021259
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j240 : Segment leftIds iso22 (grid leftK0 right0j240) clue0j240 := fromIndex treeOK (by decide +kernel)
def clue0j480 := refs25 240 26 0x1810002008000000242c24241c0c0c0c1c2c2c1c1c1c2a001f060051830047c100800000008000008000012000906003d8284000001208120808000600000e000008000a021008100808081010101600098280054240022080c140c0c08000000080808080808000000000000000008000018000c82030303030503014000a080e020402020a060c14140c0c0c14140e00048205800004e0a000505000a8201010101010101400120e141010101410101410100e0e140e160a100a0a12020c0404040c0c0c0c0c0c0c0420
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j480 : Segment leftIds iso22 (grid leftK0 right0j480) clue0j480 := fromIndex treeOK (by decide +kernel)
def clue0j720 := refs25 240 14 0x282020200600010400db8280004102028202028202020282028282828281c00dd0400060400080200000b0909090b0907030703030307070b0701050501010105090505108031c14023e0a0c0404040c14140c0c0c080000000d00128200818080808180848584848181818183808080808280830204000100040504040103010103000002000200008382808481808c4005a0810101010101008100808081016101008080808080808100808020208020a120a120a0a0a12121212060e0606160a0a0a0a0a0200040000040000000400040404040404040e040400000000000000000a4f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j720 : Segment leftIds iso22 (grid leftK0 right0j720) clue0j720 := fromIndex treeOK (by decide +kernel)
def clue0j960 := refs25 240 25 0x100808081004001f84000e4101c2c1c0406011506010105010501010109090909090906802d414026a0a08000000030018828082808481800482020200018000034018e0a00f706090a09090306030307070b0b0580044102818181828282828282818181818181818182818182800430601010101010509030011c10001e0802040202120a120a0a0a060606060606060e06060e0606061616161616160e1e001c828383838383838585858582828282828284848484808180808481058303030301010108400020c1216121212161206
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j960 : Segment leftIds iso22 (grid leftK0 right0j960) clue0j960 := fromIndex treeOK (by decide +kernel)
def clue0j1200 := refs25 87 4 0x1d82808404050404050383838585858585858402828284848484848486400820a1206160e0e0e02120a0a0a020602020e0a1202060202121612120e0606060e16160e0e0e0a020202120a120a0a0a06020230
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0j1200 : Segment leftIds iso22 (grid leftK0 right0j1200) clue0j1200 := fromIndex treeOK (by decide +kernel)
def clues0 := clue0j0 ++ clue0j240 ++ clue0j480 ++ clue0j720 ++ clue0j960 ++ clue0j1200
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso22 (grid leftK0 rightK0) clues0 := (joinRight (joinRight (joinRight (joinRight (joinRight piece0j0 piece0j240 rfl) piece0j480 rfl) piece0j720 rfl) piece0j960 rfl) piece0j1200 rfl)
def clue1j0 := refs25 240 21 0x9111001484002a46001ce1400010c000085804042c00021e0001090039880000450004e140041050014890000410080808080808000d0500028300000100000001018000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1j0 : Segment leftIds iso22 (grid leftK1 right1j0) clue1j0 := fromIndex treeOK (by decide +kernel)
def clue1j240 := refs25 240 20 0x9c8c000043c00021200810900408d801ac44008a14003b0b001e828001004000214000b1002020202020200014100800000008080001120000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1j240 : Segment leftIds iso22 (grid leftK1 right1j240) clue1j240 := fromIndex treeOK (by decide +kernel)
def clue1j480 := refs25 235 21 0x200008500354340800000127000089800042400921200270a003f848000488005a08002913000282000041800560a04000100008200000000000100002080000040000040404040409
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1j480 : Segment leftIds iso22 (grid leftK1 right1j480) clue1j480 := fromIndex treeOK (by decide +kernel)
def clues1 := clue1j0 ++ clue1j240 ++ clue1j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso22 (grid leftK1 rightK1) clues1 := (joinRight (joinRight piece1j0 piece1j240 rfl) piece1j480 rfl)
def clue2j0 := refs25 240 21 0x5d0a001383001748802422800010c007985800d42000120c003914000086800041800b60c006909001084000141400421400070808080808080808030003c14000208080808081008081008080808080c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2j0 : Segment leftIds iso22 (grid leftK2 right1j0) clue2j0 := fromIndex treeOK (by decide +kernel)
def clue2j240 := refs25 240 22 0x2022e00350800788d800043400020c005b0600498c800cc2001120a007506003783001a414007e32000508000d8404000001208100810080808101010080000850000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2j240 : Segment leftIds iso22 (grid leftK2 right1j240) clue2j240 := fromIndex treeOK (by decide +kernel)
def clue2j480 := refs25 235 24 0x82000042402ca1200a31e0085830007c2400e244000118000087800041c00660c000505001882801041c00520a0031050009820402004000208080000028204020202020402018000a0a081010101010080807
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2j480 : Segment leftIds iso22 (grid leftK2 right1j480) clue2j480 := fromIndex treeOK (by decide +kernel)
def clues2 := clue2j0 ++ clue2j240 ++ clue2j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso22 (grid leftK2 rightK1) clues2 := (joinRight (joinRight piece2j0 piece2j240 rfl) piece2j480 rfl)
def clue3j0 := refs25 240 20 0x158400004b000da22002d0600408a0037c10280000010b000084002a4200002160001070040840305030500c00021c0015090008820003c2800360e140c0c14141414141414140c0c0c0c0c0c0c0c0c140c15
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3j0 : Segment leftIds iso22 (grid leftK3 right1j0) clue3j0 := fromIndex treeOK (by decide +kernel)
def clue3j240 := refs25 240 21 0xc0c140c0300408a001254c01622014000024848025c1c181802007105000086800041800820c00010700008480004102800001504060a060a018002c24000e080c141414140c0c0c0c0c0c0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3j240 : Segment leftIds iso22 (grid leftK3 right1j240) clue3j240 := fromIndex treeOK (by decide +kernel)
def clue3j480 := refs25 235 21 0x12f17009582004ec2001c61a000118000087800041c01260e000117000087800041c006e0a006509002783000044c00360800170800048205000000a080c141414140c0c0c0c0c09
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3j480 : Segment leftIds iso22 (grid leftK3 right1j480) clue3j480 := fromIndex treeOK (by decide +kernel)
def clues3 := clue3j0 ++ clue3j240 ++ clue3j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso22 (grid leftK3 rightK1) clues3 := (joinRight (joinRight piece3j0 piece3j240 rfl) piece3j480 rfl)
def clue4j0 := refs25 240 29 0x80002001484810000046100021050006040008020036c50024e22000105004f828000004000a080800005c83850303008016a0a0c000003820301010101010140012080c00003f8500064142028202028282828282020202018005b06060408000200080a08080206020206000004000409800f41000960a0800000810080810080808000400000004000000100400001410101014100c040c0404040c0c140c000808002b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4j0 : Segment leftIds iso22 (grid leftK4 right1j0) clue4j0 := fromIndex treeOK (by decide +kernel)
def clue4j240 := refs25 240 31 0x20000c02fe1a00b9070a060601002d4141800000704007882030000012080c00003f8500064142028202028282828282020202018005d0500728283020400010004050404010301010303800a20810080802006283030200040100000401000005040404050403010301010103030503068003e0c005f06080404020000000200000200000202020202088001c102010101010100a0009040004000400080408040404080808068002c24000e0800080808080000000000000a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4j240 : Segment leftIds iso22 (grid leftK4 right1j240) clue4j240 := fromIndex treeOK (by decide +kernel)
def clue4j480 := refs25 235 34 0x2aa080000000000080006009d820202020200c02f60a0c1401000c82030303030503014000a0814140100a7828006c201800002108000282800541018180808080808080e00a70706060606018024c14004e0a003b050a08008001c1000520c0001040808080808020000410282828282808003b05004082030503000202000000020402020001000004000960800101410100c0404040c14140c0c0c08000000100810080808040000000400000c0800100400001410101014100c042e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4j480 : Segment leftIds iso22 (grid leftK4 right1j480) clue4j480 := fromIndex treeOK (by decide +kernel)
def clues4 := clue4j0 ++ clue4j240 ++ clue4j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso22 (grid leftK4 rightK1) clues4 := (joinRight (joinRight piece4j0 piece4j240 rfl) piece4j480 rfl)
def clue5j0 := refs25 240 25 0x7709005883800a420014636012d0e005f89802cc2800020c000907001284801cc40001e1a00190c001d828180804006e1e004105000082018181818181000120e02060100018301800000a080206020202020206
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5j0 : Segment leftIds iso22 (grid leftK5 right1j0) clue5j0 := fromIndex treeOK (by decide +kernel)
def clue5j240 := refs25 240 24 0x6487002cc2800020c000907001284802042401023600270a001a858019c44007a0a0206010000850006424003a1a02060100018200818040012160001140303030303020000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5j240 : Segment leftIds iso22 (grid leftK5 right1j240) clue5j240 := fromIndex treeOK (by decide +kernel)
def clue5j480 := refs25 235 19 0x3e43c00ba2000011400068b803745000921200270a003f848000488005a08002913000282000041800560a06020100008200808080808100002080202060202060606060609
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5j480 : Segment leftIds iso22 (grid leftK5 right1j480) clue5j480 := fromIndex treeOK (by decide +kernel)
def clues5 := clue5j0 ++ clue5j240 ++ clue5j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso22 (grid leftK5 rightK1) clues5 := (joinRight (joinRight piece5j0 piece5j240 rfl) piece5j480 rfl)
def clue6j0 := refs25 240 23 0x22c28004e0c005d220094880044c1c00720e00c70a0060850002418007a24007f08004483000041800b60c0069090010840001c1000521600070809090909090909030003c1400160a120a0a0a120a0a120a0a0a0a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6j0 : Segment leftIds iso22 (grid leftK6 right1j0) clue6j0 := fromIndex treeOK (by decide +kernel)
def clue6j240 := refs25 240 26 0x21a2a00c10a007a8c801fc20016a0c000106002d830027450009a14004b08003a83001b41c00720c00070700208800004280032101200001082000241000220c000704090909090180004140002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6j240 : Segment leftIds iso22 (grid leftK6 right1j240) clue6j240 := fromIndex treeOK (by decide +kernel)
def clue6j480 := refs25 235 27 0x280001ba2600db09002183001e44402160c001f09003f8d8022c24002e24009908001984800041c00660c000505001882801041c00520a00310500098204828040002080a0000028204828282828482818000a0a0a12121212120a0a07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6j480 : Segment leftIds iso22 (grid leftK6 right1j480) clue6j480 := fromIndex treeOK (by decide +kernel)
def clues6 := clue6j0 ++ clue6j240 ++ clue6j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso22 (grid leftK6 rightK1) clues6 := (joinRight (joinRight piece6j0 piece6j240 rfl) piece6j480 rfl)
def clue7j0 := refs25 240 24 0x148480004b0025220002d06004388801641801ae0c001b06004a84801741c015e0c000706000d838016c181c2c1c2c0600010e000a848004410002e0c001304000e830583804000208160e0e16161616160e16160e0e0e0e0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7j0 : Segment leftIds iso22 (grid leftK7 right1j0) clue7j0 := fromIndex treeOK (by decide +kernel)
def clue7j240 := refs25 240 23 0x383858380c01022800495300588805800006a12009707000282001341400360c0e000028840016c2000020a000b04001c8280004102c00001504070b070b018002c24000e080e161616160e0e0e0e0e0e0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7j240 : Segment leftIds iso22 (grid leftK7 right1j240) clue7j240 := fromIndex treeOK (by decide +kernel)
def clue7j480 := refs25 235 23 0x4bc5c005a08013b08006e880001430001a1a00b508004d86801142800021c001907000684800dc1c006e0a006509002783000044c00360800170800048205800000a080e161616160e0e0e0e0e09
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7j480 : Segment leftIds iso22 (grid leftK7 right1j480) clue7j480 := fromIndex treeOK (by decide +kernel)
def clues7 := clue7j0 ++ clue7j240 ++ clue7j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso22 (grid leftK7 rightK1) clues7 := (joinRight (joinRight piece7j0 piece7j240 rfl) piece7j480 rfl)
def clue8j0 := refs25 240 26 0x240c040414040a0031050b030101000ac1001b60c0051040107008036c5002462602020a0203004c8404848484818181401760c02020a06060e06061606020e0e160e160e0211002a830585858580c01120a120e0a02001f82048584848383838385828282828483400b60c02060202020e0a1202060212161212060e06060e02020a020a18002682008584848485848381838181818383858380828280808540002081206020a120a0a12060a0a0206020212060211
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8j0 : Segment leftIds iso22 (grid leftK8 right1j0) clue8j0 := fromIndex treeOK (by decide +kernel)
def clue8j240 := refs25 240 31 0x80828080c02fa1c00bb06030107070b070b070104004d4100404140c060055060b0b0b0b018022414241c1404003f0409000039c10242c24241c1c1c1c0e005d05006f840380000fe0e0a120a0a02060202020e0a120b006382848180808584848485848381838181818383858384c000a0802020a0202060202120602020e0a0d00288402848282848182818080808180848583800a6080e0606160a04001082048484848181818183808082808280848284828282850000e08020a0a0a0a0202020202020a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8j240 : Segment leftIds iso22 (grid leftK8 right1j240) clue8j240 := fromIndex treeOK (by decide +kernel)
def clue8j480 := refs25 235 29 0x14b09003b82048484848481002fa08160e020200938202808480800b60a00670400a6830280000660816161616060e060607001382818181818181001520c0e0e020202040053838083818181858585858585828005e08003904001f83000e4141c1c1c1c1c2c2c2c2c14141414141424242424040c28003906004082038583808282808080828482828081808084000960802121612120e0606060e16160e0e0e0a020202120a120a0a0a060202020602020e0a02120602021612121216120e062e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8j480 : Segment leftIds iso22 (grid leftK8 right1j480) clue8j480 := fromIndex treeOK (by decide +kernel)
def clues8 := clue8j0 ++ clue8j240 ++ clue8j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso22 (grid leftK8 rightK1) clues8 := (joinRight (joinRight piece8j0 piece8j240 rfl) piece8j480 rfl)
def clue9j0 := refs25 240 16 0x40001000a4240800002b0400838300800302040001000405040401030101030000020002000003020004818084078027a0c0a00009e830084818080c01c2080e020402020a06060e06061606020c0c140c140c0c0e00080800000008120808000600000e000008002800048204838283010301010103030582c007e080800000810080810080808000400000004000000100400001612121216120e060e0606060e0e160e020a0a0202020a120a0a02060202020e0a1202060212161212060e06060e02020a020a02141010101410101410100e0e140e160a100a0a125f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9j0 : Segment leftIds iso22 (grid leftK9 right1j0) clue9j0 := fromIndex treeOK (by decide +kernel)
def clue9j240 := refs25 240 23 0x3208000000000800050002820200001720e0c04020c0c140c140c0c09000382003c41018000009040600002141c201c1404001905080a08080a0a0a0a0a0808080806001741401be10100808080808020a120a0a12060a04000000040000040000040404040400000000000002060202120602000c080010040002100400001410101014100c040c0404040c0c140c0008080000000810080800040000000c081000040012161212060e6000048204848484818181818380808280828084020402020204040405c000e08000a0a0a0a0202020202020a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9j240 : Segment leftIds iso22 (grid leftK9 right1j240) clue9j240 := fromIndex treeOK (by decide +kernel)
def clue9j480 := refs25 235 14 0x2c1c04100000002410241010100c0000000c001c1c2c1c001010000036012704060606060a06090300014102c2c2c2c0c1c0c0c1c04040404140c18282818181828282c00dd05030303030302002b4101c1c1c2c14141414240418080808182c2c1818181808180808081c1c1c1c08040404084400d304003c8283858380828280808082848282808180808084050404050404040504038505038383858585858402840282828484848480818080848d000960800121612120e0606060e16160e0e0e0a020202120a120a0a0a060202020602020e0a02120602021612121216120e062e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9j480 : Segment leftIds iso22 (grid leftK9 right1j480) clue9j480 := fromIndex treeOK (by decide +kernel)
def clues9 := clue9j0 ++ clue9j240 ++ clue9j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso22 (grid leftK9 rightK1) clues9 := (joinRight (joinRight piece9j0 piece9j240 rfl) piece9j480 rfl)
def clue10j0 := refs25 240 30 0x521201910900238480000003208003512010000802041c01520e020a0202006182020000402021400ff0400000400040001010004000041401360e000705005483808280400060a0a0a01001882020200808201001060e020a020a020400008700054240022080800000808080808080808000000000000000000080000000a0a0a0a0a0a02020202020202020a020228
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10j0 : Segment leftIds iso22 (grid leftK10 right1j0) clue10j0 := fromIndex treeOK (by decide +kernel)
def clue10j240 := refs25 240 27 0x20000400420c00a710007183003bc18018e2800ed070055910001c10002a1200110404000001000cc1c00c20a020000080008000002080000000c00338280000000212000104050105000000000003800fc1000021200010401050105010404040404048002c24000e08000a0a0a0a0202020202020a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10j240 : Segment leftIds iso22 (grid leftK10 right1j240) clue10j240 := fromIndex treeOK (by decide +kernel)
def clue10j480 := refs25 235 33 0x5704000000040002000ac18004a0e020a020203009d840000004000a08000808000000080807007982800043801421400b30700000000018001410000000000014140c000706000087000ec1400020a004d08010404010000410101010101008001907002783000044c00360800170800048202800000a08000a0a0a0a020202020209
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10j480 : Segment leftIds iso22 (grid leftK10 right1j480) clue10j480 := fromIndex treeOK (by decide +kernel)
def clues10 := clue10j0 ++ clue10j240 ++ clue10j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso22 (grid leftK10 rightK1) clues10 := (joinRight (joinRight piece10j0 piece10j240 rfl) piece10j480 rfl)
def clue11j0 := refs25 240 40 0xd3850008c20011e120c04040200b8838021c340c0802003b0603020301005041001be0c003b05005e82000c410003e0a005f080700001a410018e080e00000482030303008014608000b060023820300000da0a0001040606060606020006c201c0000210800028280054100c0c0c0c0c08000904070707070707070307030303058003c14000208040604040c04040c04040404040c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11j0 : Segment leftIds iso22 (grid leftK11 right1j0) clue11j0 := fromIndex treeOK (by decide +kernel)
def clue11j240 := refs25 240 34 0x23a22001b0700638403000011e0e00bf0600898503800000212000107002e830039c10014a0a00e704001382800041c008e0c008109060600801b41c1c0c0c081808081808080c1400950400008480004100022080e060602001882030103010101030303030183818183810101010104c00260a0007040707070701800041000020804060606060605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11j240 : Segment leftIds iso22 (grid leftK11 right1j240) clue11j240 := fromIndex treeOK (by decide +kernel)
def clue11j480 := refs25 235 35 0x26c10004a08007306020202020702070203805d41c00021200c70c0085830035c2001720c040404040404040c0404090088820103010100c00ca0c0c04040403005d858007424008a140e0e0e0c060c050022830000410181818181808000704001882801041c00520a0031050009820381804000208060000028203818181818381818000e08040e0e0e0e0e06060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11j480 : Segment leftIds iso22 (grid leftK11 right1j480) clue11j480 := fromIndex treeOK (by decide +kernel)
def clues11 := clue11j0 ++ clue11j240 ++ clue11j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso22 (grid leftK11 rightK1) clues11 := (joinRight (joinRight piece11j0 piece11j240 rfl) piece11j480 rfl)
def clue12j0 := refs25 240 40 0x8080801000b41c014e0c002709090b00800641402ca0800c50a0002828484050404048501802720c00d707003a828404048484848405840402400ae0a0029070b00001a418242824040007040b0b0b010007c102828020049060a08080a0a0a0a0b08080808090806801cc18004e0a003b050b09008001c1000560a1200000082048484848481000020816121212161216161616160a00028304050404040501400020812101010101005
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12j0 : Segment leftIds iso22 (grid leftK12 right1j0) clue12j0 := fromIndex treeOK (by decide +kernel)
def clue12j240 := refs25 240 33 0x15d0d0055870042c102c28020001040000848020424008a180065050a0800800941801b614007f07001582801fc28000208141414141404000483040504008005a0c1216121003000a82000ac102c24282020202820242c2424282828282c20005b050000848000410202020202008000b050b0b0b0b0b02000042000020810121212121205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12j240 : Segment leftIds iso22 (grid leftK12 right1j240) clue12j240 := fromIndex treeOK (by decide +kernel)
def clue12j480 := refs25 235 30 0x20e10121216101010161007006e8384800010a0c12000000830000414009e0c00d70d006684802a414282424242808005d090b0b00801241c00da14007d0a001783040504040504040405040505050505050585858584040404040404868005a080029130002820000418005a081612120200008204848484848100002081012161212161616161609
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12j480 : Segment leftIds iso22 (grid leftK12 right1j480) clue12j480 := fromIndex treeOK (by decide +kernel)
def clues12 := clue12j0 ++ clue12j240 ++ clue12j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso22 (grid leftK12 rightK1) clues12 := (joinRight (joinRight piece12j0 piece12j240 rfl) piece12j480 rfl)
def clue13j0 := refs25 240 21 0x9111001484002a46001ce1400010c000085804042c00021e0001090039880000450004e140041050014890000410080808080808000d0500028300000100000001018000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13j0 : Segment leftIds iso22 (grid leftK13 right1j0) clue13j0 := fromIndex treeOK (by decide +kernel)
def clue13j240 := refs25 240 20 0x9c8c000043c00021200810900408d801ac44008a14003b0b001e828001004000214000b1002020202020200014100800000008080001120000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13j240 : Segment leftIds iso22 (grid leftK13 right1j240) clue13j240 := fromIndex treeOK (by decide +kernel)
def clue13j480 := refs25 235 21 0x200008500354340800000127000089800042400921200270a003f848000488005a08002913000282000041800560a04000100008200000000000100002080000040000040404040409
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13j480 : Segment leftIds iso22 (grid leftK13 right1j480) clue13j480 := fromIndex treeOK (by decide +kernel)
def clues13 := clue13j0 ++ clue13j240 ++ clue13j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso22 (grid leftK13 rightK1) clues13 := (joinRight (joinRight piece13j0 piece13j240 rfl) piece13j480 rfl)
def clue14j0 := refs25 240 22 0x6000d160073840052c4400020e009f0c002484800d410006614005f060019858005410014a1400451b000085800044c000212000104000300000303030303040000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14j0 : Segment leftIds iso22 (grid leftK14 right1j0) clue14j0 := fromIndex treeOK (by decide +kernel)
def clue14j240 := refs25 240 18 0x20e00031900008d80144180156440047040023870007c50001a0e002b0700008d800042400020800350400008280004240002080000000000060606060609
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14j240 : Segment leftIds iso22 (grid leftK14 right1j240) clue14j240 := fromIndex treeOK (by decide +kernel)
def clue14j480 := refs25 235 16 0xa820020c20004614006b0c002987001447c001e1a00010400000000000200104b8000000000c0000000c1000011c000089800042400020800060606060605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14j480 : Segment leftIds iso22 (grid leftK14 right1j480) clue14j480 := fromIndex treeOK (by decide +kernel)
def clues14 := clue14j0 ++ clue14j240 ++ clue14j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso22 (grid leftK14 rightK1) clues14 := (joinRight (joinRight piece14j0 piece14j240 rfl) piece14j480 rfl)
def clue15j0 := refs25 240 17 0x10400078a802244800662400230600678d0005c20011e3600451b000086800044c00021200010401020101010101030000418000208040202040404040407
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15j0 : Segment leftIds iso22 (grid leftK15 right1j0) clue15j0 := fromIndex treeOK (by decide +kernel)
def clue15j240 := refs25 240 18 0x20a00031a00308d0012420011a2a00970e002189000844c001e0e00290d00008d8101010100c0002080404040404040000850000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15j240 : Segment leftIds iso22 (grid leftK15 right1j240) clue15j240 := fromIndex treeOK (by decide +kernel)
def clue15j480 := refs25 235 13 0x790d000b88001045400924600010900008200024cc0808080808040404081000011d0000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15j480 : Segment leftIds iso22 (grid leftK15 right1j480) clue15j480 := fromIndex treeOK (by decide +kernel)
def clues15 := clue15j0 ++ clue15j240 ++ clue15j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso22 (grid leftK15 rightK1) clues15 := (joinRight (joinRight piece15j0 piece15j240 rfl) piece15j480 rfl)
def clue16j0 := refs25 240 25 0x7709005883800a420014636012d0e005f89802cc2800020c000907001284801cc40001e1a00190c001d828180804006e1e004105000082018181818181000120e02060100018301800000a080206020202020206
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16j0 : Segment leftIds iso22 (grid leftK16 right1j0) clue16j0 := fromIndex treeOK (by decide +kernel)
def clue16j240 := refs25 240 24 0x6487002cc2800020c000907001284802042401023600270a001a858019c44007a0a0206010000850006424003a1a02060100018200818040012160001140303030303020000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16j240 : Segment leftIds iso22 (grid leftK16 right1j240) clue16j240 := fromIndex treeOK (by decide +kernel)
def clue16j480 := refs25 235 19 0x3e43c00ba2000011400068b803745000921200270a003f848000488005a08002913000282000041800560a06020100008200808080808100002080202060202060606060609
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16j480 : Segment leftIds iso22 (grid leftK16 right1j480) clue16j480 := fromIndex treeOK (by decide +kernel)
def clues16 := clue16j0 ++ clue16j240 ++ clue16j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso22 (grid leftK16 rightK1) clues16 := (joinRight (joinRight piece16j0 piece16j240 rfl) piece16j480 rfl)
def clue17j0 := refs25 240 21 0x5d0a001383001748802422800010c007985800d42000120c003914000086800041800b60c006909001084000141400421400070808080808080808030003c14000208080808081008081008080808080c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17j0 : Segment leftIds iso22 (grid leftK17 right1j0) clue17j0 := fromIndex treeOK (by decide +kernel)
def clue17j240 := refs25 240 22 0x2022e00350800788d800043400020c005b0600498c800cc2001120a007506003783001a414007e32000508000d8404000001208100810080808101010080000850000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17j240 : Segment leftIds iso22 (grid leftK17 right1j240) clue17j240 := fromIndex treeOK (by decide +kernel)
def clue17j480 := refs25 235 24 0x82000042402ca1200a31e0085830007c2400e244000118000087800041c00660c000505001882801041c00520a0031050009820402004000208080000028204020202020402018000a0a081010101010080807
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17j480 : Segment leftIds iso22 (grid leftK17 right1j480) clue17j480 := fromIndex treeOK (by decide +kernel)
def clues17 := clue17j0 ++ clue17j240 ++ clue17j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso22 (grid leftK17 rightK1) clues17 := (joinRight (joinRight piece17j0 piece17j240 rfl) piece17j480 rfl)
def clue18j0 := refs25 240 26 0x362600470900a8890011c20003a1a004707040900800041801de0e00e30509000009c20002e1600230a003c85048204808000e0c006f06000085800044c000212000104090404040909090909040000424000208080808080804
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18j0 : Segment leftIds iso22 (grid leftK18 right1j0) clue18j0 := fromIndex treeOK (by decide +kernel)
def clue18j240 := refs25 240 19 0x20202008001a3400551f00138d0036c44008e20005515000d87000344c008e0e0001090000820200000520a00010900008204800000e08081212121208080807
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18j240 : Segment leftIds iso22 (grid leftK18 right1j240) clue18j240 := fromIndex treeOK (by decide +kernel)
def clue18j480 := refs25 235 22 0x100000370a001d828003c14010210000104000382001441400aa1a0015230016908006c2010240200070804040080214181010100400011c000089800042400020808121212121205
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18j480 : Segment leftIds iso22 (grid leftK18 right1j480) clue18j480 := fromIndex treeOK (by decide +kernel)
def clues18 := clue18j0 ++ clue18j240 ++ clue18j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso22 (grid leftK18 rightK1) clues18 := (joinRight (joinRight piece18j0 piece18j240 rfl) piece18j480 rfl)
def clue19j0 := refs25 240 20 0x820003c5401a2140145120015870039c4400ba10004f08004e88002742800f216006d0f000087000044c000212000104050505050502000041c0002080a100a101010101007
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19j0 : Segment leftIds iso22 (grid leftK19 right1j0) clue19j0 := fromIndex treeOK (by decide +kernel)
def clue19j240 := refs25 240 17 0x105001b8e0000c6000961200b51d00378c801644c008e28000f14050800800042000020810101010100400008500004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19j240 : Segment leftIds iso22 (grid leftK19 right1j240) clue19j240 := fromIndex treeOK (by decide +kernel)
def clue19j480 := refs25 235 17 0x150e0049820007c30017a1e00550d000b910001c18004e48100a1002000084800041020202020200800011d00008980004240002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19j480 : Segment leftIds iso22 (grid leftK19 right1j480) clue19j480 := fromIndex treeOK (by decide +kernel)
def clues19 := clue19j0 ++ clue19j240 ++ clue19j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso22 (grid leftK19 rightK1) clues19 := (joinRight (joinRight piece19j0 piece19j240 rfl) piece19j480 rfl)
def clue20j0 := refs25 240 23 0x22c28004e0c005d220094880044c1c00720e00c70a0060850002418007a24007f08004483000041800b60c0069090010840001c1000521600070809090909090909030003c1400160a120a0a0a120a0a120a0a0a0a0b
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20j0 : Segment leftIds iso22 (grid leftK20 right1j0) clue20j0 := fromIndex treeOK (by decide +kernel)
def clue20j240 := refs25 240 26 0x21a2a00c10a007a8c801fc20016a0c000106002d830027450009a14004b08003a83001b41c00720c00070700208800004280032101200001082000241000220c000704090909090180004140002080a0a0a0a0a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20j240 : Segment leftIds iso22 (grid leftK20 right1j240) clue20j240 := fromIndex treeOK (by decide +kernel)
def clue20j480 := refs25 235 27 0x280001ba2600db09002183001e44402160c001f09003f8d8022c24002e24009908001984800041c00660c000505001882801041c00520a00310500098204828040002080a0000028204828282828482818000a0a0a12121212120a0a07
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20j480 : Segment leftIds iso22 (grid leftK20 right1j480) clue20j480 := fromIndex treeOK (by decide +kernel)
def clues20 := clue20j0 ++ clue20j240 ++ clue20j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso22 (grid leftK20 rightK1) clues20 := (joinRight (joinRight piece20j0 piece20j240 rfl) piece20j480 rfl)
def clue21j0 := refs25 240 20 0x158400004b000da22002d0600408a0037c10280000010b000084002a4200002160001070040840305030500c00021c0015090008820003c2800360e140c0c14141414141414140c0c0c0c0c0c0c0c0c140c15
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21j0 : Segment leftIds iso22 (grid leftK21 right1j0) clue21j0 := fromIndex treeOK (by decide +kernel)
def clue21j240 := refs25 240 21 0xc0c140c0300408a001254c01622014000024848025c1c181802007105000086800041800820c00010700008480004102800001504060a060a018002c24000e080c141414140c0c0c0c0c0c0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21j240 : Segment leftIds iso22 (grid leftK21 right1j240) clue21j240 := fromIndex treeOK (by decide +kernel)
def clue21j480 := refs25 235 21 0x12f17009582004ec2001c61a000118000087800041c01260e000117000087800041c006e0a006509002783000044c00360800170800048205000000a080c141414140c0c0c0c0c09
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21j480 : Segment leftIds iso22 (grid leftK21 right1j480) clue21j480 := fromIndex treeOK (by decide +kernel)
def clues21 := clue21j0 ++ clue21j240 ++ clue21j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso22 (grid leftK21 rightK1) clues21 := (joinRight (joinRight piece21j0 piece21j240 rfl) piece21j480 rfl)
def clue22j0 := refs25 240 26 0x362400c50a00a889800fc30003608003d050019840013c2c003a18002d07060b008000414014216007b0900418205800001608006f06000085800044c0002120001040b0606060b0b0b0b0b04000041c00020816160c0c0c0c0c06
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22j0 : Segment leftIds iso22 (grid leftK22 right1j0) clue22j0 := fromIndex treeOK (by decide +kernel)
def clue22j240 := refs25 240 24 0x82000047000ba38003313006a8680174242c00006308000086800ac38004a12004b050015830000414005a0a0057070000820001c10007e080c0c0c0c0c0400008480004240002080c161616161605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22j240 : Segment leftIds iso22 (grid leftK22 right1j240) clue22j240 := fromIndex treeOK (by decide +kernel)
def clue22j480 := refs25 235 21 0xbf040022898010c2400021000510800268c8000424009212005905001c8d800741c00320e001104060000214181818180400011c00008980004240002080c161616161605
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22j480 : Segment leftIds iso22 (grid leftK22 right1j480) clue22j480 := fromIndex treeOK (by decide +kernel)
def clues22 := clue22j0 ++ clue22j240 ++ clue22j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso22 (grid leftK22 rightK1) clues22 := (joinRight (joinRight piece22j0 piece22j240 rfl) piece22j480 rfl)
def clue23j0 := refs25 240 24 0x820003c5400ba08014f110024838027418012e20001f09001b84001443c001e0e002704000e8680044182800006b0b000087000044c000212000104070707070702000041c0002080e0e0e141414141407
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23j0 : Segment leftIds iso22 (grid leftK23 right1j0) clue23j0 := fromIndex treeOK (by decide +kernel)
def clue23j240 := refs25 240 18 0x13244000518002087002c47c006a1200010d003187001443c001a100015110009828505050500c00020814141414140400008500004240002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23j240 : Segment leftIds iso22 (grid leftK23 right1j240) clue23j240 := fromIndex treeOK (by decide +kernel)
def clue23j480 := refs25 235 18 0x28281c1c060053140028850034c28006a12003519002c858014424006e38000511070a0a01000041028282828280800011d00008980004240002080e0e0e0e0e04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23j480 : Segment leftIds iso22 (grid leftK23 right1j480) clue23j480 := fromIndex treeOK (by decide +kernel)
def clues23 := clue23j0 ++ clue23j240 ++ clue23j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso22 (grid leftK23 rightK1) clues23 := (joinRight (joinRight piece23j0 piece23j240 rfl) piece23j480 rfl)
def clue24j0 := refs25 240 24 0x148480004b0025220002d06004388801641801ae0c001b06004a84801741c015e0c000706000d838016c181c2c1c2c0600010e000a848004410002e0c001304000e830583804000208160e0e16161616160e16160e0e0e0e0e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24j0 : Segment leftIds iso22 (grid leftK24 right1j0) clue24j0 := fromIndex treeOK (by decide +kernel)
def clue24j240 := refs25 240 23 0x383858380c01022800495300588805800006a12009707000282001341400360c0e000028840016c2000020a000b04001c8280004102c00001504070b070b018002c24000e080e161616160e0e0e0e0e0e0a
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24j240 : Segment leftIds iso22 (grid leftK24 right1j240) clue24j240 := fromIndex treeOK (by decide +kernel)
def clue24j480 := refs25 235 23 0x4bc5c005a08013b08006e880001430001a1a00b508004d86801142800021c001907000684800dc1c006e0a006509002783000044c00360800170800048205800000a080e161616160e0e0e0e0e09
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24j480 : Segment leftIds iso22 (grid leftK24 right1j480) clue24j480 := fromIndex treeOK (by decide +kernel)
def clues24 := clue24j0 ++ clue24j240 ++ clue24j480
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso22 (grid leftK24 rightK1) clues24 := (joinRight (joinRight piece24j0 piece24j240 rfl) piece24j480 rfl)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 22 3 leftIds iso22 ((clues0) ++ (clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid piece0 (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece1 piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route22 : RoutedChart 22 3 :=
  completeChart _ _ _ _ _ (by decide) pass22 gridOK
end Q6TwoAxis.Mid25.D22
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl
    · exact reached (by decide) (by decide) D22.route22 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
