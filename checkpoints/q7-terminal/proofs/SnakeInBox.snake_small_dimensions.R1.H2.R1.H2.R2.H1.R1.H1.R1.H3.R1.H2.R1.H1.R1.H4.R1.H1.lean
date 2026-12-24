import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

theorem allFlips (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 26) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) = 1 := by
    have h : i.val ≠ u := by omega
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    simp only [e,Fintype.sum_ite_eq]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  decide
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
namespace Q6TwoAxis.Pair26
open scoped Classical
theorem countPositive (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 26) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 26, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 26 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 26) : x ⟨n,by omega⟩ 0 = x 0 0 := by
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

  have same (i j : Fin 27) : x i 0 = x j 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  have deg (v : W) : A (mass x) v ≤ 2 + 8 * hole x v := by
    by_cases hv : ∃ i, q x i = v
    · obtain ⟨i,rfl⟩ := hv
      have localEdge (j : Fin 27) : edge (q x i) (q x j) ↔ seq u i j := by
        rw [adj u x hx]; simp [same i j]
      have hv : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
      unfold mass hole
      rw [adjPush,hv]
      simp only [localEdge, degree u hu]
      unfold last
      split_ifs <;> omega
    · have ht : A (mass x) v ≤ A (fun _ => 1) v + A (fun _ => 1) v := by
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
      unfold hole occ
      rw [if_neg hv]
      omega
  have totalA : (∑ v, A (mass x) v) = 135 := by
    unfold mass
    simp only [adjPush]
    rw [Finset.sum_comm]
    have sym (v w : W) : edge v w ↔ edge w v := by
      constructor <;> rintro ⟨a,d,e⟩ <;> exact ⟨a,Ne.symm d,fun b ne => (e b ne).symm⟩
    have each (i : Fin 27) : (∑ v, if edge v (q x i) then (1:ℤ) else 0) = 5 := by
      simp_rw [fun v => sym v (q x i)]
      exact five _
    simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide
  have hsum := monotoneZ _ _ deg
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [totalA,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    ← sumL 8 (hole x),(total u x hx).2] at hsum
  omega

theorem rotateMin (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
:     ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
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
  refine ⟨p,hy,countPositive u y hu hy,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

end Q6TwoAxis.Pair26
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
def perColor (k : ℤ) : ℤ := if k = 1 then 3 else if k ≤ 3 then 4 else 5
theorem atChart (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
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
end Q6TwoAxis.Pair26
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

theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    ∃ l ∈ menu d k, ∀ i, i ∈ l ↔ f i = 1 := by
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
  · unfold menu
    unfold perColor at t u
    have h : (k=1 ∧ a.length=3 ∧ b.length=3) ∨
        (k=2 ∧ ((a.length=3 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=3))) ∨
        (k=3 ∧ a.length=4 ∧ b.length=4) ∨
        (k=4 ∧ ((a.length=4 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=4))) := by split_ifs at * <;> omega
    rcases h with ⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩ <;>
      rw [i,j] at ok <;> simp [ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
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
namespace Cert26
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 27 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 27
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
    (one : ((adj x).filter v).length = 1) :
    x ∈ [w 0,w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 27).val = 0 := rfl
  have h26 : (26:Fin 27).val = 26 := rfl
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
  simp [one] at le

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
  obtain ⟨div,j,r⟩ := (show sep m a = true ∧ (bits m).any a.testBit = true ∧
      ((bits m).filter a.testBit).length < 27 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  obtain ⟨x,hx,vx⟩ := List.any_eq_true.mp j
  obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp hx).2)
  have sub : (List.finRange 27).map w ⊆ (bits m).filter a.testBit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound j),fit.2 _ (g.inside _)⟩,?_⟩
    have e : root u j = root u i := by
      unfold root
      have := g.hu
      split_ifs <;> first | rfl | omega
    rw [g.fixed m fit a div,e,← g.fixed m fit a div i,vx]
  have le := ((List.nodup_finRange 27).map g.inj).length_le_of_subset sub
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
  · exact few 3 1 [w 0,w 26]
      (by simp) (fun x hx p => g.tipBound x hx (Nat.le_antisymm p (g.degree x hx).1)) yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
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

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 27) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 27 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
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

theorem massPair (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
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
namespace Cert26
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26
namespace Cert26
def b0 : List Entry := [(32790,27113,16,0x4184c2251a28144e140c270b83868a9340c2b0b838e0d1918628d1a5c26861766dc1834d0b1332d0a9415468d4b5c2a8617274db830719166850aa214c8d19644c909a50a954b365b40fc2fcf9d36e0c1c6850b0a355191660509312ac49a112c4c91),(32790,76265,10,0x4f99127526859f1a3c50e56acfcb9e6d72c5617c68f53a967da56c2650897e74e372a45b937e6df9e2e59214187ef44a4d0b1438a8d2f3eb8f2e1839112),(32790,535017,14,0x17efdf770aa6d7c2c8b125428d417225c91326cb9d890abdfa37e0b9126ccb522d081d6870ad62ed8b1228b862e147979f),(32790,4205033,18,0x13a54ea93df1f38799103490a0c8906c59c2a6f0b2266cd576e5d895624ccd030c0811a3468d8bee4eb93661a1c6468c952745a15644c8212224a5ea8c881a58712145c7862f3e3910a),(32790,33565161,14,0x5fbf7ef44bcd0b145830e42cea6f0b2264950a3474d978512bdfa3b3cde16870ab322c881b64689d62ed8b1424b862e147979f),(32790,67119593,14,0x5fbf7ddd1accc9372cd4a1566449c17225c91326ce97890abd7daa7b0b438c489564409d62ed8b1228b852e187979f),(32790,2147494377,10,0x52a54984440f2b0ae1c30c34285989126427566cb1e661f963f09c2e592141966ca112469d262408db2665d1b7460f2a1c69112),(32790,2147551721,12,0x4f8552d5c7169c9b3274c3234b8f16587092e143a0d4b371c59746cd1e30c4cad3a5561c22b072d1235214),(32790,2148010473,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2149583337,28,0x44a53a6d19b46d32344de1e7260e9942444af1a3910a24d0b3420527ac1cb068c),(32790,2181040617,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,2415921641,12,0x4f856ad3b70c881382e44b92264d98a8c88322c6971e24b850e8366cbb70c481384e853a2468d98a8c48312a6569d22b44ac1c35214),(32790,92393,8,0x41851143079186f608c27ec3c8c37d84613ef0eb42a72a3c8c37d44613ee8db226e0e1aa4f230df49184fb936c49b838e0d193052a54b16f36d8c26cc3234598936264aac3890a0c254a944a8b0e0cb1775758c274c3438906142cc4ab1324d51a4448511a346144a4d0b2a345140c1512a2c3832c5ed9e6309e30d0e241851916646910a24549a93284889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(32790,551145,12,0x54a906a30a10330a810619122c258912a420c9a8c4ab120648c295519166440d12a0c11122120c0a42444ac1071214),(32790,33581289,16,0x10a241a10270a81026954a5c2c8617c78b383071895422550834c499119329342ca8d08687120c282a544a8b0e0ca2d0ab02251916644c4323488512),(32790,600297,30,0x4f890afd7837ddba34e4c9b12d48953b58bb62c48a2e18b850eb365091132a95598d0e241852b952c8890ab668cbf36fcbbf3abc71f),(32790,4270313,10,0x4f991274cb4fcdbc307151a3c50441934a9d4f7b5f09c7e79f9d2eecd9a625589332468d3a6fcd972bbd09e1aafceb72a5c9c83084889836ad3f367951a50608a81221214187e25a997de1d5e7ce185c7951a28a842e1839112),(32790,33630441,30,0x13e54e950ae2428e8c1210f8e0c354e977ba784b5b344d11214fcbbf3afcd9f8512bdfafb62de12acc89b64689d62ed8b1424bcfae18b850e),(32790,67184873,30,0x13e242af5f6795c3336a9ec220eb122d0e152758bb62c48a2e14b860eb365089234ead7a6d891628c4a91b64ccbf36fcebf2ebc71f),(32790,2147559657,10,0x4499329342ca8d0838520d07938683cac341e661e283f09c346641850204c9a552970b1f85f1e2ce0c1c6254d312666c52624cca830b0e2a34210892290a0c89329342c715085468a2e1839112),(32790,2631913,14,0x5fbf7dbbadaf860b922e44992c5ce9b8512fca774b64615224c887468db72ed8b1424b862e147979f),(32790,4729065,28,0x44a30a94c5439508342a428a060422144908922d0ab4205254f8326a312ac481923418483041091127d11214b042428b070c),(32790,34089193,27,0x13ddc2bf79b5cec2b061c2ec8b3a3c4950a343a74eacd9f972c88924283053f3cbc71f),(32790,67643625,30,0x13ecd942444db32fcebf2efcd9f8512fd7d9b4b0b42054dd62ed8b1424bcfae18b850e),(32790,268970217,26,0x42a93afecb9d84bdf746eb173cbcf8e4830a322cc8812993eb7cb1984b567e5df163c7d21418a842224a870a),(32790,2148018409,28,0x11255061250896264890ad42c7e12cf0f18444852c10b070ca34a428422442214dcbd03049a1622d0ab42090614),(32790,37759209,10,0x4f993a977ba785f9726fcdaa3478441a551895274aa7dc2185f1e7060e1a6255893214a931264151a10468508138482122a0409485061f894a634384151a28a842e1839112),(32790,71313641,14,0x10afdfcdb5f0b3266cbc49953c461a34591320a4ca12224448b2a230887861a10385170c3c4a644bf7fed57c25da153a50e2a10b862e3c2979f),(32790,2151688425,18,0x4e952aa3220b0e083490a0c8906551644d91035468b2264149910264617918442112c0811292aa3220696085871214183910a),(32790,100673769,12,0x152a54610a8610c2a040a30c89166244a909f2ab7cb1584b567e5df163c8890a5820fac1c71214),(32790,2181048553,10,0x52a54984483204a81030c3428598912642654a95103ccc2c48952c4287081f84852a163f0967479c10307121418a842a1c69112),(32790,335554793,9,0x51a345842610270a81028c3428559122642542917dc9d726cc5fbee4e9b5c786125e7c74ca0c2b08cbf7dc9d36b8f2f3eb860e44485291065091),(32790,2214602985,12,0x152a54610614814a040930c89166244a90954283cac26103cac341e561304111214b042c1c71214),(32790,2148075753,12,0x13e4c29551916344909112b042c38b850e95064d46254c9114b042c38b072d1235214),(32790,2149648617,12,0x4f852aa322c69608587092e143aa498372e4af6ea308a624cf185a748995820b2c38b072d1235214),(32790,2181105897,12,0x13e4dca18270985c7961c12b042e143a55ca9ed0c612a6169d587052c1cb042d1235214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(32790,2415986921,12,0x4f8526551a35bee17c3f50be1305d71e6458a99644cd21222560824b850e832a4d2a557de17c3ed0be1305cb2d3ac4a9a624cca2242960822b072d1235214),(32790,2150107369,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2181564649,28,0x44a336752685911214bc70d42248b42ad08149eb072c1a90a0c),(32790,2416445673,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,2153777385,12,0x4f852aa322069608587092e143a0c9a8c4819582161c22b072d1235214),(32790,2183137513,12,0x54a90a7c1a572e3a3c6169d34c49915a256081ab870a6448b109eb072c1a71214),(32790,2216691945,20,0x4c98bc70da53a64da2a4ca1222442f1a3910a24d0b34207120c),(32790,2418018537,13,0x13a6449cfa93420889165468f14522440a92b045d32b4ead123178e),(32790,2248149225,12,0x152a5461068610c2a040930c89166244a909eb072c1a71214),(32790,2449475817,12,0x4f852aa3220c8b2e3c6960824b850e832aa54ab4b85d0c3ed0be13068bb12640b5d2ab4ea2242960822b44ac1c35214),(32790,92521,30,0x13efdf76eb63e16c7070b648f8449575b1f0b12acc9112709d0a7448d417225c913274dd2a50aa5f79d530bc3874a372ae8d8a266aa54897de6d2c2e8d1b78746372654e56284a9546e55f1c6c50d3726d89162e1ecd942248dab488512a7db09e1275d895624c898aef8b5d2a72bbe2d6c9be3868cbf3afcdaf0efcb9f),(32790,551273,31,0x112a54a9baa66162448162b56ad4a8d9e1e6448b3c3041e992275ad4f7757096624189922f4e953832bd1a573ec16c261f1e35728186c789211245a102d4a8dcf70570987a74cdca061a9d22885126841a162b5da166854e241852cd942248dab488512b668cbf36fcf3f3a5d787),(32790,33581417,24,0x10a95283490289c2d0a1612c4893217e9d2a8c4ab838c0a10236c99f746dd1e342a238a8c8b10b57eabf2f74a9f7874dbc3c70638a2d0a9ca0458102946a322d40a11644d9103488512),(32790,2147510633,16,0x10613089468a0513850309c2e0e1a2a4d030ac2e0e383464618a34695b766cd342c4ccb42a50551a352ebd3a719166850aa214c8d19644c909a50a954bcf8f1c6850b0a355191660509312ac49a112c4c91),(32790,2147559785,10,0x14a94fdca1f0b72e1e25ab4e2e393a64d986870a2e18b8f0e2c4e7ceacdaa51f96470fd4ad84ca11244e372adc9972c90a0cb36508923338b8cc232c1c32e8dba30783aa1c69112),(32790,2148018537,20,0x4cb971ed16841a912b05c897244c9d310abecf2586e51b6e8d996a44eba3069a102b58bb62c4970a3cbc38ea34a7576e5d7871c885503049a1622d0ab4207120c),(32790,2151688553,14,0x10a251a361c41ef0630b93624c98687191a2a4ec58c2cab09c355db9762558933340c2112468b42ac89b02240a54b569dc17224c9b644d81130c8d10485161c5c78612b54a944b5460b91265a1530d0e146244813368892a34b8f2e1829787),(32790,2181048681,20,0x4cb971eb87583b0aa1469a916840a9d310abd8706191064689d62ed8b125c28f2f0e3a8d29d5ec9d7c25d7871c885503049a1622d0ab4207120c),(32790,2214603113,12,0x54a951841848185615c3850930c89166244a909f3ab7cb1584b22242acd942248d4ba56c1032f0ebc30783ac1c71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(32790,616553,30,0x4fbf7ddb638585d127429d183505c917224c9b3b52a44beee4b6a9385091126bdc55c2c489936f0c2c10f0e8c2a72942997de1d389063a30a843a3628d562452a44ab76d42050403060a020406c6290895820db624f8d3c30648bc3a30e372ad8a162e1ecd942444dcb890614a9ef6ae12b320d2f2986106020103018102836314d891662548a9122120c2862bbe2d74a9cb668cbf36fceaf0efcb9f),(32790,33646697,29,0x13efdf76f363e16c70b0bad8f85b587c2d0a1c1459e6c7c2c8b122709d0a7448d1b3cf6a44a3aba8e122dc9bc30b043c3c30b51bf4a171abb85d18542051a6648d93aa4520c7879a162872a44ad7aff19b785d18582110a36d48b2266893c3c30e372cd4a152e1ed5a4428953aec8b12b64cd3f36fcf2f0efcb9f),(32790,2147575913,8,0x10614450c1e461bd823087b363646136d0abc3a72cd4e9184eb226e8db8386ad52f1184f312ae4eb126e4db838e0d193052a54b6ecdb234c4c96624caac3890a0c254a944a8b0e0cbaf4eb438906142cc4ab1324d51a4448511a346144a8b0e0cbcf8f343890614645991a251292a34d0b14444940c14549a93284889),(32790,2648169,16,0x10a2416120c2810264d8587151a5060431328449119329342ca8d08687120c282a544a8b0e0c516149912d0e2418c0c1464584323488512),(32790,34105449,29,0x13efdf76d8e1617449d0a3478dbd8952fbbf9d6f09a36f0f161945a10aa4520c2872a54895af323449e1e18708372cd4a352254b87b569112156cd3f3cfcdbf2ebc39f),(32790,268986473,25,0x41a1628484830a221468930a50abd75e1cff0ba186dbb367cba41828d342cd0a949488532344885f95dd0561156cd1f7275c9b30a4409a922942a57dc9db67dc9b2c28d502462ca48c38594e1302120c28c4ab12084491),(32790,2148034665,8,0x112a54830aa322c4940a12c489520b0e0c83468b42a41499130a9526840b2a34294506040c2214490892290614),(32790,100690025,27,0x3b9f7efbad8f85b1c4c2f063c2870f1da352ebd3ad0e146e588372acc933225c393b97120c295ef16ba54e3f3cfceaf0efcb9f),(32790,2181064809,16,0x4289058485020c09a55295e7c78b1c6254d31268449119329342ca8d086871a154830a0a956aa3838c0a18766c43234c8b322688512),(32790,2148083817,12,0x152a4faedcb87950991234b042e14b8f0e2c5654fa56a858ac262c7b71585e1d32f0c1e2d5bec96c25ab54b2e8ddd32f0e952ef8b1ead950b612ce8f18341d11214b042c1c71214),(32790,2151753833,8,0x13e14482a2bd9cdb2309b6a758992b3ae4612f675748c27591a666d899625599726608d1a3637613c3bb6c613765a9d666cb98687191a2a4d499424449424b062a143a0ce853a559e29230997461d1b644cd1e485090ca51273eb2f0ebc3070f14a8b0e24283189962549aa348890a23468d76e5ca93526509112bc707),(32790,2181113961,10,0x14a94fdd61f0cc687120c295cab72e1e6446850e2a10b862e3c38b13993ea5458c1f0b72e54b566d47e591c245b956e4cb96ad4aa372a4cbba30f8b1e381d21418a842a1c69112),(32790,2214668393,30,0x13e744994a651e1e230a11246c1978604342a4d1126858e141551f6ef0f85b972c565599284491e2e2b099444853c30f0eac1071214181e242af5e66d53d8443438549d62ed8b2f0e48a2e14b860e),(32790,2150115433,16,0x10a7c498d0e1482c241850204c9b2ecdaa34a0c0862650892290a0c0f129342ca8d145c3070a952a228b0a4c89687181828b06085e1c7323488512)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(32790,2152212585,28,0x44a30a94c5439508342a428a060422144908922d0ab420527ca8326a312ac481923418483041091128890a58203a428b070c),(32790,2181572713,26,0x5b855275cf9b3b09c483073a3c519167461910253ae50e1b430903890a3a30a840c7479112543851b),(32790,2215127145,9,0x51a312cf74138540830ecd8c6850a90b732e242832ad16840a5d2a71c9d7260da91065091),(32790,2416453737,10,0x13e24ca549a1620a8d0829420d08198540812424d46255890334acbb36c4ca8304151a10844914850607894a9342c415085468a2e1839112),(32790,2185242729,16,0x10a54a8945a156044a2c18217871cc8d32264a24c98a840e6871a15293e0b090a0418134aa7080f8785d0c25dc185420e312a6989342248875c39214188890a),(32790,2218797161,28,0x44a30a9499d65e1d7860f2a1c21899262a428a060422144908922d0ab420527ca832693126c48192342840ac242418128890a58203a428b070c),(32790,2248157289,12,0x54a951842a18430a81028c3224598912a4254fa143056131c20561ad42c5612cf0f18201d11214b042c1c71214),(32790,2483038313,19,0x41a345842610270a81028c342855912216e8fbc21859122174ab93ae4c29106cc899352ce0c29858202c36706d8c26d50e145a81230f4ea41851895624042112c4c91),(32790,11241,28,0x1128d29d8590e11c8851268588b42ad08149f3a53e347ab36a54fe856c245f9b34dc9972d59f977c58f222428fa428b070c),(32790,19433,28,0x44a34a6eb84384ee1643846d0308851268588b42ad08149f56a5d62648116b537855c259890235aa51f5507099624482214dc9926e59f9e2e56a7d6ad85f972cf4abc3c74fa428b068c),(32790,2147486697,28,0x44a34a74dd708709d5e347221449a1622d0ab420527ac1cb068c),(32790,2147501033,26,0x10a8d4b9842f613d5db976854e241940c1464588b226c88129f12952a3630858c26189922d0a936870b52a3c200e17060cb42ac48936871a162052e5c7460f2428b0e2d3a306a224a858a),(32790,27369,18,0x4aa352450309061464588b226c881a88a30201c3408b02060a54a8c8b105871214182110a),(32790,76521,14,0x5fbf7ef44bcd0b145830e42bd9ae7615830e322cc89925428d1d365e144af7ebecf0385a1c2acc89b64689d62ed8b1424b862e147979f),(32790,535273,20,0x132628858100e1a045810246150a10bcf8ea34a42810885503049a1622d0ab4207120c),(32790,4205289,26,0x42a33a55458704242832fdf7478de70af84baf3e388b226c881299418510a184890906121418a842224a870a),(32790,33565417,18,0x12a528898100e1a045810286160c10bcf8ea3524281090650305191622c89b2206910a),(32790,67119849,20,0x4c98a216151185810246150a10bcf8ea34a42810885503049a1622d0ab4207120c),(32790,2147494633,18,0x12a5288985e4616040a18583040ea3524281090650305191622c89b2206910a),(32790,84713,28,0x1126cfad3143c302110a24f0f3f2e7ced76f457341c2f4e99d615f091265d79f1ad0b342a527c2955aa7ca8387ece1c245f9b644cabf3a5d9167c78d12b549f163d5af167c78d222520c0a5820fa428b068c),(32790,543465,8,0x44510b0201c3408b02048c52a4d0b10444951a14527d4a952bb72e58a905870fa428b068c),(32790,2116329,18,0x12a8d49140c24185191622c89b2206a228c08070d022c08182952a322c4161c485160d182110a),(32790,4213481,28,0x44a3367fdac385e1e3e76fdf7878eeb0af84baf3e348b42ad08149f0a55e7c78d12a0c28850c244848308890a3eb042428b068c),(32790,33573609,18,0x12a8d49090650305191622c89b22069444c08070d022c08143152a322c4161c485160d182110a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(32790,67128041,22,0x44a951820103850281c2a040a30c4895644884fbcf8f1f5834e0c99768dfd617b09eaa5c89d6855a105e7c6a418d0e14),(32790,268454633,13,0x5fbf7df52aad8a372acc8936c48b427429d123478d9789468d1afaae0e12ed0b32244cc90afac2a61d61770b132c891662409d52e468bd32d08352254a2d187579f),(32790,2147502825,18,0x12a8d49140c24185191622c89b2206a228c08070d022c08182952a322c4161c485160d182110a),(32790,2147551977,12,0x4f852aa2c38c8b1a582092e143a55c5a7561c906111214b042c1c35214),(32790,2148010729,20,0x13262f1a3a8d290a042214dcbd03049a1622d0ab4207120c),(32790,2149583593,12,0x152a429f7169d90616081ab870a6448b109eb06ac1c71214),(32790,2151680745,8,0x11274298a26bc3a60e125e3474c9949a1038a8d22243550e14527ac1ab070c),(32790,2181040873,20,0x4c98bc68ea34a42810885503049a1622d0ab4207120c),(32790,2214595305,20,0x4c98bc68ea34a42810885503049a1622d0ab4207120c),(32790,2415921897,12,0x13e550614428612242418444852c103614aa8c8b32206960824b06ae1439214),(32790,2147566313,8,0x429f1144a96e8d9a305160c1b1144c9af0e9c3052a54a3baa0e1b56b3541c2e4e9b30d8f173362160bc30b6c61366189922c8d15644cb2c3890a0c5e345929f12952a3ba60e1b56ab341c2e4e9b30d8f173362dc2db184d9862648b438d0a932ca8d14444960c1aa858a),(32790,2148025065,8,0x4288a30201c3408b02060a4fa95191620b0e24282d60d184a7c4a549a16205160c1aa8d2224a858a),(32790,2151695081,18,0x4a94a26449af0e947040e18a96a8b832c89b02261f1e2090a2c383178d102e8d48952c31325560818724281090614a979d1e3940a1822c89b2206910a),(32790,2181055209,18,0x4a94a26449af0e943862a54645882c3890a0c5e3440ba3524281090650305191622c89b2206910a),(32790,2214609641,20,0x132628858100e1a0458102462952a3630858c26189922d0a932d729517065a1526c08987c79a16208890a5e2c40da34a42810885503049a1622d0ab4207120c),(32790,27497,16,0x42608080e140a070a060385c1c3430c51a5478401c2e0c194831a1c34d0b136854a0aa352251e10070b8306461c6459a142a8853234c8992a50a954e21430b83071a142c28d54645981424c4cb12ac4991),(32790,2147494761,7,0x13a14a9d5191048519163c6890c89329342cd081c29429546254991608140e140c070b83868c52a553e856c2f8f1c3459895624c8904850622242978e),(32790,2147502953,22,0x42894a920503858912642a5460b200e17478c31225485e7c78e1a194a652a3630858c26189922d0a931a906343869a10282a8d4a912dbb36c4cac1a30e15b0d0e5030d8bb42a508b226c882214c8d12),(32790,92777,29,0x4fbf7df3cd8f85e1c2c2f2c3e179d1f0b42a5051379b1f0b22648b447831e143909d0a7448d1e37468d4754070dfbcecd1b7878e241851b96324ea54897f5ce1c26de1e18dc9963954a11a5528bd32709372cd4a3726d48952e1ed5a4428953ad92c9e12c4ebb22cc8992af78b3d2a70d3f3cfcdaf0efcb9f),(32790,551529,20,0x131442c08070d022c0812314a9342c4151a4448508a34a42810885503049a1622d0ab4207120c),(32790,4221545,8,0x10a228c08070d022c08182952a51408070b830658912ac89905871214184a952404070d1408070b83065a1528c14184850631224c82a348890a),(32790,33581673,18,0x129444c08070d022c08143152a322c4161c4850608a3524281090650305191622c89b2206910a),(32790,67136105,20,0x4c510b0a88c2c0812314a951b1842c6130c4c916854996a5450201c2e0c19685589126d0b104448508a34a42810885503049a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(32790,2147510889,18,0x129444c08070d022c08143152a322c4161c4850608a3524281090650305191622c89b2206910a),(32790,2147560041,18,0x4a94a225eaed0ab226d8b96d9e230b62c7ac388c2f0f1c5e1ca18583040e9d3aa4a5820e242830f576f3ae0e19e15f0912a5d7871cc8b32266910a),(32790,2148018793,20,0x4c98a2160403868116040918542840ea34a42810885503049a1622d0ab4207120c),(32790,2151688809,26,0x10a8cea9296083890a0c8921408a060a54587121418bc38e22c89b2204a7cca0c28850c2448483090a0c54203a224a870a),(32790,2181048937,18,0x4a94a2260403868116040a18583040ea3524281090650305191622c89b2206910a),(32790,2214603369,20,0x132628858544616040918542840ea34a42810885503049a1622d0ab4207120c),(32790,2147568233,28,0x449b3e628a4a8d222429e1810f0f073b5dbceb83867857c2449975e1c6b42cd0a949f0a554acd61547c245e1d7460f51fb8070b83067ece1c246cf1b3384cba36f0eba3078b95644d916344a956ad4aa372a4cb9e35f50b61b543656158a1f0b72e4cdbe3478b222520c0a58203a428b068c),(32790,2148026985,8,0x44510b0201c3408b02048c52a4d0b10444951a1452a54a93ebb72e1cb1520b0e2428b068c),(32790,2149599849,18,0x129444c08070d022c0814313ea54645882c3890a075834608a3524281090650305191622c89b2206910a),(32790,2151697001,18,0x12945a7c7961c19130201c3408b02052a517065913604482428b0e0c30228d48952c31325560818724281090614a979d1e3940a1822c89b2206910a),(32790,2181057129,18,0x4a51130201c3408b02050c54a8c8b1058712145834608a3524281090650305191622c89b2206910a),(32790,2214611561,28,0x44a34a4281140c221449a1622d0ab420527c2a97a854de11f0956c5d91322f0c1e2d528f080385c1832c4895644d916204a850815848222520c0a58203a428b068c),(32790,2415938153,18,0x4a51130201c3408b02050c4fa946a6f08f85b972a459132d6ab517065811644cb987c799162090a075834608a3524281090650305191622c89b2206910a),(32790,141801,31,0x4e9d59b52a4c1640cc2e0e1820fcd9a6e4cb964851112182a552664d1121532a352a90a0c7c70d3f3afcdbf2e7978e),(32790,149993,21,0x449ed6a6ea9984b3d38766d6ce1570b72649b967e79f9b12fce973f72ed2a8384cad127961c5e7d69d1a32652b961e993b40c126841a165e7c6a418d0e14),(32790,2147617257,28,0x44a53a6cdd708709d12bc68e44289342cd0ab420527ac1cb068c),(32790,2147631593,18,0x12a6c99b52a32205ad3c3cf0c1c3a65214196ade10b1859102661499566c4af1a2ea5cdb07b09eaedcbb42a71913483281828c88322c6910a),(32790,157929,16,0x109844a10070c812a040c31329342ca8d084831a1c282a544a8b0e0cb55da15a65cdb03051913645842214c8d12),(32790,207081,31,0x13a7566d4aa38d2d87ea16c261f9d38dcaaa10fcd9a6e4cb964851112182a552664d1121532a352a90a0c7c70d3f3afcdbf2e7978e),(32790,665833,26,0x10aa4e918544611140c0e4830a322cc88129f324db766ccd060424181290a0c5420fa224a870a),(32790,4335849,10,0x13e64ea512634385082a3478452a95db972a4d850803864095020c10485061f894a634384151a28a842e1839112),(32790,33695977,16,0x10a230a10070c2813844a8106064c98a840e4831a1c282a54ab6ecdb226c8b085e7c72214c8d12),(32790,67250409,12,0x54a8c21206158570e502051864488169f2ab7cb1584b567e5df163c8890a5820fac1c71214),(32790,2147625193,10,0x14a9308881e5615c394081861a14205a6506042b50b1f84b3a3c6121418a842a1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(32790,215273,28,0x449b367d6afac29e17e6c9bd3249e1e3f54b9d135efedaaf84f553a5d79f1ad0b342a524cf852ab7d9c384bb226c8b3e3c68956acfcb9ea215b0be3c59112906051f12b042428b068c),(32790,674025,28,0x44a52146109184488a06110a24d0b342ad0814933e14aa8c8b3220689506042418444851f12b042428b068c),(32790,2246889,28,0x11294851842461122281844289342cd0814933e14aa8c8b3220689506041112906051f12b042428b068c),(32790,4344041,23,0x13efdf7d135797c2d0a945830e427429d123478dc4aad4a945a316893a366cdb96bea21c2a0418bc68e3f3cfcda428304af1afce9f),(32790,33704169,28,0x449f261242c32be849c2f8f1a254424e114256083eb068ca52146109184488a06110a24d08342c90614),(32790,67258601,28,0x449f26a5e7c78b35fa1570bf3c5cadb09385e993a256083eb068ca5230a88c22110aa0609342ad08342c90614),(32790,268585193,10,0x52a4c2250815854081861a14205a4c990e6fba3c6d69d197dd1e746cc195e7c6cca213308cbf7dd1e36a4cad3abcfad18344aa1069112),(32790,2147633385,28,0x1124c2785865546441916344a884fc2284ac10b068ca52146109184488442a81824d08342c90614),(32790,2147682537,12,0x4f852aa322c69608587092e143aa49a9eaa0e12ab4e995820b2c38b072d1235214),(32790,2148141289,12,0x152a30854200e1902570e502051864488169eb072c1a71214),(32790,2149714153,28,0x44a52146109184488a06110a24d08342c527ac1cb068c),(32790,2151811305,28,0x1126cc9bf6b0e17878e8e133a94c5420d22242978e1ad0ab420527ac1cb068c),(32790,2181171433,28,0x11294851842461122110aa0609342cd0ab420527ac1cb068c),(32790,2214725865,12,0x54a8c21508158570e502051864488169eb072c1a71214),(32790,2416052457,12,0x4f852aa3220c8b2e3c6960824b850e9352a7a80385912205ae955a74cac10b072d1235214),(32790,2147696873,11,0x4d93266d485537541c39960e1a66cb95644d91a24a85163ab0e083290a0c852a654a8d6d855c2773857c25d9132a7121418c8b2b3669488526492b142578d),(32790,2148155625,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,2151825641,11,0x4d930a6c9a88100e170608193ab0e125428424283214c95630a21c261910526559b3490a0c522092b142578d),(32790,2181185769,11,0x4d930aa546440b2c384950a1090a0c853255464419163490a0c522092b142578d),(32790,2214740201,12,0x152a30854200e190254081461912205a4cf8566c5b0a18481dbb442ae12af0e98566d49924ac50b12b042c1a71214),(32790,158057,19,0x10a7b3a4b265617e78b3b346e74cac3dce9e134dcb372afcd973ecefdf4ca1f0ba3478e9ba552eb43954e9420dcb372a5d79f0e2aa58b5b616613c7191aa06120c28c8b322088512),(32790,2147625321,16,0x1098449f4aa3838696407c34aa372ae0e1a6e4cb960eb870c31329342ca8d0e4831a1c282a557ce75f0975e1d913645872214c8d12),(32790,2147633513,21,0x449ed6b2a60f86b3c3c7096ea8f84b1da95295ab6e0c98442a99b646891038dcb37265c3d46b3aa0e15e1cb965a2561c5a7468c994ae587a64ed03049a1068586a418d0e14),(32790,223337,29,0x4fbf7df3cd8f85e4c7c24de6c7c2c89b62848b447831e143909d0a7448d1e3752a44bfae6b61a649b9336f0c2c10f0f0c2c72a94a912b5ebf4d91336f4ca214b043c306893c3c30e372cd4a152e1ed5a4428953664ebb226c8b12aef4ade2c70d3f3cfcdaf0efcb9f),(32790,682089,16,0x44610a8401c3204a81028c4aa8c8b2c382110a646890c995ebaf0e7ee5d7064c553a5da15685842418d0e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(32790,4352105,16,0x10a230a10070c812a0418193295a793430be7e7cd9ebbaba0e13ae0ca81261a1526a8d08687120c282a55ab59bcde17e7cf1b896f36c1c26dc19502561c18c0a1810c89b23488512),(32790,33712233,16,0x10a230a10070c2813844a8106065298d0e2a109061a6858a0a956ad3b7e7cf1ba8e0e30286191610c89b23488512),(32790,67266665,16,0x44610a840ac2a040a3152a57aebc39fbfee6ae13f233850c225e183b4cd972a8852c1071916644c90c995ebaf0e7eedc7e78fd53a5da15685842418d0e14),(32790,2147641449,16,0x4288c28401c3204a8106064ca4d0b2a3421a1c4830a0a9512a2c3832f3e3cd0e24185191310c8d322c88512),(32790,2147690601,8,0x10a24eaf5ef3c40387685ec224f34385591a27b4e761ac78bdaaed0ab62ec8998687191a6c78b2f0e38a4e95519163479214587160e184a9529fba63e16e5c3932c8892a34a870a),(32790,2148149353,10,0x14a930894205615c394081861a14205a64fa0c0856a16070c81259d1e301d21418a842a1c69112),(32790,2151819369,16,0x10a54a895db9768559136870a2c18217871cc8d12893262a1039a1c293d850803864095020c075c39214188890a),(32790,2181179497,16,0x10a230a10070c2813844a8106064c98a840e4831a1c282a54ab51160c6050c3b36c89b22c2072214c8d12),(32790,2214733929,12,0x54a8c21206158570e50205186448816953eb5cf1584f7cb158683020f0c1e2c1d11214b042c1c71214),(32790,2147698793,28,0x1126cd9fac23e1aa5c3893b5f59d7c25d7871ad0b342a527c9852aa42a8f87ece1c3b670e13d4cd972ac89b22c6895109587ea21c34423e1a551b95265df163c69112906050958203a428b068c),(32790,2148157545,28,0x1127c9852aa3220c8b1a2541810906111214256080eb068ca52146109184488442a81824d08342c90614),(32790,2149730409,28,0x11294851842461122110aa06093420d0b149f2614aa8c88322c689506042418444850958203a428b068c),(32790,2151827561,16,0x10a230a10070c812a0418193262040386e52d53070939d7070973a61f1e546948910bc38d687120c6854a0a956adb83261de6d8385489334cb9b10c8d322688512),(32790,2181187689,16,0x4288c28401c3204a8106065298a842418d0e1a6858a0a956aa3838c0a18766d913645842214c8d12),(32790,2214742121,12,0x152a30a90a840ac2a040a2a61912205a4cfb10a04e12142a54f61570952c4b8850c242a5b0a18483d2a74cc2fa8870bc3c4a40a7874c0712b042c1a71214),(32790,2416068713,16,0x10a230a10070c812a0418194a652afacebe12ed0a935e1c6aa1069a164830a0a956a249706560d50246302861f1e64584323488512),(32790,8399337,26,0x10a8d4db3c309422c88322cc89929f3a63e387ab362d51f1c7c58f242830fa224a870a),(32790,2155874793,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,8415465,9,0x1468d1553430b428c89102a4e14aa2c883226689449945a156840e14a0c12142120c0c44485291065091),(32790,8464617,14,0x5fbf7a25e6858a2c1872151a645913746092a146a0b912e48993a6e144acd8b1424b862e147979f),(32790,8923369,28,0x44a34b6d70c2488b420d0b342a5254facd8b527c69f163c7d11214b042428b070c),(32790,12593385,8,0x10614e88a28186040a0e955161c6440d2428b070c254a931204d51a444950e14468d1a2aa6861685191220549a93284889),(32790,41953513,10,0x52a4ce92c9a185a142c6d891264264facd8b547c59f1c3c7d21418a842a1c69112),(32790,75507945,28,0x44a5476d70c24493420d0b342a5254facd8b52b902b0bc3041f163c7d11214b042428b070c),(32790,2155882729,10,0x14a933834964d0c2d0a16126d891264265061250896264890acd8b3a3c6121418a842a1c69112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(32790,2155940073,12,0x4f852aa322c69608587092e143a0c9a8c4a99582161c22b072d1235214),(32790,2156398825,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,2157971689,28,0x44a53a6cca2a4c8842444af1a3910a24d0b3420527ac1cb068c),(32790,2189428969,28,0x44a34b6d70c2488b420d0b342a527ac1cb068c),(32790,2424309993,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214),(32790,8415593,19,0x1059c2a3453409c2d0a152149340ac2e4c107668c8a37468d4bcd0e563c519162a8853234659102426a5db349a16a048c1caa74a312ac482112c4c91),(32790,2155882857,10,0x14a933a4b268616850b1b62449909f3ab362c90a0cb365089234e9312046d9332e8dba30783aa1c69112),(32790,8480873,21,0x106235a2aa6161553270a8102aa5e6469e1e7a7ce322c489cea9f855307c2a44077a7de9c327464ca30a92a342af323558f221449a1626a4c88687120c28264c2b79d4461b766254645961c18d4a1d3e60d53364a92a348890a10c49b13284491),(32790,8939625,12,0x152a54595430b224c48902c560c9a8c48312a648c295519166440d12a0c11122120c0a42444ac1071214),(32790,41969769,28,0x11214aa8c8b322068950a4da83c3078b1161064093149b527c68f16624d089224111214b040ca5476d70c246b1e44289342cd0ab42090614),(32790,2155898985,9,0x1468d1553430b428c89102a4e14aa2c883226689449945a156840e14a0c12142120c0c44485291065091),(32790,2155948137,22,0x10a54a89475ce7c245a15644da1c28b06085e1c732344a24c98a840e6870a4eb1f85b5cb0f84f075c39214188890a),(32790,2156406889,12,0x54a8d60d4595430b2245849d6244a90953e83092844b132448566c59e1e301d11214b042c1c71214),(32790,2160076905,25,0x10654a8545913644091a1d32644a2d0ab42050e0ea0c08483090a0c44485291026954d73c309444289312ac49b12084491),(32790,2189437033,22,0x4288da758fc372c3e10eb871e193262a103920c6870a0a952ad5aa8d8a3e3878c3b36c89b2202072214c8d12),(32790,2222991465,28,0x112951db5c309124d08342cd0a949f28a1c1c32693126c4819234143e1128890a58203a428b070c),(32790,16787945,28,0x1128d2685a81222d0ab420527ce94f8d1eacda97cd2d85f9b34dc9972d59f977c58f222428fa428b070c),(32790,2164263401,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,16804073,9,0x51a2c28b42a519122642542a2c89b22048d4c8945a156840a1c90305291065091),(32790,16853225,10,0x4f9d59b52a753e696c271b9522fcd9a6e4cb96485065367650897e7589962548937e6df973c7e944bcd0e142cbcfae3ca8d2e1839112),(32790,17311977,28,0x44a349a16a0488b42ad081495064d46255890324640914b042428b070c),(32790,20981993,9,0x1468b0a2d0a946448990950a551644d910344874ca4c2634385082a348890e90305291065091),(32790,50342121,26,0x10a8d4645a81422c89b2204a7cc834aa312a4e950b2185f1e2cc4ab12641214232048c5420fa224a870a),(32790,83896553,28,0x1128d2685a81222d0ab4205254983498936240899444a40914b042428b070c),(32790,2164271337,26,0x4299064d26241893324640918a842a1c2a8d4a0508b220c8b322688512),(32790,2164328681,12,0x4f855252c10c8d2e3c5961c24b850e83524ac10c4cad3a5561c22b072d1235214),(32790,2164787433,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,2166360297,28,0x112951834662910a4699124e81124d08342c527ac1cb068c),(32790,2197817577,28,0x1128d2685a81222d0ab420527ac1cb068c),(32790,2432698601,25,0x1067cc852a8b220c899a24b850c52207291a26954a05093120c4ab12684491),(32790,16804201,16,0x105851a34bb4d0c2ecd9a32d0b136854a51a353d550c2f4e9c442991a6459a142a6591324269528553e590c2f8f1c1469a142d51916605092112c4cb12ac4991)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(32790,2164271465,10,0x4f893293420d0b1c2941810a551895274a954f96430be3c70d313259895624c8211245214181e252a4d08165468a2e1839112),(32790,16869481,8,0x105442a952de6d9184db234c4c96624caac3890a12194a944a8b0e0cbbaba4613ad0e241850b312ac4c93546911214468d1851292a34d0b145030544a8b0e0cbdb3c4613cd0e241851916646910a24549a93284889),(32790,17328233,12,0x152a5460c89312240b158326a3120c4a99230a5546459910344909190284ac1071214),(32790,50358377,18,0x129444a346f60f1184f3438c8b152745a15644c82122504d4a8c881658712141822a51a044a3220c8b32266910a),(32790,2164287593,9,0x51a2c28b42a519122642542a2c89b22048d4c8945a156840a1c90305291065091),(32790,2164336745,10,0x13e64ea5126343850b1e5468456a551b95265db5cb0f84f51a553ea16c2a843e3c70d116e55b932e59214181e94498a84343850b2e3ca8d2e1839112),(32790,2164795497,28,0x4495064d46241895324640914b042c1c328d2a0488b420d0b342a90614),(32790,2168465513,26,0x42a35225494b042c1c70615a0508b220c899299064d26241893324640918a842224a870a),(32790,2197825641,26,0x10a7cc834aa312a4e950819868590c2f8f1c2cc4ab126408a4292048c54203aa1c2aa51a044a3220c8b322688512),(32790,2231380073,28,0x4495064d46241895324640914b042c1c328d2a0488b420d0b342a90614),(32790,134228457,14,0x5fbf7af425429912345a26b62f85a166854a2c1870e978512bdfa3b3c9e164689b420d489d6870ad62ed8b1424b862e147979f),(32790,2281703913,28,0x1128cd9d49a16444852f1c3508922d0ab420527ac1cb068c),(32790,134242793,17,0x4b93498904449893322a157af9aa5e1b18305e130c8d1d6265a142cc4815a65ebb22cc4ab32ec4813254a931204d112546852f3e2d089),(32790,2281710057,26,0x10a8cb9d51916485062f1c2d08922c8832264a7aa1ca858a),(32790,134244585,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346230a2c8992506063428548293284889),(32790,134293737,14,0x5fbf7af42644950a345a251bdc6abe134f0c19aa45a166854a2c1870e978512bdf995f6793c2c8d136a4441d6870ad62ed8b1424b862e147979f),(32790,134752489,28,0x1128d290a28181088512685908922d0ab4205254f8326a312ac481923418483041091127d11214b042428b070c),(32790,136325353,26,0x42a352bce483178e3e51916a65d08922c8832264a7cc832693126c4819234184830410911290a0c5420fa224a870a),(32790,138422505,16,0x42952a251685581128b06085e7c73234c8992893262a1039a1c6854a4f82c242810604d492b04313271895422489f5c39214188890a),(32790,167782633,26,0x429f32b36a9f7ab617e74e372a5cb547c59f1c3c90a0c5420faa1c2aa4ea35e99722c89af3e3920c28c8b322088512),(32790,201337065,12,0x152a54610614814a040930c89166244a90953eb7cb1584b567e5df163c7d11214b042c1c71214),(32790,402663657,26,0x42993eb7cb1984b567e5df163c7d21418a842a1c2aa4ea35e99722c89af3e3920c28c8b322088512),(32790,2281711849,26,0x10a64193498936240c91a14207e12084889485062a10a870aa93a8e785f848b2263920c28c8b322088512),(32790,2281769193,12,0x4f8552a4a6468b2c105561c24b850e8352a496264aac105961c22b072d1235214),(32790,2282227945,12,0x54a9067c2a8c8b125c296081cb46896244a909eb072c1a71214),(32790,2283800809,12,0x54a90a7c192c4c915a256081ab870a6448b109eb072c1a71214),(32790,2315258089,12,0x152a54610a0c812a040a30c89166244a909eb072c1a71214),(32790,2550139113,12,0x4f852aa3220c8b2e3c6960824b850e8326a3120c4aad3a6560822b072d1235214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(32790,134308073,9,0x13e542a32991a2649499114e8d26e58a9767528d6a2787dad3c271f9d5220ca41851b966e54b93444851f8546532344c92932a442b142d091),(32790,134766825,12,0x152a41a8c2840cc2a04186448b096244a9093064d4625589032445caa15d08612120c0aa30a532344882932ac50b42444ac1071214),(32790,136339689,26,0x42a32ebb22d4cbaf3e2d08922c8832264a7c989329342cd081c2942ba10c24121418848895420fa224a858a),(32790,167796969,26,0x42a32ebb22d4cbaf3e2d08922c8832264a7c989328b42ad081c295d04e118848895420fa224a858a),(32790,402677993,9,0x4f954615164409135264451a7469372c54b906747dad3c265f9d6e54b93444851fa30a8b220489a932a442b142d091),(32790,2281726185,25,0x10694bcef2f08b442893120c499195126516855a103852ba0fc23111214a442122a4589),(32790,2281775337,10,0x4f832693126a8d312a6550822ac48b894a62a10d0e16546971e28a85ae1839112),(32790,2282234089,26,0x42a93a5caa2a4c8842444af163920c28c8b32204a7aa16a870a),(32790,2283806953,26,0x10a8d4979e05e11684494645a99722c8832264a7aa1ca858a),(32790,2285904105,26,0x42a32e74aa8b0e08485062f1c2d08922c89b2204a7aa16a870a),(32790,2315264233,26,0x42a32e5674978442f1c2d08922c8832264a7aa1ca858a),(32790,2348818665,10,0x4f832693126c48312a6550822ac48b893293420d0b2e3c7150828a85ae1839112),(32790,2550145257,26,0x42a93a5d1644d09112bc58e4830a322cc88129ea85aa1c8890a),(32790,134244713,9,0x1468d14d0270b2244da142a42150a349a162a518545502b0b93a55c1c7068c52a3c2686126d0e383069a166854a1015468d4b17b0798c279c9d30d0e146458ab2344e8d4655430bd3ae0c1c6459a142ac89b2344110a2465091),(32790,2281711977,26,0x429f3ab36a951a590c2e0c1038dca972c90a0c9942e40cc241214194a271721846342841f1638e8c1e0ea870aa93a8e7855848b2263920c28c8b322088512),(32790,2281726313,11,0x106157af63060bc26191a6265a142cc4815a65ebb22cc4ab32ec4813254a931204d1125468511a30a8b220489a122a4cab1425787),(32790,134309993,19,0x1061339d33f0d4a332970ca7878d53c275c18347148832906146e59b950f528cea2787d9d3c271f9d5220ca41851b966e557873e5c54aa312a2c3832c5ed9e6309e30d0e2418519162aa4c88646910a24264c2a512a2c3832c5dd5d6309d30d0e241850b2a342aa57aebc39f28c8b332e8851262544313284491),(32790,134768745,8,0x112a54830aa322c4940a12c489520b0e0c83468b42a41499130a9526840b2a34294506040c2214490892290614),(32790,136341609,8,0x10a9528906931264540918d0a1620a8d0a83468b226414991312a546440b2c38314506040c2418510892288512),(32790,167798889,16,0x10a241a10270a81026a54a4d2c8617c79c1834c4996422560838c4a91193292a34d0b08687120c282a544a8b0e0ca2d0ab0225191364584323488512),(32790,402679913,8,0x4185130b08c2c0814a952c678318589330c8d313258ad464598952090a0c254a931264151a4448511a346242a2c8992502863428548293284889),(32790,2281728105,8,0x1061445140c302052a54625482c3890a0c254a931264151a4448511a346230a2c8992506063428548293284889),(32790,2281777257,26,0x10a74e9551214587040c3d5f39d7c25d7871cc89b22c4a64fa9516307c2dcb952d5be696c25ab54a4dc9952ef8b1eadf50b612ce8f18381d21418a842224a870a),(32790,2282236009,28,0x1128d290a28181088512685908922d0ab420527ca8326a312ac481923418483041091128890a58203a428b070c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(32790,2283808873,26,0x429f320c9a4c49b120648d06120c1042444a428315080ea870aa93abb72ec89af0e3920c28c8b322088512),(32790,2285906025,10,0x13e24c994951a684041c29420b0906140812424d2624d8903352a312a4161c10844914850607893292a34d081c5420a2e1839112),(32790,2315266153,16,0x42952a251685581128b06085e1c73234c89b22c4a24c98a840e6871a15293e0b090a04181352a52696430be3ce0c1a624d6082c7189542248875c39214188890a),(32790,2348820585,28,0x1128d290a28181088512685908922d0ab420527ca930693126c48113342840ac242418128890a58203a428b070c),(32790,2550147177,26,0x429f320c9a4c49b120648d0a103309042444a428315080ea870aa93a8d7c275f09722c89af0e3920c28c8b322088512),(32790,2281791593,11,0x106157af124e659187360bc26161c64684313231a142c56997aec8b312accb93252692a34c49a22465508144615194c8d1324a4ca122a442b1425787),(32790,2282250345,9,0x13e14aa32991a20a4c8825422574218540818426516855a1039468b42a414991090614444850785465323441499522092b142d091),(32790,2283823209,26,0x42a35e5a112bc587645a99722c8832264a7c989329342cd081c2942ba10c241214188488954203a224a858a),(32790,2315280489,26,0x42a32ebb22d4cbaf0e2d08922c8832264a7c989328b42ad081c295d04e1188488954203a224a858a),(32790,2550161513,25,0x1067ca8942860ac3469342c54d18a5c568617060d342cd0a90295d0661188890a52203a91626a52979e05e11688512624d20c28c4ab12084491),(32790,15785,6,0x13eb567e5cf1f4c59214444930e),(32790,23977,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2147491241,6,0x52ad4aa7172185c183868f104851316444930e),(32790,2147505577,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,31913,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,81065,6,0x13eb567e5cf262c90a22247d30e),(32790,539817,6,0x13eb567e5cf262c8891f485130e),(32790,4209833,14,0x10a241935db97625589332a045030c0811a3468d8646a4185220c952745a15644c821222579f2849306),(32790,33569961,6,0x13eb567e5cf1f4c59214444930e),(32790,67124393,6,0x13eb567e5cf262c8891f485130e),(32790,2147499177,14,0x42891ac6179d84c3438c8d363cc88162849306),(32790,89257,6,0x52ad520cfb320c2932b4ea91035b9f12c48952e4d3164851112),(32790,548009,6,0x152954a4c1c18624481c34553164449214),(32790,2120873,6,0x14a954a4c1c18624481c344d3164851112),(32790,4218025,18,0x44a3067d1a35db972ac8d133ea468933264d76e5d79f1ac4ab12665408422681823068b42ac898960618112051106),(32790,33578153,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,67132585,6,0x14aa41a9418487020c1038258912a4d3164449214),(32790,268459177,6,0x14aa41a5418487020c1034258912a4d3164851112),(32790,2147507369,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2147556521,6,0x4fad4aa41b320c2932b4ea910258912a4cba62c90a22243530e),(32790,2148015273,6,0x13ea52a94983830c48903868aa62c3530e4449214),(32790,2149588137,6,0x13e952a94983830c489038689a62c3530e4851112),(32790,2151685289,6,0x4f832693126c4819514aa312a4e93834c499030208d06120c1052210911290a22243530e),(32790,2181045417,6,0x52ad4aa7172185c183868f104851316444930e),(32790,2214599849,6,0x52acfa95cf21858912670f104449316485130e),(32790,2415926441,6,0x52acfa95cf21858912668f104851316444930e),(32790,2147570857,11,0x49832544d7274c192222cab3720c2932848a9102578d),(32790,2148029609,6,0x152954a4c1c18624481c34553164449214),(32790,2151699625,11,0x499b260a872608993a22cc830848a932acda9102578d),(32790,2181059753,6,0x14aa41a552830706081c34258912a4d3164851112),(32790,2214614185,6,0x14aa41a9418487020c1038258912a4d3164449214),(32790,32041,6,0x13eb567e78b9f4c592144449307),(32790,2147499305,6,0x4f4c39307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(32790,2147507497,7,0x428d128d8687191aa061a1522c89b62ec88142c49306),(32790,97321,6,0x13eb567e78ba62c90a22247d307),(32790,556073,6,0x13eb567e78ba62c8891f4851307),(32790,4226089,6,0x13e852a8c4a93234ebb12a46aaa9a184ab1224ed7d3b584d3f36fcf17207d2144449307),(32790,33586217,6,0x13eb567e78b9f4c592144449307),(32790,67140649,6,0x13eb567e78ba62c8891f4851307),(32790,2147515433,7,0x10a246a385e3e122c89b62ec88162849306),(32790,2147564585,6,0x4f4c39307),(32790,2148023337,6,0x4f4c39307),(32790,2151693353,6,0x4f4c39307),(32790,2181053481,6,0x4f4c39307),(32790,2214607913,6,0x4f4c39307),(32790,2147572777,6,0x13eb52a90689d5c2b4ea910258912a4cba62c90a222435307),(32790,2148031529,6,0x14ab379d7430b12254b9044493164851307),(32790,2149604393,6,0x14ab379d7430b1224cb9048513164449307),(32790,2151701545,6,0x13e0d2a8c4a93aedcbb12ac4990236641842454995a754881290a222435307),(32790,2181061673,7,0x428d128e088f85a1522c89b62ec88142c49306),(32790,2214616105,7,0x10a246a3f603e122c89b62ec88363c58a125e35306),(32790,2415942697,7,0x112146a3f603e122c89b62ec88363c589145e35306),(32790,1060265,6,0x4ea5327be3e70d1e4449316483130e),(32790,1068457,6,0x52a54a0b0997579f5a746b838e0c9812c4890344d3164831112),(32790,2148535721,6,0x132652a54983830c4890344d316383530e4831112),(32790,1074601,6,0x52a505852a2aa6861bb79e750c278eb73e5cab838e0c9a302589126411124c5920c),(32790,2148541865,6,0x13e652a54983830c4890344d316382d30e4831112),(32790,2148550057,6,0x14a9526106659b8e8f1b5a746b83825c1930c48904830d134c59112),(32790,1076393,6,0x14a9526131c087071c1930c48904830d134c59112),(32790,1125545,18,0x46891af2f3eb0e3234b8f161839106),(32790,1584297,6,0x4f9d4a63e38693163c8891f483130e),(32790,3157161,6,0x4f9d4a63e38693163c7d112483130e),(32790,5254313,6,0x13264e9f6a9382061f9b7c68f9e3888908483130e),(32790,34614441,18,0x46891af2f3eb0e3234b8f161839106),(32790,68168873,6,0x13e64ca54983830c48902698b08387d30e444920c),(32790,269495465,6,0x13e652a54983830c4890344d316107d30e4831112),(32790,2148543657,6,0x4ca53a92079185c1834788262c21112483130e),(32790,1133737,6,0x52a5367cd66fcb9db665d9b3e84889832545dbde3c4613c75c1c30218992366fdfb2e8c1e2e6d69d526509112bcf8d344d316444920c),(32790,1592489,6,0x52a4c2428108449198e043838e0c982069316444920c),(32790,3165353,6,0x14a941a4c263838e041834258912641316444920c),(32790,5262505,25,0x4485064d858706cdd702309d583445030c4ab126c48119f46c32344e8d0aa185e9d2ac89903f20c291a848a9102490c833693126c480d233148852344a22490606),(32790,34622633,6,0x52a54984c7021c1c30c4890344d20c4c59112),(32790,68177065,6,0x52a50584ca342a8615a74aa9323663838a468830258912641316444920c),(32790,269503657,6,0x14a941614a651a15430ad3a554991ae041a302589126411124c5920c),(32790,2148551849,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148601001,6,0x13264c8349438306931622a4488383530e444920c),(32790,2149059753,22,0x44851a4d890604ac10b0e3234b068e2431306),(32790,2150632617,6,0x4c9906952624c8262c45489108890d483130e),(32790,2152729769,6,0x13264e98a293820e0d18522441e388890d483130e),(32790,2182089897,6,0x4c9906952624c8262c45489108890d483130e),(32790,2215644329,6,0x4c9906952624c8262c45489108890d483130e),(32790,2416970921,6,0x4c9906952624c8262c45489108890d483130e),(32790,1139881,12,0x10a34fb706fc9cdd6f0ac3821c993b4cb915624d8bb7064c9cd6230b93064411a2d4aa12225f9e7e5df9d36bc59f64699132c49206),(32790,1598633,6,0x52a4c2428108449198e043838e0c9820693164831112),(32790,3171497,6,0x14a941a4c263838e041834258912641316444920c),(32790,5268649,21,0x419ed69c4b745910343110624dc9bf365e8d76e5c9bf36f4c9d3f46ceeaa786cccbef0f1c9031488305ce93526579f566c5899326928b0b0e0ca06093120218935e7c5a112c4c91),(32790,34628777,6,0x52a54984c7021c1c30c48904830d134c59112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(32790,68183209,12,0x428d464d8587045797273c08c221c9d36bc59fd73c30976254cd0308449164419132c49206),(32790,269509801,12,0x428d46c58b72d78b3f9e046136c4a8832844d0304591064699132c49206),(32790,2148557993,6,0x14a941a4c263838e041834258912641316444920c),(32790,2148607145,6,0x13e64c8349438306931622a4488382d30e444920c),(32790,2149065897,22,0x44851a4d890604ac10b0e3234bc58e2431306),(32790,2150638761,6,0x4f9906952624c8262c454891088924182d30e),(32790,2152735913,6,0x13274c9ea293820e0d1852245883c71112483130e),(32790,2182096041,22,0x44851adbb36c8d3226bc58e2431306),(32790,2215650473,6,0x4f9906952624c8262c454891088924182d30e),(32790,2416977065,6,0x4f9906952624c8262c45489108890b4c3920c),(32790,2148615337,11,0x1364c193375748c2b0e3930c4a9d32444240c32659566e41852650914818629102578d),(32790,2149074089,6,0x52a4c2428108449198e043838e0c982069316444920c),(32790,2150646953,6,0x52a54984c7071c08306989126411124c5920c),(32790,2152744105,17,0x1264af16369449b275c08c220ed8582161c5a746b72ec4a8c441a81824c48312665089),(32790,2182104233,6,0x52a54984c7021c1c30c4890344d20c4c59112),(32790,2215658665,6,0x14a941613e8d0aa1854882aa4cad3a3662910a468b3025891204d316444920c),(32790,2416985257,6,0x52a54a0b0a3328550c2b4ea91635c082ae0c9812c4890344d3164831112),(32790,1076521,6,0x13e952a5da6861624485b32ecd9a267d3164449307),(32790,2148543785,6,0x4f4c1d30e),(32790,2148551977,6,0x13e95282c28b59d5430975a74aa932604b1224c8262c8890d4831307),(32790,2148558121,6,0x14a94fa5da6861624485b32ecd8b344d3164449307),(32790,1141801,6,0x4fa5499d762548f73b585f9e2e9065b32ecd9a2698b22247d307),(32790,1600553,6,0x13e952612140842258992331c087071c193040d262c90622247d307),(32790,3173417,6,0x52a50693098e0e381060d09624499044493164831307),(32790,5270569,29,0x46890aff8f0f85e1c3d468b2204ea91a3460db6469c9b126483522dc9952e4862f3e1e7d3b5db49e1344df9b4449f9e4831f973e98386),(32790,34630697,6,0x13e952b6ecd9a267d3164449307),(32790,68185129,6,0x13e95261068aa9a185b972b6dc9b3224c3122409a62c90622247d307),(32790,269511721,6,0x13e952a5da6861624485b32ecd9a267d3164449307),(32790,2148559913,6,0x52a54984c7021c1c7064c31224120c344d3164449307),(32790,2148609065,6,0x4f4c1d30e),(32790,2149067817,6,0x4f4c1d30e),(32790,2150640681,6,0x4f4c1d30e),(32790,2152737833,6,0x4f4c1d30e),(32790,2182097961,6,0x4f4c1d30e),(32790,2215652393,6,0x4f4c1d30e),(32790,2416978985,6,0x4f4c1d30e),(32790,2148617257,7,0x11214683264cdd481f0b930e4dd52e7589532208d1dd51f0b72e5509112c8d32265892f1a31306),(32790,2149076009,6,0x4fa54984850210892331c087071c193040d262c8890d4831307),(32790,2150648873,6,0x4fa54a9416131c1c5221499302589120689a62c3520c4449307),(32790,2152746025,6,0x13e0c9a4c49b12065452a581a461c1d2309d7070d3132c4a93a4e0d312640c0823468d16b3aa8612eb4e9526414995221091128890d4831307),(32790,2182106153,6,0x13e952a50584c5221c1c302589120689a62c353074831112),(32790,2215660585,6,0x13e95282c28d0aa1854882aa4cad3a604b122409a62c35307444920c),(32790,2416987177,6,0x13e95282c28d0aa184aad3aa4c9852204b1224c8262c8890d4831307),(32790,2148623401,6,0x13e95293d9646110cfb9d3c25d091136ccbb36689a62c9060b4449307),(32790,2149082153,6,0x4fa54984850210892331c087071c193040d262c9060b4449307),(32790,2150655017,6,0x4fa54a9769a185891216ccbb36689a62c9060b4449307),(32790,2152752169,6,0x4f8325452a5816461766cd13a4e0d312640c08a4c483126648d1b34684d0c240c2910acd935265091129060b4449307),(32790,2182112297,6,0x14a94fb6ecd8b344d3164449307),(32790,2215666729,6,0x13e95283da6861566c4b122409a62c9060b4449307),(32790,2416993321,6,0x14a94fa5da6861624485b32ecd8b344d3164449307),(32790,1321385,6,0x13920c442930e),(32790,1329577,6,0x4d9b3e9b326fcbbf367cea12226fdfbf06bd762549915a24e9b3d7af6d65584e1aac78baf3e3510a4c5920c),(32790,2148796841,6,0x13910a483130e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(32790,2148811177,6,0x4b9f468cba2d76550c25d69d2a6c99052650911a266d1a2cf64d0c25d59b264149942444af1a2d316483110a),(32790,1337513,6,0x4895226517041c193860d2122260a8a17b6788c279c1c706989920608d1617b6790c279c1c7068c1052650911221316483110a),(32790,1386665,6,0x13920c442930e),(32790,1845417,6,0x13920c442930e),(32790,5515433,6,0x13920c442930e),(32790,34875561,6,0x13920c442930e),(32790,68429993,6,0x13910a483130e),(32790,2148804777,6,0x13920c442930e),(32790,1394857,13,0x17efdfbb12b262c1960c39069b126454893278d978906428bdb3c4613d79c1a7878e262ce4c9810885110cb462d127579f),(32790,1853609,9,0x1468b06b65b550c2fcf9b2f3e6796a18463d387d68d3a608159f32158b6ecd9a6042418149030c5220fa91a65091),(32790,3426473,29,0x4f8906428a15db97624dc1c20604262c885110cb462d12366c98319b164818899194d99342444bf2efcf3f36bc69f),(32790,5523625,6,0x4d99367d198f4e153e7549942444099105450b6ed89336e0d313240c111132fca917dd1b3068f1c5a7548812bcf8d483110a),(32790,34883753,6,0x4f837efd63c5d69d1321450aedcbb12ac4990302108922366cc99369b326fcdbf2e7441c42444af1a7d316442920c),(32790,68438185,6,0x13664d9f4663d3854f9d526509110264415142f3e3ce0e313240c11117efd62e7969d52204af3e35316483110a),(32790,269764777,29,0x13e24190a286b6118589520604262c885110cb462d12364c19b19b164818611334d99342444bf3cfcdbf2ebc69f),(32790,2148812969,6,0x48992a45198e0e10424549930686899b05450aedcbb12ac49b13240c111b326d160e0c1042454993a7148d122120c4c5910a),(32790,2148862121,6,0x13910a483130e),(32790,2149320873,6,0x13910a483130e),(32790,2150893737,6,0x13910a483130e),(32790,2152990889,6,0x13910a483130e),(32790,2182351017,6,0x13910a483130e),(32790,2215905449,6,0x13910a483130e),(32790,2417232041,6,0x13920c442930e),(32790,2148876457,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2149335209,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2153005225,6,0x12e7ca52206899b3148812bc68b483110a),(32790,2182365353,11,0x10a4aa10ac48a9b314881290622141978d),(32790,2215919785,11,0x112149542158914326cc52204a4181978d),(32790,1337641,6,0x13ebd766d5f9d36c4895276aa9dac269f9b7e78ba62c90622147d307),(32790,2148804905,6,0x4f4c1d30e),(32790,2148813097,7,0x448d09b2c50f856307c2f8e1a3d466a11354e916e55b932e28b0c5e35306),(32790,1402921,6,0x13ebd766d5f9d36c4895276b69dac269f9b7e78ba62c90622147d307),(32790,1861673,6,0x4faf05accb5534ae134fcf087a71f9b7a64e8990a2831206189910844912b6b69dac269f9b7e78ba62c7d20c4429307),(32790,5531689,6,0x13e0c85142bceb9184bb12ac499030208ca9132f3e3c70c1aa3468aa9a185b972a4c8293221091127d20c4429307),(32790,34891817,6,0x13ebd766d5f9d36c4895276b69dac269f9b7e78ba62c90622147d307),(32790,68446249,6,0x13ebd76acdf9b3ac4895277369dcc271f9d7e78ba21498b24187d307),(32790,2148821033,23,0x468d0a251d73bf0916e55b931828b07da73f0a62c98386),(32790,2148870185,6,0x4f4c1d30e),(32790,2149328937,6,0x4f4c1d30e),(32790,2152998953,6,0x4f4c1d30e),(32790,2182359081,6,0x4f4c1d30e),(32790,2215913513,6,0x4f4c1d30e),(32790,2148878377,6,0x4f91228d16bb4eae12eb4e9526a4c9842444c1515ebb12a4f69c8c25cc11522440d48313164429307),(32790,2149337129,7,0x428d137587c3268b0906082122260cdaa748a81221b952ebc68c2c29306),(32790,2150909993,6,0x4f834644a9945c103868c29104d4991321450aedcbb12640c0842248a62c35307442920c),(32790,2153007145,6,0x4f912a45198e0e10424549930684c15142bb72ec4ab126c4c903045489103520c4429307),(32790,2182367273,21,0x11a146dd61f0b72e585079f0646149185890104665d38b4ea910246a41898b221498386),(32790,2215921705,23,0x11a2428d466d53a844916e55b932c2978d181e7ccfb69f09cdaa9f0881a983d63c885241898b06),(32790,2417248297,6,0x4f8321450af3ae4612ec499030208d1a3eaa8612a414995a7548842444a62c3520c4429307),(16777238,33622505,26,0x5cb890a0c84e853a2479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(16777238,268503529,27,0x5884e893a146a0b922e4499),(16777238,100665833,9,0x50b145a153852254b952d409c2c89165a34e951932e51b932f79dc33cfad1e38f342c4ceb42ac090d4830a383841091),(16777238,301992425,27,0x58a50a95a897205615c3861e6850b0a62449d1b4edabf3afcb9f3c885322c55814644d811244213a14e891a),(16777238,100729321,12,0x152a5cb8eb06619f53ac6116b87ae143a7d2f31845ad1eb44ac1c367f6c1985f9b16fc7be1cf469f3c74b15bb7b4595c37f8d1bc26db932e58ad4ab36afdc2385b932e3d089225ab4eadef09616e4cb8f442897bc6984b153ef0f3c3ab072c1a71214),(16777238,2181104105,30,0x5888f0a3c187213a24e851a),(16777238,101188073,16,0x44a972a658a1859122c758912a32e4c8372642aedcb8400440000000000637e6df973e2948b5a3c71e68598121234eb42ac08a41851c1c),(16777238,302514665,16,0x10a944b56ae79bc3bdcb617e5cf9b9c3d70e3c31a142c2a0ca892ad54b58bcde1c6f570bf2e7cd955c3cf322c3948d182c4b022c0a221449c1a),(16777238,369099241,12,0x142854a92f36d8c26d5b0a9785858bc2eb05e15a34f1d1f9b6c6137bb05e1dd8330af1cbc68f3f9b05e1a66db9f2e2cb31265510a4224911830b8409c3c20661543858aa35daf16ab84e9f9f3f8a97c2385f16af847fbc2b865f1697845bf3cfcdbf1e74f976458ab226885129f56e955a74fad1eb072916344c2a55db7172d84f1f9f3f8a57c2345f172f847fdc2d865f1717845bf3afcdbf1e78f97fb85b0ae3c398952cc498a42258122241214),(16777238,2248147433,12,0x54a906e54b5d430b2245968d3a258912a4285093526d4fbd3f0bc3c598931ef0e9558385ac1a8852112488b82071214),(16777238,369101033,8,0x4185126615118476149184694a9526cf9c11100000000000018df9b3c7da973abf754fc3bda7e13adcb9f1e598932ab072c1a90a0c2512652a4b75a4dc277ba53c34b67e1de9370bf3a7cd8fef5a70b3365cb312a4c6aa1c5111250305118512651a352a7615db547613c77ba93c35367e1dea570bf3a7cd8fef6ab0b3365cab22c4c7291a5092122a06281425c10),(16777238,2516582633,8,0x10614b76cc99b89330a88c23b0a48c234a54a8af36cbc26f73cbc39b67e13799e5e1a66cb8f2cc4995583960d485060b25124d2a52f76cdc2ccb9bdd33f0d6d9f84df7a9f8599b2e3cb312a4d50e1aa8594444940c144614495468cbddb3b0b32e6f74cfc35b67e137dec7e1666cb8f2ac8b135234729165092122a06281425c10),(16777238,33630569,26,0x5cb89061484e853a2479c1c),(16777238,67185001,29,0x5888f0a3c18720b922e4499),(16777238,100673897,21,0x112854a17de1e766ee9f78758932270954b909030ac2b870a64498913c59c1c2032c3420d0e14),(16777238,335554921,17,0x58a566cbb75b5b0bf2e7ce9b2cc4ab028c49b02442954afde14e13f9e14e12e9062214e4e946255c9b24c49b12065089),(16777238,34146665,26,0x5cb890a0c84e893a1479c1c),(16777238,269027689,27,0x5884e893a146a0b922e4499),(16777238,35719529,26,0x5cb890a0c84e853a2479c1c),(16777238,69273961,29,0x5888f063c28720b922e4499),(16777238,100731241,12,0x152a5cb93d387b583308f9e9c3ae1ef8f8e9e9c3ad1ef4fac1c369bb36dcfb726d8935225cf1d2c56eded16570df766db932e58ad4ab57ee11c2dc9912e5bde15c35bde12c2dc9926e58b953ef0f3c3ab072c1a71214),(16777238,302057833,10,0x14ad52b4db0561616130d74e1da1528b862e1e3a7fac1585f9d1a9c3bf1ef871faaeb6c613ad8a372acc8b73e5cf16364efdebf1e9dfd5d4709d6e548b7261cb961f4e97ddf184b17b64cfba36e8f2a1c69112),(16777238,2181106025,30,0x5888f0a3c187213a24e851a),(16777238,2415987049,27,0x5884e893a146a0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(16777238,101189993,12,0x152a5c838da4e15a3449d6244a90a142a549b7dd9bdd6570b72e7c7a214b073c3c844ac1af0e962a488b82071214),(16777238,302516585,10,0x14ad52896ae6cac2b871e18d0a163642850994a7774a385d1b68547ba3c586aa1c9062112508b82069112),(16777238,102762857,12,0x152a5c8571e74ac372c5617e5cf9d9c3d70e14799122c42850a93afbb37f7a8e13ef0e8f5835089442960e78799132c449382071214),(16777238,304089449,16,0x42a56a9698a185a142c6d891262ad4a8969dd74e1d70f7e5cf9b1838f322cc0a3226c08a21449c1a),(16777238,337643881,17,0x162959776746d6c2fcb9d3e6cb3028c49b0244295fbf1efbcba585b163c1c7979b36a7bd9987deeac238b2428307dd1a7d10a7275c9b24c49b12065089),(16777238,369101161,22,0x42a14294dd5d6309da58370eb4b184e8dd67630b70e5d20c42258952644a44e162b0f171584f7dc2d8571e1c31a14202a8d48935854cc3530ae11c3d858cc2eb06619e9c3bf1e7cf54c2d86a758c2f8f9e1c769615c33d3877a7d68f3ab070dce7630b70e5c615c18470b42a5108922c89a214c8812),(16777238,2248149353,12,0x54b9520dae938568d12c48953a42850a936a7de9f84b3c3c3d60e2af0eac1a8852112488b82071214),(16777238,2449475945,18,0x58b4ecdb226c0890a35276151d8472418e8f146459d1b22c89b2206910a),(16777238,2248212841,12,0x5ca972a41b5d630ad1a269b6c2d84dc9758330d4eb18470b954bcc6116b070d442893126844b52e44b1e2a766c9830aa7dc23859132def0961f78d3096624ca92ef8bb0ab362888b1f57de15c25509112b073c3cb06bc3a71214),(16777238,103285097,16,0x112a42b972e79dc395cb617e5cf9d9c3d70e3c299122c320c29932e5cc5e7708880080800888008637e6d3877e5cf9d5c3cf342c3948b1a284b022c09241851c1c),(16777238,338166121,17,0x58bf7e3df7d41b146c48b4b5e2d70a1c783971f26e8db62cfb93ae4d99930a4c4b366b3e7e7cf64eb7874c96c2fcb9f2c7558f36a870c1a285b028c09313241089),(16777238,369623401,9,0x50a14673cc2584f3091d876612c2787342c5520c4428a1285138409c3c20561583868caf56b3ce8f853bf1e7cf1d0fc4ebe199c123e1e2b2708f1dc143e1e2c1f08ee2b2b0af1c3c6f15b784d872ed0b342a906149f6cfab1ea87291aacd8b1512a718ab878c6dc2778c55c2b4e8d2ac8b0c44298142441091),(16777238,2248671593,12,0x54a906e636bb8568d3a258912a4285093526d4b7f7ade136f0f161ef0e9558385ac1a8852112488b82071214),(16777238,2449998185,12,0x142854a96191a2c54911854ad5ab9e6f09b5c38f16152ad54b58bcde136559163c3910a60449383441214),(16777238,2516582761,21,0x106850a32bb613c2db076179b6309e363adcca983b0ab1e3948d362f69d8c2dc397483110a64589922913de15c3c5aee13b7569d1a31a142026954892dd9bed82f0e6db184d8bce7630b70e5c616c184b0b42c5110a24c49a112c4811),(16777238,369109097,8,0x142841a346bceaa73b08e8e3cba79cf8f5950f8470f6e5c3dbbb3aca8ec239f8f3a6db973ec8b15262520c4428a12a10a9529ebc7a7a4f1f08f6e5c3bd3b6e70082800200800282637e74f5339f847ef48f8439b6e5cf9662549aa1c9060a2912a549ebc7a7a4f1f08f6e5c3bb377670088800800800888637e6cf5339f847ef48f8439d6e5cf96624caac1c330a48c29061444289211245c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(16777238,369625193,8,0x418513bc08c38364613652a549ebf73c7c2dcb871f6cfbb9f3b67e11f5c3b72e7cd962ab072c1a90a0c2512652ee9470d2da384db42a586aa1c5140c44485118512651eea4b0d4da584db42c547291a5140c24848a81425c10),(16777238,371198057,12,0x162441934b458ac3a5c5613c5989358386a2244454295597389c3f1c4e13f1ed5c9c2bcf871e5eba70ef2e4e1ef6270bf367cbae1e79916644d60d1c4a8409c342056158386a2242909112420c2a939644fc3f2c8e13f1f344fc2dcf872e3e7a70ef227e1eee470bf367c7b62e799132cb072c1a488b820a05281221214),(16777238,2516584553,9,0x58910a551a7daa4e1b5d2709d2ec8b15766d9135834724284864499328dbabf7ade1d9e6f09e2f7bade15a3ceb42c6c9b42a38694ee8430d0da184da4283111214421449946dd1a9b570d4eb784eb32ec8b15364c7291a5093820a06281421091),(16777238,33620969,26,0x5cb890a0c84e893a1479c1c),(16777238,67175401,29,0x588932e4ca2f280e166c89362e589bd2af4f8d3c38a54b93ed2c1c22cf3d3f347bd1a5521418e4db9226623c28f061c),(16777238,100664297,20,0x5885328dcb931d341c379a0e13ea85ae1e34e9e68589b42a3853024c0890a34a76109d8473c3c885126859e1d22d0ab4207120c),(16777238,335545321,22,0x42a142958626499129128e4803849d385b5b0d5e615b09d3e6edd9d615b0bf3c74fc2daf873856c2fcf3f3a7cdfd0ad8571e1c5d895624c88c7065a14202a8d8a95f085fc2d8f393a7db1728c4ab936648b226c8812),(16777238,100729577,20,0x12264c98b6fcb36bcfae3ca858f1cf0e8d382a65c990ae6ca11876201c2d4895ac5db163c4950a1c746b8382120c),(16777238,335610601,8,0x42893a54c9cf9b163cbcf8d163e8d1b2a900e1388070bc40384f6e40384f9d665cdb22c549c2891861488c2d0b15854230b22cc4a932238a4a573e8e7097848bb267cdddb3673b61c2cc991367e69d1e90a2c1a2d60e184a6445b3e8eb09b848bd2a7cedbb366deb5c3858952644e9f966c79444486aa16a87281829c19),(16777238,369099497,8,0x4289468ce7880709e388070ec40384f0ed88070976458a93c21230912942a5494af384bc26ed855c39db0e12f34e8f5834596624caac1c45214184a844a54a62dd613709dae14f0eb5c384bcb363c6aa165989526a871422889281829c10),(16777238,33622889,26,0x5cb890a0c84e853a2479c1c),(16777238,67177321,20,0x58b932e4ca3da60e1ef50709726e4d8e3cf4fbd2a35c913a66cddbab67426958453c3cbc70f3e35a1522f0eb8327120c),(16777238,268503913,27,0x58854a95a78a070c4beb87b62e5170c1c79d9f2c4c54ab546ab32e4de541c3b3c0e12feaa0e17e5df8f3ed5a146c5cb153c3910a24e4eb9226613a14e891a),(16777238,100666217,20,0x1628dcb93214c4cd070ea68384bae1e3450e3c75a1626d0ab024c0890a34a75509d8472214f0f126859e1d22d0ab4207120c),(16777238,301992809,18,0x58a35275509d8472418508ba3cc8b32266a544a369dda6d5070bf2e78f9b2ac89ac1a3073234c0a30224110a),(16777238,335547241,25,0x50a1468f698386fbca8384f3b3ee4e9bef6070b3365d9162a4d20c4428a12a5526615438476109b846b93a90614625510a24c49b93645c10),(16777238,33637225,30,0x5888f0a3c187213a24e851a),(16777238,67191657,12,0x5cb152d301c2f46957244c9db366ed6a95a9b1265ca92bc58fac1af0f1b22e0cbc3a71214),(16777238,100680553,20,0x58a37265c7cf260e17e5cf9e1a75a1626d0ab024c0890a34abfd84384feb84384ba214f0f126859e1d22d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(16777238,335561577,25,0x142851a37df1eed30709fbef8f3b3ee4e9bd99070b53accd97483110a2ac8b13284a9548544b0d7c217f0b63c7cb6784384ba4185110a24e4eb936c4ab12645c10),(16777238,34145129,26,0x5cb890a0c84e893a1479c1c),(16777238,67699561,20,0x5cb132e4cbfa9a0e12f5e3975e1d78b5c287bd2af4f8d3ce4d8e7244c9db376144dc235a1522e0cbc3a7120c),(16777238,269026153,10,0x58b54ad55c5507095aad8bb42a51c9d3c59c913666cdbb33a644ae1470b52a5068fad942b612c90a0c3a7dd1e543950b22e8db83269112),(16777238,37815145,30,0x5888f063c287213a14e891a),(16777238,71369577,12,0x162e54b96bc0e17a7cf3d1a55c913a66cddbbf690e13eb073c3c5560d22f0eb83271214),(16777238,100729705,29,0x449972630103858341c2b878ad98070b62c88512d61630b52a4469e1cf0e14a952e42615070d796ac5bf367d3879ab468f22d8bb2264ae601c3742c6123387ae1c8890a3c54b3c3890a0c),(16777238,2181104489,30,0x5888f0a3c187213a24e851a),(16777238,335610729,25,0x51a7c2a0e17274dd3b7c160e117c320e17a74fa2144a968a8385a142dc660e125ef00e13ee4e9b2e5784c1c3c260e1a9b280e129c620e12bdf00e13e5d10a645895f9fc1a0e11a5f8ac1c23dd8b7275d9f364ebd3af57885fc2d8f142c48fdfb7763af0e3458fa50b89e1c2dc38a2dc670e1247cbb93ac4ab936c4991),(16777238,2214658921,20,0x132c4cb946e3ca0387b4c1c2d8b963d6c5b9364de957244e8d323aeadb345b44dc359992665c9bc3c44d8f1af0eb832d0b342a7120c),(16777238,101188457,16,0x42a8c8b30284a25cb9326574e1f5341c25da16685550b5c3c70d3c7581129531401c2c489548506222429c1c),(16777238,302515049,18,0x16224ab552562583845ae1e54f322c3863022c0a10a93975f8f7ed74ec27578d5e2c397fbb3b09f746c78e747920c28c8b32206910a),(16777238,336069481,16,0x1668d988eb60e1b55070bf2e7e68f773db1c1c21d60e16b47bd3e3461d6850a9ba90a2650ad872ba1c27b2856c2b8f0e1828b312ac0a302445c19),(16777238,104858473,12,0x152a5cb8f9e741c2b06ae1e3ad541c2f46bf2e7cf1d6244a90a15284eb614b08f787910a583989324b06bc3a548b82071214),(16777238,339739497,10,0x112858a4c49992345a1570658112052851c9007093af3c2be12f4eaf308f84e9bb75c2de137661757c3f6b0e17e78f9dce11f0ab1e6d50e165c3b12ac499170648242831112),(16777238,369099625,12,0x50a1521612c35e1615c36c2c617a34e9f8581f087ce1630972cc49954428911e10070d1e15070f138386df0583845e6d8384db73e1cbb22c559134428942a5c42b61e27870f10ad86e85ec279b9f0e5f8856c2b8f0e6254b3126298122241214),(16777238,2248147817,20,0x58a371edc79d0709e1a75a1626d0ab024c0890a34a76109d8472214f0f126859e1d22d0ab4207120c),(16777238,2483028841,25,0x142851a339f1eed3070faa8385c9d37dec0e1666cb8e2ac8b13483110a284a954958425e1170a8961c213b0b63c587393ae4da4185110a24c4ab12645c10),(16777238,100731497,12,0x588552e54b93d3879a3d60d3a559136c5cf1624b07281422556a162b096787911214b072c1071214),(16777238,302058089,8,0x44854ad52996abbcd8f843ad7e75f8f3e6da151ad8b965438f13152ad5a79b230ec71185f8f3f58bb62c78d8e442891494b07281431c1a),(16777238,335612521,10,0x16264c88b68a668385c9b26f4ab92276bd7aed0a96271cbaf0ebcf8f28386d050386884ac246b7d42d84b2c1ab8f2e1e392141866644a346cd67930709e6859a973a549dd5b3c26e15e1c79fd61470eb0a9875ca1c2589d52e769342cc49b52ed4e9522506aa1ce0ca81821112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(16777238,369101417,8,0x10a24c9d3b6788c2d8b1e1e36a201c35424612238a50a9527a76e5c3db0ab873b61c25e69d1e598932ab072c1a45214184a844994a957b6b7584dc276784dc2fce8f367d3c268f861747c27579f1e1f59e1c2dc3972cc4a931aa871422889281829c10),(16777238,100745833,12,0x162a548572e4fb6a2f08b4e1db173d3479d58359132458aa81422fddbf1eb5fb5b4b09b4429b9324dcb072e547d4ad5bef52c2dc9922e56f163eb06bc3cf0eac1071214),(16777238,335626857,25,0x122542ab46a322c4cbab54b070985838568d3a3dae6a8384bbb26e4e9b2a90a1216329d1a54e7ce683846c71edc3b93a6db9f2c54bb3989880e14cd070ea98385a957a7ce941b4260e1185eb281c2ec59b268890aa72a455485060b442895f8f6eeaf1a2c38f95dc25e1174af44a27870b70efc78c6c50f16444851f2ee4eb936c4ab12645c08),(16777238,369115753,8,0x10a251508070d74c8070cf3480708d9c80708f762cd9f20707087d88070972ac8b13c21230912942a54af7bd855c33ea84bc22df8f3a78fa7b611f08f0f9cf0e16e1cb96624caac1a45214184a844a54abdeee14f0cfae13708d7e3cd9e3e9eb847c23c3eb3c385b872e5989526a859422889281829c10),(16777238,101253737,8,0x11265c85b244616c5891e5428714b952154b93d3879a3d60d3ad8b952458f2c1c90a281431c1c),(16777238,302580329,8,0x42b56a656d9b846cb1e7950e36a85a8182a55a9512d6c91185b163c5160c1c6c5a21449c1a),(16777238,336134761,20,0x48996262dbfa9a0e12ee48bd2ae4dbd3e76fdfd6b070977245e953ab8f2f3f2cd8f44486aa166470a853a54c9cf9b163cbcf8d163d2201c30a446123f1c4616c78b0e25316cfa30a26e122f4a9f3b6ecd1ae1470917a54e9f966c7a2243550b5438538322120c),(16777238,104923753,12,0x58a97254eb5e2f09e16b074d1e7560d2aa0508953e7fd40f8439fbada308f7879112583453c3ab072c1071214),(16777238,339804777,10,0x58893262d50d070bd2ae489dfab9f0ae3cbc38f542c70d29474a01c2572a01c24e9d10af87ea21c3442f613c7dc9d2ee4db12ac49919f78fae1eb06aa16b8f0e485061989327ce78d1f09e0f66de55c384991966c7b8323550e542ca281821112),(16777238,369164905,10,0x4c89316b068386160dc244ed73b1857871e3550b283a8601c3442c61233e8607c21d60d5c3d50b1c90a0c89327f068f843f1583878ae1c24659b1e3550b28a87281821112),(16777238,2248213097,8,0x10a644b9b3c4616c58f141d72e5af3b84f2c1c7560d485061298a87281829c1c),(16777238,2483094121,29,0x16214498f5d201c2d48951d3a54e9de2309e5e1c58f38d230d9391857875e2c78e1a5255ae97845cd1eb072c1a3094c893e73c68f84f07b36eb85dc2c4a93232cd8f288892a163550e503050895d960e1174fb4c1c24d11214e4db810e4899),(16777238,369623657,10,0x58404070cc98b6ba70fa9a0e12e76b9c1c2bc38f6859a15542c70d294200e14850644a99510e12cc4a8c6050890a112652851370d70a3847b42a586aa1ca859422e08281821112),(16777238,373293673,10,0x58894200e1af4423e10f3c2be1a211f0dd443847872ff510e15c787312ac499119328ccc8d070e55838478d542c9b42a398114830a10894294c854370d70a98478d542d89526a871128e08281821112),(16777238,2516583017,22,0x42b113ea16c3750f613d7971e1c31a14211285298b6174dc277bae1c32cd8f1aa85b12a4c894704150e503040ab1461204c35252b85b2f09bf6d870cd3a3d60d165560e198424614830a11644d10a10c8812),(16777238,33653225,26,0x5cb890a0c84e893a1479c1c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(16777238,100696553,16,0x112a41b93568d3a258912a320cc8532e5167ad69e12ed0b4b364ceb42a3948b14344b024c08a41851c1c),(16777238,100761833,12,0x1624cabada308a58384ac1a724dcb975a5e13cb071d16b06ac38a05281221214),(16777238,369131753,9,0x162442952a8b5b552f0e76ab84d97645a69d2ac898e52345a4284864499328b3ad3370eb5a784e97685a59b26d0a8e522c694ae8430db4218548d1690a0c44485108512551a2bb64cec3b567613758b9e6458a931ca46a9165093820a06281421091),(16777238,33655145,26,0x5cb890a0c84e853a2479c1c),(16777238,268536169,27,0x5884e893a146a0b922e4499),(16777238,100698473,12,0x54a9720cd5a3449d6244a90a142a54befacae13f1db872eb072214b06a112f0f3c3a598932a488b82071214),(16777238,302025065,12,0x50a162a322c68911854ad4e5c38f16150655ab5b2709b644d60d1c2581144289383441214),(16777238,34177385,26,0x5cb890a0c84e893a1479c1c),(16777238,269058409,27,0x5884e853a246a0b912e4899),(16777238,100761961,12,0x54a972e5b3b186e9d8c2b072d12353878edc3973c74b15a976ac76e1cb9f2d7ab476e1cb9fd16570c76e1cb962ab072c1af0f3c3a71214),(16777238,2181136745,30,0x5888f0a3c187213a24e851a),(16777238,101220713,7,0x278952a546e58a90a951b962ae081c1962e5cdb51f09e3ac09342cc08b42a428ea88f848b42ad081c4830a17),(16777238,302547305,10,0x52a512d4e5c38f0c6850b10a1429495baa26e13ae8d8d542d50e7479a152c906211244a382069112),(16777238,369131881,19,0x106850a33b6798c27976cc1d84f0e2a9062214c8b14250b8ad3c32cdf7c278559b16299122026a4dd5d6309d5bab06e13a3520c28c4aa112c4811),(16777238,2248180073,12,0x50a152a49579b65e1362d10a624cabc3ab06a11270911b9520cd5a344b12254eb83841214),(16777238,100763753,8,0x44b9320eb49b85a9522a448d3a520c2a952e5cbad9f0a70eb071e5835a973a598932a488a814a04a42831c1c),(16777238,302090345,8,0x10a52e896b69cec29c3d62e6db16287960c1c4a65aba93709e44486aa1ca06281229c1a),(16777238,369133673,13,0x449162151995d3878e71a3e178d1f09ed5d1f09d6e7c3971cd0b136854530248489013056eb49b85a953a45c105224414b12ab5cb1584b4e3c8890a583921420b040c),(16777238,101285993,12,0x58932aeb68c22960e42444ac1a724dcb975a5e13cb071d16b06ac38a05281221214),(16777238,302612585,8,0x10a4daadb3709b1aa85a818a048a95055ca38b230ac1838d9152245a21449c1a),(16777238,369197161,11,0x106448935ae616c25a71e54386a4288890c15095f199785993364950a1046655b58570959a7521418a46a122a4409),(16777238,2248245353,8,0x41852ddb3266d5e6d9785993362c94c543940c14466291aa06281425c1c),(16777238,369655913,13,0x16244a522c4c4ad95cb612d38f2c1c3244caedeb5c7c21cbf75cf87bac7c21cfcb363948b6859a1542444a4185111214422415baa26e16a54e9128b062912e0808),(16777238,2516615273,11,0x419122c49adf5cb612d38f2a1c35214444880c15095e6d97859933649c105428411b132afb6ab84acd3a90a0c523509120a4409),(16777238,167838185,26,0x5cb890a0c84e893a1479c1c),(16777238,402719209,9,0x51b3628c26759d1e6a51b962e299122668e95953e6da5c79112183a58f14a45b834e4ea91a65091),(16777238,234881513,20,0x1628b3b9320dcdb54f09e1234e9768589b42ac093022428cd5b4a75871b8472214f0f12685878d4225e1d22d0ab4207120c),(16777238,436208105,10,0x14a944b54ae4d0c2c48939c3d70e3c31a142c42850994a752ad64f0eb59f85b9f2e4da15542c7ba3c586aa1c9062112508b82069112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(16777238,503316713,19,0x5883099a68098664cad74f0df5a784fb42cd0acb1ea458e1a5284d0c290a0c2e2991212c48908352160a1185916253294fad33f0eb59f84b8fdd3370ef5a7847b72e7d50b2c3550e44485241851895231214ca33eb4cfc3b567e12e3f74cec3bd69e11edcb9f522d9162a3948d2484894503140a12e0808),(16777238,167840105,26,0x5cb890a0c84e853a2479c1c),(16777238,402721129,9,0x58a3668c26759d1e6e59a942e299122674a9a85499d2badcfb72a58b93152ad4d89576795c3eecae13e56b176c58a0faad76795c3eecae13ed8b172a90a2e1e30f0e44289393aa46b83465091),(16777238,234883433,12,0x54a972a5c836a04e15a3449e6448b1d6244a90a142a54cd6570d32ec49ac1cf0f2c1af0e962a488b82071214),(16777238,436210025,10,0x52a5069339d3430b428dc3972c258912642850a53294ea564f0c76e1cb8f7478b0d543920c62549a112508b82069112),(16777238,167846249,26,0x5cb89061484e893a1479c1c),(16777238,201400681,29,0x5882e44b9226623c18f0a1c),(16777238,402727273,25,0x41a52b3a4bc22d10a24c4991954a95a6755b956c50b9e2d2c7b93a4d11214a45a12225c1a),(16777238,234889577,12,0x54b9520d4b90ae40cc2b870a3cc891612c48953a42850a953dcd5c34cb9678758932a488b82071214),(16777238,436216169,10,0x52a5069339d3430b428dc3972c258912642850a54a756b27863b70e5c7ba3c5950e62549a418a85a112508b82069112),(16777238,469770601,9,0x1468d9a2cdd4d0c2dcfb72c5d9122675a142a42850a346558aa787ddacc25d20c1ca45a21574fb93a4da162a509382065091),(16777238,234946921,12,0x152e54b93d387b5d6308f9e9c3ac1cb478d9e9c3be1cfc7bd1a7ff9d8c2dc3df1edc9b624d48b73e5cf163a567cd9cf944e17f3f87c7c21cb8b1424fddbf7a3b70e58b95ab523b70e58bf0fab863b70e5ca9f1ef0f2c1cf0eac1a71214),(16777238,436273513,10,0x52b5499b0b278663099b86e613c23c6d74e1d70f7c7c724185108962548c4b9e630ae1c31b956c51b9f2e4cf169f3a7d6fb85b096485068c3f260c4bd5a3af0e5cff15ad878d6bc25da152c538babc23088d96247aa16e8f2a1c69112),(16777238,2315321705,30,0x5884e893a146a23c28f061c),(16777238,2550202729,9,0x51b3628c26759d1e6a51b962e299122668e95953e6da5c79112183a58f14a45b834e4ea91a65091),(16777238,235405673,16,0x44a972a658a1859122c758912a32e4c8372642ade770d74e1df973ea458a5a3c71e68598121234eb42ac08a41851c1c),(16777238,436732265,18,0x162a5a95120cac552f0e369784eae1ea468b123071e2ac8b3028c0890a939749838587612236b50ec359c4e1b2b3b08d2a84889aa73b0af0ebcfaf1a2c78e4831d1e28c8b32206910a),(16777238,236978537,12,0x152e54b90ae74cc305e74ac372c5617e5cfdd497845b126456891b387ae1c28f322458e90a142a66b2385e1ea65d9132c488b82071214),(16777238,438305129,10,0x52a5069629a185a142c258912642850a52694ead64f0c76e1cb8f7478b2a1c3520c542d08926508b82069112),(16777238,471859561,25,0x1069449b9e06e11a52a4b562efe6fad84fcacee2f08b5c38f0f2c90a0c72769974428931264685099466d6a27876ad4c25c7b93ac8b13522c7291a9061444289212225c10),(16777238,503316841,19,0x106850a32984cec3b309e13c3a654c27847291a2f69d8c2dc397483110a6458a9425099f15a7866709998462a1cac7a91a2cb8a6448809a94a149613370eac2784e8d994b09e11aa870bd67630b70e5c516c18530b22c4920c28c4aa112c4811),(16777238,2382365033,12,0x152a5ca9720daea18568d12799122c758912a42850a953dcd5c2f0ed32ec49962a488b82071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(16777238,2583691625,10,0x52a512d52793430b1224e70f5c38f0c6850b10a1426529d4ab593c3f6b5e12e4da15542c7ba3c586aa1c9062112508b82069112),(16777238,503318633,12,0x589106949aeb143e10f9ce561cca1f0e7715847b73e1cbb12ab070d2cc49a22444542a32abaa48f843e7393873247c39da4e11edcf872ec8b2c1a38ab2264a8d2d28430962b426861268890a4244490830aa549e9c3e739f873547c39da3e13a1c7d32e598932ab072c1a488b820a05281221214),(16777238,503324777,19,0x106c42675a64e19942666118a870b2e29912212a144a3626761dac4f09edac3b0d63c5d9162a50938203948b502940c1026c54854a756b27847cf4e1eead3c23cf4e8edc38f6c78b96543950b15828461645910a2490614625442112c4811),(16777238,2650800233,19,0x5883099a68098664c9d74f0d698f843b42cd0acb1ea458e1a5284d0c290a0c2e2991212c48908352160a1185916253294fae73f08fdd31f0b72e1d50b2c3550e44485241851895231214ca33eb9cfc23f74c7c2dcb87522d9162a3948d2484894503140a12e0808),(16777238,33625513,6,0x14aa3838693164851112),(16777238,67179945,6,0x152b59b2848897874f38328891c4c59214),(16777238,100668841,6,0x54a8e0e104c59214),(16777238,335549865,18,0x1123578d787363c7db1768559132c51106),(16777238,100734121,6,0x54ad4ab54838dd46112c48952e4e70f4c39c083c8891c4c59214),(16777238,335615145,6,0x14aa56acf930e3cdcf972a4d2144449316),(16777238,369104041,18,0x1123578d787363c7db1768559132c51106),(16777238,33627433,6,0x14aa3838693164851112),(16777238,67181865,6,0x152b59b2844917874f38328891c4c59214),(16777238,268508457,6,0x14ab59b284491746cf383290a1a4c59112),(16777238,100670761,6,0x54a8e0e104c59214),(16777238,301997353,6,0x52a4e0d104c59112),(16777238,335551785,6,0x15ab5d3bd84bce1e7931648511124c39307),(16777238,33641769,6,0x14aa3838693164851112),(16777238,67196201,6,0x152b59b2848897874f38328891c4c59214),(16777238,100685097,6,0x54a8e0e104c59214),(16777238,335566121,18,0x448d193d7bcd8f1f68559131e1db172c51106),(16777238,34149673,6,0x152938348891c4c59214),(16777238,67704105,6,0x152b59b2848897874f38328891c4c59214),(16777238,269030697,6,0x14ab59b284889746cf383290a1a4c59112),(16777238,37819689,6,0x4f9f3e934bc2a448d167ed5c7070d4e3d1cb8f48511124c39307),(16777238,71374121,25,0x5c8d1ae424ef1c3e150e1f0b72a7cbdd5e3579f1e48f0e0e9031482e48b91275c1c),(16777238,100734249,22,0x10a2468cc1c3e16c787362e1da1c2849306),(16777238,2181109033,6,0x14aa3838693164851112),(16777238,335615273,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,2214663465,6,0x152b59b2848897874f38328891c4c59214),(16777238,101193001,6,0x54a8e0e104c59214),(16777238,302519593,6,0x52a4e0d104449316),(16777238,336074025,6,0x56ad74ef612e7931648511124c39307),(16777238,104863017,6,0x50b951f5c9ef469d3e5670f3ce0e10444930e4c1d214),(16777238,339744041,6,0x1420d1a3a648612a4c4d7b39cebe1365d895624d08922987260ee0c904851112),(16777238,369104169,14,0x10a246f983b0b63c598102849306),(16777238,2248152361,6,0x54a8e0e104c59214),(16777238,2483033385,6,0x567c7931648511124c39307),(16777238,100736041,6,0x152b52a93d30e6e7ca938e3d3072e8891c4851316),(16777238,302062633,6,0x14ab52a93d30e6e7ca938e3d3072e90a1a4449316),(16777238,335617065,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,369105961,6,0x15ab5d3bd84bce1e7931648511124c39307),(16777238,100750377,6,0x54ad5a954c5e570bc3adcfb122549973c8891c4851316),(16777238,335631401,6,0x15ab52a8f9b9f2a4cba60e793164851112),(16777238,369120297,18,0x448d193d7bcd8f1f68559131e1db172c51106),(16777238,101258281,6,0x152a56ad3ee9cdc23530e7874f471e5d3072a8891c4851316),(16777238,302584873,7,0x468512327b4d9c3e136bcf8f6c7991a6c5cb142439306),(16777238,336139305,6,0x56ad74ef612e793164c393074851112),(16777238,104928297,6,0x4f9f3d6d47a55e9c3aa448d167ee57cae9f093fae9f09f7020e4e3d1cb8f44492144c39307),(16777238,339809321,7,0x10a2465c9de387c291c3e16e4cf973d26cdb5d185488332cda1222578d5e2c78e2849306),(16777238,369169449,22,0x42891a37c70f85b1e1cd8b872849306),(16777238,2248217641,6,0x54ad5ae9dec25d3079c3d30e3c8891c4851316)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(16777238,2483098665,6,0x159f261c793164851112),(16777238,369628201,6,0x56ad74ef612e7931648511124c39307),(16777238,373298217,6,0x1420d7933ae5e1171c797625589323474a10c2572a10c24d09112987260ee04104851112),(16777238,2516587561,6,0x567c7931648511124c39307),(16777238,34669993,6,0x4ca498b38347130e444920c),(16777238,68224425,25,0x17235cbb19f163e7960d1c9030c82e48b91275c1c),(16777238,101713321,6,0x4ca498b38207130e444920c),(16777238,303039913,6,0x52a4e081a4c59112),(16777238,336594345,6,0x1329528366756f2184f4b1e6d48b12c489370648262c8890d483130e),(16777238,370148521,6,0x4ca498b38202130e444920c),(16777238,34671913,6,0x4ca498b38347130e444920c),(16777238,68226345,29,0x5882e48b9126624c9d793167a7c7bc3c3530e0cf061c),(16777238,269552937,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101715241,6,0x4ca498b38207130e444920c),(16777238,303041833,6,0x52a4e081a4c59112),(16777238,336596265,6,0x14a65283667d17a54fa60eb479d12c48931ae0c904c5930e4831112),(16777238,34678057,6,0x4ca498b38347130e4831112),(16777238,68232489,29,0x5882e48b9126624ead1cb8f7879316444930e4c1dc190cf061c),(16777238,269559081,27,0x1620b922e4499854af3b3e9873a3c4d3160ce891a),(16777238,101721385,6,0x4ca498b38207130e4831112),(16777238,303047977,6,0x52a4e081a4c59112),(16777238,336602409,6,0x14a941a366cde7c7ab409c2ec59f3a6ca8962449b832413164c393074831112),(16777238,34686249,6,0x52b932e52af5de953fb4ef617e7cba60ee8d933a34f3838693164831112),(16777238,68240681,27,0x162cd942444c4a55a8c19f1c7a60ef46892acc8bf3e5de1e26889262c19e0c3a720b922e4499),(16777238,269567273,27,0x58854a4cf963c4bb16e8f3b3e4d3164c1c33a246a0b922e4499),(16777238,101729577,6,0x52b8fa65caef4abf2e7469f3ce0e104c5920c4c1d112),(16777238,303056169,6,0x52a4e081a4c59112),(16777238,336610601,7,0x428d62251ae9f0307c2bc68f3fae78612ec4ab93ae4da1124591318659102c49306),(16777238,101778729,6,0x4c994a74ff78370bc3a7cf56e2e9f09e8e5c7a60e4c6a62c8891c4c3920c),(16777238,2182153513,6,0x4ca498b38347130e444920c),(16777238,336659753,6,0x4ca53ab472e3df4f78d2f0a9122ee9dec23cf9e2635316444930e4831307),(16777238,2215707945,6,0x1326529d5a3971f66ca12225e1d3ce0c931a7130e48313164449307),(16777238,102237481,6,0x4ca498b2224e081c4c3920c),(16777238,303564073,18,0x46b0c88323459106),(16777238,337118505,6,0x14a641b35ea976254e91b33d48b5a3cea122253071ae0c904c591124c3920c),(16777238,103810345,6,0x4ca498b38207130e444920c),(16777238,305136937,6,0x52a4e081a4c59112),(16777238,338691369,6,0x52994a0d99e983cb1ea459b12c48931ae0c904c5930e4831112),(16777238,105907497,6,0x13284ca53ebc72e3d6fb39b847bd3a7d895263508922e081c4c39307444920c),(16777238,307234089,6,0x1327d2697854891706952afdce9e1766cf9a62549d762558932046ab52a848ad3aa45898e5c7a2243530e4831307),(16777238,340788521,6,0x13273e9ef1a5e1522459f3d4a8586264893835d895624c8d95a7509112e0c908e5c78d444930e4831307),(16777238,370148649,6,0x14a652833eb9d0c23d48b4c1c4b1224c6904c5930e4831112),(16777238,2249196841,6,0x4ca498b38207130e444920c),(16777238,2450523433,6,0x52a4e081a4c59112),(16777238,2484077865,6,0x1327568e5c7be3c98b22243530e4831307),(16777238,370150441,6,0x4ca498b38202130e444920c),(16777238,370156585,6,0x4ca498b38202130e4831112),(16777238,370164777,6,0x14a44ca53fb4d0c3f56861ade4309e367eb9d0c23c9a9163509112e04104c59307444920c),(16777238,2517632041,6,0x4ca498b38202130e444920c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24)
end Cert26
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
  ids32790.map (fun h => (32790,h)) ++ (ids16777238.map (fun h => (16777238,h)) ++ ([]))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([32790, 16777238] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact False.elim ((by decide : 1 ∉ ([32790, 16777238] : List Nat)) subd)
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 9 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 129 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 2147483649 ∉ ([32790, 16777238] : List Nat)) subd)
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 22 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 8201 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 268435465 ∉ ([32790, 16777238] : List Nat)) subd)
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : 278 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 105 ∉ ([32790, 16777238] : List Nat)) subd)
    · refine ⟨_,_,_,work32790,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work16777238,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · exact False.elim ((by decide : 134217750 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 24585 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 2105353 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 268443657 ∉ ([32790, 16777238] : List Nat)) subd)
    · exact False.elim ((by decide : 2415919113 ∉ ([32790, 16777238] : List Nat)) subd)
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([32790, 16777238] : List Nat)) (hd : D ∈ charts (count u x))
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    ∃ D H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨sh,col,top⟩ := atChart u x hu hx lo hi D E hE db
  obtain ⟨ids,ts,refs,cert,sub⟩ := dispatch _ (by omega) D hd subd
  obtain ⟨l,h,inl⟩ := menuMem _ _ _ ⟨lo,hi⟩ sh col top
  obtain ⟨H,hl,F,adj,fix,hit⟩ := resolve _ _ _ _ _ cert l h
  refine ⟨D,H,sub H hl,F.trans E,fun i j => ?_,fun i => ?_⟩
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
end Q6TwoAxis.Pair26
namespace Cert26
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
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
set_option maxHeartbeats 1500000 in
theorem reject (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ labels26) (G : N ≃ W)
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
    refine ⟨r,Classical.byContradiction fun no => ?_⟩
    have zero := Cert26.sound v S g.bd one g.degree (g.reject no) 28 _ _ code
      (Cert26.up fit g.bd i (i+32) ha hb)
    exact Nat.zero_ne_one (zero.symm.trans (eq_of_beq proof))

end Q6TwoAxis.Pair26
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
end Q6TwoAxis.Pair26
end
open Q6TwoAxis Q6TwoAxis.Pair26
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj link fr
  obtain ⟨D,sub,p,E,lo,hi,hd,hE,db⟩ := fr
  have hx : ordered 27 z := ⟨inj,link⟩
  let y : Pair26.X := fun i j => z i (p j)
  have hy : ordered 27 y := by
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
  obtain ⟨D',H,lab,G,hG,hm⟩ := cover 27 y rfl hy lo hi D sub hd E hE db
  let x := y
  obtain ⟨r,m,s,e⟩ := reject 27 x rfl hy D' H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  refine ⟨t,ht.bd,ht.inj,ht.link,fun a => ?_⟩
  change m = host at s
  subst m
  have u : host.testBit (t a) = true ↔ present (physical x G r) (t a) := ⟨e.1 _,e.2 _⟩
  change host.testBit (t a) = true ↔ _
  rw [u,present,decide_eq_true_eq]
  change (∃ i, t (z i) = t a) ↔ _
  simp only [ht.inj.eq_iff]
