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
def b0 : List Entry := [(134217750,34081257,26,0x5fbf7ef42bcc8b1254287445eb072c1a31bb42cd0a94385c79d84e853a2479d9f),(134217750,2148010473,24,0x5b84e893a146a0b922e4499),(134217750,100665833,12,0x54a9529e58a1849b224598912a427af1f368faa9384aa12226afaa9f84abf2e3e9546b350892255f9724f8b3f1e79d933f42a4f5e3de9f2a46c107861e1e3ab072c1a71214),(134217750,2181040617,10,0x14a95aa56a2308158570e787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,101188073,20,0x4c997efdbbe9370a9122cf1d972e8383179c6e1aafcb9eacfcbbf3c75a166854822248488a12ec59fb6bc5af3e3c70da34b0491c249a1622d0ab4207120c)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(134217750,2181562857,24,0x16e14ab4e2a322cc0a1088f0a2c1870f0e254a0d48969e1e187189560508ab1241112142e13a24e851a),(134217750,2248147433,28,0x44a34b0491c2cc992685908922d0ab420524c1853673c3c76a54dd53f0ef69f84efb99f85a9d2e58ad8606080f254ac4d7874c10444958f14ec991172a151b139e1e304093b26ac78b9ebc7ab162909112b072c1a90a0c),(134217750,34089193,30,0x5b954aad26840a572afcebf2e59112153c73f1e7e13a24e851a),(134217750,67643625,29,0x16e74eadbdeb612c8890c14fcf4f1cfcbbf1e7e0b922e4499),(134217750,2148018409,24,0x5b84e893a146a0b922e4499),(134217750,100673769,12,0x152a54a796286126c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2181048553,20,0x4c990a7dac183f0b02062a3c8c2e8c1a1e4950a1c228d2aedcbb32649a1622d0ab4207120c),(134217750,2214602985,20,0x4c990a7d4791870a8fc262a3c8c2c0c101e4950a1c228d2aedcbb32649a1622d0ab4207120c),(134217750,101189865,12,0x54a9532c50c2c89166244a90932a8289c22960e12b06ac1071214),(134217750,302516457,30,0x5b953652c103278d1d4aad26840a572af8716444853f3afcbbf1e7e13a24e851a),(134217750,2181564649,10,0x52b54ad44a1b630a810f0e0c3cd0a16304265ca1df08612071214747862a1ce8c2a1069112),(134217750,2416445673,24,0x5b84e893a146a0b922e4499),(134217750,102762729,12,0x152a42a7962861274eddc7e75f9e3e5d89322299122c424caa0a2708a583909112b06ac1071214),(134217750,2183137513,10,0x52a506d44a4d0b1490314083025891204e9d29126e3a3cb0e0d485063a304150842248bb2669112),(134217750,2216691945,10,0x53b74989032460d1b312634385240c5020c101349890ae5999742248bb324d112),(134217750,369101033,23,0x5ba34e0cda33af54ec23910a2090a0cba344b72c48acdf6f3708d42248bf3cfcebf1e7e0c2993225fd6f770b52a76fae3cb4e8f28386d06120c10485064c543948d503040a12ecfb324cc893),(134217750,2248149225,12,0x152a54a796286126c89166244a90932a8289c22960e12b06ac1071214),(134217750,2449475817,22,0x42a56a930894308615020618685189120789d3a54f85d0c2e8c176255a142045d93342adb226c8d12),(134217750,2248155369,12,0x152a54a796286126c89166244a9095268289c226941a54ef5d0c37d0be130ac7972cc4a9120ec9ab122d11214b072c1071214),(134217750,2516582633,11,0x418522228a06181028224ca58386d4a937774bc2d4b9ddcf230e0c1f84c7b99f85a9d2e3cb15b0c0c10583960d1090a0c254a4cca54ef5d0c3430be1305cb312a90a0c543958f1a415084448511854664aa34ef5d0c3430be1305d9162aac78e48506291a4148824848ab1425d93),(134217750,34089321,24,0x5bb56910a24e2a7ac2b84ad26859812284223c18f0a1c7e753877e3df973c7e13a14e891a),(134217750,67643753,9,0x16ecd1b2e18549c2d0a1030fcf3d38fcb953a7efdfbf1ee5c4830a50a2d0a94b040e39301c79e2ee4ebb3e65091),(134217750,2148018537,24,0x5b84e893a146a0b922e4499),(134217750,100673897,16,0x44a9529e58a1849b224598912b62fd5ab4bef56c259812624cb91ba54fbc3af0f2c1c60e0c994615d7a75d9f14c8913a4c49b02445a16685472418d0e14),(134217750,2181048681,10,0x14a95aa56a2206158570e787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,2214603113,17,0x5bb2e2cc47831e143a70c3120cc913a552e7185384e2418e4e946255c9824c48312665089),(134217750,34146665,24,0x38b76ad22242a23c28f061e3e7213a24e851a),(134217750,2148075881,24,0x5b84e893a146a0b922e4499),(134217750,100731241,12,0x54b952e5be31570b122dcb937e7cf163a55c18b17e6ce60a2708a1357d615c255f971eec99f787960e787560d3071214),(134217750,2181106025,24,0xe2dda88f0a3c187ad447851e0c3c88512267213a14e891a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(134217750,36178281,24,0x5b854ad6ec1585f977c39f1c3c5854ab4e2a3028c8b107e3df1c3c3910a247e13a14e891a),(134217750,69732713,24,0x5bb36509112e2a6ec2d84b566049a16284223c28f061c4e1df977e79f8f3a7e0b922e4499),(134217750,2150107497,24,0x5b84e893a146a0b922e4499),(134217750,101189993,12,0x54a9532c50c2c89166244a909f3d3d46e59b957e74b873ebefdcd9f84f5ad9f84e87abef6ae12afcbbf3cfce9f1eb072c1a71214),(134217750,302516585,30,0x5b9f36154a8d589120552147c5892e1430755af49a106c48b14ba546bf3a9c3bf2efc79f84e853a24ecf9a),(134217750,2181564777,10,0x52a512d5cd958570e3c31a142c42e4c4830a50a4d0b14b040e3a3ce8c2a1c69112),(134217750,2416445801,24,0x5b84e893a146a0b922e4499),(134217750,102762857,23,0x5b830a852a0e0c3438d8f162911862c21871409c2b069c3032f6d8bd84f3438d0b1420284b322cc913b97121419367d29c885126e583a428b070cba34e3f3afcf3f1eec99f),(134217750,2183137641,10,0x14a95aa58ac861898b0861787061e6850b186244813a74ae5c4830a3a3d60e3a30408bb2669112),(134217750,2216692073,17,0x5ba572a2428326cdf783f08f5839214197469c726110a24e4eb120664d9716622c18f0a1d38618901ac4cb3244d089),(134217750,369101161,23,0x5ba34e0fb39386e8d12dc3b72c48acdf693708d42248bf1efcf3f3a7e0c28941c18b176fecf3184f0dd5d6309d30d0b342a40a5061532610c25b1610c254c10485060a12ecfb324cc893),(134217750,2248149353,16,0x112a54a796286126c89166244ad8ab07d549c224ad2f9b5b096624d81262548bc3cb073c3ab0698383264ca306155edd4f09db9decf613ddeaee13a5c50964489d2624d81222d0b342a386a418d0e14),(134217750,2449475945,16,0x5b830a944b4f205615c38f0c6850b0a64484b1224e158746053224ec99a),(134217750,101196137,12,0x152a54cb1430b224598912a42fdbbd7e1548edc39564409172cac50b1f2ab7cb1584b222429d8b3f5285ff78bb08f2374f95b041e187874f2c1c71214),(134217750,2181570921,24,0x5b852ad38a8c8b30284223c28b061c3c38952835295a88f061e2c7189560508ab1241112142e13a24e851a),(134217750,2215125353,9,0x16ee5c4830a51ba56c1038e4eb930668c2a352259b2f0e981871a146458a9220ac529322d091),(134217750,2248155497,21,0x44a9529e58a1849b224598912176850a9f70b616a5cb3126488d820f0c3c3cb071d383265ca573679dc27510aac5c9342c79c18684072418d0e14),(134217750,2248212841,20,0x4c9972e4b976de754c3c64ee12dc62f616858aa224848931426fa4dc2a448b96b852d12bc58f3c75c181c36c4c9b37e609c2ac5891e3a74ef582b0ab16287fb6318470d7879e1d30d0b342a7120c),(134217750,103285097,12,0x54a90adb6b8fce97cae2b0ae1c78fdecae7b09e767d58f543858a6448b109f3dd8b3f6e141a97ed751c276fb62ef0e9e2d61818204492b14ac48b93eda4e112ec5bf3afcf1f1eb072c1a71214),(134217750,2183659881,10,0x5bb54a944b573cc617870c0c68508163cac7aa1cac48b997121419429342c52c1038e8c3a3ca872a1669112),(134217750,2217214313,9,0x5bb93120c29425d0f784b0b42c507a2144ac1038e4eb930a4699b2f68c2b3118147830c122070ea91aac529322d091),(134217750,369623401,11,0x418512a54bf7eff16bb8568d1e78ef13978638f6e1cb962a326f183b84ef1853846a41851c18b0c0c10257e7cfa5e1f0871a7958f5439112144615f9f3ea747c21c71d563d48d24848ab1425d9f),(134217750,2248671593,28,0x1127cf4f066f7c0f85e183a4614eef81f0bc307892122ac5092e1c5af92d9e4e1121e0c2a95379cfc35c3c76e1cb962b6181820488ab14ac48b1eb072c1a328d2c124709242248b42cd0ab42090614)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(134217750,2449998185,10,0x5b834ad44b573cc613ca870c6050c1022ac48ba1424cba5f708e16854b3a3c3d50e1a9061442248d820e8c2a1669112),(134217750,2250244457,28,0x44a5460ca97f1c4e1fac3b08df78db0bc3af0c1e1e3999712ec593c12470b3264510a24d0b3420524c1853673c3c76a7dc23870611c2638b91c2f0c1e2d61818203c952b135e1d3041112563c53b26445ca8546c4e7878c1024ec9ab1e2e79e513847ab162909112b072c1a90a0c),(134217750,2516582761,11,0x418512a54f78570f0e9786d9ddc23f8a4bc2b478d3bc6e3e10fc673e16e1cb962a3267185584771853846a41851c18b0c0c10254ac52894e6bd3b3b0be1a581f0871a5d895563d50e185981430411121446151b1462539cf8f4ec2f86a607c21c717645958f52346156050c1024848ab1425d93),(134217750,34105449,30,0x5ba9edeae12b72657a4d0836245bdbdec2d0b15106120c295df16ba54e270efc7bf3afcb9f84e853a24ecf9a),(134217750,2148034665,24,0x5b84e893a146a0b922e4499),(134217750,100690025,23,0x5b830a851a4d0b154830a20513866343890614211285c7a75a156870828305140c10284b324cc893b97120c29edf3e1393c3bf1efcf3f3aec99f),(134217750,2181064809,24,0x16e0caa0a2708a8512d6d83d84f322c5191024a052818204d26649890224e13a14e891a),(134217750,36186217,30,0x5b950aa7bb5f84a3e2c4875299eef76118f871644485270efcbbf1f74e3f3a7e13a24e851a),(134217750,69740649,29,0x16e65ee9d84754ddd5b096485064efaf3b08eadf6eb612c90a2c1c30e270efcbbf1efcf1f82e48b912ecf99),(134217750,2150115433,24,0x5b84e893a146a0b922e4499),(134217750,38283369,12,0x54a90585081385408312a52c1c2110a64689096244a90956ad3c3c628719218483a306911214b072c1071214),(134217750,2152212585,24,0x5b84e853a246a0b922e4499),(134217750,101197929,12,0x54a9532c50c2c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,302524521,30,0x5bab5e93420d89162974abf3a9c3bf1efcb9f84e893a14ecf9a),(134217750,2181572713,10,0x52b54ad44a1b630a810f0e0c3cd0a16304265ca1df08612071214747862a1ce8c2a1069112),(134217750,336078953,29,0x16e74eacd8b222490a0c155bebcec290614bc5873f3c9c3bf1efcb9f82e44b922ecf99),(134217750,2215127145,9,0x51a312cd0d93854083031a142a42e4c4830a51f7be3090ba54e393ae4c291065091),(134217750,2416453737,24,0x5b84e893a146a0b922e4499),(134217750,102770793,23,0x16e14189329342cd081c9949a166840e2a1c20a50a10270904851408182453322cc913b9712141974e3f3afc7bf3cec99f),(134217750,2183145577,12,0x54a90ae7b431854087468c3d3a299122c4255db5438750c240d3c307511214b072c1071214),(134217750,2216700009,29,0xf6dd988f0a3c1862cc47831e1430844b120cc91126720b912e4899),(134217750,104867945,23,0x16e14199128b42ad08143941810906121419126516855a1038a8714503040914cc933224ee5c485064e9df7a561582060abc38e3f3cfcebf1eec99f),(134217750,2185242729,17,0x5b854a45cfb84309c747950e485063a3041508152145458712141821d18644110a246a93120ecd33244d089),(134217750,2218797161,9,0x51a30ace5413854083029912204e9d1912ae393ab0e0e48506393041488442893b2665091),(134217750,369109097,16,0x41a70b8409c34304e1316141810ecf8a27469dbbafce9f2ec8b34285510a644c909b74e97dead85f9e6850b3f3a5ea322cc0a123ec4aa112c4991),(134217750,2248157289,12,0x152a54a796286126c89166244a909542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2449483881,10,0x14a941b54304e15020c096244813a74a4708198550e485063a30a842112408bb2669112),(134217750,2483038313,10,0x14edd26240c918365eb12a748d1b34304e15020c1042444bb324d112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(134217750,369625193,29,0x4483abade16a548bd75b270dfb5d6f08f6a5da10105665fbfabade16a54b9e1cb47a9103509112520bd937ed75bc23da976240415957de6cac27911214b072d1eb040d236bade15a344a4283277dd9d84756fbb5b096485063f3c9c3bf2efc79f),(134217750,2449999977,10,0x52b54a250db18540818d0a163042650ef843090485062a1ce8c2a1069112),(134217750,106956905,12,0x1520d3cb143093a76ee3f3cfce9f2e8853226484dba771f9e7e74bdcb8fcf1d606091f422589322424caa0a2708a583909112b06ac1071214),(134217750,2187331689,10,0x52a506d4498d0e1490314083025891204e9d29126e3a3cb0e0d485063a304150842248bb2669112),(134217750,371198057,23,0x16e0c2893265fa5b62f6120d8b1e8ebc38f1c3662a1ca468829431a10c241214502060a12cc8b3244e6cda73bef4ec23910a248488919746bf3afcf3f1eec99f),(134217750,2250246249,12,0x152a42a7962861274e4b681585b60ac26160e1bc368615060421125d89322299122c424caa0a2708a583909112b06ac1071214),(134217750,2451572841,22,0x42a56a9698a185a14624481e274e953e34430ba305da142045d93342adb226c8d12),(134217750,2485127273,9,0x53a34647bc2185214523461072614884429c9d324acbdb332f758c23968f30a442d1834ebb324d091),(134217750,2516584553,24,0x106160db185810664c95289436c6150206302841c44ef0630945030431204d112144615189436c6150206302841c44ef0630945030432204c953ee8630a8104d1121484889),(134217750,2248171625,11,0x10614890e3dc18c2f0e9c48518103032aa48c352a312a4161c4850608254e95f3af8589520a84179e1d58f4448511854e8df3af8591620a44179e1d58f24848ab1425d93),(134217750,2250252393,12,0x54a90ae7b4318540830f4e8a6448b109576870ea18483c307511214b072c1071214),(134217750,2252349545,28,0x1128d285265afdcf1f0871ea87332e2053b164f0491c2cc99242248b42ad081495260d2a6def5c7c21cbb12aac79022ec98ba0a270ab162511214b072c1090a0c),(134217750,2516590697,16,0x41b70b8409c34304e131614181029912270a553be75f0c4be75f0b22c31a142a5e7871cac7b226494885628589b70a9d2893ae661bcc1f087563d50e18d0a162ea840aa8c8b302849e9d62545a112c4991),(134217750,34081513,26,0x17efdfbd0af322c4950a1d11bb42cd0a949ab068c385c79d84e893a1479d9f),(134217750,67635945,12,0x54a9532401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,2148010729,26,0x10ac28b0b0e0c10e8c32204ac5999442861485062a1c4483a30a84222429d99),(134217750,100666089,12,0x54a9529e2803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,2181040873,12,0x152a54a78a00e126c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2214595305,12,0x54a9529e4803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,101188329,12,0x54a9531401c2c89166244a9095438a10c241112583641814b042c1c71214),(134217750,2181563113,12,0x54a9531401c2c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2215117545,12,0x152a54c90070b224598912a42550614428612241112583641814b042c1c71214),(134217750,2248147689,12,0x54a9529e2803849b224598912a42550e2843090444a41814b042c1c71214),(134217750,34081641,24,0x5bb56910a24e2a356244ad26859812284223c18f0a1c7e753877e5df8f3c7e13a14e891a),(134217750,67636073,12,0x54a9532401c2c89166244a909f7eeb4fc2787d9bb66a7d0b184b3c3c618902a45d993f3ea7d6ad85f972cf4abc3c7e68f3ab06ac1c71214),(134217750,2148010857,24,0x5ba9531541c25485c993169a103858341c2c08125c2878d1c7920c294a8faa8385a142a49c1038e4eb9226613a14e891a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(134217750,100666217,12,0x152a54a78a00e126c89166244a909f3d3d46e59b957e74b87764cfdfbad3f09eabedaae12afcbbf3c7e69d1eb06ac1c71214),(134217750,2181041001,18,0x16e8d49d5427611c9063a3c5191622c883a306ad4ab4e2a3c28719163c38c3220c8d33224d10a),(134217750,2214595433,25,0x14e8d1a752c383070bb22cd0a15204a954b9c610e138906393a5189572609312045d93),(134217750,101188457,20,0x13262dbf6ce34bc2a850b3cbabfc71b84b270ea858a7e5de957e78f9db6bc5af3e3c68ea34a1491c249a1622d0ab4207120c),(134217750,2181563241,12,0x54a9531401c2c89166244a909529d8b356ad3c307ab4fad63f08f542cb3a3c6911214b06ac1c71214),(134217750,2215117673,20,0x13262d74d070d1e0d070b93040ceb09b848d16841e996a44a9db7727341c2e4898a35da1620e48bd2a763975e1ccaf163c68ea34b0852c249a1622d0ab4207120c),(134217750,2248147817,21,0x44a9529e2803849b22459891213e7a7a5e963e144289372c5c3bb262ed541c3edb0e1223e7ceadf5ab612c8890a78785cd1e7560d5838e0c9972851b9b3c0e13cccbb22c4c9352275c18684072418d0e14),(134217750,34089577,10,0x52b54a24850206342858c10997eea0fc23dd9f747862a1ce8c2a1069112),(134217750,67644009,12,0x152a54c90070b224598912a42550a102b090444a41814b042c1c71214),(134217750,2148018793,18,0x5bb52aa604038520c28e0e382021c913066cd8516161c182191022e8c3b326910a),(134217750,100674153,12,0x54a9529e2803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,2181048937,12,0x152a54a78a00e126c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2214603369,12,0x54a9529e4803849b224598912a42550a102b090444a41814b042c1c71214),(134217750,34097769,12,0x152a54c50070b224598912a42542a8c8b3220e8c12356a8714218481a444a41814b06ac1071214),(134217750,67652201,21,0x44a9532401c2c8916624485fb77d53c1c23d891325ecd9a21630b120608bb327edbd32f4f9d5835608383294ca92230a214209342cd082418d0e14),(134217750,2148026985,10,0x16ed52a0a070b81041c913066cd8b1f428616850e3a3c4150822e8c3b3269112),(134217750,100682345,31,0x14e8d3a353d541c271f9d7e799166850a97204a953a5f42b617e79a142cc4a972152a44a979f1e3831b972c5642810906503052a322cc4ab0284110a2445d93),(134217750,2181057129,10,0x53a54ae4c4830a3a30a845e38e8f163446952896a4281060634285883b344d112),(134217750,2214611561,25,0x14e8d1894ea7080385c18385d91618d0a154428812a5524281090614625510a72609312045d93),(134217750,34146921,24,0x16ed5a444853898b46ca583940a18226ad1af061c7e753877e5df8f3c7e13a24e851a),(134217750,67701353,13,0x449931442a8d230d4c1185c993a48c2a142072daf7f65cdc278bd75e1df973e3edbd32f4f9d6859a153852a549572c3d327641814b04162ab072428b0e0c),(134217750,2148076137,10,0x16ed52b5571541c256ab62ed0ab43851c9d3c59c913066cccb15a8856c25921438e8f0c543950822e8c3b3269112),(134217750,100731497,20,0x13264c5153046130a850e1a228d7857eeec6838469ebdc6a0e178615081cf0f1d14cc917767c9d2aeecfb32e4e1491c2cc99222d0b342a7120c),(134217750,2181106281,10,0x14a9d299442b61485062a10e8f16543889aa56ad3898a8728182223428f061c3c60b3b344d112),(134217750,2214660713,20,0x1326289909b608c35100e17244cd4403859912648698542840ea345d99275f5857c25eb597861e1d3cc4cb324ccb9322d0b342a7120c),(134217750,36178537,30,0x16e7cd94b042e143072d95edc6e114b070c1a9c3bf1efcebf2e7e13a24e851a),(134217750,69732969,12,0x54a90b2a10c320c30ca143091506040a6448b109542840ac241112906052c1cb06ac1071214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(134217750,2150107753,18,0x16ed4aa98100e14830a3838e08087244c19b3621448c22191022e8c3b326910a),(134217750,38275689,30,0x5b9f3652c10b850c1cb655cf1b8561c14b070c1afcea70efc7bf2e7e13a14e891a),(134217750,71830121,12,0x152a59c5507099b36ed541c2fcbbf1ef469f318a00e17260c9d6244a909542840ac241112583641814b042c1c71214),(134217750,2152204905,10,0x16ed5298e0e4818e04107244c19b362c650a185a14384150822e8c3b3269112),(134217750,101190249,12,0x54a9531401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,302516841,30,0x16e6cf94b042e143862daa90a5d2ab070c1a9c3bf2efc7bf3a7e13a24e851a),(134217750,2181565033,10,0x52a512d485020c0c6850b109943ba10c24121418a843a3ce8c2a1c69112),(134217750,336071273,29,0x10adce5df5a76158352141839f8f7e78fc85022870803848242831c98767dc91324add66d3af0e4830a164e1df977e3df9e3f438401c241c98767dc91328890a),(134217750,2215119465,12,0x54a9532401c2c89166244a909542840ac241112583641814b042c1c71214),(134217750,2416446057,26,0x10acd85151916485060864408ba304acd899442861485062a1c4150822e8c222429d99),(134217750,102763113,12,0x152a42614428612320c30e2143091506040a6448b109542840ac241112906052c1cb06ac1071214),(134217750,2183137897,26,0x42a74a6510a18521418a872a10e8c10222a8d4c21470946459d1822c88221449d93),(134217750,2216692329,28,0x112951a2ecc93c214b0b3264510a24d0b342052550a102b090906111214b042c1c90a0c),(134217750,104860265,12,0x152a53a76ee3f3cfce9f2e4b1401c2c89136244a909542840ac241112583641814b042c1c71214),(134217750,2185235049,12,0x54a94f1401c24edb234c89926244a90956a8714218481a444a41814b042c1c71214),(134217750,2218789481,17,0x5ba5530852c25189572609312066a42b10b0a613166c6b0918441dbb8426e11af0e98382920c665ca312ac483324c4c93),(134217750,369101417,22,0x10a9d2a76fe856c2fcf1f2ec4ab428408d0a2d0a94c90070b42842fd4bfac2ee13a518956240f332e45d9f262a8dba913d855c36c2b617e79e8d3a31b972bf610e16c78a1f22c882214c8992),(134217750,2248149609,20,0x4c98a2154c1185810246150a103a8d26d2470b32649a1622d0ab4207120c),(134217750,2449476201,18,0x5bb4e25304038560c1c20c3220cc893a35242810906146459d1822c8832266910a),(134217750,2483030633,25,0x53a3469c4e10070faa8385c9d3031a142ec8b104428a92a55242810e4c24185110a24c4ab12045d93),(134217750,101196393,12,0x152a54c50070b224598912a42550e2843090444a41814b042c1c71214),(134217750,2181571177,12,0x54a9531401c2c89166244a90956a8714218481a444a41814b042c1c71214),(134217750,2215125609,12,0x54a9532401c2c89166244a9095418510a184890444a41814b042c1c71214),(134217750,2248155753,12,0x54a9529e2803849b224598912a42550e2843090444a41814b042c1c71214),(134217750,101204585,12,0x54a9531401c2c89166244a90950afdf7878edfbb7f6b5ec2d8b172af0c1e9a747bb3e485d0e2843090444a41814b06ac1071214),(134217750,2181579369,8,0x10ad4ab4faa3220d8a1688f0a2c1870f0b30a2a322090a2c3831d18344adaa16a8d0a),(134217750,2215133801,12,0x152a54c90070b224598912a42542b166cdb0bb858953a44859a21630b02045e1d30ecc9217418510a184890444a41814b06ac1071214),(134217750,2248163945,12,0x54a9529e2803849b224598912a42542a352a5ef61570bc3af0c362e78b1523529f0803868541c2f0e982ec4895645883b26485d0e2843090444a41814b06ac1071214),(134217750,101253737,15,0x5b950a54e7118560c104978d5e1c756cab5b096444853f3cfcebf2e7e157bf5efc49ab468c3a55b143c5a3979532eac3934e8c10bc72f1a1c93b3eac50b),(134217750,2181628521,8,0x5b852a25ad92230b62c78a2c183892a142e14a50e8c2c183893b16a851a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(134217750,2215182953,8,0x1114429939e1e38da4461a922308b488070b922ec5b83867e388c2d8f343858712316e6587060e2a1c6550b1452a549f0a76ef1785b173c4950a177655b59f8453b166669d1eb06962ab072428b0e0c),(134217750,2248213097,13,0x11264c50c1016138d230b6c11858201c2cc8931f5304611648c2a143842db7e9a0e1f6137091273bd78dc27978e562858f9132956fb8d7097268892a163855810f0c3c3c75a166854e149572e5d43d84f1d485161c906052c1cb040c),(134217750,103285353,12,0x54a90b1401c39510e1ca1430a8302088a6448b1095438a10c241112906052c1cb06ac1071214),(134217750,2183660137,10,0x5b99418510a184890485062a1ce8c2a106ad4c543a40c30a842a342d112),(134217750,2217214569,12,0x54a90b2a10c320c30ca143091542d41810299122c42550614428612241112906052c1cb06ac1071214),(134217750,105382505,20,0x4c98a2642612230b02048698542840ea376144dc2366ad1bf428e17e79f971eec59fd614709d22d0ab4207120c),(134217750,2185757289,24,0x16e14a95130488c2c0814583040e253150e9031508142e13a24e851a),(134217750,2219311721,13,0x449931442c12230b02048c2a14384515b0a26e1f61370991fac28e17264e916855a10385255c9061f1e5871214444852c1cb040c),(134217750,369623657,12,0x4a950afdae9784edf5c7a69d1eecf92583470ba1c508612088948302a5429f7eeb5ec27a69d1eecf92173eeb6bc23d50b14b072c1a21214),(134217750,2248671849,12,0x54a9531401c2c89166244a9095438a10c241112583641814b042c1c71214),(134217750,2449998441,8,0x42956a544c18230b0205160c1c605a894b070c7461d8b344adaa16a8d0a),(134217750,2483552873,17,0x5b856145985d2309d583521418230858c262a322cc4ab030c0a102532c510a1852142120c0c5439112542050ba933d84dc2378848c22120c28c4ab93ac483930ec599),(134217750,2250244713,12,0x54a9098510a1848c830c38850c24550b506040a6448b1095438a10c241112906052c1cb06ac1071214),(134217750,2252341865,13,0x449931442c18230b02048c2a1438451f61370fdac385e1e7860e916855a10385255c4851f1e5872418444852c1cb040c),(134217750,2516583017,13,0x445b6fd341c3ec26e1224e57a6918442f1cac50b1f74ad1a2e840e1753070eae8384bb42c2991220ec593d6177091a34a54ab080708e10885126859d8b6a5c9b420d48953a52550e28430904851112906052c1cb040c),(134217750,34085097,30,0x16e6d56bbc8ae1285509112b655f71b8454f1c246bf3afcbbf1e7e13a24e851a),(134217750,2148014313,24,0x5b84e893a146a0b922e4499),(134217750,100669673,23,0x16e8d3833970e44284b72c48acd5a3508922fcf3f3afc79f830a830a24430942120c4f5e3d50e523440a12ecfb324cc893),(134217750,2181044457,10,0x14a941b5214083025891204e9d2a6dd7404c2d0a162ec4aaa10e8c1042248bb2669112),(134217750,101191913,15,0x16e4d5ded5709542444caadbdcb612c8890a5e386bf3cfcebf2e7e0c2932978e1aa30204c340a30206041222ecfab14ac48b),(134217750,2181566697,10,0x5b934185122184a10746109154384aa106ad49be8370ab1e34c2a10a8d2b122d112),(134217750,2248151273,9,0x16e14a96be8ef69f84ab32ec880e1ea4688254185122184a1090627af1ea87291a21112144e14aa34ef5cec2c8b17203958f523548824ec9ab142d091),(134217750,34085225,10,0x5aa54ad5bb8a130be1c7cf342858818bf7af38b0985a14b040e161eecfba3ce8c2a1c69112),(134217750,2148014441,24,0x5b84e893a146a0b922e4499),(134217750,100669801,9,0x53a34edd1a9eaa26138fceb22cd0a153e5c812bf7e6ad1a747c2a1469342c54a30a99202612d8a02612a62eeb23b84eb438d0b342a5080a6648bbb3e4d091),(134217750,2181044585,18,0x16ea51c24470dc6a75a1c6a5caba30844917478a322cc881ab569c547850e186440f322cc8d33224d10a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(134217750,101192041,11,0x418552a54bf7f82c4c3c5a2611ef46bc3078edf6c79a9d2e70b15c24470e122585a162b40c14a8c4ad838c0c30284094fbf7526e13c3558f54385119f7eda8ec27472b1ea46ab1425d9f),(134217750,2181566825,10,0x5b834ad52a96a6ad1af0eab1ea871e38598956050c1022ac48b97064d0a57488e16855a1c2c52e404c3c5d2612960e101a447d061c48861284109112e8c2a1ce8f2a1669112),(134217750,2248151401,11,0x14e0d1a34ea589db3c2613d51c2611ca4698385da146458815563d10a124a152a54ea589baba2613b49a2611aa8718385da146254816563c554a953d544c3f2c261e0b130dd689847bc30f871e7a34efb98985a9d2e58a9cc24470e122585a162b40c14a8c8b312ac0a1044289211245d93),(134217750,34093161,30,0x16e14aafede7612af8b0e254a95cb0985a1420f8716444853f3a9c3bf1efcb9f84e893a14ecf9a),(134217750,67647593,17,0x5bb3664ce5c3ab36c245b0b02050b2224a870a4e1df8f7e784187e5ce9fbf52eeb22f85a1638e4c146240bb12ae4ebb3e65089),(134217750,2148022377,24,0x5b84e893a146a0b922e4499),(134217750,100677737,18,0x5ba752a54baf4e9c2c564281140c14a8c8b312ac0a1042248ce5c39f8f7e78b9fa352fed23d85a1c3c519162aecfb32ec8833224d10a),(134217750,2181052521,10,0x14a941b5214083025891204e9d2a4b202616850b3a3ca873a304150842248bb2669112),(134217750,2214606953,17,0x5ba94a42810885127260a312ac4819b365ed46241e143860eb12ac4cb3244d089),(134217750,34150505,30,0x16e6cfaad71915c250aa122384adab8aa6e12a848891afcea70efcbbf1e7e13a14e891a),(134217750,2148079721,24,0x5b84e853a246a0b912e4899),(134217750,100735081,23,0x16e9d1833970e44284b70edcb15253568d42248bf3cfcebf1e7e0c2a99502612d448a61e289309cca893096298d13e16e1db962b20c4fbad3f08f543948d506040a12ecfb324cc893),(134217750,2181109865,18,0x5b832ad5a95531544c2564798c2f0e14523471e665d91630204b3224ea70e0984e41a34ee353ad0e172a26428108449128e8c3a3cc8b32266910a),(134217750,36182121,30,0x5b950aa6d21d84a3e38f8b121d4a7ef71b846be1c59112149c3bf1efcebf2e7e13a24e851a),(134217750,69736553,29,0x5b9d3eb36de45b0942c8890d14ba4d9906109112a840a1cfcf270efc7bf2e7e0b912e4899),(134217750,2150111337,24,0x5b84e893a146a0b912e4899),(134217750,101193833,7,0xd8e2616c7130b6b8986a64d8985912205aa62d898589120dcb152e3fb1c4c3d8e2617e5c79f91b1f0c8d8f8646d7c376475bc275a1c6c78b5e91e6f09e6871a9d6858a971fdc83e1ee41f0bf2e3cf94),(134217750,302520425,30,0x5b9b3eab5f64570942a8488e12b6aa12374a891a9c3bf2efc7bf3a7e13a24e851a),(134217750,2181568617,26,0x42a963b908c2228e1223848b42a71d1e28c8b3a30c8812a14ac343858a7680986f3438d0b1420a873a3ca843a308890a),(134217750,2416449641,24,0x5b84e893a146a0b922e4499),(134217750,102766697,23,0x16e9c19cb8722142494d5a3508922fcf3f1efce9f830a86342184848313eeb4fc23d50e523440a12ecfb324cc893),(134217750,2183141481,10,0x52a506d485020c096244813a74a92c80985d1e6850b2a10e8c1042248bb2669112),(134217750,2216695913,9,0x1468c2b3214083029912204e9d1a729bae809876917c25038e727548d2ec8b2910e4c10442893b2665091),(134217750,369105001,23,0x16e8d3833fd9cec2384dd1adc3b72c48acd5a3508922fc7bf3cfce9f830a871421848483142c10506040a12ecfb324cc893),(134217750,2248153193,10,0x53a54e9546d0130d0d8985c083071a142c5d89520844918343ba10c242418a1df086120a0c2a1ca46881352958ee423088c246309868719972c518956241089224d112),(134217750,2449479785,10,0x14a941b5214083025891204e9d2a74b8404c2d0a162ec4aba30a841042248bb2669112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(134217750,101199977,15,0x16e5c98359b5d22d84a1644488aa1c205556bec8ae12974e1542444bf3cfcbbf3a7e0c2955e4613b184c3120563975e1c728c29230b0206041222ecfab14ac48b),(134217750,2181574761,26,0x12e4aa102a14aa12a4388c2e8f0e6458a3220e8c0825428409c241d18543911254205212225d8b),(134217750,2215129193,9,0x16e550614488612841c9844485291066ccabe83b0ab1e38c2910a4cab142d091),(134217750,2248159337,11,0x41852a460c0985810303a9204c2224281140c302050952a74aa4eb8986f1c4c21ce342858bb12a4158f54395084448511852a8d3be73b097213c3ab1e3948824848ab1425d93),(134217750,101257321,15,0x16e0c2932978e1aa2edf608130b8409852204c2d8b1e38d4a172aea2461b48130b52854ed3391857875e3869810488ab14ac48b932e4dd39b8578710bc70a1b55ae322b84a1542444bf3cfcebf2eec59f),(134217750,2181632105,10,0x5b836a4d0c1b846ab1e608aa10ac48b935a8584c25af7144984e6544984b14746109112a842a1ce8f2a1669112),(134217750,2248216681,9,0x5b85532a04c25b1a04c2568913c3448a61e289309c2f9512612d8d12612a524189f6d67e11ea87291aa0c08152a5caab8daae12accbb22d34e8e1ea468844289138529751a7b247616c58b953c3958f523548824ec9ab142d091),(134217750,103288937,8,0x4197094608918581030485c9976fdb8dc2fce9f1ea870d542c511b72e55b39d857877e7870f9f75b5e11ea870a3ea46a122a4589),(134217750,2183663721,18,0x4ab52a0e08918581022a4488302e5caa12a4388c239d1e6458a2122c883a30204bb166910a),(134217750,2217218153,9,0x5b95431a10c241c984449c9d52345291066cd9b687709d5234c2910a4cab142d091),(134217750,369627241,11,0x418521c302061460c11858103020949bf73c6e13ca872b1e35508144655fb5d3b09d1cac7a91aa442b1425d9f),(134217750,2248675433,8,0x4197094778118581030485cb93736261ba46f0949c7950e1a3d112542c511970a55ad8986d91bc25269d1c487cfadb3f08f543911214a46a122a4589),(134217750,2450002025,10,0x16e0d2b54302616050c2a10408ab122e4d0e2843090746109112a842a1669112),(134217750,2250248297,9,0x5b852a5caa93c87e1b641f08728c8b332f34e8e1ea46b22020950c684309090627db59f847aa1ca4688444851385465536eb9c3e10ec8b171cac7a91a4148824ec9ab142d091),(134217750,2516586601,9,0x16e14a972a8fb6ab859972b34e8e1ea46b22020950e2843090906285820a0c084448513854652ea7b3c7612ec8b1e1cac7a91a4148824ec9ab142d091),(134217750,34113769,12,0x152a41a8c31a10c2a04186448b096244a90932ada09c2284ac10b072c1a71214),(134217750,2148042985,24,0x5b84e893a146a0b922e4499),(134217750,100698345,12,0x54a9529e58a1849b224598912a424d5b5527095424669d12b06ac1071214),(134217750,2181073129,20,0x4c98b60d2e9b85a9522754891a228d2aedcbb32649a1622d0ab4207120c),(134217750,101220585,12,0x152a41a99628616448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,2181595369,30,0x16e542947164615831489104874c9c31508562550e142e13a14e891a),(134217750,2248179945,12,0x54a906a53cb1430936448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,34113897,10,0x16a952896a72e1c786342858818bd7a834296081c2cecfba3ce8c2a1c69112),(134217750,2148043113,24,0x5b84e893a146a0b922e4499),(134217750,100698473,7,0x27b746a52d731f09228dcb3f3a45b953f46a5dd5d1f09d6871b9f28dcb106e559926644997),(134217750,2181073257,18,0x16ea4e5c39d1e4830a322cc881ab569c547850e186440f322cc8d33224d10a),(134217750,101220713,16,0x44a9532c50c2c89166244ad8bf2655651384509762d60e3ef0f2c1af0e98383264cb976ba70efcb9f3d7aba70efcb9faef3abe12efcf9e3a386b42cd0aa418d0e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(134217750,2181595497,14,0x4288ba55ac183b0b020605ba3478a54a95191620b06955871214184adaa16a8d0a),(134217750,2248180073,12,0x152a41a94f2c50c24d9122c258912a424c18552a7de9787db8bc27beb4bc2f0f1d2c56c303040952a5f5cb612c411129c7853b26445d5f6d57095424669d12b072c1a71214),(134217750,34121833,10,0x16ed5298f8e4e18f87163c7ef5f8f7debab0f85a1438dca9d0e5cb2a1ce8f3b3e69112),(134217750,67676265,28,0x112556b962b0969c7911214b072c10328d290a0450308851242248b42cd0ab42090614),(134217750,2148051049,24,0x5b84e893a146a0b922e4499),(134217750,100706409,12,0x54a9529e58a1849b224598912a42556b962b096444a71e14b072c1071214),(134217750,2181081193,12,0x54a9529aa9a185b9726c89166244a90956ab7d72d84b1a444a71e14b072c1071214),(134217750,2214635625,12,0x152a54a6aa68616e5c9b224598912a42556b962b096444a71e14b072c1071214),(134217750,34179177,10,0x5bb54a63e393863e1cfcb963c7ef5fbd132b96c231a14385cb2a1ce8f3b3e69112),(134217750,2148108393,24,0x5b84e853a246a0b912e4899),(134217750,100763753,7,0x27b746a6a88f84a372cfce916e54fd4830a64c9871a3e1d8d1f09ed4e1f0bc3c7470d393150e523440a12906146e599926e559916e7c997),(134217750,2181138537,12,0x54a90ad4e5c38f5c7461d1e342adb226c8d122c564cab682708a583a69d12b06ac1071214),(134217750,36210793,20,0x4c98b661c6918550a1c754891a2295ab4f0c1e9cb873a3c6910a24d0b34207120c),(134217750,69765225,20,0x13264c38d230a912a85081c3694e95b24461786041e5db247613c3910a24d0b34207120c),(134217750,2150140009,24,0x5b84e893a146a0b912e4899),(134217750,101222505,12,0x152a54cb1430b224598912a424caa0a2708a583a69d12b06ac1071214),(134217750,302549097,10,0x5bb54a2526840a4e18f87163c7ef5f8f32e587c290a0c5421d180e5cb2a1ce8f3b3e69112),(134217750,2181597289,10,0x14a944b56a72e1c78c0c6850b109943bb90c24121418a873a30e8f2a1069112),(134217750,2416478313,24,0x5b84e893a146a0b922e4499),(134217750,102795369,28,0x1124caa0a2708a12b042c1cb068ca5460d74e1dd9f665c493c12470b3264510a24d0b342090614),(134217750,2183170153,20,0x4c98b6974dc2754891a2295ab4f0f18913970e747843a306910a24d0b34207120c),(134217750,2216724585,9,0x51a30acc498d0e1490314083029912204e9d1915252c1c7191648506393041488442893b2665091),(134217750,369133673,31,0x14e9d7af1243831eceae1b675b0bf3c7560e583440c6850b312055387442908924463d1a5535cc7c2509372c45b950efcf3f3a5dd93),(134217750,2248181865,12,0x54a9529e58a1849b224598912a424d5b5527095424669d12b06ac1071214),(134217750,2449508457,26,0x10a8c85151916485060842248b220e8c12a74a471721852145438610746150842248a22429d93),(134217750,101228649,12,0x152a54cb1430b224598912a425566d1ee587c21cb96444a71e14b072c1071214),(134217750,2181603433,30,0x16e542947164615831489104874c9c315085439589142e13a14e891a),(134217750,2215157865,28,0x112556fae5b0969c7911214b072c10328d290a0450308851242248b42cd0ab42090614),(134217750,2248188009,12,0x54a9529e58a1849b224598912a42556fae5b096444a71e14b072c1071214),(134217750,101285993,13,0x1120add51370b52a748db9533dacdc2f4e9c14a441f522c494b9224d48352e4e5438f166a5c895767c58a5a24eb830b042c3890a0c),(134217750,2181660777,30,0x16e54294716461522560c104874c9c3150e5421589142e13a24e851a),(134217750,2248245353,12,0x152a53a76e438313aa5e19dd2f09d583960d108850b4224911c67570b1224d3878edc3972c564cabada308a583a69d12b06ac1071214),(134217750,103317609,20,0x4c98b661c6918550a1c754891a22948c184b098e12230ce5c39e1e302110a24d0b34207120c),(134217750,2183692393,30,0x16e542947164615831489104874c9c31508562550e142e13a14e891a),(134217750,2217246825,29,0x16e4c192696461542960c10446cc9a3148d522158a122e0b922e4499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(134217750,369655913,13,0x4188b759cdc29c3d52ed4a9d292655e6d72c6e18f72c3e10e74ba2245a71e14b073b3e2d6084850611b72a8383112ba10c2326574e1fdacdc2fce971cd0b342a90614208890a4244fa910a4589),(134217750,2248704105,12,0x152a41a99628616448b096244a90932aeb68c2284ac10b072c1a71214),(134217750,2450030697,14,0x42956a51c5918560c522441e172e52e747960c1025d8b344adaa16a8d0a),(134217750,2250276969,20,0x13264c38d230aa14a44881c3694a5d236388c221e183c3a8e0923848bb262d10a24d0b34207120c),(134217750,2516615273,16,0x106dc2e2b430d743184c58506040a64489c2992a8fb6ab8669d2a90a0e18a46b226494885628589b70a9d28927eb96c338f2a1c346342858baa102aa322cc0a12625508916c4991),(134217750,50858217,12,0x54a95183122c89102c56549902452c10b072c1a71214),(134217750,2164787433,9,0x51b74583224d0a10345664a902862910ecd291a65091),(134217750,117442793,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,2197817577,12,0x54a8c2a322c498912a424ca583a40a12b06ac1071214),(134217750,2264924393,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,50858345,18,0x4ab56ebd49979c6e11a906147c71f9d2a9c3bf2ef8b3f1e7cf0ea946f3b3ed0e3a3c5681128c8b32206910a),(134217750,2164787561,9,0x146dd160c89342840d1599128b420d0a943955ad06042d4aa8d8b2c3838f221448b9548506393aecd291a65091),(134217750,117442921,12,0x152a5460c89312240b159f3d3d46e59b957e74b87764cfdb5f7ed3c7c276a372cdcab3225c393abeb8ae12afcbbf3cfce9f1eb072c1a71214),(134217750,2197817705,18,0x5ba94681128c88322c6a55a8346a6d83d85a1c4830a1564404b32e799161cc8d33224d10a),(134217750,117965161,20,0x4c997efdbf29370a9122cf1d972ee52aafcbb42a41f163d46b3f2ed0b107e79e953a8892122284bb167edaf16bcf8f1c368d2a0488b420d0b342a7120c),(134217750,2198339945,28,0x449529d9a176ed4d7874f2b1eac48b933eb3c9c23c4aa166911214b072c1a32951a04493420d0b342a90614),(134217750,2264924521,12,0x54a95183224c48902c567cf4f066eae8f85a953a468c2a339e407c2788372c48aa122ac5092e1dd931726d3c9c2260c2a953dc15c385ab617878ec76e1cb962b519166254812764c8ab14ac48b1eb072c1a71214),(134217750,50866281,10,0x52a4c2d54b6f8f9c3cc4a916850b10997eea0fc23dd9f747a40918a872a1069112),(134217750,84420713,12,0x152a5460c89312240b1595260d46241895226640914b042c1c71214),(134217750,2164795497,10,0x52a4c2db13245a142c42649766640918a872a1069112),(134217750,117450857,12,0x152a30a8c8b126244a90950695462549d081584822244640914b072c1071214),(134217750,2197825641,10,0x52a4c29342c51891204e9d2994a8590c2e8f16485062a1c4150842248bb2669112),(134217750,2231380073,12,0x152a30a8c8b126244a9095260d46255890226640914b072c1071214),(134217750,117966953,12,0x54a95183224c48902c564ca90284ac10b072c1a71214),(134217750,319293545,10,0x52a4c2d5baafcebf2e7cf312a45a142c42649bf7d69d1eecfba3c3640918a872a1069112),(134217750,2198341737,12,0x54a95183122c89102c56549902452c10b072c1a71214),(134217750,2433222761,9,0x51b74583428c8910345654c903052910ecd291a65091),(134217750,119539817,12,0x54a8c29dbb8fcebf3c7cbb12645912205a4ca90284ac10b072c1a71214),(134217750,2199914601,12,0x54a8c2942a16430aa10a873a3c28d312645912205a549902452c10b072c1a71214),(134217750,2233469033,12,0x152a30b6c4cb12645912205a4ca90284ac10b072c1a71214),(134217750,385878121,9,0x14edd3a34627aaa185f9d18d0a106e58aa2145cf92851264cbf7f5a1dc2d4a9d2f7d71e5a7478e1b3150e523441490a040c155ea5fbfb60f613c7520c28c8815645910a665c93b3e4d091),(134217750,2264926313,12,0x54a95183224c48902c564ca90284ac10b072c1a71214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(134217750,2466252905,10,0x52a56a93068518912078b13a74a97cb2185a142ce8f2a1c408bb2669112),(134217750,2264932457,20,0x132628976e151c0e230e0f1184f332ec8b15644091342447a9162550a103a8d2a0488b420d0b342a7120c),(134217750,2533359721,19,0x4b83264c4978284619cf230e040f843b32e598951ea871458306b12021112222a14a972a2519cf230e040f843b32ec8b1528b060e1ea46b2202094499328d26858afb421868750c275a16685480e1b3150e523441490a040c44485212225d8b),(134217750,570951913,12,0x54a90aa62aa1858912a299122c42549b6827089583511214b072c1071214),(134217750,604506345,12,0x152a42a992a8616244a8a6448b109526da0ac22560d14b072c1071214),(134217750,2684881129,24,0x5b82e48b9126613a24e851a),(134217750,637536489,12,0x152a42a94f1550c24d8912a299122c42549a0a27089583511214b072c1071214),(134217750,2717911273,12,0x152a416b529b224dc9962e2589120564cab682708a583a68f12b042c1a71214),(134217750,2751465705,12,0x54a8d6a536e4d9122c5d89120564cab682b08a583a68f12b042c1a71214),(134217750,2785018089,28,0x1128d7a4cc913aa5c8b42ad0b3420524cf94ac50b9a3c4ac1ab072c1090a0c),(134217750,570952041,10,0x16a952896adf8c2d85e1c7e5cf9e18d0a162062fdebd41a14b040e161eecfba3ca873a3069112),(134217750,604506473,20,0x13262da345a1520848a93226dc1b9ad26e16254f3930c48115224caf3e3c68ea5475c12c245a1524d0b34207120c),(134217750,2684881257,24,0x5b82e44b9226613a14e891a),(134217750,637536617,28,0x1127cf4f51b956e59f9e2e1dd933f06d6cfc34eb7d6ad84b221449f977e78fd46255890767d99226466891eb06ac1c328d7aeec99faa5c8b42ad0b342090614),(134217750,2717911401,18,0x16ea4e5d470a8ec24478e747920c28c8b32206a55ab4e2a3c2870c3220799161cc8d33224d10a),(134217750,2751465833,9,0x51a3668c26b3aa8616e1db962ed0a0a64488182a4e9d1a3c2a8616850ab9304148d442893b2665091),(134217750,638058857,12,0x54a90aa62aa1858912a299122c427cf767c5c9830aa54b56570c76e1cbdd6ab85b173c54b58606081222ecfab142e6891eb06ac1c71214),(134217750,2718433641,12,0x152a42a98aa8616244a8a6448b109529d8b356ad3c307ab4fb563f08f542cb3a3c6911214b06ac1c71214),(134217750,2751988073,20,0x4c98b65c9837171e7261890226452f163eda932a45891a3a951d704b091685510a24d0b34207120c),(134217750,2785018217,28,0x1128d7a4cc913aa5da1642248b420d0a94930614f9dc163e17860f07a952d595c3f676e12f75aae16c5cf162b61818203c952b14a7fcb0f843bc3c58c10444958f14ec991173e7cee2d1f0bc30783ab142e68f12b072c1a90a0c),(134217750,570959977,12,0x54a906a62aa1859122c25891205655ab4f0f18a1c38861747883a306911214b072c1071214),(134217750,604514409,12,0x152a41a992a8616448b09624481595260d46255890226685081584848302511214b072c1071214),(134217750,2684889193,24,0x5b82e44b9226613a24e851a),(134217750,637544553,12,0x54a90aa53c55430936244a8a6448b109542860ac263840ac35a858ac259e1e304111214b072c1071214),(134217750,2717919337,12,0x152a42a94f1550c24d8912a299122c4255ab4f0f18a1c38861747883a306911214b072c1071214),(134217750,2751473769,17,0x5b8526cc49949a1638a87145030c312020533244e94851518954850608726110a24c48312665089),(134217750,570968169,12,0x54a906a62aa1859122c2589120564ca8551916644091ab682708a424668f12b042c1a71214),(134217750,604522601,12,0x152a54c95430b122559122c424d9b6827098a1c5a86120e4c199a3d09112b06ac1071214),(134217750,2684897385,24,0x5b82e48b9126613a14e891a),(134217750,637552745,12,0x54a9529e2aa1849b122559122c424d0a1827098b50270db41384c109a3d09112b06ac1071214),(134217750,2717927529,19,0x41a50a94461214083031a142c2885ab4fa23c28f061c30799164428909a4c48332445d9a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(134217750,2751481961,12,0x54a9529e4aa1849b122559122c424d9b6827098a1c5a86120e4c199a3d09112b06ac1071214),(134217750,638060649,12,0x152a42a98aa8616244a8a6448b1095268289c22560d14b072c1071214),(134217750,839387241,10,0x14ad52b56e250c158540818f871f3cd0a16304265fbd42e590c2412142c3dd9f747862a1ce8c2a1069112),(134217750,2718435433,12,0x54a90aa62aa1858912a299122c42549b6827089583511214b072c1071214),(134217750,872941673,9,0x5ba3668c4a18570a81031a142a6081f99438b50c24121418a46b930a443b3e65091),(134217750,2751989865,12,0x152a42a992a8616244a8a6448b109526da0ac22560d14b072c1071214),(134217750,2953316457,24,0x5b82e48b9126613a24e851a),(134217750,639633513,12,0x152a42a7962861274eddca185b0a81061f9e3e5d89322299122c424caa0a2708a583909112b042c1a71214),(134217750,2720008297,20,0x4c990a652691854891a4950a1c2295ab4f0f1891c38461747843a306910a24d0b34207120c),(134217750,2753562729,9,0x51a30acc498d0e1490314083029912204e9d1912aa322cb0e0e48506393041488442893b2665091),(134217750,641730665,12,0x54a8d60d3b7728615c2a04187e78f92c55430b2244c4976244a9095268289c22560d14b072c1071214),(134217750,2722105449,12,0x152a416b4edb2344b1550c2c89132e258912a42549b6827089583511214b072c1071214),(134217750,2755659881,9,0x1468d1c95430b428c89102a4e9d19146d550c25548d48506393041488442893b2665091),(134217750,905971817,18,0x5ba722549583470c88a28186040a4f4e1eb7d6ad84b3f3c3d214583560e182108923397549369c4e112b069048516081978b0e7e79f8f2e7ea51bfb3cae13cecf9528c8b332ec8833224d10a),(134217750,2785020009,20,0x1326429949a46152246925428708a545b491c2cc991685510a24d0b34207120c),(134217750,2986346601,22,0x42a56a930894308615020618685189120789d3a54f8d50c2e8c312a5da142045d93342adb226c8d12),(134217750,3019901033,17,0x16e149b3124e0c1b846b0205140c3020533244e95490a0424188851424c483930c4ab12665089),(134217750,2785026153,12,0x152a42a94f1550c24d8912a299122c42549a0a27089a506953e35430eb42d85e1e30ac7b12a5cb1120ec9ab122d11214b072c1071214),(134217750,2785034345,12,0x54a90aa53c55430936244a8a6448b10932a8289c22a8c2a746d550c36d0ae13054bb22c4883b26ac50b9a3d09112b06ac1071214),(134217750,3053453417,9,0x5b852a5c49546754fc36aa3e10eccbb22c559101c5268c1ea4688251264ca0e0c579d7370976859a152179a3e10ff573e15c797871e386cc543948d105283090608281090a0c444851385328d194d675d5c36aa3e10e5d916563c7152090a0c523548824ec9ab142d091),(134217750,34086057,6,0x52ad4985462548ba3040f3b3e693164449214),(134217750,67640489,6,0x52ad5ae797c2fcf979c3cf104851316444930e),(134217750,2148015273,24,0x16e1567479316485033a246a0b922e4499),(134217750,100670633,14,0x10a344a38227616c79b1768548b220519132c49306),(134217750,2181045417,6,0x52a4ecd134c59112),(134217750,2214599849,6,0x52ad5a95cf21858912078ba4284d316444930e),(134217750,101192873,6,0x52ad52b5cf2f85f9f2e70f261c412144c59112),(134217750,2181567657,6,0x52a55985462548ba307883b16693164449214),(134217750,2215122089,6,0x15ab5cf2f84f174c5930e4851112),(134217750,2248152233,6,0x14ab52b9e430b12240f24284d316444930e),(134217750,34086185,6,0x14ab4f767e70f3c90a1a4c591124c39307),(134217750,67640617,6,0x52ad3eb3f3c7e38f2e413164c393074851112),(134217750,2148015401,6,0x52a55985942248ba307883b32693164449214),(134217750,100670761,6,0x14ab4f767e38f2e90a134c591124c39307),(134217750,2181045545,6,0x52a4ecd134c59112),(134217750,2214599977,14,0x10a344a3f6076122c88363c519132c49306),(134217750,101193001,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181567785,6,0x52a552a587060e1534413164449214),(134217750,2215122217,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2248152361,14,0x10a344b6ba32f0e3c5b63c519132c49306),(134217750,34094121,6,0x529ebc7bb3e693164c393074449214)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(134217750,67648553,6,0x52ad3eb3f3c7e38f2e413164c393074851112),(134217750,2148023337,6,0x52a55985942248ba307883b32693164449214),(134217750,100678697,6,0x529ebc7bb3e4d3164c393074449214),(134217750,2181053481,6,0x52a4ecd134c59112),(134217750,2214607913,14,0x10a344a3f6076122c88363c519132c49306),(134217750,34102313,7,0x112342a38223e122d0ab62ec88122c51306),(134217750,67656745,6,0x152a5282c243810604b12240e154c593074449214),(134217750,2148031529,24,0x16e1567479316485033a246a0b922e4499),(134217750,100686889,6,0x52ad4aa633a184ab12240ba4284d3164449307),(134217750,2181061673,6,0x52a4ecd134c59112),(134217750,2214616105,6,0x14ab52ad3bc8616244f471e40ba4284d3164449307),(134217750,34151465,6,0x14ab4f4c1e70f4c39d9f3c693164851112),(134217750,67705897,6,0x15a7d67e78fc71e5d3164c393074851112),(134217750,2148080681,6,0x14ab59b2848897460f3b32691124c59214),(134217750,100736041,7,0x11a242b69e32f1c3cfb226d8b922859306),(134217750,2181110825,6,0x52a4ecd134449316),(134217750,2214665257,6,0x52ad5ae9dec27a38f2e90a134c591124c39307),(134217750,36183081,7,0x10a246b75db173ec8d162849306),(134217750,69737513,7,0x10a246bed8f573ed8b962849306),(134217750,2150112297,7,0x10a246aed8b962849306),(134217750,38280233,6,0x16e7dd39f8479ab54ad4f5b214881235f8f7e74f1030ecd1f4c393074449214),(134217750,71834665,29,0x5b8c9c3cfa8f4e3d2a352144c393070cfcf3f2efc79f82e48b912ecf99),(134217750,2152209449,9,0x59a36e4381068818b5622586870a10522110624ecd393065091),(134217750,101194793,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,302521385,7,0x10a2468d6d72f1ed8f1f6468b0e2849306),(134217750,2181569577,7,0x10a344ddb1f0b62e5191a2c49306),(134217750,336075817,14,0x10a246bed8bde3ed8f162849306),(134217750,2215124009,6,0x14aa569d7430a60e5d8912a411124c59214),(134217750,2416450601,24,0x16e0b922e4499855921474793160ce891a),(134217750,102767657,6,0x14ab4f8e3cbbb3e4d3164c393074851112),(134217750,2183142441,6,0x52a4ecd134c59112),(134217750,2216696873,7,0x11a144a3be03e122c88362e519132459306),(134217750,104864809,19,0x429f74e7e11e987260e1a3418c9efcd3abc68f1c259970ecc8a20c49d9f),(134217750,2185239593,7,0x42891adaea3f6076122c880f7478d51ae559976469910664498e2849306),(134217750,2218794025,6,0x50a55189526460b0a3227af1ea46882ae4c98136d8936264890444930e4c1d214),(134217750,369105961,14,0x10a246b779b1e3ec89962849306),(134217750,2248154153,14,0x10a344f9b3b0b63c519132c49306),(134217750,2449480745,6,0x52a4ecd134c59112),(134217750,2483035177,14,0x10a246bcd8f162849306),(134217750,101200937,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181575721,6,0x529ebc7bb16693164c393074449214),(134217750,2215130153,6,0x14aa569d7430a60e5d8912a411124c59214),(134217750,2248160297,6,0x529ebc7bb164d3164c393074449214),(134217750,101209129,6,0x14ab54c67430b12254ba60e412144c59112),(134217750,2181583913,22,0x10a25aa2d0ad02261b1e6440a323449306),(134217750,2215138345,6,0x15ab4ef2f84f174c593074851112),(134217750,2248168489,7,0x44851a9e088f85a1560408b62ec89962451306),(134217750,101258281,7,0x10a3448c9efaf3e3db1e6c5cb141c49306),(134217750,2181633065,6,0x14ab4f4c1e70f4c38f3b16693164851112),(134217750,2215187497,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2248217641,6,0x15a7d2764c5ce1e7931648511124c39307),(134217750,103289897,7,0x10a246bed8f573ed8b962849306),(134217750,2183664681,7,0x10a246aed8b962849306),(134217750,2217219113,7,0x112342aed8b922c51306),(134217750,105387049,6,0x4f9eec59fbf56e9d5c255f9d762cfce3d1cb8f444930e4c1d214),(134217750,2185761833,6,0x5b9f74e7e11e6ad4f78d2f0a9123670f3cecd0b4c393074851112),(134217750,2219316265,6,0x13ee9cfc23e0c95126c9a59186e9c8c23ce8d30208cf523558f12ecc8b4c393074851112),(134217750,369628201,14,0x10a246bed8bde3ed8f162849306),(134217750,2248676393,6,0x56ad3bcbe13c5d3164c393074851112),(134217750,2450002985,6,0x56ad3bcbe13c5d31648511124c39307),(134217750,2483557417,14,0x112342bcd8f122c51306),(134217750,2250249257,6,0x14ab4f8e3cbbb164d3164c393074851112),(134217750,2252346409,6,0x53a54dbb12a5c8119f74e7e11eec5934c393074851112),(134217750,2516587561,14,0x10a246bcd8f162849306),(134217750,35130537,18,0x11a344b1850c6130b040c1cc88323459106),(134217750,68684969,6,0x4c993292870614892020e0d4c391124c5920c),(134217750,2149059753,18,0x468d12c49583640930b040c1cc88323459106),(134217750,101715113,16,0x428cc8b129932658706041c1a987241888906),(134217750,2182089897,18,0x46b6c8d322659106),(134217750,2215644329,6,0x4c994a0d262408934c591125224688483130e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(134217750,102237353,6,0x13264ca561c182020e0d4c391124c5920c),(134217750,2182612137,6,0x4ca53262870614891070d262c8890d4c3920c),(134217750,2216166569,6,0x4c99314527040c291220e0d4c391124c5920c),(134217750,2249196713,16,0x428cc8b129932658706041c1a987241888906),(134217750,35130665,6,0x14a7d78e5c7bb3e693164c39307444920c),(134217750,68685097,6,0x4c994add9b2844917a74fd87060c904c58e0d4c39307444920c),(134217750,2149059881,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101715241,6,0x14a7d78e5c7bb3e4d3164c39307444920c),(134217750,2182090025,6,0x52a4ecd134c59112),(134217750,2215644457,6,0x132652a5668bd2a7589120ecc934c58e0d4c39307444920c),(134217750,102237481,15,0x468d6d79f5e2c707995eb3f3c7e3974c591121a906261c98386),(134217750,2182612265,6,0x132652a561c1820ec59a4c58e0d4c39307444920c),(134217750,2216166697,6,0x132652b706bb72ec4a9152245d87060c904c58e0d4c39307444920c),(134217750,2249196841,6,0x14a7d69de3f09e8e5c7a60eec5934c591124c3920c),(134217750,35138601,7,0x44851a35b9ebc79f6468b0e2431306),(134217750,68693033,6,0x4c994b8408c2e0c10109839c4c591124c3920c),(134217750,2149067817,24,0x16e0b922e4499854af38389873a3c413160ce891a),(134217750,101723177,7,0x44851a35b9ebc79f644cb0e2431306),(134217750,2182097961,6,0x52a4ecd134c59112),(134217750,2215652393,6,0x4c994a930706189120ecc934c5841c4c39307444920c),(134217750,35146793,6,0x52af7f69d7c27a38f2e983bb3e69316444920c),(134217750,68701225,25,0x17efdf8d09b122d1d3070c7879782e48b91275d9f),(134217750,2149076009,6,0x52a4c2ca1124663810e0e1820983bb3269316444920c),(134217750,101731369,19,0x10a3322c4abdfda77b09e8e3cba62c983a22419d9f),(134217750,2182106153,6,0x52a4ecd134c59112),(134217750,2215660585,7,0x112146b746ec95820e58582161c1ac4ab930e4ea1124591032c89962431306),(134217750,35195945,22,0x10a25b8d193af1e39b970e7c6323449306),(134217750,68750377,6,0x13264c5166dbd3e75c1930a4488383530e4c1d1124c5920c),(134217750,2149125161,6,0x14a64c5131c1c30a448d10906261c693164449307),(134217750,101780521,7,0x1123428d6d3af1edcb9f644cb121c31306),(134217750,2182155305,6,0x52a4ecd134c59112),(134217750,2215709737,6,0x5299320d7625599722a448d10906261c4d3164449307),(134217750,37227561,22,0x11215b8d5db970e7d91a2431306),(134217750,70781993,6,0x13264ca4a1c185224808383530e4c1d1124c5920c),(134217750,2151156777,8,0x11232c1c32628996dc1a7064e1852246a61c90606),(134217750,39324713,6,0x13264c5149c107068c291288908383530e4c1d20c),(134217750,72879145,6,0x13264c5166dbd3e75c1930a44884c1ce0d4c3920c),(134217750,2153253929,6,0x4c993145b7069c1930a44884c1ce0d4c3920c),(134217750,102239273,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,303565865,18,0x11a3448d61c18582070c644191a2c1d106),(134217750,2182614057,6,0x52994b8408c2e0c1010983a61c9061a4c59112),(134217750,337120297,6,0x132641516ecd77e5de953a7dc993098b11522440d4c39307444920c),(134217750,2216168489,6,0x13264ca4a1c185224808383530e4c1d1124c5920c),(134217750,2417495081,18,0x468d12358c2863098582070c644191a2c1d106),(134217750,103812137,7,0x1121468d6d3af1edcb9f644cb0e2431306),(134217750,2184186921,18,0x46b6c8d322659106),(134217750,2217741353,6,0x132641a5498902698b2224454891a2120c4c39307),(134217750,105909289,6,0x13264c51070a48c2e081130a44884c1ce0d4c3920c),(134217750,2186284073,6,0x13264c5149c107068c291220e0d4c39307444920c),(134217750,2219838505,6,0x4c98a26599d39e4611ef0f1d7064e185224688483130e4449307),(134217750,370150441,6,0x14af3e3cecf934c5930e444920c),(134217750,2249198633,6,0x13264ca54ac3830409a62c20e0d4c39307444920c),(134217750,2450525225,6,0x52a4ecd134c59112),(134217750,2484079657,7,0x1123428d793ae1ed8b9e644cb121c31306),(134217750,102245417,6,0x132652b0e0c10109839c4c591124c3920c),(134217750,2182620201,6,0x529ebc7a60eec59a4c591124c3920c),(134217750,2216174633,6,0x4c994b8408c2e0c10109839c4c591124c3920c),(134217750,2249204777,6,0x529ebc7a60eec5934c591124c3920c),(134217750,102253609,7,0x10a344a3baa3e16e5cac9936161c1a2e4ddc1d2309d767d61c16b0688422681822319102c49306),(134217750,2182628393,6,0x14a94992a1c18103584c7071c08308488920ec59a4c59307444920c),(134217750,2216182825,6,0x52ad5de550c2c48953cde75d0c2c48958e3cba418413164449307)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(134217750,2249212969,6,0x14a941615d54d0c2567d13a1854881b1c797302589120983bb164d316444920c),(134217750,102302761,15,0x1121468d1adaf16bcf8e0e5890caf59f9e3f1cba60e98b222490606),(134217750,2182677545,6,0x4ca53265870604260e70d222498b0d4c3920c),(134217750,2216231977,6,0x13264c51667568e5c7bc3c75c1930a44884c1ce222498b0d4c3920c),(134217750,2249262121,6,0x529f5a778fc27a3971e9873b164d3164449307),(134217750,104334377,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,2184709161,7,0x428d5edc6bce1f0af1e39b1e165d91a2c49306),(134217750,2218263593,6,0x4c99320a8a4e08184c588a91220e0d4c39307444920c),(134217750,106431529,6,0x4c99320a8c0d230e1391847b820608a9122130738351124c3920c),(134217750,2186806313,6,0x13264c5149c107068c291288908383530e4c1d20c),(134217750,2220360745,6,0x13264c51660c9c11230bd2ae080b2275c1930a44884c1ce0d4c3920c),(134217750,370672681,6,0x132641a55e75c8c25d8952098b11522440d4c39307444920c),(134217750,2249720873,6,0x4c99329587060808383530e4c1d1124c5920c),(134217750,2451047465,16,0x10a3322c4a652b0e0c1a4c584261c983a41888906),(134217750,2484601897,6,0x4ead1cb8f7c7930e4c1d1124c5920c),(134217750,2251293737,6,0x14a7d69de3f09e8e5c7a60e9872418ec5934c59112),(134217750,2253390889,6,0x13264c82a294b9cf2308f762c9b820608a9122130738351124c3920c),(134217750,2517632041,7,0x1123428d793ae1ed8b9e644cb121c31306),(134217750,34082529,17,0x42a952254b75db973e706323458accb15db976855d9f6459d1e3471408a06120c295191662558142049083),(134217750,2148011745,3,0x16e8d998e0e4818e0418206a95a98e0e4818e041820ecd194449091),(134217750,100667105,3,0x14d1124245193),(134217750,2181041889,3,0x14d0914449193),(134217750,101189345,12,0x54a906a658a184b22248c5836244a909f3dd8b3f75b4611f20c2c10b072c1a71214),(134217750,2181564129,3,0x5b89469342c56b4c5021d183cdcbb42cd0ab43840a506121c083041214188489a444918b),(134217750,2248148705,3,0x5b462d193),(134217750,34082657,3,0x1428d26858a9488c2a54595430e33a184b962b69e1e7068e18195dbd27668f976859a152841091461d112),(134217750,2148011873,26,0x1668c1b346254c96430ba3c586342854eb8380d9122062158b3535c11c2d0a946459d1e3a71d1864409210645d99),(134217750,100667233,3,0x14d1124245193),(134217750,2181042017,3,0x14d0914449193),(134217750,101189473,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2181564257,3,0x16e8446152a658a184b157070c0c21469342c56bb72ed0b342ad0e104830a230e8489a444918b),(134217750,2248148833,3,0x5b462d193),(134217750,34090593,3,0x50a349a162a52230916a95ba8b2a8612afcb9f2c79c1a5870418195dbd27668f976859a152841091461d112),(134217750,67645025,3,0x1428d26858a9488c2451b2eb6861a8b2a8612cfcb9f3a55c195870418195dbd17664f976859a152841112461d091),(134217750,2148019809,3,0x5ba3666383920638106081aa56a6383920638106083b34651874449091),(134217750,100675169,3,0x14d1124245193),(134217750,2181049953,3,0x14d0914449193),(134217750,2214604385,3,0x14d1124245193),(134217750,34147937,3,0x16ed529eb6adca9b84a8c7e746be1cfcb967e3cf1fbf7e7b7c675f0957c5871e2f5ebe58cf84b158e5c7bb3e691874449091),(134217750,2148077153,3,0x5bb346cd66d94eb612e5ab352ed0b147478e95306ad52b555ae33ab84b95aad8bb42a51c9d3c58c3b34651124245187),(134217750,100732513,3,0x14d1124245193),(134217750,2181107297,3,0x14d0914449193),(134217750,36179553,3,0x14ad5bb54b1590c2d0a167e5cf1f3042fd7bf74e7e17c38f161edefcf7c38f168e3cbbb3e691874449091),(134217750,69733985,29,0x43836d3bf1efcb9f7264887a36ecd6df25b0967e78c3f1efcb9f214184c502120c6870a107261d9f3288921228c383),(134217750,2150108769,3,0x5ba3666383920638106081aa56a6383920638106083b34651874449091),(134217750,101191265,12,0x152a41a99628612c889036244a909f3fba07c28c1873f75b4611f20c2c10b072c1a71214),(134217750,302517857,3,0x50a349a162a51844914ad4f583670f5838f16706840c315e937767cd176859a1528411124245187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(134217750,2181566049,3,0x50a349a162a52230915316d0c255c1a5870418195db976859a152841091461d112),(134217750,2416447073,3,0x50a349a162a52230916dc1a7064418195db976859a1528411874449091),(134217750,102764129,3,0x14d0914449193),(134217750,2183138913,3,0x14d0914449193),(134217750,2216693345,3,0x14d1124245193),(134217750,369102433,3,0x14d1124245193),(134217750,2248150625,3,0x14d1124245193),(134217750,2449477217,3,0x14d0914449193),(134217750,101197409,7,0x4383093df74b1f0b52a74bcc51128146040c08bd7ea372a90a32205cb4e3c3178e1eecf92222d183),(134217750,2181572193,3,0x16e851a4d0b1528c224870206383862bb72ed0b342a50821228c39a444918b),(134217750,2215126625,3,0x16e851a4d0b1528c224870206383862bb72ed0b342a50822248c399424518b),(134217750,2248156769,3,0x5b462d193),(134217750,101254753,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2181629537,3,0x5b9f3d71c6898662810e8c3e2c51f1c3cb060e1b56be55cf84b14c6b9f0958e5c7a1228c3a2246918b),(134217750,2248214113,3,0x5b462d193),(134217750,103286369,3,0x16e7cf5cb5f9d3cb060e1b5ab9d6c259f9e7e5c7a122889230e7d18b),(134217750,2183661153,3,0x16e7cf5cb5d38dc2f8e1d3cb060e1b4296f5cf84b14c6b9f0908e5c79a4449187424518b),(134217750,2217215585,7,0x4383093a258f8572c7c2c8b302840bccbb6642c1060e242934e8c5e3978d1e488bb322d183),(134217750,369624673,3,0x16e7cf5ab9f9e3ab060e1b56b9d5c255f9d7e5c7a224848a30e7d18b),(134217750,2248672865,3,0x4f9ed9c6e1583070dae76f08f4449091461d18b),(134217750,2449999457,3,0x16e251a4d0b15aedcbb42cd0a9029418487020c1048506230e8489a444918b),(134217750,2250245729,3,0x5b462d193),(134217750,2516584033,3,0x5b462d193),(134217750,34343649,28,0x1128c2b5b608e13d315085439d1e34d0b0a420e81822d08342a52541b57505613d3d78f767dd1e344560d440e41814b042c1c90a0c),(134217750,2148272865,10,0x41b762654a16430ba3c59895485062a1c41d185420d58b552660f1185a1638906146254f2a1c21c986241d9a3245103),(134217750,100928225,3,0x51a34edd4f554309c6e59f9d3e5da142a4110a4245193),(134217750,2181303009,3,0x16e8d16112554a1643096747873810e0e0c30d0a102a6910a4245193),(134217750,2214857441,3,0x51a34e8c46142a8617021c9d7070c0c68508172a885194245193),(134217750,2248409825,3,0x5b464d18b),(134217750,34343777,3,0x16ed4aaed7654ec2906147e74abe2cfcbbf1e38f1f9f7efd53af85f162e78757bf7ebceb2b85a142c78e958e5c7bb3e69187424510a),(134217750,67898209,7,0x10a0db4f76f347c235f9d6e54bccb4a1f08c5e35f9d7e79f975e3879fa97eef1ae184e17767dc9d28c4ab930c48192229183),(134217750,2148272993,3,0x5bb346cd18951b4eb2184b9674786342854eb83840c1ab52ad4498b6acea9b84ac72e3c6bc3852a54c55430902a90a2c3831c9d3c38c3b34651874429091),(134217750,100928353,3,0x5ba74675539d8473f3c8853f1e8c3bf3a54b9f4245193),(134217750,2181303137,7,0x10e0c24f52c5adb01f09e6858e5030518901eecd0a6255997224d183),(134217750,2214857569,3,0x51a34e8b09d5430b93a61a14211c797461ca994245193),(134217750,101450593,3,0x5b972aab598d0e241850abf3afcbaf1a387a30e7d091462d10a),(134217750,2181825377,7,0x10e1414f32f347c236a54a9c203e10000000000c00080c6f0f3c3a6160d38588546e598902a90a0c2e4550e546958f142d183),(134217750,2215379809,3,0x4a976e255a35da16207664ea9b85e9d1ad0e15296ce7e158346472e65091461c78e442918b),(134217750,2248409953,3,0x5b464d18b),(134217750,34351713,3,0x12ad4ab56ef388c2fc79f3cb060e30227dfbfb4ebe17c58b9e1cbefd77c58f472e387bb3e6910a4245187),(134217750,67906145,24,0x106dc287124281032830205038a3ee4c91b7668ce5d7aa761485060e7e3df9e7a71f972a74fdfbf1c7977275d9f328c3a21484883),(134217750,2148280929,3,0x5bb346cd18943a86170706342854eb81040c1ab52a8d4f70230a41851c1c2ae4eb82020c3b3465187424510a),(134217750,100936289,3,0x53b746e5c4830a3f3d74e3f3afc7a30e54f974245193),(134217750,2181311073,3,0x5ba34e8c46144e8617021c1c3031a14208c3972a6910a4245193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(134217750,2214865505,3,0x51a34e8b09d5430b93a61a142088517461ca994245193),(134217750,34359905,24,0x42836e1c4a0c081490a040c0e7c8ba342adcab555acd5a3520c2855f9d7e5df8f3c20fdfbf1cb8f7479d9f348c3a12288503),(134217750,67914337,29,0x10a0db869df977e3c39f726488ab7468c4b55430bf2ef468c6850a907e3cfc850228302090a0c7261d9f328c3a12288503),(134217750,2148289121,3,0x16ecd199528590c25921418e0e3a3ce0410306ad4ab5530788c2906147070f382020c3b3465187424510a),(134217750,100944481,3,0x53b7468ceaa185a142055f9d461cf974245193),(134217750,2181319265,3,0x5ba34e8c46144e8617021c1c3031a14208c3972a8851a4245193),(134217750,2214873697,3,0x1468d3a2c27550c2e4e986850817461ca994245193),(134217750,101452385,12,0x54a905854595430e33a184b964429187300d8912056543834143e1b682b08f22b0687906110314b042c1c71214),(134217750,302778977,24,0x10615b87128302052428103039f7468511b72ad4a89b1c4617c59f8f28b060e3c20fdfbf1cb8f7479d9f348c3a21484883),(134217750,2181827169,12,0x152a30835316d0c3de2861345918744281986244815950e0d0d9587ba07c36d07e11ee8f1a22b0687440e41814b042c1c71214),(134217750,2416708193,7,0x42836ec4cb343a8613ac4aa4283150e20a843a306ac5aa983c4614830a312a7950e10c483930ecd192229183),(134217750,103025249,3,0x16e9ce5d71f9d58712141839f9e7e3d1872e8851f4245193),(134217750,2183400033,3,0x14e8b79d7430b428588471e5d1874245193),(134217750,2216954465,3,0x1469d16f3ae8616850b108e3cba30e885194245193),(134217750,105122401,3,0x5ba7468ceaa185a1420fc7a30efce952e8851f4245193),(134217750,2185497185,3,0x14e8b79d7430b428548471e5d1874245193),(134217750,2219051617,3,0x1468d3a33ae86168508471e8c3972a885194245193),(134217750,369363553,3,0x16e9d19beceae1485065d1afcebf1e8c3954428b9f4245193),(134217750,2248411745,3,0x51a74676d0c2d0a108e3d1872e5510a4245193),(134217750,2449738337,3,0x5ba34e8c46144e8617020c0c68508471e8c3972a6910a4245193),(134217750,2483292769,3,0x1468d3a2c27550c2e4e9868508471e88517461ca994245193),(134217750,2248417889,3,0x5b464d18b),(134217750,2248426081,3,0x5b464d18b),(134217750,2516845153,3,0x5b464d18b),(24585,37366,19,0x4b977dfddbd43181fc24199234dcb332265b952e7d71e5a74509a126ac0a9384aad3a265630158453b346599720cc933226d18b),(24585,102646,25,0x136f48975e9817c25d193162170a3cf4fbd38f4a9d950efbfc5f030b3225cfdf665dd9f36b8f135a7452916a4409),(24585,2134262,29,0x1264d16245193404150a1622f489762aa48c26bca4bc2e4d98464d010162170a3cf4fbd3865689),(24585,33591542,24,0x40a72656341384509462c9b024c08909736750f2947091b851e1c3c8c99d40405a814a0488),(24585,268472566,11,0x53a7029cdd512f0b52a74baa14a448860409119136753634db491c2e8d122ae4c91be5df9f3c7501010ac52b126d193),(24585,39286,27,0x43a74d11c0c268e0617225c9d32c08122376ecda77b66d2c2e8d1e6e589392224a99bd7af51d5b470917a64e372a58d5f3c76ede6e59d9a32dcabf3cfce9f2e1e859b2b449dab8c0ae12ac0a18aeecfd22c6abbb3f44abb346483324cc8a30eccb93),(24585,561526,9,0x176edd9d0df247c2dcb87562c53e3c7ce15872efbfbd7787dcc2e0c1c34dcb372a5cfae3c2a855bbc63061385289520e48b9306c3a9166569d),(24585,104566,9,0x176edd9ce12061a0903098502053e3c7ce159171e38501878700c268a1c5c78553ab77bc40c27cbd12a4dc91726cc29106569d),(24585,563318,10,0x17af5e9b03470ac2d0a1050204bd3a7ce168122e3cbbc62e616044cb42a50e2d3a26e495a25c193ac0a38386082a106971e),(24585,2136182,24,0x1029c9bba624e138b4e89a26518726c093028c08909b3a831a0cc91372648dc28f0e1e3a8082814a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(24585,33593462,24,0x409d36a54f29630be3458adc28f0e1d3ca04a814229d5915b2c56c25971e14b449da2549b022c0a302480410),(24585,268474486,20,0x409b3a1d0695de9f665cab62c49a577c7cb332ed4a9127469b52e575511c2d4a91464c39eb179e9f5c78caa34a0c0a3b42ed89d75f1f3c68a915a75499506140a1222448b36a9f19638499a6048cb022b8f2d3a284b03080410),(24585,2147522678,8,0x14285087618d488f85a972aa851a9bad28e16a54ea91264394664c9119b3aa50a9418491c2cc9927c68b117a64adc28f0e1e3aa05281261010),(24585,626806,25,0x136f48975e7817c25d187162170a3cf4fbd38f4a9d950ee3c70a030f0e0184d14397e87c0c27dc9b30b8f075a7452916a4409),(24585,2658422,17,0x406336858511230aa1468a3d38e4c1d5224c889122e3c6050e2d3ab8f2b16284b03080410),(24585,34115702,30,0x12a54db141e1439e52c617870c230e750105224588bb225d4aa95309440405885a24ebe3ef8e3e2c6970a),(24585,268996726,31,0x13604e94f8d1e86feb7c7c26eedeef87f0bb36e0c1a6e58cb72a5c3ab16b8f0a213a53e34a459e502840993268b122f4aa0202c42d12f4c9d),(24585,2148044918,24,0x409736754a153c611c2f8d1622f4c95b851e1c3c745a814a048891264cdb4acdae3c7551a322c555bba62ae13944c955a744b024c08b02880410),(24585,104806,29,0x43a74d8b688f85e9f2a44dd162469de6e5af9e6e7cdb52254b87af5ef526448d3d38f8f163f5ef587061f1a3cf4e167a7cad9664599b2e8c393bd5eba30e4edff55384d7f8d385991277cd975c28f3d3ef4e3d2a65689),(24585,2136422,24,0x1028506289a2617225c9d726ccb3264495ebd3a9dec9f5b0b72e7c9ba36e890a2c6aeddf18530be2cf8d1f3370e9ebd766d471386976f93849ba36e890a127dc197874d342cf0f1c28129dab4b851ead962b612cccb9ba8e0e522c69187a2649b0228023028c0910),(24585,33593702,17,0x40630e8526858a50491130a270985d0a7478d184911f0b52ed4eb42c509072b4285ab4b851ebf5da953b6cf9a666cc146649187665c984b56970a3d538c96c2f8f16b070d3030c092008c0a10),(24585,268474726,27,0x10e9d380c511c4c29223e16858a15a4d1f0b912e4e9908c08122376ecda779e6d2c2e8d1e6e589392224a99bd7a75375b470b93245d1214dca96357cf1dbb79b967669f9e32dcabf3a7cb87a166cad1276ae2c2b84ab02862bbb3f48b1aaeecfd12aecd19401083324cc8a30eccb93),(24585,627046,31,0x1367437f5be3e13776edeb0e0c1a6e58c9c6e54b87562c54abaf8e2932acd8b5c29f1a3c264d99cac53f3c6d8917a545ad12f4c9d),(24585,2658662,29,0x126cd962c0811313abfeeb785f1c7c68b5f2efcf9e5628da30e2ef4bb5e525e1315525e135628b92241c987668da30e2d70a3cf4fbd3865689),(24585,34115942,30,0x12ad5a64e1f1c2cc08182537fa5bc2fcf9d5624da30e2eecbaf4cebe12e8c38b5a24ebe3ef8e3e2c6970a),(24585,268996966,9,0x176ec3dc91f0b72e1e759b2e18103045f1a3cac52b362cf95872efbfbd52a200843b7d4c3618182050d372cdca973eb8f0aa12b1acac22ac1a20e4c39226c3a9166569d),(24585,2148045158,7,0x12e6c9977a85ce3193094401083922e4c1a7a7171e3664e8a9d2a5dda17689520e48b93065f1c3668f40b97181828f1c289c2e0d383262ee32398581832c08b42a50e10b976f342c54a3ca08922617264898bb7a870e23848b83068cb42cd0a9438808045c7852d3a2518b),(24585,2723942,17,0x319b225a25918550a16e4dbd3821c983b2ad5ce1c4709c34b8f2d3ae4db9302948b5220499)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(24585,34181222,26,0x13aec897529914c25100416216893af8fbe38f8b1e93021dce1c2709cbf43e4e13ee8d985a743845c784aa16a840a),(24585,269062246,31,0x4d813a53e347a1bfadf1f09bbb7bb7c4c3dbea6128ecd9a6e58cb72a5c3ab16b8f0a093a53e34a459e50284099326cce5429f9e36c48bd2a2c42d12f4c9d),(24585,39410,2,0x13a9527c58d1e4449193404110a),(24585,561650,2,0x12e5509739d1e3660d202088909462d10a),(24585,626930,2,0x12918b402110a),(24585,563570,2,0x4ea142ecda0e48893370ebc3860a230e8891e404110a),(24585,628850,2,0x12274a9175f1f7c70c1a3cb4e89402110a),(24585,629090,2,0x13ad5a70edf1f3935c897274c9b3152a914c251f1c7c58d230e80222247910a),(24585,38326,25,0x4dbd2e1d5afff93612c51991277cb9baffd2be12e8c98b5c18f3d3ef4e3d2a761d5bb42ae3033858186e58a106648fb3365e862a81859972544815a0e4c3324c483336449ad3aa4589),(24585,103606,17,0x10e6b1a7aa25e12ee4d99935ef4d023857063c59a977a7de9c10f4c953b6ecd088184c29107d59b5a75499122e5df7f597067c58f1f66499975a744a316ccd93),(24585,2135222,24,0x1029c9c68270d1322518b26c093028c08909b265b936668b1234dc9b7244ca3262cea020a0488),(24585,4232374,25,0x1026d46851e9c7a54ea912221cdaedcbbd3ef4e3d2a754891726edd9d8b8361706033e3c7ce512ac48ad3a2518b2680410),(24585,33592502,16,0x12645360491936044c0b8756addb58b44e134ccdb42c718182ec0914a256ab32ec0a312ac0911274e9b02445193566c5ad3a25008),(24585,67146934,27,0x439b268b1a1cb08e17a70c3528548a020228c8726100820f4ab92264eab122e856acb831ea45883324ccbb3228c593),(24585,268473526,9,0x5dbb66cc0502181030461ef5ab8599766449ab166cf95810eaddab8b2a616060a372ccc91f666cbd12ac489320a45a9106569d),(24585,562486,22,0x13aec38f6ffa4bc266f9b2e2e5ff33784da3161d6893af8fbe38f8d1e8736bde7a70adeedf2f0bb3669e997a71e953f4329e0c241b146c48b9dbafeeb72a5cfab36a4cad3a245ae3c98386),(24585,105526,26,0x13af5e9afdf183c34df712c2e8c120eeccbb266e1cef8d8599b269c39712f4e9f390e932244d3072c1a357bb4edfeba585e957460c92be6ce977c7df1c464c3ae0cf8b1e),(24585,2137142,24,0x1029c9c6827089a26518726c093028c08909b46859666c9230e4d8d0f14470bc3851992461c991a1e52a6128e48b83864ea020a0488),(24585,4234294,19,0x47bf5ef3d3854ebfaafaa3612acc8bb326e4d4685101010b44bd32f4e3d2a74fae3c1a85ab56ecbf3a7eaf996385c1c3b44a9960517064020f18a46883324ccdb3225d187),(24585,268475446,26,0x13af56acd1fbea258599336f4e956040a12873b4361666d992269c3973f0e850bf93ed613eccd98665c8d220c89134c1cb068d5e9d2a7598142240ddba7029488c2a448874618102265d1b245df1f464c3ae0cf8b1e),(24585,627766,7,0x1264cd977bf808c279e9f7a71c983674c88bb76ebfdeb7f09b6e5df1e3e70adab16df1f387ae38d0184e5d7c7df1c3c6b1ac0c2e489bc68030b922e4d985220cad3a2518b),(24585,2659382,17,0x1018cda0a2246128f4e393075489322245c79597067c58f1c60518125a744b03080410),(24585,4756534,25,0x409b51a147a71e953aa44889b0e75fbbbbee617060e572a7d3970d76ebe3e728b122557063c1d48b1326bb72ef4fbd38f4aa30e2d6893a80410),(24585,34116662,28,0x13a35b766df1f7c6918b0ef8b1e8736bb7a194ebe120d89362858bbd2af4f9d817dff73bf84b9f566c82d3aa4409175ab4065438491c245c18342181028493974c5918b0eb8f06)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(24585,67671094,24,0x102b565c783522cc0a3022c09109b265b936663c69d41b146c48f162f7a8b122f4abd327e8317a548bc28e0c9c5c783230e2cea020a0488),(24585,268997686,31,0x4d810e756b55981430fcd97b156895605181132c0c127c69f163d5ab3028493164e5d71e0c1ecd96044c2932acda30e2c843b3418ef5a385b972a4501036a0c29321d48b10264c9a2c48bd2a808230e2c43d32b449d),(24585,2148045878,17,0x409ac686a89184a3930664d48f7a850dd12f0ba366091a5c783230ed4b966a51e9c16f4c953b62cd6da384da9167169d5061499122245c79597067c58f1c604969d60504a010c0c10),(24585,2724902,17,0xc66c89689646116e4dbd3821c983b021ceb16df1f3975f1f7c70d1e4c18384726d48b72614885a74499),(24585,4822054,25,0x1360439d76ebe3e728daa46995d7c7df1c3449c9b72608953c98307522c2291026f4468524c76e5d18716804045c18f3d3ef4e3d2ab449d),(24585,269063206,6,0x408736f5ea57ebf1a1184ab628e8c3b326db172468b59af564508c3230a617668c142cfcb9b6245e957a64f9d52245d6697b7914c27ca944e5d3160e22b5eacca1f73a585d9b168041a247cba42898b260e1171e),(24585,40370,2,0x13a9527c68b1e44491934041106),(24585,562610,2,0x4ea142edda135c892254cdc3af0e1828791124041106),(24585,627890,2,0x4e935ab346ef8f9cb38d04e13144cb52254b94baf8fbe38f8d165a744a2248c5a01079106),(24585,564530,2,0x4e8d423b62e511122c79010461d106),(24585,629810,8,0x10a1de84caf3ee2585c187a74e1a247d3975c793160e19002),(24585,630050,2,0x1191874011106),(24585,1073779126,23,0x43a74d8a268186dbe88184f896a74ad2681869440c2d4a9d5224cb020488cdbefcf9d5629589362e5cbb342ee303f84fd12a4199232cc8ad3a284a316ccd93),(24585,1073844406,27,0x4e875b2996c259997664999126ac58a952e1d95061499664569d26244489b4ebff02385c992a46f97a6c5c997a548bf2e7cea3262158916b8506),(24585,1075876022,8,0x50a0c61d28918550a16a4499664c892973675162469b922e4d990c7519316a05281261010),(24585,1077973174,18,0x1021b29b324761a921b0865428ea912685cb96a0509462d99b2622448b8f0e3028c08ad3a284a010c0c10),(24585,1107333302,24,0x40a72656341384509462c9b024c0890973a6d0a342e147a70a9263e528e17a70a91464ce8640405a814a0488),(24585,1140887734,24,0x1029ca93950561122918b26c08b024425ce9b458d4c2385e9c2a468bd2ae48993a8c98640405a812a0508),(24585,1342214326,24,0x409736751634ffe51c2f4f9b6a5ca91a6e48b9366431d464c5a814a0488a726555c6857095605169d142518b26c09302280410),(24585,1073781046,23,0x43a11aeff94184eb72adcf96b53c0d6134b8506666c83324cc8939d4a9d2a7598142240d9a65024561214e86c90184a3a30c0811746cd12bb4ffd66c246f9b3adcab73e58523269c307),(24585,1074303286,28,0x136edd87bbe4e16e5c3bfb33a77c6c2dcb065629187305d59b167cac379425d048a030f0e0184d125c185393647881cc240a4a70a030d048a0309228e48ae0c29c1a726dc10301d48b32264d7b2dedfeb8185c103459e14317cd977a7d1877a545ad12f4c9d),(24585,1073846326,18,0x10e72450186453a6892061bae220613975c480c271b9f6e58a99225dd1b5a744ba306a048dc2ca6812c258ea812a8d08155d9539154096110e8c1b5c28d154e5d3160c1e3d9b2b449dab5de9f3b44a99664570a666c3230eccb93),(24585,1074305078,17,0x409ac686b4a384a3930668545913b0f8887853070c59e9c5028c3528d4bbd3254ed8b15388e1386940a506169d52644889122e3c38c0a2d3a284a010c0c10)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(24585,1075877942,20,0x40a1418d289b869511c2f4e1d5224cb3264494db8f0e1d50294093022448b34e89332c08ae0cb4eb024284a010c0c10),(24585,1077975094,20,0x40a1419439923b0d4d2586a491c34a44615224c9b4e5c3075428d3326488cdb8f0e1d50294093022448b34f2c4ac348d512a4d81232c08ad3a284a010c0c10),(24585,1107335222,20,0x102850630e944dc289c3e1d92470a62c1940a121da9d6a5cab3264494db8f0e1d502540a3022448a7771709c27289526c08ae0cb4eb024245303080410),(24585,1140889654,20,0x40a1419439921f0876c19b172ccc9922336e3c387540a5024c089122cd3cb12b093604970632c08ad3a284b03080410),(24585,1342216246,24,0x1029ce8da64b612c2a44aad94e3612f48b1a12b8506461c9b024c08b0284274d8742cb3364a86aa2385a9528cc911a15de95665de9f24e0d3936e4899274ebd77a7ca91464d3974c5839d0c8082814a0488),(24585,3221264438,20,0x40a1421b19b61c491c2d0b1c12d4eb52e566eb4a385a953aa44990ecc9922336e3c387540a5024c0891229d9bb563230eb83176858e512a6569d26c093022284a010c0c10),(24585,1074368566,31,0x1365487d8030f6f8184d18526559b170df1c0c376ebc71403094a0a030b83460e372c65b952e1d58b5c1854abbc40e613869499506148b50284099326cd9f20630bd3861d9a36c48bd2a2c42d12f4c9d),(24585,1076400182,17,0x1018cda1e288e128f4e3930754893222448ada64b612cb832b16284b0308043028c0910),(24585,1078497334,9,0x10254e916559b6045499308c386170f298ac348d55c66570956051811241d58b5c185109d0eeddae54fa9329cb870ca45a8142169d),(24585,1107857462,24,0x40ab224d6cb15b0965c1959b546858a5a24ed12ac0a3024c0890973a6d4a1e528e12256e14a0c48bd2af0a1c3a8c38640405a814a0488),(24585,1141411894,24,0x40ad22556ca71b097461c5895c283522cc0a3022c0910973a6d0f2a4b092b8528317a548bc28e0c9c3a8c386168082812a0508),(24585,1342738486,24,0x13a056d325b09660518126044828102a1c8816559b52658115a748099b4282890d85b1628498d04911b0b0923874a91c268b3d3ed4b926a50ab93244ea020a0488172a5a8122118b0eb8506),(24585,3221786678,25,0x1364499103cef1c2c0890b85151a30acd8b155286aa23848dc305101010f4abd38765438156addc5c5f0b42c71818285e895b5de4d6134c093936c0c11201d70614b4ea916a4409),(24585,1073846566,18,0x439cc92287c377f48ac275b9f6e55b142e5a9d363778d51c276c1c331a0484c2d4a046e59a9d2a44bba36e8c1a155d9549018570a34553044e5d3160c1e3d9b2b449dab5de9f3b44a995c29991666c3230eccb93),(24585,1075878182,16,0x11a344a6c08b02450b23261e1dab55b2c56c2599976050dd132c0898caa1b0d22c6acb336c0c5132ccbb028c08b22c489d3a6c08924e5d316464c3ae1419004),(24585,1077975334,6,0x1021dab5571546c25599736c0a30226291aab8aa3612accbb028c0892274e9b022491934e5c390a10e833224c9202090a260e1170a),(24585,1107335462,16,0x46894d8116048a23261e1daab6999b2f44ab028c0898caa1b0d22c6aa516044ab32ec0a322c489d3a6c08924e5d316464c3ae1419004),(24585,1140889894,16,0x44a951e54e2b858117064c3d3a70ac3a4c89134c1cb2e141a9c6ca41b0a30e1a91626c09302251004),(24585,1342216486,7,0x14e9d381392287c2e8d0a4c1821b60409119d1a932a7414491c2d4a9474608ba36689202012edba74ffd51c2c08122266f9b3adcfb72a585270c5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(24585,1074368806,31,0x1361ce7f29f240c2ecc9a3698b272e982068919f1c0c2dcb962903e3e1bb760704c3c40e6181f2b0b834e4d982864e372cdca9708b830a0f65f44ec2c5fcefa384b950c8c391526559b5628589b326cb87668d8b30c48bd32f4abd38b449d),(24585,1076400422,17,0x40633684eb12dc9b542cd0a4818a3d38e4c1d873a8504912b0ddedf4709fe1c4709c3449c9b28e4c0a4c183ad3aa4589321225aa9938d613948b1a60618125c283302880210),(24585,1078497574,18,0x32813a1d0992130cb491270cc923866487c2d4b9532b4e89746ca1174603aa162a1d0a15248e1eea4b099746cc1148505ae1498386086a259b2b449dab51e9c3b44a99604570a606032008c0a10),(24585,1107857702,17,0x406342830923858444c298316711370b888985c491c298b0612f4e9c304a3564911f0926a5c3b42c903142a1225ae326b09a60618125c283302880210),(24585,1141412134,18,0x3281392283c33245610f363d0a0922261726559b3045b142e75589461c58a4c182168966cad1276a583944a995c29818604432008c0a10),(24585,1342738726,18,0x409d0d94c91584b4ba16685de1f4709fbefcfb52e54a1922e8c2d3a25d1b341e3b2a0c2426130d8a162eac4a30ea8d0b150ea5065418491c3dd49613245d1b3460aae142d2144c1d3160c12259b2b449da955b172d44a9960618115c2832008c0a10),(24585,3221786918,18,0x102743653245612d4284bb3778711c2737487c2d4bb42c54cad3a25d1b2251d18341e6b28f43a484c261b142e58eab128c3aa342c543a94197752585d1b3460aae142d30748513160c12259b2b449da955b172d44a99604570a606032008c0a10),(24585,1076465702,17,0xc66c89689646154285b936f4e087260eca810ec3889584e5cbbdbe8e13e538711c270d0708b832d3ae4db9302948b5220499),(24585,1078562854,9,0x409d0f298ac348d32992270dd99f4b09f99c4b09c32e8dba3068907562c5439176ed42a714993090a0b5c293070c12743bb7777dcc27ce2932a0c272e1c32008a45a8142169d),(24585,1107922982,11,0x4d8d224388da302612cf0a1c5468c0a4020248ab8d33e12f8d32612944ab1a511b0d2b23869448c3e528e13049e9f6a5cb3d38d4a1522802085c2831d9d0244abfdcebe14c58bad3b6cfab3668c040cac5291025187),(24585,1141477414,25,0x13644893e76c61566c58a3153ce14c370c14401043d2af4fbd38765408777b7cac27f870ac2731acac2e489bc682b0b922e4d980eb83045a7452916a4409),(24585,1342804006,6,0x1021cdb3658fe89185e9f6a50a91376ecb08978489ffdb630d5918530946245e957e5cf9bb35225e1235ebd27448b15be5dd9f3668c57a675f0977a55e9f3275489172e54bbb778ddfc2553973e6cd2830a4cad3a2518b0e2244390e2ef6fb184fab3668c2932b4e8b12804260e1170a),(24585,1073781170,2,0x4e4429106),(24585,1074303410,2,0x4e441910a),(24585,1074368690,2,0x4e441910a),(24585,1074305330,2,0x4e4429106),(24585,1074370610,2,0x4e4429106),(24585,1074370850,2,0x4e4429106),(24585,1073781172,1,0x1368d17a54c9d42451934041089),(24585,1074303412,16,0x1061c1b2b4eab36c0c29324558a1625001),(24585,1074368692,1,0x12518b4021089),(24585,1074305332,1,0x136850b8f0e1828750914041089),(24585,1074370612,1,0x489b263ff8af85e9f2ef4aa12264ea30eb830a4021089),(24585,1074370852,1,0x4d8d66cb876f4f9ccaa1b0d22ce891a3662a5322984a3d38f4a99424570a0c8c3a00875089),(24585,1610650006,27,0x10e84b938c05617668c8aab2c0ae12ab4289665c83324cc8939b3abd3af4e87288185c9930c08126a50b112b7cbd3a365818204a95a6060824881858102445d9a7664f860a8c9ab14ac48b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(24585,1610715286,27,0x43913675981123091a34e9f5025849172bcc08e1234ea811c245d123463fa60c2ecfbb346430510ac52b122e4cb938c0ce1506151a3228455c65570955a144b324cc8b32e8c593),(24585,1612746902,17,0x1021b19d2a26e1a5117085522432a14645cb96a0509462d99b2622448b10d48b624ccbc38c0a3024284a010c0c10),(24585,1644204182,24,0x1029c9958d04e1142518b26c093022425cd9d428d0a6d4b942a498d0a512f0d292385d1a36d4b926a50a91464c30540405a814a0488),(24585,1879085206,24,0x409736753a74d12c5c2d4a9724468b1a6c248e174689352e548d0ea94b0927069c91326c305464c5a814a0488a726555a25570955a15814142518b26c09302280410),(24585,1611174166,17,0x4d8f0d8c7a1ca206130d4a172aa4cab142c34e449030d0a0914061491030cc88184b4a38185a972a68a393649c98322a54b449030b9326cd272e98b2e141918b0e261ce8d1d1140c2d4a972c291140c342824301852440c352206135496061726cc9630d4b926a50aae14185cb632e86a88184a39306cca72e94a8a462d3860eb4485ad6b281ac26970a0d6b2816c2b830aa468b3c38c0c3028c0910),(24585,1610717206,9,0x11e1c78bfe23616e7d992666e8996645b962a5c986a74d8f32a384ab93244dcea34e9b27468939306ccb1a692206124e4db930648ff30185b9f2dfca0616e7db962aa040a4e18ba3261d685),(24585,1612748822,24,0x10274d8742d54d0b84d3336ccb91b34b22e132ccdb322ccb92269c3850ca052812229c98f2b2c49c26970a0cb4289a26518726c08b02480410),(24585,1879087126,24,0x1029c5d3157095935646250b85c1a145e89532b4485461c9b024c08b028426ce874286ca0d85b1628ccb92a1aa82e16a54a332ecc911269c3860a8082814a0488),(24585,1611239446,7,0x13675544703091aac6a3c38e4c1922d1c500c34280613070a7f30185b9f2c5e51c0c3fca0616e7db962e55408152a54bca06b0c0da58607d2c27c91b34a4ca8309cba62c2170a0c264cb932f1819c30368e181f4709f226d51a32a0c272e94a8a10b44a70c1518b),(24585,1613271062,17,0x1018cd4450f0d288b845cb9743a491c248daa349c328302918b0e154893222448875a6956c25981460496855c183ab16284b03080410),(24585,1644728342,24,0x1025cd9d4a85ab9418916854e1b6c5ca1665429491c245b176c50b12f2aa70b83868305461c5a812a0508ab224c6c56170965c1918716296890b44ab022c09302880410),(24585,1879609366,24,0x4093224cdc59170a30e16895566d51a1628cd5d31570955a144b028c093022425cd9d4282890d85b1628498d04911b0b0923874a91c268b352e49a942b6a948bc249c1a726cc910c8c385168082814a0488),(24585,3758657558,17,0x1026c39cc69445c2668506552436135ba48e1dea4709ade94b0b83464b1824d4a352e5432a142e731a12f56d1c2a8d1b28a0c194e5d295462c5270c1c2cbe5b4709b526548b50284889162458ef26b0b9366851912f0e3030c0a2010c0910),(24585,1613336582,4,0x4d9d1f1949c344cb19512b0cad23865444c3e4a8e1292b88e13848d3936e4c19228c587150e3b795dbebe134acd9f2e98b24282d70a4c1c309910e34791e68c615468c54385cb24282c52d12943a40c15008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(24585,1879674886,4,0x1363ceab558d64911309299113096726dc983244be928984ad55111f09150a270d9ad42709b34c284e1318a8561e315309ac685309833aa88e1225eacc88f848e53158691a6c48b96ad2a43e1258ca4e1a265a912ed0b15288c58a0f0e2c790e31615c3a308e122acd9a5264c174c58aa4282d70a4c1c309910e34791271658c3a308e122acdaa3464c172c94aa4282c52d12943a40c15008),(24585,1610652050,2,0x4e4429106),(24585,1611174290,2,0x4e441910a),(24585,1611239570,2,0x4e441910a),(24585,1611241490,2,0x4e4429106)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25)
end Cert26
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
  ids134217750.map (fun h => (134217750,h)) ++ (ids24585.map (fun h => (24585,h)) ++ ([]))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([134217750, 24585] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact False.elim ((by decide : 1 ∉ ([134217750, 24585] : List Nat)) subd)
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 9 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 129 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 2147483649 ∉ ([134217750, 24585] : List Nat)) subd)
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 22 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 8201 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 268435465 ∉ ([134217750, 24585] : List Nat)) subd)
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : 278 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 105 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 32790 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 16777238 ∉ ([134217750, 24585] : List Nat)) subd)
    · refine ⟨_,_,_,work134217750,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work24585,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · exact False.elim ((by decide : 2105353 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 268443657 ∉ ([134217750, 24585] : List Nat)) subd)
    · exact False.elim ((by decide : 2415919113 ∉ ([134217750, 24585] : List Nat)) subd)
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([134217750, 24585] : List Nat)) (hd : D ∈ charts (count u x))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
