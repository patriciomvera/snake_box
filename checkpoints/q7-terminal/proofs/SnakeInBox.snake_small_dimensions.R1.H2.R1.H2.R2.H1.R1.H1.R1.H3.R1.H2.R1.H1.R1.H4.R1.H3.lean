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
def b0 : List Entry := [(2105353,537002934,31,0x4d973eb436e4cbc62cb832e3c38553a762ab02842c98766892b14ecc9ba952b4e9d02456114f8d3030789260cb071c20dcb35285d19316321d5993ab4e54e8d1e24293066859a103851b9726bc72d18bc58f),(2105353,537019062,6,0x26ab429c3b595436134ac52010d8f2b1edcf8b3641b126e4cbd3a102d6550d84d28148c5b63ca06343820c136a5db126840a16),(2105353,570557110,14,0x1361d5af0234ba168001430243420042719a5c79a1c306db125c283086840b1497599926e5970614ccdb5285d79f26bc58f8156a438d229da000c05090d010809c66971e6e7cd986c4970a0c2db932c5e4566049a165c1853030d4b94587082d1eb040c),(2105353,604111542,24,0x102ac3a7666d49f18003014242c0420271ae3c1872b1459c1c18ecfab1e64d8bad539c86c2e0c9c0cdcb132ec093028426c39766accaf18001430242c2004271ae3c18b332439c1c28ecfb32e64d939d339a86c2e0c9c0cbc70b1ea052020a0608),(2105353,805438134,8,0x50a15e5cbaf39448ac2e8d1e4c1940c5e38f8f148c5b3364e74e50286461cd83363c59a9724526ce9c9a83624d8a160c7a5c3af4235acacab09a5c783142cbcfb32ecc91336bc58e1ea05281861010),(2105353,537004854,22,0x5586dc9b70e5e6ccaebcfaf0e387c7a730e0616c18923261d68f18d0e352ed0814),(2105353,537527094,7,0x4d9f2eb566a50bae3d18b2e0c2870cab32baf3ed0b34207178e5a30a272e3d18b),(2105353,537020982,20,0x11e1c74d0285a6c7a51a5028c34382168c6c49a102c1898fa75e3360c58923261da97),(2105353,537528886,14,0x136bd6fd70f09eb93381e139fcc1e13c5ae4ee0784e2e3c19a942ebcfaf0e3e055a93db9f6e1cb179162b2e0cd0b3024b8f1a14c0c14587082d1eb040c),(2105353,541198902,7,0x14ebcda755940b0ca896132b0e087460d30205090c5e3cf9b9f193861cdcfa71e5d193),(2105353,570559030,7,0x57a75674e5a307b63d187360cc0814245a7cda8b0e3528dcb270cb040c1cdcfa71e5d193),(2105353,604113462,20,0x57ae8c98781326d75e7d7871e3a84e6c1968f5839b1e24a0c0c68704342059a97),(2105353,805440054,7,0x57a75674e5a307b63d187360cc0814245a7cdad02b485c298182440f3528b040c6e593861cdcfa71e5d193),(2105353,2684488246,20,0x438f5e04c8f6971e9469b125c2830e6870434205968c1e4e9d79d3168c1ed8f3439187360c58923261da97),(2105353,537021222,20,0x57ae8c98780d08340859a97),(2105353,537070374,20,0x57ae8c987991ebd3a6f8e0616c19b1e246cfa3261d68f18d0e340859a97),(2105353,541199142,4,0x4d8752ad06648b9c8e903352e509d75e7d1934e5c38fa8b0e242831010),(2105353,570559270,20,0x57ae8c98780d08340859a97),(2105353,604113702,20,0x57ae8c98780d08340859a97),(2105353,805440294,20,0x57ae8c98780d08340859a97),(2105353,537543462,22,0x5580d083408521cfb569b123d28d2b14acd8f6e7c5b528dc397),(2105353,571081510,14,0x1361af16bc38f8152b565c783352ed0b3024c0c14587082d1eb020c),(2105353,604635942,14,0x1361af16bc38f8152b565c783352ed0b3030c0914587082d1eb020c),(2105353,805962534,22,0x1561cf9d39b1e0cbc72d18ac50f6e7c5b70e5e03420d0214),(2105353,537004978,2,0x1429b52e511934449010),(2105353,537527218,2,0x12e84ead18b0e4419a97288892020b460f442918b),(2105353,537529138,16,0x42850eaa72e1c3302849002),(2105353,537594658,2,0x1123ad1e311874419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(2105353,537004980,1,0x50a6d4b94ab528549d3968f19187363c70c360c58bd7a75e74e5a307c61cd8f1f36d83166a5ca12464d010),(2105353,537527220,11,0x1026d5a93e35e946970a5c7830e6e7cb4f9d3ab078000000000000063726559b6061d1a2428f260cdcb1f5838e17af5ab265c3831e3ec09342cc0c3438d4b94193a74caa99b162ed0a1c3cbcfab361958a5e3968c1e41181),(2105353,537529140,20,0x10e0569b5bc306c2b871e68706271e1981268588078f5e6575e7c73438b461640407a30e05a97),(2105353,537594660,1,0x13624caebcf8e6a5ca0f8f3ea2c3839a942eb478c461d004),(2105353,537920438,17,0x14e1d7a6922061604093b34ecc9f563c59b976edd097c940615e38518347d8991e8c5b336cc931204da97),(2105353,537922230,23,0x51a7228b990c941e1746851b32310086060910a165c99b56f18d9c264f5ef328f09e7071c193461b9f666d0086e58833244da91),(2105353,537936566,11,0x53a6d4b919b2205360498112062c2c38808283128d0818ac52b1e6d193),(2105353,537985718,11,0x53a7469b29f19b061cd8f167669d9f563cd99245e9d7a75f9491c2ecd3b327d58f36589352e45193),(2105353,538444470,24,0x102acc91326de8cb83165e7d71e1e39c1a14e0c9cbd7af56f321b0863438fdea469b9f2d70f4f9f3a7260cdcb0a7878f8b5839c1938b478c2ec093022426cba3425369078579f1c49c1a3365c99226e74ca31a236122e0c9c0cbc70b1ea052020a0608),(2105353,542114486,11,0x53a6d4b919b3930691029b024c089030b040e18ac52b1e6d193),(2105353,571474614,19,0x55972edd09131c1c30b462010419923429b9f1eccd9797025d050605081eccdb32ecc931204518b),(2105353,605029046,27,0x43aaccbb3224e6c0914d8126044c109d3bca86c27961c0cb070818ac52326ac78b),(2105353,806355638,27,0x43aaccbb3224e6c0914d8126044c10a35ec3b34a0c3b327da972280808562919318ac78b),(2105353,2685403830,27,0x10e6ce9c9a9b624d8b960c7a440a6c09302240c2c103862b14ac78baaccbb3228c593),(2105353,537922358,7,0x53a75e9d79b30e0619cf9406114d8f261c1862f1e7cd966040911a34e9d19f340ce11cc0c1936dcfa70cdcb1220d48a71e5d193),(2105353,538444598,7,0x4f9736b4f6e7cbc62cb8f2e0c3050eaf3a72a98f8e1a147968c2c9c32f1cbcfa72e3d18b),(2105353,537938486,7,0x136053a74644cc95845303065b96249c317a6c09352e448589469418404161c502840caebcfa72e3d193),(2105353,537987638,19,0x11ebd5991d36500d859922c1842d18bc73132ccd913e3e7c64c1ad56ca71b086356bfcaac26970a5c18f0e5a307b73eccdb324dcb33225d187),(2105353,538446390,14,0x136bc0913243850785c1a5c78c1c5c18510a14685490785c1a5028c1924808086a44baf3ebc38f81563c89fe0c1e16e58fb0246170a0d7bc9a3c279b9f6e593860e5ec3132c0c1120b0e2d1eb040c),(2105353,542116406,7,0x14e9c0a6cabd492385d993ee8c3a1468d886040911a33db9f8c3938620d48a71e5d193),(2105353,571476534,18,0x10e6c0a7229bb7469b9f36298186e58bb022427d79d39b063ca05283059b973eb072020206575e7d3971e1eab322ccb93),(2105353,605030966,7,0x136053a7464329158451960613866e58917a6c09352e4484ea74d94e6c78b1240408a72e1960e502840caebcfa72e3d193),(2105353,806357558,17,0x11e1c08f5e85ae72ab09a666d40a6264c16664830862409ad183e9c0af4ebcd9d39b1e0cb0728143178f3e6cb086040923261da97),(2105353,2685405750,7,0x51a7369d190e5948ac2e8d1b4e1851960609372c310084e3cb90a75e9c07761c6d2c2b061c7260cce9cb478c9439d0a7479d18342181036589352e45193),(2105353,538460726,7,0x12e6c096aa7e4f9585b97a459d1e3ee8c3a2468d90502060aaebcfc62c9c3272e3d18b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(2105353,538509878,15,0x10e74e4d5db175e7cb1e0cbc72b142e64caf3a681cc2a0c0a4e18b2f3e7042f1c9cba3161d68c),(2105353,542638646,12,0x47871d34091e643616048c2c3841a915c296081c18597973e32e0c38523161d68f),(2105353,571998774,7,0x13e5cdad3db9f2f18b2e3cb8328103050e993a757996dd9b7c68e163c2938610b462f1cbcfa72e3d18b),(2105353,605553206,14,0x4d86bc5af0e3e055871e4799558581230b8506173db9f462d3860e5ec3132c0c1120b0e2d1eb040c),(2105353,806879798,12,0x438f3e04f8f22d6550d84d30246171e5c283372c7da9120b040e2e2e5cf975a7b73e5d71e3718b2e0c38523161d68f),(2105353,2685927990,12,0x438f3e047916bccaac26971e6048c2e141961c6a4482c1038b8b973e5deace891a5c7961c3718b2e0c38523161d68f),(2105353,537922470,19,0x55a16f18d9c26626518d8435f9f2970a1c7968f186900420dcfb72cccdb3245e0509b4abf7cc784f9ae63630f394784d161fcc6c615870631326199208ccdb32ec4811),(2105353,537936806,11,0x53a6d4b919b469d3a36bfa99c279d9f32c0c172442bd3bea4b0b02048fb52e4651a562862b1e6d193),(2105353,537985958,18,0x43a74da912f367ce6539b062cfcb9e7668fd490185604946872b143158f362eab322ccb93),(2105353,538444710,6,0x40993663cb4c092e14e0d302260e2e3cbc58f1d20c1e196b850e9231b0d52478570a1c2d68f18426cc9538f183c2f8fbe2c78d2a70a0f0dc50784f1a1472f58e0784e2f3e98b2e3c3a64eaf1ae3612f69b127c68b1e562979f38acdaf1c2d0101e90604),(2105353,542114726,11,0x14e9d7a6c981024ecd2b14ecc9f563cd91a34e9d16574b0bb34c0c3b3eac7993648835225d193),(2105353,571474854,27,0x10eab32ecc8939b029d3b53ffa9bc239f9f3d3e50e767cd303048bd36049a9722427240cb0704562862326ac78b),(2105353,605029286,27,0x43aaccbb3224e6ceaa41b0a4081864a1cac52326ac78b),(2105353,806355878,27,0x10eab32ecc8939b029d19f4f8a99c2c0c3b344873b3e64bd36049a9722427240cb0704562862326ac78b),(2105353,2685404070,27,0x10eab322ccb939b029d1a76995d2c2d8b1e6061d9a2464bd36049a9722427240cb0704562862326ac78b),(2105353,537987750,4,0x1226cc993382615c78e2e0c3878a9d39558f192b0ba3665d123570c1e587052c1cb47a40c31008),(2105353,538002086,17,0x43a75f9bd1c2ecc9f563cd8b976e5dbad326200821f1c3d48b33246852d187d8991eccda3164da97),(2105353,538509990,4,0x4d99226103c2b830a5e2c70f9f3a74fb1e771e13570c2c38acd9f3c2920616b072d1e31008),(2105353,542180006,18,0x43654e9d17664d97a75dd9f36d4b91342eab32ecc893),(2105353,571540134,27,0x10e6cf9d2abd39cd83122cfcb883cecd1f80b022c103958a18ac78baacc8b32e8c593),(2105353,605094566,27,0x43aaccbb3224e6c09c9032c1c1275520d8432c1c80208562862326ac78b),(2105353,806421158,11,0x53a6d48979b3e54eaf4e7360c48b3f2e7843b347e02c08b040e18ac52b1e6d193),(2105353,2685469350,11,0x14e9b52e466ce9d013536c49b172c212040c7a02c08b040e562862b1e6d193),(2105353,537938726,7,0x14e9c0af193062c1181024468cda74e8b6ca58653a1469818326db9f4e19b9624310044e3c835225d193),(2105353,537987878,7,0x4daf4ebd3a73950a9921f08e9ca85363c98706e5f470ba3cecc9a246cb113f4e7d36529d0a34dcb1258107373e6d3866a44b8caebcfa72e3d193),(2105353,538446630,15,0x4c8932a703c2b85270eb8f0e0c72851a15593290785d1b347881e19840f08e6c79b9f6c18b270e5cc19251ebccaf39c283c229f1e3e7130e2c1a7465098452f1c9c3076a5c8a0201168c),(2105353,542116646,7,0x14e9d79b4e04c90f852065838230204862f1e7cd91a3367d3a745b652c3c4cce134b0e30306491b4e187373e8020c20d48a71e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(2105353,571476774,7,0x14e9c0af5e6447c2bc79f8c393062c1181024468cda71a9bb94e851a36dcf8e6e589270c8020c20d48a71e5d193),(2105353,605031206,7,0x4d814e9c69545948ac26581814393866e58917a6c09352e4484e542960e481820caebcfa72e3d193),(2105353,806357798,27,0x10e6c0a7467d36d94b0d834c0c372c487270c65b9f2f4d8126a5d899224272a9ce8f1a14b07240c106575e7d3971e1eab32ecc893),(2105353,2685405990,7,0x1469c4a71a8b96d94b0f17b384d2c386ccb03039b9624310044e1938f2e429d7a70266d2c354cb617429d1e35187260c1181036589352e45193),(2105353,538460966,7,0x4b9f36acb55cbe5617665d1e342888c6e5cf9baf1168c8c113862cbcfa72e3d18b),(2105353,538510118,14,0x1361af16bc38f8f2e7be38185b973eb8f0a462c3cbaa40308b5c2971e0cb0e2d1eb020c),(2105353,542638886,7,0x4b9f367ccf8f85b973eb8f2c38b832c083070a893a6284c22822d18bc7270cbcfa72e3d18b),(2105353,571999014,7,0x4f9b2e7d67d61f0966e5cfae3cb830a581060e893abce98a1308a2c7822d189c32f1cbcfa72e3d18b),(2105353,605553446,10,0xaa1cd813df287c2dcb9f5c7882c08b830c5e3c38e9f1e6ae18187230eac78b),(2105353,806880038,7,0x4f973604b9f59f587c25971e6e5cf9b20b022e0c3050eaf3a24e98a1308a087968c2c9c32f1cbcfa72e3d18b),(2105353,2685928230,12,0x4f9e8c587811e5cbbd3365612d5a9167449d18346d71e148c587976bcaa4c26251a461c5ae14b8f06587082c083968f),(2105353,538004006,4,0x13644c90aa9e4e15849ba36e0cba24e8f1a307050f8f5e9de99e4b09e6e7c935225e31658711930e9032d1e31008),(2105353,538511910,4,0x4899363cc7040f09c5c7979f2ebc3ae0c3c70a8f3a77919584f0a0eb47ac1c9032c3831008),(2105353,542181926,12,0x4f9f4e9d36539d0a7478d12226db973e8c98780b022c103968f),(2105353,571542054,14,0x1361d7b56ad2e3c28c7796384d3336cc9372ccc8975e7c9af0e3e02c08b040c),(2105353,605096486,4,0x48913154d70a130ae3cbc3ae0c3c71c302a72d1ea852c1c9032c3831008),(2105353,806423078,14,0x1361d7ad1242e14804043d6aa9dac2b851a5c7833324dcb3322ccd975e7c9af0e3e02c08b040c),(2105353,2685471270,4,0x4c91363c3accc92e3cdcb132ebc3ae0c3c50e8f3954ea6e8dba24b0e3a3078d2326283ad1e9032c1c31008),(2105353,538526246,31,0x4d812e3d520d843230e2d40a111e5cc50f85b97148c587481900808321af16bc38f),(2105353,542704166,12,0x4f9e8c58780b022c103968f),(2105353,572064294,12,0x4f9e8c58780b022c103968f),(2105353,605618726,12,0x4f9e8c58780b022c103968f),(2105353,806945318,12,0x4f9e8c58780b022c103968f),(2105353,2685993510,12,0x4f9e8c58780b022c103968f),(2105353,537922482,2,0x1469b52e889114041193),(2105353,538444722,2,0x12e8509765c9936608a2248080f462d10a),(2105353,537987762,2,0x53a6d48974449193),(2105353,538510002,2,0x1225ad1e3118b4429008),(2105353,538446642,16,0x42850eaa72e1c3302249002),(2105353,538511922,2,0x47908852d183d1064021187),(2105353,537988002,2,0x53a6d48974449193),(2105353,538510242,2,0x44968852d1e31106401118b),(2105353,538512162,2,0x1123ad1e311064011187),(2105353,537922484,1,0x145010464d091),(2105353,538444724,1,0x142855a2caf466c187373ed8f1696e853a3668c97246118b4041091),(2105353,537987764,1,0x14e9d1a6caf466c187373ed8f1690e853a30689193680417464d091),(2105353,538510004,10,0x40873558f5030588ab3644cacc9d1a2518b2e0cb8f0e303e5cfacc9d1a2518b2e0cb8f0e36b478c2e848a31680401),(2105353,538446644,7,0x41816ad3bb5cb6561147cf1bad5eb4dc8c1b0be383138f0cf871f3d48b1a62658126061a972045181),(2105353,538511924,7,0x1020cd995e73c99c2b0be3479418149c3165e7ce2f1c3e7ce9d6bccaac26b6486c2d8b12587031e5028fa830b072d1e31a972221181),(2105353,537988004,4,0x41876ed5a716950a7c39f165830e183c7eb57adde43617c3831f3d48b1a6649899666d9972645001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(2105353,538510244,1,0x559b3224b98f3f71bc3fd4e613460e1b5c2971e0cbcf8e1f3e7cb977ab3a246961c5c185372cfcf1b3e3968f185d004462d091),(2105353,538512164,1,0x1566c49932a9dcc2b8f2f3e7170a1c187c79f3ea906c2dcb1f587170a1c1968f185d1874011091),(2105353,537924022,11,0x53a6d4b919aac4ab1e6d193),(2105353,537925814,23,0x146833244e8d391229aab0e141e13839d1a36b478a12c0c12336ad5bc632b099146328d0c3e651e17071c193069b9f6e5999b66489a01041a91),(2105353,537940150,11,0x53a6d4b919aac7ab126d193),(2105353,571478198,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032630,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359222,11,0x53a6d4b919aac7ab126d193),(2105353,2685407414,27,0x43aacc8b32e4e6ab12ac78b),(2105353,537925942,7,0x4da34e9d1a73e06d2c3c4d0613439b9f36c0c196e589270c5c857a74d1240c2c08127264d9f6a5c889aebcfa72e3d193),(2105353,538448182,7,0x4b9f2e7cbabcbe4e19891f0ae0c7ac9872648b72e28f9b1c265aa93565d07449c9836c4811326852f1cb44a72e3d18b),(2105353,537942070,18,0x1026c3aaccbb3224ebaf3e9cba3261c7d0b128d2932454185a3d40a1222448554dd1b644cd0a12c0c2010c0890),(2105353,538449974,25,0x136ac091e621e17070c10a590f0f948785c1c30808084e1cbc0af1e9183c2bc7063f5e99a3c25978e4e1979f0ed4b88624088f81567c79f88c1e16e587063f3f19a3c2393866e7c397624482d1ea4409),(2105353,542119990,7,0x14e9c0a6cabd492385d993ee8c3a1468d886040911a33db9f8c3938620d48a71e5d193),(2105353,571480118,23,0x10e8d39f4ddccd9d85d1e346c7270cdcfb72c488271e1e84f9122d7f89584f7796384d0a30b44b3363db9f4021b9620cc9230e4da91),(2105353,605034550,7,0x53a6ca9d79ada48e172644af1e7cd966040911a34e9cf99b4b08e36dcfa70cdcb1220d48a71e5d193),(2105353,806361142,23,0x10e84f92e6462c9585c1a1460cad123db9f666db964020833244e6d1a746453553245611ce8d1b14658186e589270c80410464c4a71e1da91),(2105353,2685409334,19,0x15685ab5695475c3d7061c28f18b3e779617070c5b326900820ccdb72ccc9178f02bd08f6bbcaac26999b0ca053132619922cb44881eccbb12045187),(2105353,537926054,23,0x146833244e8d3a779e1cd920f09ee170f0bb3e6af3c38d8f373ec8d1636c0c12336e3650c36b18dec2e0e1e306728d0c36728c9c225c193069b9f6e5999b66489a00841a91),(2105353,537940390,11,0x53a6d4b919aac7ab126d193),(2105353,537989542,11,0x53a6d48979aac4ab1e6d193),(2105353,538448294,9,0x13e5cf965121e154a0f0de7871c986e59f9e2ee4899a19121e120f0e3a3ce8c3a24ecc9a147cd8eb56ed5c9d6a3486c24833e2cf871c3c7cc4feea8f09f9438d2b36ac529322d68f),(2105353,542118310,11,0x53a6d4b919aac4ab1e6d193),(2105353,571478438,27,0x43aaccbb3224e6ab1eac48b),(2105353,605032870,27,0x43aaccbb3224e6ab1eac48b),(2105353,806359462,11,0x53a6d4b919aac4ab1e6d193),(2105353,2685407654,27,0x43aacc8b32e4e6ab1eac48b),(2105353,537942310,7,0x53a75e0464c182166040911a34e9d19b79e6d2c27a53a146938640118181264db73edcb124e3c835225d193),(2105353,537991462,7,0x4da75e9d3e51270b93248d96234e9b29cb873a14e8c3a3c69b96246d3866a44b89aebcfa72e3d193),(2105353,538450214,4,0x156850a2c92103c2dc3b60c5aff74b3856891f6cfba3ce8d9a3248c178f5e3d7b56b0483c248c2a15dbe1e1b0f0e7288784c3b326cd5a7e6db125429f1a3cb449f4c383161f18e261af3462612cbcfaf1c3e7cd8d1270f71bf85c9b32253163e987271e183b52e45010),(2105353,542120230,7,0x14e9d79b4d2449c2c0812b261c9912bc79f36468d3a3367d399b4b0ca7428d121c9c32008e4c09326db9f20d48a71e5d193),(2105353,571480358,7,0x14e9d7813222614c182166040911a34e3537729d0a346db9f1c802270cdcb1220d48a71e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(2105353,605034790,17,0x478702bc7a1954c616264c2a14987062ccc92d1211890263e9c0653242614c18b046040923261da97),(2105353,806361382,7,0x14e9d7a75e04c3898530608bc79f365981024468d39f4e8f0da586c1a6060c9b1cdcfa70cdcb1220d48a71e5d193),(2105353,2685409574,7,0x1469d19b4e353bdb4b0ca7428d1b1cdcb30304849940113864e3cb90a75e9c06d2130ccb0985d1e35187260c1181036589352e45193),(2105353,538464550,7,0x12e5cb9f579289c2e4c916e5cf9b1426ac9815d79f8c5938608c4819229cbad123d18b),(2105353,542642470,17,0x47875d79f163e5cf97cee4e17264d9f132604b98a1308a5e3938608c48195a247a3161da97),(2105353,572002598,7,0x4b9f3e5d596d944e1a1c644e120e8c3a2468d916e5c51f1c265aaaf2db58ac2e891b2cbcf9a5e385270cb44a72e3d18b),(2105353,605557030,10,0x10d54b9f565b651385c993645b973e2578f1c1e6ab12ac78b),(2105353,806883622,10,0x10e7cb973eab65138797c9c2e8f1ab261c9922dcb9f362475796a9b3a24e8f1a36b44965e7d3974e1978e1e1e6ab12ac78b),(2105353,2685931814,7,0x4b9f2e5bba18b656120e48b93066856ac9cb86a45883a24f0e3a30e8f1a362870996aa5c9adbac5612ce8f3a3064d9a14bc7270c9cbad123d18b),(2105353,537926066,2,0x1469b52e889114041193),(2105353,538448306,2,0x4b96b448f442918b),(2105353,538450226,16,0x42850eaa72e1c3302249002),(2105353,537991586,2,0x53a6d48974449193),(2105353,538515746,2,0x11e3c68d6b2a9bc26d1122d28d2f3e3910a4010b8f461d106),(2105353,537926068,1,0x145010464d091),(2105353,538448308,1,0x4bab425cba1d24561746890a3660ba1223d089404118b),(2105353,538450228,1,0x136ad1a14195291f869992c2d830e6e7db1e2ddd2ce1746cd123064b8f461d0894041091),(2105353,537991588,1,0x14e6d1a74e96d2c3c52ce17460d12be790047e7cd991e84497464d091),(2105353,538515748,27,0x1060f289385c9922266d57767fa9bc2e851835fe34e1337cf2008fcf971e8c3a12284481),(2105353,545264054,19,0x4b96b448fa156d58f31830993d272809c225d9934d0e3030d0b1420cc933226d18b),(2105353,545265846,17,0x5081528248878599324e0d3832714091062458a7c921e136684b1328043030c09312641a94),(2105353,545280182,8,0x14283528465cdb56d79f464c92b363e51a16a05281261010),(2105353,578818230,27,0x43ab42458bcecfba3c69a1c14c0c342c8041028cc933224e6ab12ac78b),(2105353,612372662,24,0x40aac0a3022426cba342a5492385c193849a94228c98b50290101ea0488),(2105353,813699254,24,0x102ab022c0a109736ddb7068cab368c9af3ebc70f16a052020a0488),(2105353,545265974,17,0x54a1421d49a89206172644b8b0187f980c27979f5e396894e187960ecc99230721d39bfc0de15e7c7f30138449b626581860483b12641a94),(2105353,545788214,27,0x43973e5cf6ca270d5a18c056120e4c147244cd0ca0270907461d127664d1f14384de97fcc561145978e4e1af9e5e7d6891e1e6ab12ac78b),(2105353,545282102,16,0x4890aaad38e983230ed0b136048a53e4a2709b624d812626489a14b4789aac0a302261008),(2105353,545331254,7,0x1368d3914d2280c2e8d1214e4c1b32892061914d2280c371e1c7478d1214e4db93065a942346d40da384dd502384d3528a051152654181026f5e9d7a6716c2d0a1c1468b5bb74e9c8a60670887460911326af9b3cbcfad129c32f1c3d193),(2105353,545790006,20,0x142050a3e529617069c1c32a0498104a458b1232c43c39631e10eb478a34644b0308043438d0b302441a91),(2105353,549460022,8,0x51a1428f94a985c1c32a0498284e84da0caa38386999324a050f5024c352845010),(2105353,578820150,8,0x142854a14a48e1664c93834a049c22628d0a136d5c7870f7755384d3336a05230e3d40930489b52251010),(2105353,612374582,16,0x5591629c7cb11b086461c9b024d0b2d1e65a1c12c0c14914f96c9c26d81212c4cb030c0a312645008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(2105353,813701174,24,0x102ab022c0a109b0e851a1699512c2d8b1e666dc1a2464a506649a94224e75bb6e0d19be6d1933cbcfaf1c9c3071ea052020a0488),(2105353,2692749366,17,0x50815285b766d99324e0d3832714091062458a7cb64e136684b1328043030c09312641a94),(2105353,545804342,8,0x14283522526cbb56eaa52c26579f248c3ab3728d0b50287a81261010),(2105353,545853494,9,0x439f2e5cf987030be5018727c0c2e891a4c5971e0c39408146cf879f1e7c87efb00617c68f18526559b3e1872b14a44230e2d68f),(2105353,549982262,18,0x4065428517064c14a151c1c30d4a113422ab028c0890),(2105353,579342390,24,0x409b2ed5afe94b0923ddd54e134bcfab368c3af1c2d40a1ea0488aac08b02880410),(2105353,612896822,24,0x102ab028c08909b2e8d54b384cd4a15248e124e0c9c6a508af3eacdaf1c8c38b50287a020a0488),(2105353,814223414,24,0x1026cbb76bfa5ec278cd1a15248e1a96470ce88d8431674789352845c1934bcfab36bc7230e2d40a1ea0488aac0a302280410),(2105353,2693271606,8,0x14283522525cdb569954a000620002a2cc02038c8b83271b066c50b123d47ba91c245c1934acda30ebc70f16a05281261010),(2105353,545282342,16,0x55a719306461c9b42cc0c302452a54796950a7c68f1c60618122cc0a312645004),(2105353,545331494,22,0x5587126804c212a4f7dc030be3c7ce261c9c7a608183dab4e2dbe3e70c31327999ba4699922646746bcbcf871f1ce1c0c21e1dea4c891a5e7c9af0e3c753ca4030936c48353f32030936c49b063cd0e3522d0214),(2105353,545790246,4,0x50a942854491130d290985c8932e241e14c1db1e0d5388e17429d1e7064d1c2460b11a17a83294e851a2439a16b879a1c30903352251010),(2105353,549460262,4,0x51a1423d1a1e52ce1666c92d12647a30e9035c3cd0e18284e8506551c491c2e0c9c7478d332648c352845010),(2105353,578820390,4,0x142854873222614c18396664c911a3423c6a17979fb879a1c30387a30e903342c489b52251010),(2105353,612374822,24,0x1028d0a1e30961685893438509d4a10d94c909853062c1d9932471a942212ab028c0890),(2105353,813701414,4,0x51a11e8d08ce59612c3dd2ce134bcf981cd0b333649689323d1874818a13a152843612130ccb0985d1e35187260c1d99330589352845010),(2105353,2692749606,22,0x558142843a9324261991130b83268e461c98307664c9180951e5376c4c9b7c68f1c60618934011812204603408d0814),(2105353,545804582,7,0x12e5cb55268719158483a3065d12346d79f4e1850f973e5aa7ca270ba3cecc9a367c52d1e2518b),(2105353,579342630,4,0x142a50a1518491c32fba91c22dd1b7428d1c2460b11a0ca878c2584c343869a1624903352251010),(2105353,612897062,25,0x1361f75538558a566c5cb54bc70a462c38f872e5cf55438c4ac241c981c7dc9136283ad1ea4589),(2105353,814223654,25,0x1365c3bd2ef64b1585d122c28d5f3cbc7270cbcf87376bfa5ec27bbaa9c26958a5e3979f461d59b163e5c39f2d550e312b090726070a7668fb9221cdad1ea4589),(2105353,545347622,4,0x13644892aa9f7915849ba36e891a326050f871eacf7ef92361c9f270963c7d99b62659922290a0627569cc90f85a162490314987130d491ca24e17264c2aad4dd1b3ce24561746091a14713160cd4a11464c3ad1e25008),(2105353,578885670,17,0x10e6a24818491c4c3527b88938652a14f8d1e3e713164c3830489527549ef8f9c6c48f2814987160c8020813124225098452d128042f1c113861e1ed5ab4e15475c1970f1c714083028f56ad52a7790d85f0e381031ea458d3336cc9230e4da94)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(2105353,612440102,19,0x55813634f20d8434a1d671a59c265418143e7ca1ca052d1e2444790aa449c582b0b43864c342c3852d123d2064020214a95a4cfc9f2709f5a3c4b132ccd8640202522ccc9352845187),(2105353,813766694,17,0x439b027143898454c3898474f7efa24e17264dbe893879449c26e9ecfa5849393664f1f4c5930e0c122549d4e7f2da385f1a3e6db123ca05261c5832008a4c8813124c890aa9ba24e4d9a3028cad128042f1c113861e1ed38b4a0508315aa56933e7be3e3968f128041e081a91634cc9230eccdb1324da94),(2105353,545266098,2,0x50a0d4a114449010),(2105353,545788338,2,0x4b96b448f442918b),(2105353,545331378,10,0x102143b2e4cb336a0c33224c9281221102),(2105353,545790258,2,0x50a0d48944449010),(2105353,545855538,2,0x47908852d123d106461d008),(2105353,545855778,4,0x10a1c2550aa3891584e3a3c49316349870a4e3c3a42819002),(2105353,545266100,1,0x1451934041091),(2105353,545788340,1,0x4ba1425cba1d24561746890a3660a21223d089404118b),(2105353,545331380,1,0x126453914fa48ac249d1a146cc19464d0914021089),(2105353,545790260,1,0x1428cda141952c2585a1c2ddd2ce1746cd18248c38f32844944041091),(2105353,545855540,1,0x4dab26448557b198ac25979f5c1971e1dde2ce1746cd0a3064a230e3d0914021089),(2105353,545855780,1,0x559b1a35e954ace34b384cba304851affcab0ae147979f6870b0e9e41b0d53c98570a1c187a30e510044245089),(268443657,537924022,11,0x53a74ead8c1203098b14b20615224ce088185c193068a9760409119aac4ab1e6d193),(268443657,537925814,24,0x17af46bd3605abe82b08a6048828102578f3e18b0e80e08381069e1e),(268443657,537940150,27,0x10e84996aa7bb3e6852d1e2500820cc933224e6ab12ac78b),(268443657,537989302,15,0x4997265c3c60670b322ecd133665418142245eb554046134acdbc307979f5e3842b142d689),(268443657,538448054,24,0x5ebd1af4d816a8283c2ac58a6048828102578f3e18b0e80e08381069e1e),(268443657,540020918,11,0x53a6c6052ca385c1810a449960408929aac7ab126d193),(268443657,542118070,11,0x14e9b281629652c265489706041a60409119aac7ab126d193),(268443657,571478198,24,0x5ebd1af4d816a8289c2ac58a6048828102578f3e18b0e80e08381069e1e),(268443657,605032630,27,0x10e856af3df0e7e3cf9ea45883324d4ab32ecc8939aac7ab128c98b),(268443657,2685407414,24,0x40b57ad53df25b0b32e4cd9614e0d3024c0890bd6a6cb5e2c7921ce0d2814808281221e1e),(268443657,537925942,7,0x14e9d3b18240613171d1e7460d1b60409119b3a7ce5429f1a7e6db963e7af5f31d84fd2da64b0927c69f1f3d18b0e129c3271e5d193),(268443657,538448182,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e36685270cbc72d123d18b),(268443657,537942070,8,0x58a17253a147891ab57ad54da585993365892814f0f3834e0ca81261010),(268443657,537991222,26,0x1727c8aa0230c6ace89272e1e70614216891ef8fbe2cf871e9338e240c23a8240c22968f12e0cbc3ce0418),(268443657,538449974,24,0x5ebd7a6c0b595056114c091050204af1e7cb0e80e08381069e1e),(268443657,540022838,24,0x17af5e9b02d5051385c1914c091050204af1e7cb0e80e08381069e1e),(268443657,542119990,26,0x17203820e04189f22858aa923099742892020216891ef8fbe1cf0c1e),(268443657,571480118,26,0x5c9f2285549185d0a24808085a247be3ef8b3e1c7a03820e0418),(268443657,605034550,24,0x1029c9ad7bbc89c27d99b2e25c19a4589b022c09109b7a7268752c361a9f1b0b33649b97265832f0e7c7ca1ca053832808281221e1e),(268443657,2685409334,30,0x122048b13e9ba368c9ba241d68f7c38d0a20268589b42c5549185d0a34487a912648a02021e18),(268443657,538464310,8,0x5cb1425ba37285ba14f8b12347a6c9bcbcf8b7065c1a78787a81261010),(268443657,538513462,7,0x4b973e5cfb94140617468c3e3c7cd8e5020509932ee49977405617468d995c38f28302842d123d18b),(268443657,540545078,24,0x17af5e9b02d654158558b14c091050204af1e7cb0e80e08381069e1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(268443657,542642230,26,0x17203820e04189f2284ba922308b742892020216891ef8fbe1cf0c1e),(268443657,572002358,24,0x17af5e9b02d505138558b14c091050204af1e7cb0e80e08381069e1e),(268443657,605556790,7,0x12e7cb813ee5051385c1930f8f1f20a040a1c264cbb9265dcd9584daf3e6570e3ca0c0a404042d123d18b),(268443657,2685931574,26,0x17244f9e8c5875a3c4d0b12ed8b746ccba144901010f8b3e1c7a03820e0418),(268443657,537926054,4,0x162e50a15241e1664c8ba14f873e2c48f1abd7a3260c58751a145a95665d916666c913634f9443c26f0443c248ad6ca35b096665d99b66489917064d3c3c61010),(268443657,537940390,10,0x10d54b96b4789b8e8f3a30cc91b344e6ab1eac48b),(268443657,537989542,10,0x43972d6891eaab64b1584b4f7c7d70f3c3ab522ce8f1a6649a956645997364e6ab12ac78b),(268443657,538448294,9,0x13e5cfb92f9243c2e4c8a30f8f1f363ad587860f4e9ef8f9e9438d2b36ac529322d68f),(268443657,540021158,27,0x10e8499fbe24e13eb4789a26483324ccbb3224e6ab1eac48b),(268443657,542118310,19,0x12e5ad123e858cb14309993ce44e112e0c984011a95665e91a20cc933226d18b),(268443657,571478438,27,0x43a18b8861b58a0561147ab658ad84b3c3c632c50c2e0c1a4011a9520cc8b32ecc9139aac4ab1e8c98b),(268443657,605032870,27,0x10e856ca41b0866a55997a45900420cc8b3244e6ab1eac48b),(268443657,2685407654,27,0x10e856ad2203610cf0c1e97be4561152f7c8ac22968f1348d1640108352accbb324cc8939aac7ab128c98b),(268443657,537991334,26,0x5c9f223260c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,538005670,9,0x4b813e5c354ecd13367c228102a45ba7cd48e12269193566d49930ac529102d68f),(268443657,538513574,9,0x4b9f2e7dca0a0f0ba3461f1e3e6c728102a45a9d5467611c69e1e566d49930ac529102d68f),(268443657,540086438,27,0x43933eb4f7c38f572ccc9332e7d68f1344cb3224e6ab1eac48b),(268443657,542183590,19,0x12e5ad1e264c9cb1670b83020ccfb1cef96130ecc9f5a3c4d234cc9352accbb3226d18b),(268443657,571543718,9,0x10e5cf97618289c26140814ecd332e7cd93913ad5fa9f3b09f34acd8e7878c2b148c9a9102d68f),(268443657,605098150,27,0x10eb579ef873f1e7da953cccbd22ccc8b3244e6ab1eac48b),(268443657,2685472934,26,0x1724489eb47ab16284c64c1900410f8b3e1c7a049972dd1b153afa8ec23958a16b4789706423c3ce0418),(268443657,537942310,10,0xaae50a75e7e479584797461df1f26e8dbe2c41d123d429d6c962b096665c9ba36e0c917479d127040c1a),(268443657,537991462,14,0x5cbd7a6c758e1f0a60c1e1b726dc39712bc79f2d2a9d6bdde4fe15e3cf97a4589ba24e8db83228d18b13e6d26449193121e3da5c2af9b2ebc3ae0c3df1f32f8b3c30f8d1e),(268443657,538450214,26,0x5c8142759746d6891f2873a14498cdbd7979f1c8881e144f0f0aa88785b973e987062d1a22614e1838fe51270892a4423832e08189f1a358a631309940402272e1cf183c29c3865a247be3ef8b3e1cf0c1e),(268443657,540023078,24,0x17af5e9b1ef98ec21e3c36e4cba60e184af1e7cb0e81418d6c9647096665d187666c9919d7a1a60ec89960d2873a14e8d9208e0cb82069e1e),(268443657,542120230,23,0x10e6ce9f3950a7c68f9e81338761b16ff99bc26ccbe34f8f9e98e270bc3ce0c98211820e129c3271e1e85ab4f0c1ea46883324ccdb3228c393),(268443657,571480358,24,0x17af5e9b1ef7c9c21e1b726dc39712bc79f2c3a050a54e1b16e543972d7d997b67d99b264675e86983b2265834a1ce853a36482382069e1e),(268443657,605034790,7,0x53a6ca9c0992130a60c10d9660409119b3950a957af38ac27e832254e9fed9584d91d922b092401083c30f8f9e98e2b0be3c5850e129c3271e5d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(268443657,2685409574,19,0x478f7ae3c6c27af64b1f85912356950a7861f1a6c48f16b97ad5a666c916946970a30b8f0e5a2430fa16ad3c3c63bc90c2e0c1a401199b20cc933225d187),(268443657,538464550,10,0xaa1cbb8e8f3a306e5dc7479d1836b448f0e6a6ab12ac78b),(268443657,538513702,7,0x4b9f2e5cfb8c144e17265d1a30f8f1f362870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,540545318,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,542642470,7,0x4b9f2e5cfb8d944e17265d1a30f8f1f362870996aa5dc7461d1e36685270cbc72d123d18b),(268443657,572002598,7,0x12e7cb9f725b651385d1a3661f1e3e2870996aa5dc7461d1e366852f1c9c32d123d18b),(268443657,605557030,10,0x10d54b9f725b651385c993661f1e3e2578f1c1e6ab12ac78b),(268443657,2685931814,7,0x12e4cb552ee3830e8f1b34bc70a329c30f9f2e5bbb18b656172448393066e3a3ce8c1a146c72d1e2518b),(268443657,538007590,25,0x1724589f024537449d1b14111930ef8fad1e684cd871e9906c21bfa4fc2fcf97274ebff4b785f1a2c6d79f4e5d1930e8020f522441e8122d39362550a08e0d3c3ce0418),(268443657,538515494,26,0x1727c88d7483610c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,540088358,26,0x1727c88d7483610c802085a247be3ef8b3e1c7a0499d51c4e11d7e87c9c27dd1b14b4789706423c3ce0418),(268443657,542185510,23,0x43b569e1e3148d3336cc8b3244e6c09d54c7611ca0528302274c509845461c80404129c323269c787),(268443657,571545638,30,0x162d5a64edf1f2ccc99b2536ea4ac2b870f502452008227c88d4c83610c802085a247be3ef8b3e1c69e18),(268443657,605100070,18,0x438f1ecf78b384cb336cc8865a247b32e4d940992130a60c126dc9ef8fbe1c79418137a9d3fdb4b09b229cbbc307979f5e396891e802082c8c987),(268443657,2685474854,26,0x5c911aa906c219004114ec59502445b324dd1b744853e2cf871e812675471384753ca8270937449d1b14b4789706423c3ce0418),(268443657,538529830,7,0x12e5cf96aac3b32e8c1a502051f36264cb932ee7ed9585d1a3c9cbaf3e6cca8302842d123d18b),(268443657,540610598,24,0x17af5e9b026384c29830450204af1e7cb0e93025e34138454ec6a3b08e56285b1221168f12e0cb81069e1e),(268443657,542707750,7,0x12e5cf8119306083940814264cbb9265bcd958579f7468d995c38f28302842d123d18b),(268443657,572067878,14,0x1361c89fdbe761566cfbc3c6158a52205cb813122614c18228102918b0e261af16bc38f),(268443657,605622310,9,0x10e0489f1ea60ec2f0f2932187185628229102e5c0553142614c187045020523161d68f),(268443657,2685997094,7,0x12e5cf97026384c2d942617468f462c98304363940814264cb93725dcd9585d1a3678ca8309c32f1c2842d123d18b),(268443657,537926066,2,0x14294e787a50e348c99844490104429106),(268443657,538448306,2,0x4b96b448f442918b),(268443657,537991346,2,0x48913973c3c3968f302510a4021106),(268443657,538513586,2,0x1265ad1e88509402118b),(268443657,538450226,10,0x43810a15c54b873a3479818249c786201d102),(268443657,538515506,2,0x47908852d123d1064021187),(268443657,537991586,26,0x1021428571d1e746090614127467c58f4a1c883221480202),(268443657,538513826,2,0x4b96b448f442918b),(268443657,538515746,2,0x478d6a33e2c79112946910a1c8020f461d106),(268443657,537926068,1,0x4da14e9d0bcfcfba3448d977878c21223d0894041193),(268443657,538448308,1,0x4ba1265debcbc71f36e0d3c3c64c21228080f462d089),(268443657,537991348,1,0x1224d3914fa48ac248538346d1934244c984021089),(268443657,538513588,1,0x125008462d089),(268443657,538450228,1,0x136850bd7979f1d65d1b7064d127878c21228080f461d089),(268443657,538515508,1,0x489b26f5e5e7c73834647a30ef0f184021089),(268443657,537991588,1,0x4da74ef5ca6e8918357cf3f3e6cba0088488f464d089),(268443657,538513828,4,0x1061c1636ac3c307a74f7c7cf4a1c68aab36ac511526558f1625001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(268443657,538515748,1,0x4db97af5e5e7c71abd7979f1d6693a246dc193458c59c69670997860f21223d0894011187),(268443657,553652662,11,0x14e9d3a98240612971b1e6c50b1760409119aac4ab1e6d193),(268443657,553654454,8,0x54b94284c9078599322d833e1cf8d123c5af5e94a851a1d4685ede37f09f666d91a665c913d510f0daca36b09a666d9922754b916854b3c3c51010),(268443657,553668790,27,0x10e84996ab2a0ac26852d1e2500820cc933224e6ab12ac78b),(268443657,553717942,15,0x4997265c3c60670b3224cd99142245eb7540461348c9ab367979f5e3842b142d689),(268443657,554176694,20,0x409b2e4cbbd79d9f357979f546871b322af2f3ebc72b142c7cb502968f522c488ad7b5c97c268bb42cc09342ac08a01041e1e),(268443657,555749558,27,0x43a1279c49c280409a26483324ccbb3224e6ab1eac48b),(268443657,557846710,11,0x53a6ca0549118550a522441a60409119aac7ab126d193),(268443657,587206838,27,0x43a1265e34138452d1e2500820cc933224e6ab1eac48b),(268443657,620761270,27,0x43a15ab3c3c5291620cc9332ecc8939aac7ab128c98b),(268443657,2701136054,27,0x43a1265cfaad4ad67879a1628ccb8e14b4789402083324cc8939aac7ab128c98b),(268443657,553654582,19,0x478e9abaf3e3ae50afa8c0615e38fb42a45b126840a5c78d85f1f5c38f165a2430fa1520550c256d6503584d3c3cd0a94ca0430b4285999b20cc933225d187),(268443657,554176822,7,0x4b9f2e5cfb97a3260c5a8650138483a25648bb3268a3e3c7cd8a1c265de552dd1b347979f4e5c5270cbc72d123d18b),(268443657,553670710,7,0x13605cad5aa53fe65709b6e7d8112a5c9462d4e9b024453970c7a9b024c089421479a91c245010526540a1026baf3f18b272eb44a70c3d193),(268443657,553719862,9,0x438f3e3a6bddbe36134f8f0e0cdcb33367cb93a74ecb93244dcebd7cc7613e3ab329ce853e1c6893c287a7b73f187164e18ba3261d68f),(268443657,554178614,8,0x54b9423cd1a5843b62ed833e1cf8d123c5af5e94a851a1d1ebc7bd90c1e134d892d121978e3e3efef1bf84fde5e3979f1e1e83625548976854b3c3c51010),(268443657,555751478,19,0x11e7c74d69f686c269f1e1c199926e5999b3e5e3a6aebcf8eb90285fddf1b0af1c7d99b2221b126840a5c78d85f1f5c38f160d65c99664599b6648bad123d187),(268443657,557848630,23,0x439b3a7ce54a040a7c68f9e8c39386129c787a16ad648158452010f0a1ea46883324ccdb3228c393),(268443657,587208758,8,0x152e50a8d55491c2cc9912af8fb62ef8d123c5af5e94a851a1d458918f5e3d0d511b0916c4832f1c7c7a30e4e85522d89176854b3c3c51010),(268443657,620763190,23,0x43a125c998f3fbc86c27c32d1e26916402083322ccdb3244e6c0b93aa98ec2395513158470a3d3974c7158450e7878a109d2872814808084e19193129c787),(268443657,2701137974,20,0x5ebd0252a1422b53ad92e3616854ba30e4d8110cc0910343a051a11db06461d997244e9eb823849478f6b5c9ac26999b5a24786461d9922754b9168544342059e1e),(268443657,554192950,7,0x12e5c0552f2a0ac2e891b344140814264cb932eb567878a462c9cbaf3e6cc8a4e1842d123d18b),(268443657,554242102,7,0x4b932e5defee8309e5e7cda72e2978e103e5cb9f3ee50f81868500c2dcab72c5d40828f8f1f1c6c52d1e2518b),(268443657,556273718,9,0x40b90e3cf9ef8f8e0c2e5cf9ef8f8e148c5873d5af56c571b0a70e5c7066859812a2658117878a1096a0529162168f),(268443657,558370870,7,0x12e5cf8d3f7a1fc29cb9f5c7830e5020509932ef4bfee9b09b3cbcfa72e9c32f1c2842d123d18b),(268443657,587730998,11,0x4d917a852891848bc288081e5e3842b14bcfab363e3cf9f69f1eb668fab363958a0cac7a91025187),(268443657,621285430,11,0x13645ea152446124f0a20207979f566d78e10ac50f9f1e7d4f9d85f1e3eacda9321872b14ac7a91025187)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(268443657,2701660214,30,0x152840a1537552c255b17222093e34f8716933642b143c5c38f3e3da5d21b092566df1a5264bab14f8b0e0c2e5cfa262b0ae0cf8d0e148c5875a3c4a01041e14),(268443657,553654694,22,0x1727c4b8f1b086a131e2616c1892020116891ef8faa14f8d3e1c7a03420d0214),(268443657,553669030,10,0x43552e5c97664d8f973dd9f36b4789344e6ab1eac48b),(268443657,553718182,9,0x10e7cb9fcbe4e17c79d9a7664fb32e6c713a74edf352384d29324558a2eacda3262d68f),(268443657,554176934,22,0x1727ca542add31b384cab362d6891ef8fbe34f871e80d023420f0f14),(268443657,555749798,11,0x53a6c69651c2a449960408929aac4ab1e6d193),(268443657,557846950,19,0x12e5ad123e8546a56f5adf22b08a3ef0f342a51997401291a20cc933226d18b),(268443657,587207078,20,0x17af5e9b2e1bb266e52a142c4af1e7cd0e80d02342059e1e),(268443657,620761510,27,0x43a15ab3c3c5291620cc9332ecc8939aac4ab1e8c98b),(268443657,2701136294,19,0x12e5ad1e268546a56b3c3cd0b14665d00420cc933226d18b),(268443657,553719974,4,0x5ca959ad65520f0b32648886b74d7483c248d7eb8784dd26449f1a7e6cfe31ab85991666db9f265caca5429f1a7c38b1ebd5af5f31d8578f3e5c7240cf0f342c51008),(268443657,553734310,10,0x10e5cb5a3c4aa938b256132a0488ace8f522c699926645997364e6ab1eac48b),(268443657,554242214,15,0x1265c9977224e0cb871ebd79d9f357979f546873c3c50d991480208917a24640d8433c287979f566d78e401042b142d689),(268443657,555815078,27,0x10e4cfe77c70b32e7d68f1344cb3224e6ab1eac48b),(268443657,557912230,19,0x12e5ad1e264e58b384ccfe77cb0bb327d68f1348d3324ccbb3226d18b),(268443657,587272358,27,0x10ead6cb16f0ef96384fd23459e1e28ccbd12acc933224e6ab1eac48b),(268443657,620826790,27,0x43ad59e1e2948b332ecc8b3244e6ab1eac48b),(268443657,2701201574,27,0x10eb567878a55b5025e4795872996c2b830e1ea04881548d3408f0f14cb1570952cccbb324cc8939aac7ab128c98b),(268443657,553670950,4,0x15285087523260c583b32648895ad5a8b3275489724f0f342cd0aa40c51010),(268443657,553720102,18,0x439b4e9d97264d91653af5e91d84f8e9ce853e1c78d5c6c79b142c9c317134ebdee9b4b0ba347978e4e18b1b5e7d3971e1e3c7b2e4cb336196891eccba30ecc893),(268443657,554178854,20,0x5ebd2af4d8f7c67610f03291fc320c1e14e1cbb024412040c2578f3e28d0e80d02342059e1e),(268443657,555751718,22,0x1727c4b8f1b0a70e1a847992130a3261db176c1892020116891ef8faa14f8d3e1c7a03420d0214),(268443657,557848870,6,0x439b4e9d97264d914e5c4a71e1e05ca1419922279214089ae6520d858126044a4f7c7d70f3c39004208c393),(268443657,587208998,20,0x17af4abd363def93843c79091b0a4081af389c29c3072e2578f3e28d0e80d02342059e1e),(268443657,620763430,4,0x5ca9423cc909851930ed8bbe1cd83122c7af56655999726487240cd0b3c3c51010),(268443657,2701138214,4,0x1528508752e6eaa585b177c68f160ecc9922256f56ad45993aa44b921cf0f342c903342a51010),(268443657,554193190,20,0x17af4d970e5f25138453b321cdca562858986bc3af163cf9a80d02342059e1e),(268443657,554242342,7,0x4b9f2e5cfb97a638ac298316e72270ba25648bb3268a3e3c7cd8a1c265de552dd1b347979f4e5c52f1c9c32d123d18b),(268443657,556273958,20,0x17af5e9b2e5c3ad593970ce8907146e52a142c4af1e7cd0e80d02342059e1e),(268443657,558371110,7,0x12e7cb9f2ee408c9030498e2b0e5215843342b48d3024c08a00840a3e3c28f9b1c265aa9779d1e36bcf9a14bc72d123d18b),(268443657,587731238,22,0x1727ca542ad476c5db06248c3ab36ac50b5a247be3ef8d3e1c7a03420d0214),(268443657,621285670,4,0x5ca9423cc909843b62ef87360c48b1eacc89240cd0b3c3c51010),(268443657,2701660454,20,0x102b37ac9c3072ed0b3024d0ab02242b56d574b09724d0b240cd0aa02011e1e)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(268443657,553736230,23,0x10e7c74d5121408dcb066e54fd972656891eccdb324cc8939b0225a64d8b12787a51a526540a2822b567878a32992130eb32585a1528689462c80404129c323269c787),(268443657,554244134,26,0x5cbd7a6c7be33b087812940a109020612bc79f1d4a3c09d7979f1f346761542870868543b62ed83126810b14a93e45c5098670614b44a0103df1f7c3823c28f8b1e),(268443657,555816998,18,0x10e6d3a6c5c99226d94e5d23b0de91d84f8e9ce853e1c78d5c6c51b1e2c9c317135ef53e9b4b09b7c68f2f1c9c3165e7d3971e1e3c7b2e4cb322b44b336187b32e8c393),(268443657,557914150,23,0x10e6ce9f395281029f1a3e7a05531d8540a111820e129c3271e1ed5a551130640104475c1970f1cf0a0a3d48d3324cc8b3368c393),(268443657,587274278,4,0x5ca95ab35552470b32644906873eb4c9098490e6e7d38f4e183d166449972b2950a7c69f0e2c7af56bd1ef98ec21d78f3e5c7240cf0f342c51008),(268443657,620828710,18,0x10d944a7aa48e122d0ab63cd8b94992130b42812e363cd8a260818b078f65c995a247b32e8c3b336cc893),(268443657,2701203494,23,0x439b1e7daef26b09ab4b853e347ae3628d8f16ef1670991c184d972656891eccdb324cc8939b0224ebea3b08e5028a089d3a8284c2f0a1e157cc261be63b0bc3c523161c804044e184a3269c787),(268443657,554258470,7,0x1265cb897a5d6a459d121469e1e289c32008bcf9b4e5c788972e7aaa0a270bb32694083e28dad1e2518b),(268443657,556339238,7,0x12e5c09f2e7d131d85f1e3e6e3164c1870450205099312f2f3ebc73c3c51386401042d123d18b),(268443657,558436390,7,0x12e5c09f193061c1140814264cb897979f7878a270cbc70a401042d123d18b),(268443657,587796518,11,0x136047b93e7be3e38f2428182291026446a481b0865e3900410ac52b123d187),(268443657,621350950,7,0x12e7cb8144c5614c1822810287099312f2f3ebc73c3c51386401042d123d18b),(268443657,2701725734,27,0x10e5cb813e8984c344c7617878a462c9830e08a040a1326246977a93a24685165e39e1e289c32008216891e1e6ab1eac48b),(268443657,553654706,2,0x142950a755a152e44b3c3c511124041193),(268443657,554176946,2,0x4b96b448f442918b),(268443657,553719986,2,0x489cbab2224f8b3c287872d1e2510a4021106),(268443657,554242226,2,0x4b96b4789442918b),(268443657,554178866,20,0x40b5391069438d22248850284c09200441e1e),(268443657,554244146,2,0x47908852d128040f4419187),(268443657,553720226,2,0x1129d3aad4a97228c9a224885144419004),(268443657,554242466,2,0x4b96b448f442918b),(268443657,554244386,20,0x102d6553584d22248850284903200411e1e),(268443657,553654708,17,0x41810ea7391384b312ac0931324d8142025081),(268443657,554176948,1,0x4b972685072ca45617468d922880821226450f462d089),(268443657,553719988,1,0x136453a74fa48ac2e8d12365d091143d0894021193),(268443657,554242228,1,0x125008462d089),(268443657,554178868,1,0x136850bd7979f1d1db066c5cb127878a21228080f461d089),(268443657,554244148,1,0x136449738b2561af8b2be12ebcfae3c38dd12a65091143d1874021089),(268443657,553720228,1,0x4da74ee5ea6d8916297cf3f3e6cba1223d004464d089),(268443657,554242468,4,0x4187058f2e23867da6449f167c68ff35238471e6850aab1445499566d58f1625001),(268443657,554244388,1,0x136e5ebd7979f1c6af5e5e7c7528ed8bb60c48d342a58a54a98aa7e12af8fbe1cf8d167850f21223d0894011187),(268443657,1610617270,27,0x43a1271819c2e0c199f03e4e17664fad1e2599720cc933224e6ab1eac48b),(268443657,1610619062,16,0x1729c9a91aa4e12b9464e12cb47897069c1926c09302262458b14f2c63c24d68f34c091960444b03051008),(268443657,1610633398,11,0x14e9c09b6d79f946958a1ea448860409119aac7ab126d193),(268443657,1610682550,9,0x4b872e7be48185d993eccb9b262a9db7d10309f22acda9328c98b96a0529162168f),(268443657,1611141302,9,0x13e5cf9702c587668cd048785c193040d9f502050e9102d3024e0d10566d49930ac529102d68f),(268443657,1612714166,11,0x53a6c6052ca385c1810a449960408929aac7ab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(268443657,1614811318,27,0x10e858aad4ab02861008a46883322ccbb3244e6ab1eac48b),(268443657,1644171446,27,0x43a1267e2f9384fad1e2500820cc8b32ecc9139aac4ab1e8c98b),(268443657,1677725878,27,0x10e8499f93e4e17664fad1e2500820cc9332ecc8939aac7ab128c98b),(268443657,3758100662,27,0x43a1265cfb161d9a33cd04e17064c0e14b4789402083324cc8b32e4e6ab12ac78b),(268443657,1610619190,24,0x152850a90e9aa88185c9936dcb872ccc99222569d99f03e4e13eb4789aad4ab32e6d18770689b024e0cb02241e14),(268443657,1611141430,11,0x4d8f1e7cfa9f3b09f566e51a1cac5065264b898f5d35ca8d85a142c54359b7fd40617040d18fe9670ff48185c103064baf3ebc72b14acdab123d187),(268443657,1610635318,17,0x409b0e8507860a33244ebc62c9cbaf3e9c323261c7d852654181222e3030c0a10),(268443657,1610684470,23,0x439f1ea3ea0d84a372c19b953f65ce2c8185c0830656891eccdb324cc8939b3e75450a030946e59b95502051f5d31c061502050e129c323269c787),(268443657,1611143222,20,0x122048b1631699c33f2c63c21dd9f36b47b42c698126854cb02228809a142c589b552461ba9670ba36a870a1e6948932488a02021e18),(268443657,1612716086,16,0x122c5ca6c095126c089432264d38f3f17c9c27d99b2eb47a30e4d81112e0cb834c09302861008),(268443657,1614813238,8,0x4da14195066449b8344940a3142c50874cc9614e183b32644c927860a0fb0a4ca83025010),(268443657,1644173366,18,0x102858a0c69d492385d0a36d4bb42c559932268a54a14a48e1664c8a814e0d1678514093022e3030c0a10),(268443657,1677727798,8,0x509b42a50a92470b3264a50e5028b3832447a8126285065aa48e16854b3326488bc3051010),(268443657,3758102582,8,0x1428509b6dd9b664c7b83449c1922a0498a1421d8b1369d549185d0a369cba70c3d48934643b326488bc3051010),(268443657,1611157558,7,0x4b973e5aab0eccba3069408147cd89932e849b12e83a246cd192880828302842d123d18b),(268443657,1611206710,27,0x10e5cf9f2ec587668cd048185c9930a040a1c7c4c99727fba0c2bc719506052f3e216891e1e6ab1eac48b),(268443657,1613238326,17,0x4063426d8a12e5ba362a9448c2a850b24687945225c183222e3028c0c10),(268443657,1615335478,18,0x406542c509b2e5ba362a9488c2a850b1e454893251c183422e3028c0c10),(268443657,1644695606,11,0x1364409ebad2b36c093834187302840c2b14a440991629688c26a832a14a48e1225893c28e0d185e7d59b404042b14bc72b123d187),(268443657,1678250038,18,0x101950a0c64d49238540a16548b832a0498a1aa48e168548b60cf0c142c22e3030c0a10),(268443657,3758624822,16,0x48b962443b12e7e331d8403980000000000031a72e19a156859812604471b341d68f14a459928264cb766ed2b36ac50b6049c1a5a3d81112e0cb02861008),(268443657,1610619302,4,0x142854a1529aa88785c99373081e16c18b96664c9152262858a1aa21e1664c9342a648bc3051010),(268443657,1610633638,9,0x4b9eaa5c3764cd9a3e2ada326acdca34a4cab142d68f),(268443657,1610682790,9,0x43973e5be5138453b34ecc9f665cd93a76edd4fa38558a347c8ab36a4ca3262d68f),(268443657,1611141542,4,0x50a152854595130cffe61308f6e7cbc61d3f7b95c23eb9f4c39b170c589152262850d52470b42c49a15229033c3051010),(268443657,1612714406,27,0x10e8499f8be4e13eb4789a26483324ccbb3224e6ab1eac48b),(268443657,1614811558,19,0x12e5ad123e8546a56c5acb12b08a6854cb03051997401291a20cc933226d18b),(268443657,1644171686,27,0x10e855ad8c83610cd0b20085289520cc8b32ecc9139aac4ab1e8c98b),(268443657,1677726118,27,0x43a15ab6520d84320085291620cc9332ecc8939aac4ab1e8c98b),(268443657,3758100902,11,0x53a7029d4a9426444c33242617068cc61cd83182a5aab42a50b8460409119aac7ab126d193)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(268443657,1610684582,4,0x1226c990aa6284c2b830e70685191ef0a18b9455243c2551243c246ad4ca3270b32458bc6a9384af319384893a756a658c784b33245e89526e4db834e489931624589fdbe561766cfcc7078668cec24f598ec2447342a685342c903197860a2d1e25008),(268443657,1610698918,9,0x1025c3552e7bb3e6cd13154eddefa384f91566d499464c58496a0529162168f),(268443657,1611206822,9,0x4b813e5cfb94121e17264c58b0ecd197860a1f3638228102a048951b07611d3a7f71bf84f86aa33b08e34acda932f0a185628229102d68f),(268443657,1612779686,27,0x10e4cfdf17f0b32e7d68f1344cb3224e6ab1eac48b),(268443657,1614876838,11,0x53a74d94dfd74b0af3e3ec7292384c2910a4c893448b919aac7ab126d193),(268443657,1644236966,27,0x10eac0972ffc5bc38dc5615e38ff196384d0a1f2d40a5a3c488ac903342c11e1828ccbd12acc933224e6ab1eac48b),(268443657,1677791398,27,0x43ad5b2906c29020628ccbd22ccc8b3244e6ab1eac48b),(268443657,3758166182,9,0x43972e04faad4ad8b0ecd197860a332ecc93322382281028d938122dd3a6c69ae923879d11c258b952444d2b36a4cbc286158a088c9a9102d68f),(268443657,1610635558,16,0x5ca8d69d46e589b0245cab022629c64c19a16461c9b024c08b03051004),(268443657,1610684710,18,0x43a74e6f289385c99135ebfeb2b85a142abc7270c5979f1e44dcd65120484c2136480c3b4096108f0c1435126804c211b142c253864e3cb878f1ece34b384cad12cc8b336187a30eccb93),(268443657,1611143462,16,0x172a54cb1570966048ab022623568dac67611c9c7970f20c1e1af246fe13e9c7a72e1c3342cc09342ac08b03051004),(268443657,1612716326,16,0x5c89529e58ad86db73eccd97706918726c09160ce0cb022629d9b19624e1342689968589b024c08b03051004),(268443657,1614813478,4,0x142854a0caa491c2e853a36e0c9a664c8952462850d52470b32645a15249033c3051010),(268443657,1644173606,4,0x50a0c6833244da152252854a1521cc889853060e5999324548bc2861010),(268443657,1677728038,4,0x50a0ca833224da162452854a0ca1cc909853060e59993225493c2861010),(268443657,3758102822,16,0x172254a8d69b7265cb3024558110c629c64d5e45c6c25da151c19a16461c9b024c08b03051004),(268443657,1611157798,7,0x12e5cb55268719158483a2465d18346d79f4e1850f973e5aab19144e1744883b32e8c1a367c52d1e2518b),(268443657,1611206950,7,0x4b972ffb8ac26d79f4e1978e143e5cf9f2e21c48184e280c2ecd197860a4d01d8425491f030944c593974c1031b3e3852d1e2518b),(268443657,1613238566,17,0xc604d876a9491c24aaa51c26979f5e3958a566c5cbb912b0af1c2918b4e1838f96e4dad1ea45890866e3030c0a10),(268443657,1615335718,4,0x50a142a32975248e116e8db832e851a2a44918a1435491c2d0a91481893c3051010),(268443657,1644695846,26,0x17207196385811604885062d0a9140402148142831a92fba91c22dd1b2ce8515244423c28e0818),(268443657,1678250278,10,0x10d54b973ce287c353538ac251b956e58bd491f2b0944c113164e5c31f362578f1c1e6ab12ac78b),(268443657,3758625062,16,0x5ca9532c55c2598122ac0898ad5e5cf972e46c9c3236561cb19309a326c50e128c5a71e1c3378daae7611c9c7a70c1cbb42cc09342ac08b03051004),(268443657,1610700838,8,0x172a449b0ea54a8d85b972a4d3871ea05383418b3832a04989b0e3a6ca41b0b6245835972cc899666cb93af5da152cbcfa72e8c9a70c1c7d894a051a52644bc3051004),(268443657,1611208742,24,0x40a912a4db860f0db766d79f1c9c38f2c19c1a7064aa814a0488912554d2840f0af0eb830f1ce0d19151e7c7a93d5243c28921e12345c91327ca974c587069d1942611519c2611d527c6fab84fa72e553164c383075a3c4a01011e14)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(268443657,1612781606,17,0x10d8cda76245380e22261d92470b42c502270c4851a2ee4db930a4409a723fa51c221689726179f369cb8f321e3c7af73e3615e38fdab53970e14f0a18a468b3324b44b336187b32e8c393),(268443657,1614878758,23,0x43b56a02a98a130cfc9f2b09f5c3c30e78502281028c333748d3322cc9139b1204e5c3940a50604149d3d54c50987598ac250d372a7c5201118704129c323269c787),(268443657,1644238886,23,0x439f22a7f96384b3c2863fc69c2216891f53bd71c251b963eccdb32544ab3224e6c0893970e5028a28302274f289130ea51384a372adcb1f1531c4e11c804044e184a3269c787),(268443657,1677793318,18,0x4365129ea923848b42ad8b94992130b42812a4f7d54b09f4c38aa72e9c7b628982062c1e3d9ef1670995a247b32e8c3b336cc893),(268443657,3758168102,23,0x439b3e3c0b528d281422a62a9385008a264aa42898b040c384d9ef1670995a247b336cc933224e6c0893970e5029418282272a70a130eab9585a16aa45a15294142617850c1a157cc7611c804044e184a3269c787),(268443657,1611223078,7,0x4997265c4975993a344a66cac3ff136134d0a9650605144e1979f36802194e5c788972d5589eecf997460d281028dad1e2518b),(268443657,1613303846,17,0xc66c3911a9446c21978e401042b14acd8b93125c6dee470a72e5978e14510044e18423161c7cb726d68f522c499),(268443657,1615400998,7,0x12e5c09f193061c1140814264cbb9265dcd9587fe2ec2693975e7d78e4e18d9928a0c0a401042d123d18b),(268443657,1644761126,27,0x10e5cf9f2e04c7138530608a040a1c7c4c997fdcde15e385085e7d6891e1e6ab1eac48b),(268443657,1678315558,7,0x49972e4f171584ca830bc70a1e225aa8131c5614c1820e502052d1e2518b),(268443657,3758690342,7,0x12e7cb812e6384c2d9c4e1c663b0b92265e182918b1b4c18228102870993125c6932f1b99c3adc8e1226ccb42a9cb9614bc73c3051386401042d123d18b),(268443657,1610619314,2,0x50a0f0c144449010),(268443657,1611141554,2,0x4b96b448f442918b),(268443657,1610684594,2,0x12272e1cb47894429106464d008),(268443657,1611206834,2,0x1265ad1e88509402118b),(268443657,1611143474,2,0x50a0f0c144449010),(268443657,1611208754,2,0x47908852d123d1064021187),(268443657,1610684834,2,0x44a74e9d56a5489b2e8892214510044419193),(268443657,1611207074,2,0x4b96b448f442918b),(268443657,1611208994,20,0x102d6553584d22248850284903200411e18),(268443657,1610619316,16,0x1060dc60618142225001),(268443657,1611141556,16,0x1060dc60618142225001),(268443657,1610684596,1,0x48934e453b448538346d1934244c984021089),(268443657,1611206836,1,0x125008462d089),(268443657,1611143476,16,0x41b8c0c302845001),(268443657,1611208756,1,0x13644892aa3ff89584bae0cbcf8e7068ca12229e14303d0894021187),(268443657,1610684836,15,0x1069d3befcf9b2e848a32605689),(268443657,1611207076,1,0x4b932e5d4c592b0f18b384d3c3052895148489b328020f462d089),(268443657,1611208996,4,0x418706e7289385c9931aa23e1aa5da164819a15284568f0e25001),(268443657,537956758,27,0x10e849819430b83066ab52ab4289665c83324cc8939b468d9a6c091820575445c34ec6088184c302049a972a46f58fe9830907860f3b3eecd1956282a326ac48b),(268443657,537958550,24,0x17af46bd02d5a934144e112e0c9b14c0910b553e7616c5c92020a05083e1871680e08381069e1e),(268443657,537972886,8,0x172c5096e8dca16e853e2c48d1e936a8f3523848a3266d40a16e0cb834f0f281261010),(268443657,538022038,27,0x10e6c881c230d8a6023099aa02309a3d7aa80ec239c197879c1a302158a0aac48b93271819c2e0c191155a955a144b324cc8b32e8c593),(268443657,538480790,26,0x5ca15bfc97c25c8489754696116e8da02021d0a249833e2cf8fbe1c7a03820e0418),(268443657,540053654,26,0x172b57a0cc8b2204c937a1fe4be120cc9132e9833e2cf8fbe1c7a03820e0418),(268443657,542150806,8,0x172c5096916461522519316e8dbe1ce8512347a5d2644919316a053834f0f281261010),(268443657,571510934,8,0x50a162e43a51230a9122df0e7428f1a664c9119b2ef5549d8473c3ce0d0b50282a81261010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(268443657,605065366,27,0x43a126ab52accbd22cb4289402083322cc9139b22c5549184cd1e6a470917064c4a1c8080856282a326ac48b),(268443657,2685440150,25,0x5c91021d8ef1670bb3669891264148b136285087dd2ce1746c5b3264889a4041489107a03820e0418),(268443657,537958678,30,0x58b14e9d3befcf97364a2e300b842d12a8c393a74a9df7c7cb9636c09312644c90af5d187274e1dba7b2406160408994e18392a1fe506120cc913be6cbbe3ef873e2c69e18),(268443657,538480918,26,0x5c932e822481848ba24284cdb2c6fbf3ed4b9522163d43018434a1cac52d0a2518717439440c245d1236e0cb820628589752406116e8519746c957ad7403610c1ffca0c25e5c64c1918716e853a364883e3ef873e2cf0c1e),(268443657,537974806,8,0x58a17253a147891ab57ad54da585993365892814f0f3834e0ca81261010),(268443657,538023958,26,0x5c8d5e9ffb258495f365d1930f22a806c22270a0cf8b3e3ef871e93389180c3789180c2f920614e5c39f2c18e240c23a8240c22968512e0cbc3ce0418),(268443657,538482710,30,0x58b08080891032b8ac2e89101542c7752584cba36e8512404043e3ef873e2c69e18),(268443657,540055574,26,0x5c8d5ff957c29c297464c3a6ba51b0a70a1c33e2cf8fbe1c7a03820e0418),(268443657,542152726,26,0x5c80e08381062450b14b24615224cba364901011429d22641d129c19d1b14f8fbe1cf0c1e),(268443657,571512854,24,0x102d2abd4f2c4ac24d8112c3853024e0d10bd5527611ca053834808281221e1e),(268443657,605067286,8,0x4db142843a52470a52a1d9932444cce4d7a1d4f8d85b97267dc192c9c386787a50e5028c05b0a4ca83025010),(268443657,2685442070,8,0x50b136843d69470a52a1d993241548932466deb55367613639e1e706940a0ae0ca81261010),(268443657,538497046,16,0x122e58b10e4579552b095ff22b0977c7df167449d1b141d48b32b429a3c26f5a556959b1628b3024e0d3c3c61008),(268443657,538546198,30,0x162c4d874c0461a60670ab36285cb97599129a02b0be1c593864a55397362918b0e154893222448b8a030ab162454baa02308b97fc0de15264da916265ba36a85a8122843e3ef873e2c69e18),(268443657,540577814,25,0x17204891632b8ac2e893e1c685291624858a0ca44615225d1b742893e2c69010107a03820e0418),(268443657,542674966,18,0x328172c3291185489746ccba1479c18106a448b171d1e34284a010c0c10),(268443657,572035094,8,0x58b9425f7525845ba36f873e2ce85123c6a5deaa93b08e16a053c3ce0d281261010),(268443657,605589526,8,0x16285c9b41947992470a52a1db067c7db172c4829e22a44999336726bd53e361aa71b0973e5834a1cf0f05461d40a16e0ca81261010),(268443657,2685964310,8,0x50b136858b92ed8b746cf1a241548932464dabd5367611c6de1e706940a16e0ca81261010),(268443657,537958790,16,0x172c53a74efbf3e5cd928b8c62e10b44a93a74a9df7c7cb9636c09312644cc64c19f0e7c58d1ebd4ed651ad8599736e0c936044b3024f0f383461004),(268443657,537973126,11,0x4d814ecb9aa9670ab14ecd1b32c0c12a76a51a5628db030c091121475991c2450104a5520608169db946958a22a4cab3625193),(268443657,538022278,5,0x439726f7f8b385e183cecd3b3eccbd12acc899364e9d3aad4a912f7ad5491d8490eb16997f4a585d9f6c5cb1232f0c1ebd4dd12be5dd183cecfca1cecc9a5628da3262d689),(268443657,538481030,31,0x5cbd7a0464c1825ab4d941e1562c538326d8122038b407f25f243c227b8dfc22cbc9e490f089762cd847065c103462c588c9833e1c802197c5883c30f8d1e),(268443657,540053894,16,0x172c5aa7449b0224a1dac69670b0224958a52245d1624499b33193067c39f16347af5aa7272c49c22518b26c08b8326cb3024f0f383461004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(268443657,542151046,18,0x10e9b2814ec52ca585489338248e17064c1708698102335958a594b0b022658182171d1e7460d2b1415589362e5cbaad4ab32e2968566444a316ccd93),(268443657,571511174,18,0x4381369d3632a48e1951130b60cd8f162a5c8ab36ac509a2c48a52a9032d121425ca74efbf3e6cbb0228021e606080b9755a955a144b336cc8b32e8c593),(268443657,605065606,19,0x12e5aab6f944e17c78fd08142ab52accb9208f0f18c592b0b8304283324e4c312044c8e14b4289a15ab6480d8432008f0c1ea45883324ccbb3226d18b),(268443657,2685440390,23,0x439b0355c5c34ece34b384cb03049a912a428a021548a52a102d3b74ec6152384c302048d2b14b4291526559b122e5cba1171549c344c95401083324cc88a5a144b3368c593),(268443657,538024070,26,0x5c81268aa48784aa2487848e519386fbf3eccbb336489ad0a2423832e0418912205c50985685093830a1319306401043e3ef873e2cf0c1e),(268443657,538038406,27,0x4393265e2c958453b34e0c083355a955a144b32ecc933224e6c8b1552461336aa6d2c2caa7d2c354c9616c18b963e49e1e7064c4a348020856282a326ac48b),(268443657,538546310,24,0x5ebd7a0464c1824baa33b08b502540a107c71693025f248784dcebd7bb8dfc27cb06aa33b08e566c5d04878558b14b428412e0cb81069e1e),(268443657,540119174,26,0x172049872a5389c23a8949c2289d36245193566c5ad0a2423832e0418912205d28985685093830a1319306401043e3ef873e2cf0c1e),(268443657,542216326,18,0x10d94d81524461706150a112243a30290080816453e5247091566d49930ac5291024d0b9755a955a144b3368c5b32ecc893),(268443657,571576454,27,0x439b229708c36a9488c24aaa48c268f5eaa93b08e7879c1a30802080aac52b122eac9978b82e1b8a170d65c19f161ce8d1e506052008216890b44ab322cc9332e8c593),(268443657,605130886,27,0x43ad5abe58ab84ae570d85f0e3ef0c063cccbd22ccc8b3244e6c89d1bfa88c2f8f967860f5520d8434a1c8020856282a326ac48b),(268443657,2685505670,26,0x5c912205c50985685093832b16245464c1900410f8b3e1c7a049872f2a09c2e890a95c9c4e11ce851b274e9b1e65470952445193566d58a16b4289706423c3ce0418),(268443657,537975046,7,0x53a74e04de51270b93225285086d8102446252992130924042316089c3270a5d193),(268443657,538024198,23,0x438b171815c210ad9c69670995a242b336cc933224e6c4809130d381c130df7e7cf39306ccc0889848cb00984a844e184a3269c287),(268443657,538482950,26,0x5c8d1a8551a585d0a248080709754361a175496124808240a1270a0cf8b3e3ef871e81368b12294aa40c94385a342a549c2e85122bca24e122b4289706423c3ce0818),(268443657,540055814,19,0x11e3c0906170e520b84b4830b8591624b44904810305a166d3c3ce0d18a26483322ccdb3245d187),(268443657,542152966,23,0x10e24c689868caa8984acc889866944c2548898c39010089c3270a1e85ab4f0f18a46883324ccdb3228c393),(268443657,571513094,23,0x43a1175c45c280205a25483324ccdb3224e6c4a2a922612a89226122808044e184a3269c287),(268443657,605067526,7,0x53a6ca024389853064a14216604091189368caa8984aea8898693224dcb152225010089c3270a5d193),(268443657,2685442310,23,0x10e845b38d2ce132b4485401083324cc8b3364e6c4a3aa2261234a5484c249b962a808044e184a3269c287),(268443657,538497286,30,0x58a12dd1b942dd0a7c5891a8b126c56b615246c2f8b1a62648a72e5518b12183c38d1ed5a566c53e34d89172c9b2906c2d89160c2e4cb96a9d1a146cca3169c3075a242a00841e18)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(268443657,538546438,22,0x172f5eb56a1ac715853060eac59b14b92380c29820648e030c091d84245912030854c1d3040c2891f1d4a5deeea7f09f94385ba36e0cba1448d18b16ad5c91584512b595c561151ff6d2c28c5876c1895f2e6ccbe3ef8d3c30f871e),(268443657,540578054,26,0x172846cae1b086401084baedcba30e2dd1b25423200938310744853e2cf8fbe1c7a050b32ef7753f84fca1c2dd0a5a144ba3649891706423c3ce0818),(268443657,542675206,18,0x10195ca1625f7525845ba36648be1ce851e977aa7d2c27e50e16e8db832e853a3c60d04b9162b5889c3170e56cb9c594b0ba346e89532b44853cc08a008c0c10),(268443657,572035334,17,0x4063363a2487863d8b4f0f18eea4709a566d58a2e2c34a8938518b0e252852a12e5ab4a9dbe3e3958b362a36570d8433e1cf8b1a60490043cc0c10),(268443657,605589766,18,0xca04d8f3242610f1db174c1db1e0c261c7a3ad296133548b63c5d2955a245a50e90305085ae458ad62270c5ca87b3c62ce132b448560450043cc0c10),(268443657,2685964550,26,0x5ca11b2b86c219004212ecd8b2c0890136cc8b746c9508c8024e0c41d1214f8b3e1c7a04d87458914a545a40c94385a1465f752b845ba14e8d9524c79449c3df28e11764d9522b4289706423c3ce0818),(268443657,538040326,23,0x438b675c59c2656890b7acbc3144c9e6e59b9f2accdb324cc8938931a261ad4a44c5098451a7860f4c909849201026316089c323269c287),(268443657,538548230,30,0x58b1363467c38b5320784356644a98c8c34c656114f8fbe1c592954e5d3860e802055224c888d1a4465098452010942840f22ea86c2802089c2833e3ef873e2c69e18),(268443657,540121094,23,0x10ecc58f631609c39624e134f0f1840203045a144b33744cb324cc8939b12b52914dd1b1469e183d2a42612534a2612c804044e184a3269c287),(268443657,542218246,23,0x43b569e1e3148d3336cc8b3244e24c6898644e7878c4c509845461c80409089c323269c287),(268443657,571578374,23,0x438936f1c48984758905122617c3851a7860f4c48984b0940202270c9c2878b6ad3c307b5cb1c2696890b44ab322ccdb3248c393),(268443657,605132806,18,0x436536240b8d8f28302034c9098530608269ea923848a52a9cba70c942052c1e3d9ef167099666d9915a242b32e8c393),(268443657,2685507590,23,0x10e2c59b8aa4e140204d13210ad9ef1670995a242b336cc933224e6c49162c5cb8a130be1c78d19153a8284c22a6384c239e1e30804044e184a3269c287),(268443657,538562566,10,0x1026c355728289c2e0c98b15e554ac257fc8ac25dd127c7dd1b32f8b3a3078d07562c4c88726f76f9584fbc3ce0d19566c5985a252870a126dc8761cdaa594b09222acd9954685c9975991299b2b0be3e59d1a4a55386369cb99462c39e40102a830a0488),(268443657,540643334,17,0xc66c3445030c8917bb7d1c27c53834f0f39366025288b85004102e4cb9772b32257225617c38b3a3479418369cb8a4e19004108c5870b22e58b912b0be1c68f0a726148b5220499),(268443657,542740486,30,0x58b136d5a8795c561ca66f0be3e393974a553860eac59b14c8920081548932229489691646152245ba3621d0a24f8fbe1c69e18),(268443657,572100614,26,0x5c9122e289c2ac58a131b8b86c21900410f8b3e3ef871e81361c8bd6cfab369032a1c285a50e161deeea3b08eb67d59b56285ca5c9830eca8270ba24e8d8a462c3ad0a2423c3ce0418),(268443657,605655046,7,0x4d81122b596daa8e136a4c914e5ca865029418112252e4c19e1e1c6154c509853061c29008082604b932ee7171587fe1bc2f8f8e3c9cba52a9c31b32a0c0a10b44a5081518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(268443657,2686029830,14,0x17204d8f0ef47a973b0973498b2b142c34c709853060e261ae937bb98ec258cab36a8d0a16b44a40c9438509365aeaa43b086461c5a814150045024418b16a246ac9cb870ab830a6449f16401043e34f0c1e),(268443657,537958802,2,0x509cb873c3c6111244291064041193),(268443657,538481042,18,0x4381721429cb870a0c79818202d102),(268443657,538024082,2,0x12272e1cf0f1844291064021193),(268443657,538546322,6,0x40850ee4e5438f28302d4091421102),(268443657,538482962,10,0x10e042857272e1c79818249c286201d102),(268443657,538548242,2,0x47908852d12151064021187),(268443657,538024322,2,0x44a74e9d56a5489b2e8892214150044419193),(268443657,538546562,2,0x44968852d1215106401118b),(268443657,538548482,10,0x428702f262d38f261c113850e19102),(268443657,537958804,1,0x4d4225085),(268443657,538481044,1,0x4d4215089),(268443657,538024084,1,0x4d4215089),(268443657,538546324,1,0x4d4215089),(268443657,538482964,1,0x4d4225085),(268443657,538548244,1,0x4d4225085),(268443657,538024324,1,0x4d4225085),(268443657,538546564,1,0x4d4225085),(268443657,538548484,1,0x4d4225085),(268443657,1610650006,20,0x142c50b10e9640c2a44bb362cd332648c91a7564c0c8b84cad1216ce303384cb3365d18b68589b024d0ab02241e18),(268443657,1610651798,8,0x50a1626eb48b85a950aa449922526d4a1412443c2cc992706940a70648950af0a281261010),(268443657,1610666134,11,0x14e9c0a7375445c2d4a852ea44886040911916297552584918404251a10ac52b126d193),(268443657,1610715286,27,0x10e4c9c60670b83020cd5c65570955a144b32ecc933224e6c881c230d8aa02309aa602309929469f502584915e60470917851c1a7064c0856282a326ac48b),(268443657,1611174038,8,0x50b13686a88b85a95221548932524cda942846923849112a15c1a50285b832f0a281261010),(268443657,1612746902,16,0x17245887449a916c089912524d3c65270a3164d8125a144b832c08b02861008),(268443657,1614844054,5,0x4991024b83240c0ba14195066449b83448c58a1aa82e16a548997860a202021689),(268443657,1644204182,16,0x122e48b10f2c49c24d81234ac58a6045a155a14a09a7564a316b4485a2549b024c08b02861008),(268443657,1677758614,17,0x102850653248e16c19b176854b332648a49a15248e1248c9bc28a050b70654093022e3030c0a10),(268443657,3758133398,16,0x48b9621c8b18b4ce1766cd30242981126a459928264d5a78caae126c09155a144b832c08b02861008),(268443657,1611174166,20,0x58a162824881863cc881843b60cd8b968f2a40610ed42b52ed0b152468899af56b270c143c5817170859b632809c26b1819c36ab80ac228de58c184d19128c5a70c9c2872ec09342cc08b42a41e18),(268443657,1610668054,18,0x409b0e8507860a33224eba52a9cbc62c9c323261c2d852654181222e3030c0a10),(268443657,1610717206,17,0x10e6a248186e53d51030b52a5dc9b28651240c2e4c9881c470b19604709528a4ca830204b1a7229811c221c9836656894a553970a1e3d79366db8346043132d4a157e7d99b5a242b32e8c393),(268443657,1611175958,24,0x1024d5c55270955a144b832c093022426d0a9412443c2e0d124a1dc192a4540a0a808281221e14),(268443657,1612748822,16,0x122c5ca6c095126c089432264d38f6a8289c22999b2eb42a30e4d81112e0cb834c09302861008),(268443657,1614845974,8,0x1428589bad2a616a542a912648949b521d0a0cc91126943950af0a281261010),(268443657,1644206102,8,0x142858a10d8ca92385a166a5d2852a1d99322689149b521d0a0cc91126943950aa04bc2861010),(268443657,1677760534,8,0x50a1626d0a52470b3264aa976a542a912648949b521d0a0cc91126943950aa04bc2861010),(268443657,3758135318,8,0x1428589b435a51c2cc9926a542a912648949b521d0a0cc91126943950aa04bc2861010),(268443657,1611190294,10,0x1024497064c4355732289c396256132d0ab022c09147060d07562d68512428589b42c4b542dd1b344829928a04a020a0c08)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(268443657,1611239446,7,0x136e4aa0a0308a98e0308eab2aa0612a9cb863122c58b8a030cc701872c40c3934061726c8ec901849272e98b061c68c8a7860a5cb12f281ac3560512c2d8b17c658309525cc08e123740de1ba07f09f4e5c35501d8471b34a4ca8145141810264cbb9265dd03386e811c246680ec238d994e5d29528a0c0a4e1842d121518b),(268443657,1613271062,17,0x4063426d8a088a1e1a511708b972dd1b148c58724682945225c183222e3028c0c10),(268443657,1615368214,18,0x101950b13682892385a9522154893251c183422e3028c0c10),(268443657,1644728342,20,0x40b1428318f2a48e10ed42b52ed0b152248d089122c43cb1270b022d0aad0a1da166048d2b16284a01041e18),(268443657,1678282774,18,0x406542849a92470a8142c8b832a0498a11e6491c21db1768548b60cf0c142c22e3030c0a10),(268443657,3758657558,20,0x4881222d8ab632c57c2c091a2ec089968583ad0ad0a8a2026c589b4286a891865ba36a858aaa5da9524442a91268ca02021e18),(268443657,1610717318,4,0x136e55e51270b932465549c3cca4e1238caae17244c953122c58af56b3324449b2b87857443c24718d9c2cc893beecf9b2e68cb42cd0a8a4819e182826448a974c5618c38b252a292063090a2d1215008),(268443657,1610731654,19,0x12e5c05562e577e7e664ac2cc8974819a166854a19a0a270b83260d04502052d0a264c9978b256114ecd383020cd56b113066859a042944c955a144b324cc8b32e6d18b),(268443657,1611239558,21,0x1362408898e183c239a16502832830a458829725543c28921e172648cb1ab8658d1c24559b526558a16610086850209817225493746361aa33b08e706940a16e0c960c62cd132d48bc30516891094205),(268443657,1612812422,17,0x10d8cd445030d288b84448914fa491c249c1a14e4d9840212140815489322e5dbb0ea0652b58420a34e4c291065f9f665d9925a144b3368c593),(268443657,1614909574,18,0x10d94d815244615429c18112243a14610084850205914f9491c245499566cc2b14a4409342e5d5df157095665d9915a144b3368c593),(268443657,1644269702,19,0x4b9702e30513872a09c2e891a3162bbf3f9344e16648ba40cd0b1a7861a1528b42845020509ab5604bc54170e588b84b6588b84d28302842d12902052944ab322cc9332e6d18b),(268443657,1677824134,27,0x10eb564d02a386c3372906c2154091421e181c9020628ccbd22ccc8b3244e6c8891aa205c2d0a967860a5d50d8434a1c8020856282a326ac48b),(268443657,3758198918,27,0x10e4c99b531645c2e0c1440102d12a20cd5df1570955a144b32ecc933224e6c8b912a54a7d3696125cb68e12258a867069c1931658b52a46d529118493b3465e18288020856282a326ac48b),(268443657,1611255814,25,0x4d81721c68fad22e12ed0a96a641b086172e5ff8b38717d9c27ffd51c3abe8e13e44da72e94a8a4e1918b0e51c1811221c8a91e664ac332256122acdb8345cb252a29206485059840212870816043b92156331586644ac244d342cd0a8a4818a55a255c917850c075a1422916a4409),(268443657,1613336582,17,0xc66c0b888a1e1a511708b972e32889d8477fba386b9f2c9cb9b148c5a70c1ca383022443911eb32257225619913b08e2c5d59b706850b30804240c943a428102c8b102e439512b0ca89d847342c903072811685726cd0a522dc985220499),(268443657,1615433734,7,0x13624089165ffbb785499375cfa72e5540a0ca0c08292ae98ac22a30eb92a70a4c38c2428190080826044932e5dca1586650ec239912a4e891a362939732f0c252a5138610b44a5081518b)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(268443657,3758723078,4,0x4d871ee458f2b1b95c3cdc8e12269754ec2ba27612298b0e566d4992e5558a3090a0617725505098454c7098474a9c2930e0c62458b18dc561b912b091c663b0cc89d8488e3465a1668545240cf0c14462c38987224476f26e5cac332e7611ce0d2b3664b174a545240c6121416b44a50e15008),(268443657,1610652050,2,0x50a0f0c144449010),(268443657,1611174290,2,0x50a0f0c144449010),(268443657,1610717330,2,0x48914e9d3b245c99365c49844290084449193),(268443657,1611239570,2,0x4a462d70e44290084449106),(268443657,1611241490,2,0x47908852d12151064021187),(268443657,1610652052,1,0x4d4225085),(268443657,1611174292,1,0x4d4215089),(268443657,1610717332,1,0x4d4215089),(268443657,1611239572,1,0x4d4215089),(268443657,1611241492,1,0x4d4225085),(2415919113,1610650006,11,0x14e9d3491030b020ecd12766489ba74eddba1aa20616a54a383068cb020488bf365d193),(2415919113,1610657942,8,0x1428548b7f9445c2cc99b6a5c29522e0ca81262858a10e4a9122d99324648bc3051010),(2415919113,1610715286,11,0x14e9d3b1ca48e130ecd125625d99226e9d3b76ee2892385b16aa15a9528e0c1a32488bf365d193),(2415919113,1612746902,8,0x142858a1629a892385b162eecd9a664c9192252831a0cc91370648bc2861010),(2415919113,1644204182,8,0x142850635da166a5cab32648894a1525d0a52470b8344919316a051522a04bc2861010),(2415919113,1611174166,20,0x58a162fea88185a952eecd9a2266bd9c60670997e6cbb42cc08b42a41e18),(2415919113,1610659862,7,0x53a75e2dc81cd28e1706540910c08186a50295226e9d4954470b02051b9622dcaa70c9c2bf365d193),(2415919113,1610717206,7,0x53af4ebdce74470b93261a142c44a9ba6c6a6aa2384a372c648a70adcabf365d193),(2415919113,1612748822,7,0x53a76eddcd944b0b02051c183465b96245e9d36361d9a7260cb0204493f2e6d193),(2415919113,1611182102,8,0x142850b7ca48e136e0d1270648a81262850b162fa892385b16aa15a952eecd9a32488bc3051010),(2415919113,1611239446,27,0x10e3c7af5ee48b60170d301b846885629d9a5625d9930d0a162a1828bb9565540c256b4cb0184b270c165a814a04883122c587668c89932ee80ac301c3e1af032ae100002a29000045c9c644ab22498b061cecd0a332ad809c2ecc9ab603b08e50284cb01b846c9976c05619a03b08e76685199a26bcd01b86681bc3034b6100004c49000023a9c648d3122a4ca8142630e2c94a8d4e182887860a23161df97),(2415919113,1613271062,17,0x1018d0b17e82892385b16245dd9b3451c183222e3028c0c10),(2415919113,1644728342,8,0x50a0c63d0952470b42c4a28d0ed42b52e54894a1425d2923845a814e0d1250248bc2861010),(2415919113,1611247622,5,0x102e43bf558b93245295369cb878f2234a589170800022e48000051ce324c48b83269b952cb8709b38d2ce133aa22e16a548ab1229f9b2e8c38b4818c2428121df892e34a5891708000262c800001d4e324c48bb3269a152cb8709b38d2ce133aa22e16a548a81229e18289c31b4e5c3a5b95da166a5ca54bf129185c349c2e11ca04b83419c195028db72e59e1430551871680208),(2415919113,1613336582,4,0x1724d990ac51b16a6df389384d8db77e3dab938655cdc236936245834d8d8b4b619a12000095c40000c648b2e1c9030d0a8c39734ac52b362c4d132c65c8bf1e74e2a000049c100006364493161c1968dacc895a88b86944dc234b240c151872ee0d0a16e44b936648988f22d949c28c5898a343a40c902bc3051008),(2415919113,1610652050,2,0x50a0f0c144449010),(2415919113,1611174290,2,0x50a0f0c144449010),(2415919113,1611239570,2,0x12970e4429106462d008),(2415919113,1611241490,2,0x47911a5524448d165c38c221480417461d106),(2415919113,1619005846,20,0x142c50b10efd2c81855891e2dd9b34cc99232469d98194f099b0ecd3b326d18b68589b024d0ab02241e18),(2415919113,1619007638,8,0x142858a162fd2c8786a683c2a05091eecd9a664c9192252854a16f3443c26d993245540970648bc2861010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(2415919113,1619013782,11,0x17edc8562a48832ac48f91628f34a3848a02061d9a10ac53b32ac4ab1e6d193),(2415919113,1652560022,11,0x5f916e9688c2e0c1a10ac52f1cbc6ab123e44faa93b08e923442b14ac4ab1e6d193),(2415919113,1619007766,21,0x5ca152843955030ccb01853860a1d99324588b5a78c0ae126c093832158112062850d92030b32649a166a148bc30d0814),(2415919113,1619530006,7,0x12e5cf973ce347c353694dc2513160d14ad4d663b0948c592954e1828e143449b972ed289c22978e4e184af1a9c2bf363d18b),(2415919113,1619015702,8,0x50a1624dfb1421d52b5853854e1978e50283b32648d0f726c4992252854a16f3a51c26d99324a049570648bc2861010),(2415919113,1619073046,26,0x5c9122c5fb49030dc5018578e1a3dd9b322454f9d03ed619f2c06e11a9c2bb328c99b0c1ea81ac2fcd8f943a7d301b846d9a60670997e6c7aa1ca048a1052ddf9126e280c2bc70d14a63923018578e0cb428d123d18727239240c225d0a36e0cbc28e0418),(2415919113,1619531798,8,0x50a162858bfdd2ce1eea6b0a814247bb36689192252831b7cb68e136e0d2814548b832a04bc2861010),(2415919113,1621104662,8,0x50a162c50877e5651c36ca8e1129c2af1cbc6a70c3c3bb36cc9913464914a1418b32645c19706893c2861010),(2415919113,1652561942,8,0x142850a52470b326a05491aa04917068918a142c31d92470b42c55993344493c3051010),(2415919113,1619537942,7,0x4b973e5a9b0ecd393065408143849b972e5289c2a040914bc7270c9c2bf363d18b),(2415919113,1619595286,7,0x12e5cf973ec587668cd048185c993039408143449b976e5da48185408149c2af1a644bf363d18b),(2415919113,1621626902,17,0x406342c50bf2e5a814269651c2a448b1e49d9b3451c183222e3028c0c10),(2415919113,1653084182,7,0x12e5a996a050812bc6a70a3e5cf9f2e04a693866389c29c30520a040a1c344bf1e6d18b),(2415919113,1619015942,4,0x50a942a5087152850ecc9922c44a98a1435491c2cc99268588b42a902bc3051010),(2415919113,1619073286,7,0x5f9b3d744385030d964e030996a44abc3052680ec2105270c382ada4d030a508146a9a7455349c29429525ca24e122369b2b890e061d52030856855b066810a16766893922e4c19126e253a76edc0e09875811c2d0a947060d1924442270cbc7270abc6bf363d193),(2415919113,1619532038,4,0x50a152854595130c7b950f0a61c3d3070d1ed583c29468f4a1d2060a589152262850d52470b42c4920568548bc3051010),(2415919113,1621104902,4,0x142854a0c6db834e4d99664c9162262850d92470b32649a1622902bc3051010),(2415919113,1652562182,4,0x50a152843996470a60c1d9932258918a0c6833244c8b42a902bc3051010),(2415919113,1619538182,7,0x12e5a997631289c2e48907668539306449b972ee289c2bc70a4e144bf363d18b),(2415919113,1653084422,17,0xc6050a1515444c31ee551c29870f4c1c347b56470a51a3d28748182962461a140856e3028c0c10),(2415919113,1619081222,25,0x172049b54d944d52170856c19a152c49c91764cdf153585d9b34a05091122458bf1e5289c2bc7074819a161eecd9a14d0aa40a25008085205bbf21547a592b0d250b8589522157061c2aae248b842d12ae4889461c79391d5256114e449b7069e1408e0418),(2415919113,1652627462,9,0x1014c78f22543eee270937e6cd189c2978e485030f94d270af1e1e3a40cb47a50e14684b96ad369078594e5c39b062c1d99324fc79b8d3a2270a3c3f150d867f151b846a70a9c7870d2871a5028a2008a0c08),(2415919113,1619007890,2,0x14283c30511934449010),(2415919113,1619530130,2,0x4b96fcd8f442918b),(2415919113,1619073170,2,0x489159b164449e14126110a4021106),(2415919113,1619532050,2,0x50a0f0c144449010),(2415919113,1619597330,8,0x4285721566c5831424a04a83029002),(2415919113,1619597570,2,0x119746a963b0961e391874419004444910a)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def data : List Entry := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22)
end Cert26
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
  ids2105353.map (fun h => (2105353,h)) ++ (ids268443657.map (fun h => (268443657,h)) ++ (ids2415919113.map (fun h => (2415919113,h)) ++ ([])))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) (subd : D ∈ ([2105353, 268443657, 2415919113] : List Nat)) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact False.elim ((by decide : 1 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 9 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 129 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 2147483649 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact False.elim ((by decide : 22 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 8201 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 268435465 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : 278 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 105 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 32790 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 16777238 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 134217750 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · exact False.elim ((by decide : 24585 ∉ ([2105353, 268443657, 2415919113] : List Nat)) subd)
    · refine ⟨_,_,_,work2105353,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work268443657,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2415919113,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (subd : D ∈ ([2105353, 268443657, 2415919113] : List Nat)) (hd : D ∈ charts (count u x))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
